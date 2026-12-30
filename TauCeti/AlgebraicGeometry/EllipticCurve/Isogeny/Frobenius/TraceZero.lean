/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.QuadraticExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.KernelCard
import TauCeti.FieldTheory.Finite.Card
import TauCeti.GroupTheory.FiniteAbelian.InvariantFactors
import TauCeti.LinearAlgebra.Basis.Card

/-!
# Elliptic curves of Frobenius trace zero over the quadratic extension

Let `W` be an elliptic curve over a finite field `F` with `q` elements whose Frobenius trace is
`0`, and let `E/F` have degree `2`. The `q`-power Frobenius `π` satisfies `π² = -q`. On points over
`E` the map `π²` raises coordinates to the power `q² = #E`, which is the identity, so every point
`P ∈ W(E)` satisfies `P = -q P`, that is `(q + 1) P = 0`. Moreover `#W(E) = (q + 1)²`.

For a divisor `d` of `n = q + 1`, multiplication by `d` on `W(E)` has kernel `W(E)[d]`, of order at
most `d²`, and image inside `W(E)[n / d]`, of order at most `(n / d)²`. The two orders multiply to
`#W(E) = n²`, so both bounds are equalities, and `W(E) ≃ (ℤ/n)²`. As `n` is invertible in `E`, the
whole geometric `n`-torsion of `W` is therefore defined over `E`.

For `q = 3` this says that the `4`-torsion of a curve of trace zero over `𝔽₃`, such as
`y² = x³ - x`, is rational over `𝔽₉`. For `q = 2` it says that the `3`-torsion of a curve of trace
zero over `𝔽₂`, such as `y² + y = x³`, is rational over `𝔽₄`.

## Main results

All are for an elliptic curve `W` over `F` of Frobenius trace `0` and `E/F` of degree `2`.

* `WeierstrassCurve.natCard_point_baseChange_of_frobeniusTrace_eq_zero`: `#W(E) = (q + 1)²`.
* `WeierstrassCurve.card_add_one_nsmul_eq_zero_of_frobeniusTrace_eq_zero`: every point of `W(E)` is
  killed by `q + 1`.
* `WeierstrassCurve.natCard_torsionBy_of_frobeniusTrace_eq_zero`: `#W(E)[d] = d²` for `d ∣ q + 1`.
* `WeierstrassCurve.nonempty_basis_torsionBy_of_frobeniusTrace_eq_zero`: `W(E)[d]` has a basis of
  two points over `ℤ/d` for `d ∣ q + 1`.
* `WeierstrassCurve.natCard_basis_torsionBy_of_frobeniusTrace_eq_zero`: `W(E)[d]` has `|GL₂(ℤ/d)|`
  ordered bases for `d ∣ q + 1`.
* `WeierstrassCurve.nonempty_point_addEquiv_of_frobeniusTrace_eq_zero`: `W(E) ≃ (ℤ/(q + 1))²`.
* `WeierstrassCurve.torsionBaseChange_bijective_of_frobeniusTrace_eq_zero`: for every field `L`
  over `E`, the `(q + 1)`-torsion of `W(E)` maps bijectively onto that of `W(L)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.4 and V.2.3.1.
-/

public section

open WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] (W : WeierstrassCurve F)
  [W.IsElliptic]

/-- **The point count at trace zero**: if `W` has Frobenius trace `0` over a field with `q`
elements, then it has `(q + 1)²` points over the quadratic extension. -/
theorem natCard_point_baseChange_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) : Nat.card (W⁄E).toAffine.Point = (Nat.card F + 1) ^ 2 := by
  have : Module.Finite F E := Module.finite_of_finrank_eq_succ hE
  have : Finite E := Module.finite_of_finite F
  have h := W.pointCount_baseChange_of_finrank_eq_two hE
  have hF := W.frobeniusTrace_def
  rw [hW] at h hF
  rw [pointCount_eq_card_point] at h
  zify
  linear_combination h + (Nat.card F + 1 : ℤ) * hF

variable [DecidableEq E]

/-- **At trace zero, `q + 1` kills the points over the quadratic extension**: the `q`-power
Frobenius `π` satisfies `π² = -q`, and `π²` fixes the points over the quadratic extension. -/
theorem card_add_one_nsmul_eq_zero_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) (P : (W⁄E).toAffine.Point) : (Nat.card F + 1) • P = 0 := by
  have : Module.Finite F E := Module.finite_of_finrank_eq_succ hE
  have : Finite E := Module.finite_of_finite F
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  have h := TauCeti.Isogeny.map_frobeniusAlgHom_map_frobeniusAlgHom W.toAffine P
  rw [hW, zero_smul, zero_sub, Point.map_map] at h
  -- `π ∘ π` is the power map of exponent `q² = #E`
  have hid : (FiniteField.frobeniusAlgHom F E).comp (FiniteField.frobeniusAlgHom F E) =
      AlgHom.id F E := by
    ext x
    have hx : x ^ Fintype.card E = x := FiniteField.pow_card x
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hE, sq] at hx
    simp [← pow_mul, hx]
  have hP : Point.map (W' := W) (AlgHom.id F E) P = P := by
    cases P <;> rfl
  rw [hid, hP] at h
  rw [add_nsmul, one_nsmul]
  nth_rewrite 2 [h]
  exact add_neg_cancel _

/-- At trace zero, the `(q + 1)`-torsion over the quadratic extension is everything. -/
theorem torsionBy_card_add_one_eq_top_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) :
    AddSubgroup.torsionBy (W⁄E).toAffine.Point ((Nat.card F + 1 : ℕ) : ℤ) = ⊤ :=
  eq_top_iff.2 fun P _ ↦ AddSubgroup.torsionBy.nsmul_iff.2
    (W.card_add_one_nsmul_eq_zero_of_frobeniusTrace_eq_zero hW hE P)

/-- **At trace zero, `W` has full `d`-torsion over the quadratic extension for `d ∣ q + 1`**:
multiplication by `d` on the group `W(E)` of order `(q + 1)²` has kernel `W(E)[d]` and image
inside `W(E)[(q + 1) / d]`, and `n`-torsion has at most `n²` elements. -/
theorem natCard_torsionBy_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) {d : ℕ} (hd : d ∣ Nat.card F + 1) :
    Nat.card (AddSubgroup.torsionBy (W⁄E).toAffine.Point (d : ℤ)) = d ^ 2 := by
  set G := (W⁄E).toAffine.Point
  obtain ⟨e, he⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at he
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hG : Nat.card G = (d * e) ^ 2 := by
    rw [W.natCard_point_baseChange_of_frobeniusTrace_eq_zero hW hE, he]
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have hle (n : ℕ) (hn : n ≠ 0) : Nat.card (AddSubgroup.torsionBy G (n : ℤ)) ≤ n ^ 2 := by
    simpa using (W⁄E).natCard_torsionBy_le_natAbs_sq (n := n) (by exact_mod_cast hn)
  let φ : G →+ G := nsmulAddMonoidHom d
  have hker : φ.ker = AddSubgroup.torsionBy G (d : ℤ) := by
    ext P
    rw [AddMonoidHom.mem_ker, AddSubgroup.torsionBy.nsmul_iff, nsmulAddMonoidHom_apply]
  have hrange : φ.range ≤ AddSubgroup.torsionBy G (e : ℤ) := by
    rintro _ ⟨P, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, nsmulAddMonoidHom_apply, ← mul_nsmul, ← he]
    exact W.card_add_one_nsmul_eq_zero_of_frobeniusTrace_eq_zero hW hE P
  have hcard := AddSubgroup.card_ker_mul_card_range φ
  rw [hker, hG, mul_pow] at hcard
  refine (hle d hd0).antisymm (Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < e ^ 2))
  rw [← hcard]
  exact Nat.mul_le_mul_left _ ((AddSubgroup.card_le_of_le hrange).trans (hle e he0))

/-- **At trace zero, `W(E)[d]` has a basis of two points over `ℤ/d` for `d ∣ q + 1`**, where `E` is
the quadratic extension of the field `F` with `q` elements. The basis is noncanonical, so the
result asserts its existence. -/
theorem nonempty_basis_torsionBy_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) {d : ℕ} (hd : d ∣ Nat.card F + 1) :
    Nonempty (Module.Basis (Fin 2) (ZMod d)
      (AddSubgroup.torsionBy (W⁄E).toAffine.Point (d : ℤ))) := by
  obtain ⟨e⟩ := (TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff
    (G := (W⁄E).toAffine.Point) (r := 2) (ne_zero_of_dvd_ne_zero (Nat.card F).succ_ne_zero hd)).2
      fun _ hc ↦ W.natCard_torsionBy_of_frobeniusTrace_eq_zero hW hE (hc.trans hd)
  exact ⟨.ofEquivFun { e with map_smul' := ZMod.map_smul e }⟩

/-- **At trace zero, `W(E)[d]` has `|GL₂(ℤ/d)|` ordered bases for `d ∣ q + 1`**, where `E` is the
quadratic extension of the field `F` with `q` elements. -/
theorem natCard_basis_torsionBy_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) {d : ℕ} (hd : d ∣ Nat.card F + 1) :
    Nat.card (Module.Basis (Fin 2) (ZMod d)
      (AddSubgroup.torsionBy (W⁄E).toAffine.Point (d : ℤ))) = Nat.card (GL (Fin 2) (ZMod d)) := by
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy_of_frobeniusTrace_eq_zero hW hE hd
  exact b.natCard_eq_natCard_GL

/-- **At trace zero, `W(E) ≃ (ℤ/(q + 1))²`** for the quadratic extension `E` of the field `F`
with `q` elements. -/
theorem nonempty_point_addEquiv_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) :
    Nonempty ((W⁄E).toAffine.Point ≃+ ZMod (Nat.card F + 1) × ZMod (Nat.card F + 1)) := by
  obtain ⟨e⟩ := (TauCeti.AddCommGroup.nonempty_torsionBy_addEquiv_pi_zmod_iff
    (G := (W⁄E).toAffine.Point) (r := 2) (Nat.card F).succ_ne_zero).2 fun _ hd ↦
      W.natCard_torsionBy_of_frobeniusTrace_eq_zero hW hE hd
  exact ⟨((AddEquiv.addSubgroupCongr
    (W.torsionBy_card_add_one_eq_top_of_frobeniusTrace_eq_zero hW hE)).trans
      AddSubgroup.topEquiv).symm.trans
        (e.trans (LinearEquiv.finTwoArrow ℕ (ZMod (Nat.card F + 1))).toAddEquiv)⟩

/-- **At trace zero, the geometric `(q + 1)`-torsion is defined over the quadratic extension**:
for any field `L` over `E`, the points of order dividing `q + 1` over `E` map bijectively onto
those over `L`. -/
theorem torsionBaseChange_bijective_of_frobeniusTrace_eq_zero (hW : W.frobeniusTrace = 0)
    (hE : Module.finrank F E = 2) {L : Type*} [Field L] [DecidableEq L] [Algebra F L]
    (ψ : E →ₐ[F] L) :
    Function.Bijective (W.torsionBaseChange ψ ((Nat.card F + 1 : ℕ) : ℤ)) := by
  refine W.torsionBaseChange_bijective_of_natCard ψ ?_ ?_
  · rw [Int.cast_natCast, Nat.cast_add, TauCeti.FiniteField.natCast_natCard_eq_zero F E,
      zero_add, Nat.cast_one]
    exact one_ne_zero
  · rw [W.natCard_torsionBy_of_frobeniusTrace_eq_zero hW hE dvd_rfl, Int.natAbs_natCast]

end WeierstrassCurve
