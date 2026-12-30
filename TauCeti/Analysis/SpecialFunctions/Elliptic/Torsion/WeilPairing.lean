/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.GroupWithZero.Divisibility
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Translation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Theta
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.WeilPairingFunction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Compatibility
import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# The Weil pairing under complex uniformization

On the Weierstrass curve of a period pair `L`, the algebraic Weil pairing of the points of
`m / N` and `l / N` for two periods `m, l` is `exp((η(l) m - η(m) l) / N)`, where `η` is the
quasi-period map. In particular the ordered frame `(τ / N, 1 / N)` on the lattice `ℤ τ + ℤ`
has pairing `exp(2π i / N)`. This fixes the root of unity for passing from a full level
structure to a multiplicative marking.

For positive `N = m * k`, multiplication by `k` sends the point of `u / N` to that of
`u / m` for every period `u`. The pairing of two such points is raised to the `k`th
power under this change of level (`PeriodPair.weilPairing_torsionEquivLatticeQuotient_symm_mk_pow`).

The pairing is compatible with the isogenies of lattice curves and their duals. Let `c ≠ 0` with
`c Λ ⊆ Λ'` and `d = [Λ' : c Λ]`, so that `z ↦ c z` induces an isogeny `E_Λ → E_{Λ'}` of degree
`d` whose dual is induced by `z ↦ (d / c) z` (`PeriodPair.dual_scalarIsogeny`). For `m ∈ Λ` and
`l ∈ Λ'`, the pairing on `E_{Λ'}` of the points of `c m / N` and `l / N` is the pairing on `E_Λ`
of the points of `m / N` and `(d / c) l / N`
(`PeriodPair.weilPairing_torsionEquivLatticeQuotient_symm_mk_mul`), and for `m, l ∈ Λ` the pairing
of the points of `c m / N` and `c l / N` is the `d`th power of that of the points of `m / N` and
`l / N` (`PeriodPair.weilPairing_torsionEquivLatticeQuotient_symm_mk_mul_mul`). A homothety
`Λ' = c Λ` has `d = 1`, so it preserves the pairing.

For `N ≥ 1` and `Im(ω₂ / ω₁) > 0`, `PeriodPair.weilPairing_coordinates_of_im_pos`
gives the pairing `exp(-2π i (a d - b c) / N)` for integer coordinate rows `(a, b)`
and `(c, d)`. For `Im(ω₂ / ω₁) < 0`, `PeriodPair.weilPairing_coordinates_of_im_neg`
gives the inverse value. For `τ` in the upper half-plane, the frame `(τ / N, 1 / N)`
has rows `(0, 1)` and `(1, 0)` in the basis `(1, τ)`. In the basis `(τ, 1)` the rows
are reversed, so the determinant and the orientation both change sign. In that basis the
pairing is `exp(2π i / N)` exactly when the determinant is `1` modulo `N`
(`UpperHalfPlane.weilPairing_periodPair_eq_exp_iff`).

The function `PeriodPair.weilPairingFunction` constructed from Weierstrass sigma represents
a rational function of divisor `[N]^*(P(l / N)) - [N]^*(O)`. The comparison of places with
analytic orders identifies the divisor even when the two fibres coincide. The comparison
of translations then computes `TauCeti.Isogeny.algebraMap_weilPairing` in the field of
meromorphic functions on the torus. For the theta product,
`UpperHalfPlane.exists_torsionTheta_functionField` constructs a rational lift with the Weil
pairing divisor and shows that its translation quotients give the determinant character.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8 and VI.3.
* B. Conrad, *Modular curves and their analytic families*, Proposition 7.16.
-/

public section

open Complex TauCeti TauCeti.Isogeny TauCeti.RiemannSurface WeierstrassCurve.Affine
open TauCeti.AlgebraicGeometry
open scoped Real UpperHalfPlane

namespace PeriodPair

variable (L : PeriodPair) (N : ℕ) [NeZero N]

open scoped Classical in
/-- An elliptic function with these orders represents a nonzero rational function with
divisor `[N]^*(P(w)) - [N]^*(O)` on the lattice curve. -/
theorem exists_principal_eq_weilPairingDivisor_of_order (w : ℂ)
    {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f)
    (hord : ∀ z : ℂ, _root_.meromorphicOrderAt f z =
      ((if N * z - w ∈ L.lattice then 1 else 0) -
        (if N * z ∈ L.lattice then 1 else 0) : ℤ)) :
    ∃ g : L.weierstrassCurve.toAffine.FunctionFieldˣ,
      L.functionFieldEquiv g = hf.toMeromorphicFunction ∧
      Divisor.principal L.weierstrassCurve.toAffine.isFunctionField g =
        weilPairingDivisor L.weierstrassCurve
          (psiFunctionField_ne_zero _ (n := N) (by simp [NeZero.ne N]))
          (L.weierstrassPoint w) := by
  classical
  obtain ⟨g, hg⟩ := L.functionFieldEquiv.surjective hf.toMeromorphicFunction
  have horder (z : ℂ) := (hf.order_toMeromorphicFunction_mk z).trans (hord z)
  have hg₀ : g ≠ 0 := by
    intro h
    have h0 := horder 0
    rw [← hg, h, map_zero, AddValuation.map_zero] at h0
    exact WithTop.coe_ne_top h0.symm
  refine ⟨Units.mk0 g hg₀, hg, ?_⟩
  apply WeilDivisor.ext
  intro v
  obtain ⟨P, hP⟩ := L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace.surjective
    ⟨v, v.degree_eq_one_of_isAlgClosed_of_isFunctionField
      L.weierstrassCurve.toAffine.isFunctionField⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hv := congrArg Subtype.val hP
  dsimp only at hv
  have hN : ((N : ℤ) : ℂ) ≠ 0 := by simp [NeZero.ne N]
  -- The order at P(z) counts the two fibres through Nz, with opposite signs.
  rw [← hv, Divisor.coeff_principal, Units.val_mk0,
    ord_pointEquivDegreeOnePlace_weierstrassPoint, hg, horder, WithTop.untopD_coe]
  rw [weilPairingDivisor_def, ← map_sub, coeff_divisorPullback_mulByIntIsogeny _ hN,
    ← WeilDivisor.pointDifference.eq_def, WeilDivisor.coeff_pointDifference,
    ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
  simp only [Subtype.val_inj, Equiv.apply_eq_iff_eq, natCast_zsmul, ← weierstrassPoint_nsmul,
    nsmul_eq_mul, weierstrassPoint_eq_zero_iff, weierstrassPoint_eq_weierstrassPoint_iff]

/-- The multiplier for translation by `m / N` of the Weil pairing function for `l / N`
is the algebraic Weil pairing of the corresponding division points. -/
private theorem weilPairing_eq_of_weilPairingFunction_add_div (m l : L.lattice) (u : ℂ)
    (hu : ∀ z : ℂ, L.weilPairingFunction N l (z + m / N) = u * L.weilPairingFunction N l z) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l))).toMul : ℂˣ) : ℂ) = u := by
  obtain ⟨g, hg, hdiv⟩ := L.exists_principal_eq_weilPairingDivisor_of_order N (l / N)
    (L.isEllipticFunction_weilPairingFunction N l) (L.meromorphicOrderAt_weilPairingFunction N l)
  rw [← coe_torsionEquivLatticeQuotient_symm_mk] at hdiv
  apply (algebraMap ℂ L.weierstrassCurve.toAffine.FunctionField).injective
  rw [algebraMap_weilPairing _ _ _ hdiv, coe_torsionEquivLatticeQuotient_symm_mk]
  exact L.translation_div_eq_of_add (L.isEllipticFunction_weilPairingFunction N l) hg
    (Filter.Eventually.of_forall hu)

/-- **The Weil pairing in periods.** For `S = P(m / N)` and `T = P(l / N)`, the value of
`e_N(S, T)` is the exponential of the alternating quasi-period form divided by `N`. -/
theorem weilPairing_torsionEquivLatticeQuotient_symm_mk (m l : L.lattice) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l))).toMul : ℂˣ) : ℂ) =
      cexp ((L.quasiPeriod l * m - L.quasiPeriod m * l) / N) :=
  L.weilPairing_eq_of_weilPairingFunction_add_div N m l _ (L.weilPairingFunction_add_div N l m)

variable {N} in
/-- For positive `N = m * k`, the points `P` and `Q` of `u / N` and `v / N` satisfy
`e_N(P, Q)^k = e_m(kP, kQ)` in `ℂˣ`, with `kP` and `kQ` represented by `u / m` and `v / m`. -/
theorem weilPairing_torsionEquivLatticeQuotient_symm_mk_pow {m k : ℕ} (hk : m * k = N)
    (u v : L.lattice) :
    letI : NeZero m := .of_dvd (Dvd.intro k hk)
    ((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk u))
      ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk v))).toMul : ℂˣ) ^ k =
    ((weilPairing L.weierstrassCurve m (NeZero.ne _)
      ((L.torsionEquivLatticeQuotient m).symm (Submodule.Quotient.mk u))
      ((L.torsionEquivLatticeQuotient m).symm (Submodule.Quotient.mk v))).toMul : ℂˣ) := by
  have : NeZero m := .of_dvd (Dvd.intro k hk)
  have hk₀ : (k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hk.trans_ne (NeZero.ne N)))
  apply coe_weilPairing_pow_eq_coe_weilPairing_nsmul _ (NeZero.ne _) (NeZero.ne _) hk <;>
    simp only [coe_torsionEquivLatticeQuotient_symm_mk, nsmul_weierstrassPoint, ← hk,
      Nat.cast_mul, div_mul_eq_div_div, mul_div_cancel₀ _ hk₀]

section Isogeny

variable {L' : PeriodPair} (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice)

/-- **The dual isogeny is adjoint for the Weil pairing, in periods.** Let `c ≠ 0` with
`c Λ ⊆ Λ'` and `d = [Λ' : c Λ]`. For `m ∈ Λ` and `l ∈ Λ'`, the pairing on `E_{Λ'}` of the
points of `c m / N` and `l / N` equals the pairing on `E_Λ` of the points of `m / N` and
`(d / c) l / N`, since `z ↦ (d / c) z` induces the dual of the isogeny induced by `z ↦ c z`. -/
theorem weilPairing_torsionEquivLatticeQuotient_symm_mk_mul (m : L.lattice) (l : L'.lattice) :
    weilPairing L'.weierstrassCurve N (NeZero.ne _)
        ((L'.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk ⟨c * m, h m m.property⟩))
        ((L'.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l)) =
      weilPairing L.weierstrassCurve N (NeZero.ne _)
        ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
        ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk
          ⟨((c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup / (c : ℂ)) * l,
            relIndex_div_mul_mem_lattice c l.property⟩)) := by
  apply (scalarIsogeny c h).weilPairing_eq_weilPairing_dual N (NeZero.ne _)
  · simp [mul_div_assoc]
  · simp [dual_scalarIsogeny, mul_div_assoc]

/-- **An isogeny of lattice curves raises the Weil pairing to the power of its degree, in
periods.** Let `c ≠ 0` with `c Λ ⊆ Λ'` and `d = [Λ' : c Λ]`. For `m, l ∈ Λ`, the pairing on
`E_{Λ'}` of the points of `c m / N` and `c l / N` is `d` times, additively, the pairing on `E_Λ`
of the points of `m / N` and `l / N`. For a homothety `Λ' = c Λ` the index is `1`. -/
theorem weilPairing_torsionEquivLatticeQuotient_symm_mk_mul_mul (m l : L.lattice) :
    weilPairing L'.weierstrassCurve N (NeZero.ne _)
        ((L'.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk ⟨c * m, h m m.property⟩))
        ((L'.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk ⟨c * l, h l l.property⟩)) =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup •
        weilPairing L.weierstrassCurve N (NeZero.ne _)
          ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk m))
          ((L.torsionEquivLatticeQuotient N).symm (Submodule.Quotient.mk l)) := by
  rw [← degree_scalarIsogeny c h]
  apply (scalarIsogeny c h).weilPairing_eq_degree_nsmul_weilPairing N (NeZero.ne _) <;>
    simp [mul_div_assoc]

end Isogeny

/-- For `N ≥ 1` and `Im(ω₂ / ω₁) > 0`, the points represented by `(a ω₁ + b ω₂) / N`
and `(c ω₁ + d ω₂) / N` have Weil pairing `exp(-2π i (a d - b c) / N)` for any
integer lifts of their coordinates modulo `N`. -/
theorem weilPairing_coordinates_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) (a b c d : ℤ) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivCoordinates N).symm ![a, b])
      ((L.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (-(2 * π * I * (a * d - b * c) / N)) := by
  simp only [torsionEquivCoordinates_symm_intCast]
  apply L.weilPairing_eq_of_weilPairingFunction_add_div
  apply L.weilPairingFunction_add_div_of_im_pos h <;> simp [zsmul_eq_mul]

/-- For `N ≥ 1` and `Im(ω₂ / ω₁) < 0`, the points represented by `(a ω₁ + b ω₂) / N`
and `(c ω₁ + d ω₂) / N` have Weil pairing `exp(2π i (a d - b c) / N)` for any
integer lifts of their coordinates modulo `N`. -/
theorem weilPairing_coordinates_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) (a b c d : ℤ) :
    (((weilPairing L.weierstrassCurve N (NeZero.ne _)
      ((L.torsionEquivCoordinates N).symm ![a, b])
      ((L.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I * (a * d - b * c) / N) := by
  simp only [torsionEquivCoordinates_symm_intCast]
  apply L.weilPairing_eq_of_weilPairingFunction_add_div
  apply L.weilPairingFunction_add_div_of_im_neg h <;> simp [zsmul_eq_mul]

end PeriodPair

namespace UpperHalfPlane

variable (τ : ℍ) (N : ℕ) [NeZero N]

/-- The theta product for `(r + sτ)/N` lifts to a rational function with the Weil
pairing divisor. Its translation quotients give the determinant character directly,
so `algebraMap_weilPairing` applies without the quasi-period formula. -/
theorem exists_torsionTheta_functionField (r s : ℤ) :
    ∃ g : τ.periodPair.weierstrassCurve.toAffine.FunctionFieldˣ,
      τ.periodPair.functionFieldEquiv g =
        (τ.isEllipticFunction_torsionTheta N r s).toMeromorphicFunction ∧
      Divisor.principal τ.periodPair.weierstrassCurve.toAffine.isFunctionField g =
        weilPairingDivisor τ.periodPair.weierstrassCurve
          (psiFunctionField_ne_zero _ (n := N) (by simp [NeZero.ne N]))
          (τ.periodPair.weierstrassPoint ((r + s * (τ : ℂ)) / N)) ∧
      ∀ a b : ℤ, translation τ.periodPair.weierstrassCurve.toAffine
        (Point.equivBaseChangeSelf _
          (τ.periodPair.weierstrassPoint ((a + b * (τ : ℂ)) / N))) g / g =
          algebraMap ℂ τ.periodPair.weierstrassCurve.toAffine.FunctionField
            (cexp (2 * π * I / N) ^ (r * b - a * s)) := by
  have hf := τ.isEllipticFunction_torsionTheta N r s
  obtain ⟨g, hg, hd⟩ := τ.periodPair.exists_principal_eq_weilPairingDivisor_of_order N
    ((r + s * (τ : ℂ)) / N) hf (τ.meromorphicOrderAt_torsionTheta (NeZero.ne N) r s)
  exact ⟨g, hg, hd, fun a b ↦ τ.periodPair.translation_div_eq_of_add hf hg
    (Filter.Eventually.of_forall (τ.torsionTheta_add N r s a b))⟩

/-- **The determinant formula for the Weil pairing.** In the ordered basis `(τ, 1)`,
the pairing of the division points of `m = aτ + b` and `l = cτ + d` is `ζ_N^(ad - bc)`. -/
theorem weilPairing_periodPair (a b c d : ℤ) :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![a, b])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I * (a * d - b * c) / N) :=
  τ.periodPair.weilPairing_coordinates_of_im_neg N τ.periodPair_im_div_neg a b c d

/-- In the ordered basis `(τ, 1)`, the pairing of the division points of `m = aτ + b` and
`l = cτ + d` is the power of `ζ_N = exp(2π i / N)` with exponent the determinant `ad - bc`. -/
theorem weilPairing_periodPair_eq_zpow (a b c d : ℤ) :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![a, b])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N) ^ (a * d - b * c) := by
  rw [weilPairing_periodPair, ← exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- **The standard torsion frame** `(τ / N, 1 / N)` has Weil pairing `exp(2π i / N)`. -/
@[simp]
theorem weilPairing_periodPair_standard :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![1, 0])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![0, 1])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N) := by
  simpa using τ.weilPairing_periodPair N 1 0 0 1

/-- **The determinant criterion for the Weil pairing.** In the ordered basis `(τ, 1)`, the
division points of `m = aτ + b` and `l = cτ + d` have Weil pairing `ζ_N = exp(2π i / N)` exactly
when `ad - bc ≡ 1 mod N`. -/
theorem weilPairing_periodPair_eq_exp_iff (a b c d : ℤ) :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![a, b])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![c, d])).toMul : ℂˣ) : ℂ) =
      cexp (2 * π * I / N) ↔ ((a * d - b * c : ℤ) : ZMod N) = 1 := by
  simpa only [weilPairing_periodPair_eq_zpow, zpow_one, Int.cast_one] using
    (isPrimitiveRoot_exp N (NeZero.ne N)).zpow_eq_zpow_iff_intCast_eq (NeZero.ne N)
      (a * d - b * c) 1

/-- Reversing the lattice frame inverts the distinguished root of unity. -/
@[simp]
theorem weilPairing_periodPair_standard_swap :
    (((weilPairing τ.periodPair.weierstrassCurve N (NeZero.ne _)
      ((τ.periodPair.torsionEquivCoordinates N).symm ![0, 1])
      ((τ.periodPair.torsionEquivCoordinates N).symm ![1, 0])).toMul : ℂˣ) : ℂ) =
      (cexp (2 * π * I / N))⁻¹ := by
  rw [← neg_weilPairing]
  simp

end UpperHalfPlane
