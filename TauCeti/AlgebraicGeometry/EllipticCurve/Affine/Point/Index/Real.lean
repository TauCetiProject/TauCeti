/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.ComponentCount
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapEquiv
-- Proof-only: `|c| Ω(W₁) · [W₂(ℝ) : φ(W₁(ℝ))] = #ker φ(ℝ) · Ω(W₂)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RealPeriod
-- Proof-only: `[n]` is `n • id`, it pulls `ω` back to `n ω`, and `deg (n • f) = n² deg f`
-- (`MulByInt.Separability` re-exports `MulByInt.Hom`).
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.GroupTheory.Index.NSmul
-- Proof-only: the real roots of the two-division cubic and the points of order two over them.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.OneRealRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant

/-!
# The cokernel of an isogeny on real points

Let `E` be an elliptic curve over `ℝ`. For a natural number `n ≠ 0`,

`n · #(E(ℝ) ⧸ n E(ℝ)) = #E(ℝ)[n]`.

So the local factor `#(E(ℝ) ⧸ n E(ℝ)) / #E(ℝ)[n]` of multiplication by `n` at a real place is
`1 / n`, the inverse of the absolute value `|n| = n`. This is the archimedean counterpart of
`WeierstrassCurve.index_range_nsmul_eq_natCard_torsionBy_mul`, where the local factor at a finite
place `u` is `#(O_u ⧸ n O_u)`, the inverse of the normalised absolute value of `n` at `u`. It
reflects `E(ℝ) ≅ ℝ/ℤ × (ℤ/2ℤ)^ε`, but the proof does not use that structure. It reads the equality
off the real period: `[n]` pulls the invariant differential back to `n ω`, so the transformation
formula `|c| Ω(W₁) · [W₂(ℝ) : φ(W₁(ℝ))] = #ker φ(ℝ) · Ω(W₂)`
(`TauCeti.Isogeny.abs_mul_realPeriod_mul_index_eq_card_ker_mul`) gives
`n Ω(E) · [E(ℝ) : n E(ℝ)] = #E(ℝ)[n] · Ω(E)`, and `Ω(E) > 0`.

For `n = 2` both sides are explicit. The points of order dividing two are `O` and the points over
the real roots of the two-division cubic `Ψ₂Sq`, which has three real roots when `Δ > 0` and one
when `Δ < 0`. So `#E(ℝ)[2] = 2c` and `#(E(ℝ) ⧸ 2 E(ℝ)) = c`, where `c` is
`WeierstrassCurve.realComponentCount` (`2` if `Δ > 0`, `1` if `Δ < 0`): `E(ℝ)[2]` has four elements
and `E(ℝ) ⧸ 2 E(ℝ)` two when `Δ > 0`, and two and one when `Δ < 0`. These are the values at the
real place in Bhargava and Shankar's computation of the average size of the two-Selmer group,
where the ratio `#(E(ℝ) ⧸ 2 E(ℝ)) / #E(ℝ)[2]` is `1/2` in both cases.

Consequently, for a nonzero morphism `f : E₁ → E₂` over `ℝ` of degree `n`, the local factors
`#(E₂(ℝ) ⧸ f E₁(ℝ)) / #E₁(ℝ)[f]` of `f` and of its dual `f̂` multiply to `1 / n`:

`n · #(E₂(ℝ) ⧸ f E₁(ℝ)) · #(E₁(ℝ) ⧸ f̂ E₂(ℝ)) = #E₁(ℝ)[f] · #E₂(ℝ)[f̂]`,

since `f̂ ∘ f = [n]` (`TauCeti.Isogeny.Hom.index_range_nsmul_mul_card_ker_mul_card_ker_dual`).
This is the archimedean counterpart of
`TauCeti.Isogeny.Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_mul`. Together
with it and the product formula for `n`, the local factors of `f` and `f̂` multiply to `1` over all
places of `ℚ`, which is how they enter Cassels' proof that the Birch–Swinnerton-Dyer quotient is
an isogeny invariant.

## Main results

* `WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy` and
  `WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal`:
  `n · #(E(F) ⧸ n E(F)) = #E(F)[n]` for `n ≠ 0` over `ℝ` and along `F ≃+* ℝ`.
* `TauCeti.Isogeny.Hom.degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual`
  and `..._of_ringEquivReal`: the local cokernel/kernel ratios of a nonzero morphism and of its dual
  over `ℝ` (or along `F ≃+* ℝ`) multiply to the inverse of its degree.
* `WeierstrassCurve.Affine.infinite_point_of_ringEquivReal`: an elliptic curve over a field
  isomorphic to `ℝ` has infinitely many points.
* `WeierstrassCurve.natCard_torsionBy_two_eq_two_mul_realComponentCount` and
  `WeierstrassCurve.index_range_nsmul_two_eq_realComponentCount`: `#E(ℝ)[2] = 2c` and
  `#(E(ℝ) ⧸ 2 E(ℝ)) = c`, with `c = 2` if `Δ > 0` and `c = 1` if `Δ < 0`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5 and III.6.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3.6.
-/

public section

open Polynomial WeierstrassCurve.Affine

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) [W.IsElliptic] {n : ℕ}

/-- **The index of `n E(ℝ)`**: for an elliptic curve over `ℝ` and a natural number `n ≠ 0`,

`n · #(E(ℝ) ⧸ n E(ℝ)) = #E(ℝ)[n]`.

So the local factor `#(E(ℝ) ⧸ n E(ℝ)) / #E(ℝ)[n]` of multiplication by `n` is the inverse of the
absolute value of `n`. -/
theorem mul_index_range_nsmul_eq_natCard_torsionBy (hn : n ≠ 0) :
    n * (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) := by
  have hnR : ((n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn
  let φ := TauCeti.Isogeny.mulByIntIsogeny W.toAffine
    (TauCeti.Isogeny.psiFunctionField_ne_zero W.toAffine hnR)
  have hφ : (TauCeti.Isogeny.Hom.ofIsogeny φ).pointMapHom = nsmulAddMonoidHom n := by
    ext P
    rw [TauCeti.Isogeny.Hom.pointMapHom_apply, TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny,
      TauCeti.Isogeny.Hom.zsmul_pointMap, TauCeti.Isogeny.Hom.id_pointMap, natCast_zsmul,
      nsmulAddMonoidHom_apply]
  have hc : φ.pullbackDifferential (invariantDifferential W.toAffine) =
      (n : ℝ) • invariantDifferential W.toAffine := by
    rw [TauCeti.Isogeny.pullbackDifferential_mulByIntIsogeny_invariantDifferential,
      natCast_zsmul, Nat.cast_smul_eq_nsmul]
  -- `n Ω · [E(ℝ) : n E(ℝ)] = #E(ℝ)[n] · Ω`, and `Ω ≠ 0`
  have h := TauCeti.Isogeny.abs_mul_realPeriod_mul_index_eq_card_ker_mul φ hc
  rw [hφ, TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, Nat.abs_cast] at h
  have h' : (n * (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index : ℝ) * W.realPeriod =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) * W.realPeriod := by
    linear_combination h
  exact_mod_cast mul_right_cancel₀ W.realPeriod_pos.ne' h'

/-- Along a ring isomorphism `e : F ≃+* ℝ`, `n · #(E(F) ⧸ n E(F)) = #E(F)[n]` for `n ≠ 0`. -/
theorem mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal {F : Type*} [Field F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] (e : F ≃+* ℝ) {n : ℕ} (hn : n ≠ 0) :
    n * (nsmulAddMonoidHom (α := W.toAffine.Point) n).range.index =
      Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) := by
  let _ : Algebra F ℝ := e.toRingHom.toAlgebra
  let eqv : W.toAffine.Point ≃+ (W⁄ℝ).toAffine.Point :=
    (Affine.Point.equivBaseChangeSelf W.toAffine).trans
      (Affine.Point.mapEquiv W (AlgEquiv.ofCommutes (e := e) fun _ => rfl))
  rw [eqv.index_range_nsmulAddMonoidHom n, (W⁄ℝ).mul_index_range_nsmul_eq_natCard_torsionBy hn,
    ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy,
    ← TauCeti.natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy, eqv.card_ker_nsmulAddMonoidHom]

/-- **An elliptic curve over a field isomorphic to `ℝ` has infinitely many points.** -/
theorem Affine.infinite_point_of_ringEquivReal {F : Type*} [Field F] (W : Affine F) [W.IsElliptic]
    (e : F ≃+* ℝ) : Infinite W.Point := by
  classical
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  obtain ⟨n, hn, hlt⟩ : ∃ n, n ≠ 0 ∧ Nat.card W.Point < n :=
    ⟨_, Nat.add_one_ne_zero _, Nat.lt_add_one _⟩
  have hidx := WeierstrassCurve.mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal W e hn
  have hle : Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) ≤ Nat.card W.Point :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have := Nat.le_mul_of_pos_right n
    (Nat.pos_of_ne_zero (nsmulAddMonoidHom (α := W.Point) n).range.index_ne_zero_of_finite)
  omega

/-- **The real points of order dividing two**: an elliptic curve over `ℝ` has
`#E(ℝ)[2] = 2 · W.realComponentCount`, that is, four points of order dividing two when `Δ > 0` and
two when `Δ < 0`. The nonzero ones lie over the real roots of the two-division cubic `Ψ₂Sq`, which
has three real roots when `Δ > 0` and one when `Δ < 0`. -/
theorem natCard_torsionBy_two_eq_two_mul_realComponentCount :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2) = 2 * W.realComponentCount := by
  classical
  obtain ⟨e, he, hpos⟩ := Affine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval W.toAffine
  have hroots (x : ℝ) : x ∈ W.twoTorsionPolynomial.roots.toFinset ↔ W.Ψ₂Sq.eval x = 0 := by
    have hne : W.Ψ₂Sq ≠ 0 := fun h ↦ (hpos (lt_add_one e)).ne' (by rw [h, eval_zero])
    rw [Multiset.mem_toFinset, Cubic.roots, ← Ψ₂Sq_eq, mem_roots hne, IsRoot.def]
  -- Mathlib defines `AddSubgroup.torsionBy A 2` as `(Submodule.torsionBy ℤ A 2).toAddSubgroup`,
  -- so the two subtypes have the same carrier.
  rw [show Nat.card (Submodule.torsionBy ℤ W.toAffine.Point 2) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point 2) from rfl, W.natCard_torsionBy_two]
  rcases Affine.one_real_root_or_three_real_roots (W := W.toAffine) he hpos with
    ⟨a, b, hb, hW⟩ | ⟨e₁, e₂, h₁₂, h₂₃, h⟩
  · -- One real root: `e` is the only root and `Δ < 0`.
    have hroot : W.twoTorsionPolynomial.roots.toFinset = {e} := by
      ext x
      have hq : 0 < (x - a) ^ 2 + b ^ 2 := by positivity
      rw [hroots, hW, Finset.mem_singleton]
      constructor
      · intro hx
        simpa [sub_eq_zero, hq.ne'] using hx
      · rintro rfl
        ring
    rw [hroot, Finset.card_singleton,
      realComponentCount_of_nonpos (W.Δ_neg_of_one_real_root hb hW).le]
  · -- Three real roots `e₁ < e₂ < e`, and `Δ > 0`.
    have hroot : W.twoTorsionPolynomial.roots.toFinset = {e₁, e₂, e} := by
      ext x
      simp [hroots, h, sub_eq_zero, or_assoc]
    have hΔ : 0 < W.Δ := by
      have : (e₁ - e₂) * (e₁ - e) * (e₂ - e) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
      rw [W.Δ_eq_of_eq_prod_three_roots h]
      positivity
    rw [hroot, Finset.card_eq_three.mpr ⟨e₁, e₂, e, h₁₂.ne, (h₁₂.trans h₂₃).ne, h₂₃.ne, rfl⟩,
      realComponentCount_of_pos hΔ]

/-- **The real doubling quotient counts the real components**: an elliptic curve over `ℝ` has
`#(E(ℝ) ⧸ 2 E(ℝ)) = W.realComponentCount`, which is `2` when `Δ > 0` and `1` when `Δ < 0`. -/
theorem index_range_nsmul_two_eq_realComponentCount :
    (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index = W.realComponentCount := by
  have h := W.mul_index_range_nsmul_eq_natCard_torsionBy two_ne_zero
  rw [Nat.cast_ofNat, natCard_torsionBy_two_eq_two_mul_realComponentCount] at h
  omega

end WeierstrassCurve

namespace TauCeti.Isogeny.Hom

variable {W₁ W₂ : WeierstrassCurve ℝ} [W₁.IsElliptic] [W₂.IsElliptic]
  (f : Hom W₁.toAffine W₂.toAffine)

/-- **The local cokernel/kernel ratios over `ℝ` of a morphism and of its dual multiply to the
inverse of its degree**: for a nonzero morphism `f` of degree `n` of elliptic curves over `ℝ`,

`n · #(E₂(ℝ) ⧸ f E₁(ℝ)) · #(E₁(ℝ) ⧸ f̂ E₂(ℝ)) = #E₁(ℝ)[f] · #E₂(ℝ)[f̂]`,

all four orders being finite. -/
theorem degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual (hf : f ≠ 0) :
    f.degree * (f.pointMapHom.range.index * f.dual.pointMapHom.range.index) =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker :=
  f.degree_mul_index_range_mul_dual_eq_card_ker_mul_dual_of_nsmul
    hf (W₁.mul_index_range_nsmul_eq_natCard_torsionBy (f.degree_eq_zero_iff.not.mpr hf))

/-- Along `e : F ≃+* ℝ`, the local cokernel/kernel ratios of a nonzero morphism `f` and of its
dual `f̂` multiply to `(deg f)⁻¹`. -/
theorem degree_mul_index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual_of_ringEquivReal
    {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic]
    [W₂.IsElliptic] (f : Hom W₁.toAffine W₂.toAffine) (e : F ≃+* ℝ) (hf : f ≠ 0) :
    f.degree * (f.pointMapHom.range.index * f.dual.pointMapHom.range.index) =
      Nat.card f.pointMapHom.ker * Nat.card f.dual.pointMapHom.ker :=
  f.degree_mul_index_range_mul_dual_eq_card_ker_mul_dual_of_nsmul
    hf (W₁.mul_index_range_nsmul_eq_natCard_torsionBy_of_ringEquivReal e
      (f.degree_eq_zero_iff.not.mpr hf))

end TauCeti.Isogeny.Hom
