/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.NumberTheory.LocalField.Topology

/-!
# The Weil index of orthogonal sums and of the negative of a form

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K`,
and `Q`, `Q'` quadratic forms on `K^ι` and `K^ι'` with nondegenerate polar forms. Their
orthogonal sum is the form `x ↦ Q (x ∘ inl) + Q' (x ∘ inr)` on `K^(ι ⊕ ι')`
(`AddChar.orthogonalSum`). Its Weil index is the product of the two Weil indices
(`AddChar.weilIndex_orthogonalSum`): the box `(P ^ m)^(ι ⊕ ι')` is the product of the boxes of
`ι` and `ι'`, the product measure splits accordingly, and `ψ (Q x + Q' y) = ψ (Q x) ψ (Q' y)`,
so the Gauss integral of the sum is the product of the Gauss integrals; the Gram matrix of the
polar form of the sum is block diagonal, so its determinant is the product of the two
determinants.

The Weil index of `-Q` is the complex conjugate of that of `Q` (`AddChar.weilIndex_neg`):
`ψ (-a) = conj (ψ a)` and `|det (-B_Q)| = |det B_Q|`.

## Main definitions

* `AddChar.orthogonalSum Q Q'`: the orthogonal sum of `Q` and `Q'` on `K^(ι ⊕ ι')`.

## Main results

* `AddChar.weilIndex_orthogonalSum`: `γ_ψ(Q ⊕ Q') = γ_ψ(Q) γ_ψ(Q')`.
* `AddChar.weilIndex_neg`: `γ_ψ(-Q) = conj γ_ψ(Q)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, pp. 17–18.
-/

public section

open MeasureTheory Measure TauCeti Set ValuativeRel
open scoped ComplexConjugate

namespace AddChar

section Sum

variable {K : Type*} [Field K] {ι ι' : Type*}

variable (K) in
/-- The orthogonal sum `x ↦ Q (x ∘ inl) + Q' (x ∘ inr)` of quadratic forms on `K^ι` and `K^ι'`, as
a quadratic form on `K^(ι ⊕ ι')`. -/
noncomputable def orthogonalSum (Q : QuadraticForm K (ι → K)) (Q' : QuadraticForm K (ι' → K)) :
    QuadraticForm K (ι ⊕ ι' → K) :=
  (Q.prod Q').comp (LinearEquiv.sumArrowLequivProdArrow ι ι' K K).toLinearMap

/-- The value of an orthogonal sum is the sum of the values of its two halves. -/
@[simp]
theorem orthogonalSum_apply (Q : QuadraticForm K (ι → K)) (Q' : QuadraticForm K (ι' → K))
    (x : ι ⊕ ι' → K) :
    orthogonalSum K Q Q' x = Q (fun i ↦ x (.inl i)) + Q' (fun i ↦ x (.inr i)) :=
  (rfl)

/-- The polar form of an orthogonal sum is the sum of the polar forms of its two halves. -/
theorem polar_orthogonalSum (Q : QuadraticForm K (ι → K)) (Q' : QuadraticForm K (ι' → K))
    (x y : ι ⊕ ι' → K) :
    QuadraticMap.polar (orthogonalSum K Q Q') x y =
      QuadraticMap.polar Q (fun i ↦ x (.inl i)) (fun i ↦ y (.inl i)) +
        QuadraticMap.polar Q' (fun i ↦ x (.inr i)) (fun i ↦ y (.inr i)) := by
  have h := LinearMap.congr_fun₂ (QuadraticMap.polarBilin_comp (Q.prod Q')
    (LinearEquiv.sumArrowLequivProdArrow ι ι' K K).toLinearMap) x y
  simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.compl₁₂_apply,
    QuadraticMap.polar_prod] at h
  exact h

/-- The Gram matrix of the polar form of an orthogonal sum is block diagonal. -/
theorem toMatrix'_polarBilin_orthogonalSum [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (Q : QuadraticForm K (ι → K))
    (Q' : QuadraticForm K (ι' → K)) :
    LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (orthogonalSum K Q Q')) =
      Matrix.fromBlocks (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)) 0 0
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q')) := by
  have hl : ∀ i : ι, (fun i' ↦ (Pi.single (.inl i) (1 : K) : ι ⊕ ι' → K) (.inl i')) =
      Pi.single i 1 := fun i ↦ by
    ext i'
    simp [Pi.single_apply]
  have hl0 : ∀ i : ι', (fun i' ↦ (Pi.single (.inr i) (1 : K) : ι ⊕ ι' → K) (.inl i')) = 0 :=
    fun i ↦ by
      ext i'
      simp
  have hr : ∀ i : ι', (fun i' ↦ (Pi.single (.inr i) (1 : K) : ι ⊕ ι' → K) (.inr i')) =
      Pi.single i 1 := fun i ↦ by
    ext i'
    simp [Pi.single_apply]
  have hr0 : ∀ i : ι, (fun i' ↦ (Pi.single (.inl i) (1 : K) : ι ⊕ ι' → K) (.inr i')) = 0 :=
    fun i ↦ by
      ext i'
      simp
  ext (i | i) (j | j) <;>
    simp only [LinearMap.BilinForm.toMatrix'_apply, polar_orthogonalSum, hl, hl0, hr, hr0,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_zero_left,
      QuadraticMap.polar_zero_right, add_zero, zero_add, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply]

end Sum

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

variable [DecidableEq ι] [DecidableEq ι']

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle}

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The Gauss integral of an orthogonal sum is the product of the Gauss integrals. -/
theorem quadraticGaussIntegral_orthogonalSum (Q : QuadraticForm K (ι → K))
    (Q' : QuadraticForm K (ι' → K)) (m : ℤ) :
    ψ.quadraticGaussIntegral (orthogonalSum K Q Q') m =
      ψ.quadraticGaussIntegral Q m * ψ.quadraticGaussIntegral Q' m := by
  set S : Set K := {a : K | valuation K a ≤ uniformizer K ^ m}
  set e := MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ K
  have he := measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ ψ.selfDualMeasure
  have hpre : e ⁻¹' ((univ.pi fun _ : ι ↦ S) ×ˢ (univ.pi fun _ : ι' ↦ S)) =
      univ.pi fun _ : ι ⊕ ι' ↦ S := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ_pi, Sum.forall]
    rfl
  rw [quadraticGaussIntegral_def, quadraticGaussIntegral_def, quadraticGaussIntegral_def,
    ← setIntegral_prod_mul, ← hpre, ← he.setIntegral_preimage_emb e.measurableEmbedding]
  refine setIntegral_congr_fun (e.measurableSet_preimage.mpr
    ((MeasurableSet.univ_pi fun _ ↦ ?_).prod (MeasurableSet.univ_pi fun _ ↦ ?_))) fun x _ ↦ ?_
  · exact (isCompact_leAddSubgroup K _).isClosed.measurableSet
  · exact (isCompact_leAddSubgroup K _).isClosed.measurableSet
  · simp only [orthogonalSum_apply, AddChar.map_add_eq_mul, Circle.coe_mul]
    rfl

/-- **The Weil index is multiplicative under orthogonal sums**: `γ_ψ(Q ⊕ Q') = γ_ψ(Q) γ_ψ(Q')` for
quadratic forms with nondegenerate polar forms. -/
theorem weilIndex_orthogonalSum (hψ : Continuous ψ) (h1 : ψ ≠ 1) {Q : QuadraticForm K (ι → K)}
    {Q' : QuadraticForm K (ι' → K)} (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hQ' : (QuadraticMap.polarBilin Q').Nondegenerate) :
    ψ.weilIndex (orthogonalSum K Q Q') = ψ.weilIndex Q * ψ.weilIndex Q' := by
  have hne : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det ≠ 0 := by
    rwa [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
  have hne' : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q')).det ≠ 0 := by
    rwa [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
  have hS : (QuadraticMap.polarBilin (orthogonalSum K Q Q')).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mp
      (Matrix.nondegenerate_iff_det_ne_zero.mpr ?_)
    rw [congrArg Matrix.det (toMatrix'_polarBilin_orthogonalSum Q Q'),
      Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hne hne'
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 hQ'
  obtain ⟨m₂, hm₂⟩ := exists_weilIndex_eq hψ h1 hS
  set m := min m₀ (min m₁ m₂)
  rw [hm₀ m (min_le_left _ _), hm₁ m ((min_le_right _ _).trans (min_le_left _ _)),
    hm₂ m ((min_le_right _ _).trans (min_le_right _ _)), quadraticGaussIntegral_orthogonalSum,
    congrArg Matrix.det (toMatrix'_polarBilin_orthogonalSum Q Q'), Matrix.det_fromBlocks_zero₂₁,
    map_mul, NNRat.cast_mul, Real.sqrt_mul (NNRat.cast_nonneg _)]
  push_cast
  ring

/-- **The Weil index of the negative form** is the complex conjugate: `γ_ψ(-Q) = conj γ_ψ(Q)` for a
quadratic form with nondegenerate polar form. -/
theorem weilIndex_neg (hψ : Continuous ψ) (h1 : ψ ≠ 1) {Q : QuadraticForm K (ι → K)}
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ψ.weilIndex (-Q) = conj (ψ.weilIndex Q) := by
  have hA : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (-Q)) =
      -LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q) := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix'_apply, QuadraticMap.polar_neg]
  have habs : normalizedAbsoluteValue K
      (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (-Q))).det =
      normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det := by
    have hm1 : normalizedAbsoluteValue K (-1) = 1 := by simp
    rw [hA, Matrix.det_neg, map_mul, map_pow, hm1, one_pow, one_mul]
  have hQn : (QuadraticMap.polarBilin (-Q)).Nondegenerate := by
    refine LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mp
      (Matrix.nondegenerate_iff_det_ne_zero.mpr ?_)
    rw [hA, Matrix.det_neg]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    rwa [← Matrix.nondegenerate_iff_det_ne_zero, LinearMap.BilinForm.nondegenerate_toMatrix'_iff]
  have hG : ∀ m, ψ.quadraticGaussIntegral (-Q) m = conj (ψ.quadraticGaussIntegral Q m) := by
    intro m
    simp only [quadraticGaussIntegral_def, _root_.neg_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
    exact integral_conj
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 hQn
  rw [hm₁ (min m₀ m₁) (min_le_right _ _), hm₀ (min m₀ m₁) (min_le_left _ _), hG, habs, map_mul,
    Complex.conj_ofReal]

end AddChar
