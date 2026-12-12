/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalSum
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.NumberTheory.LocalField.Topology

/-!
# The Weil index of orthogonal sums and of the negative of a form

Let `K` be a nonarchimedean local field, `ψ` a nontrivial continuous additive character of `K`,
and `Q`, `Q'` quadratic forms on `K^ι` and `K^ι'`. Their orthogonal sum
`QuadraticMap.orthogonalSum Q Q'` is the form `x ↦ Q (x ∘ inl) + Q' (x ∘ inr)` on `K^(ι ⊕ ι')`.
Its Weil index is the product of the two Weil indices (`AddChar.weilIndex_orthogonalSum`): the box
`(P ^ m)^(ι ⊕ ι')` is the product of the boxes of `ι` and `ι'`, the product measure splits
accordingly, and `ψ (Q x + Q' y) = ψ (Q x) ψ (Q' y)`, so the Gauss integral of the sum is the
product of the Gauss integrals; the Gram matrix of the polar form of the sum is block diagonal, so
its determinant is the product of the two determinants.

The Weil index of `-Q` is the complex conjugate of that of `Q` (`AddChar.weilIndex_neg`):
`ψ (-a) = conj (ψ a)` and `|det (-B_Q)| = |det B_Q|`.

Neither identity needs the polar forms to be nondegenerate: when one of them is degenerate, both
sides are the junk value `0` (`AddChar.weilIndex_eq_zero_of_not_nondegenerate`).

## Main results

* `AddChar.quadraticGaussIntegral_orthogonalSum`: the Gauss integral of `Q ⊕ Q'` is the product of
  the Gauss integrals.
* `AddChar.weilIndex_orthogonalSum`: `γ_ψ(Q ⊕ Q') = γ_ψ(Q) γ_ψ(Q')`.
* `AddChar.weilIndex_neg`: `γ_ψ(-Q) = conj γ_ψ(Q)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), I.4, pp. 17–18.
-/

public section

open MeasureTheory Measure TauCeti Set ValuativeRel
open scoped ComplexConjugate

namespace AddChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']

variable [DecidableEq ι] [DecidableEq ι']

variable [MeasurableSpace K] [BorelSpace K] {ψ : AddChar K Circle}

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The Gauss integral of an orthogonal sum is the product of the Gauss integrals. -/
theorem quadraticGaussIntegral_orthogonalSum (Q : QuadraticForm K (ι → K))
    (Q' : QuadraticForm K (ι' → K)) (m : ℤ) :
    ψ.quadraticGaussIntegral (Q.orthogonalSum Q') m =
      ψ.quadraticGaussIntegral Q m * ψ.quadraticGaussIntegral Q' m := by
  set S : Set K := {a : K | valuation K a ≤ uniformizer K ^ m}
  set e := MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ K
  have he := measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ ι' ↦ ψ.selfDualMeasure
  have hpre : e ⁻¹' ((univ.pi fun _ : ι ↦ S) ×ˢ (univ.pi fun _ : ι' ↦ S)) =
      univ.pi fun _ : ι ⊕ ι' ↦ S := by
    ext x
    simp only [e, mem_preimage, mem_prod, mem_univ_pi, Sum.forall,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply]
  rw [quadraticGaussIntegral_def, quadraticGaussIntegral_def, quadraticGaussIntegral_def,
    ← setIntegral_prod_mul, ← hpre, ← he.setIntegral_preimage_emb e.measurableEmbedding]
  refine setIntegral_congr_fun (e.measurableSet_preimage.mpr
    ((MeasurableSet.univ_pi fun _ ↦ ?_).prod (MeasurableSet.univ_pi fun _ ↦ ?_))) fun x _ ↦ ?_
  · exact (isCompact_leAddSubgroup K _).isClosed.measurableSet
  · exact (isCompact_leAddSubgroup K _).isClosed.measurableSet
  · simp only [QuadraticMap.orthogonalSum_apply, AddChar.map_add_eq_mul, Circle.coe_mul,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply]

/-- **The Weil index is multiplicative under orthogonal sums**: `γ_ψ(Q ⊕ Q') = γ_ψ(Q) γ_ψ(Q')`. -/
theorem weilIndex_orthogonalSum (hψ : Continuous ψ) (h1 : ψ ≠ 1) (Q : QuadraticForm K (ι → K))
    (Q' : QuadraticForm K (ι' → K)) :
    ψ.weilIndex (Q.orthogonalSum Q') = ψ.weilIndex Q * ψ.weilIndex Q' := by
  by_cases h : (QuadraticMap.polarBilin Q).Nondegenerate ∧
      (QuadraticMap.polarBilin Q').Nondegenerate
  swap
  · rw [weilIndex_eq_zero_of_not_nondegenerate
      (mt QuadraticMap.nondegenerate_polarBilin_orthogonalSum_iff.mp h)]
    rcases not_and_or.mp h with h | h <;> simp [weilIndex_eq_zero_of_not_nondegenerate h]
  obtain ⟨hQ, hQ'⟩ := h
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 hQ'
  obtain ⟨m₂, hm₂⟩ := exists_weilIndex_eq hψ h1
    (QuadraticMap.nondegenerate_polarBilin_orthogonalSum_iff.mpr ⟨hQ, hQ'⟩)
  set m := min m₀ (min m₁ m₂)
  rw [hm₀ m (min_le_left _ _), hm₁ m ((min_le_right _ _).trans (min_le_left _ _)),
    hm₂ m ((min_le_right _ _).trans (min_le_right _ _)), quadraticGaussIntegral_orthogonalSum,
    QuadraticMap.det_toMatrix'_polarBilin_orthogonalSum, map_mul, NNRat.cast_mul,
    Real.sqrt_mul (NNRat.cast_nonneg _)]
  push_cast
  ring

/-- **The Weil index of the negative form** is the complex conjugate: `γ_ψ(-Q) = conj γ_ψ(Q)`. -/
theorem weilIndex_neg (hψ : Continuous ψ) (h1 : ψ ≠ 1) (Q : QuadraticForm K (ι → K)) :
    ψ.weilIndex (-Q) = conj (ψ.weilIndex Q) := by
  have hdet : (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (-Q))).det =
      (-1) ^ Fintype.card ι * (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det := by
    have hA : LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (-Q)) =
        -LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q) := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix'_apply, QuadraticMap.polar_neg]
    rw [hA, Matrix.det_neg]
  have hQn : (QuadraticMap.polarBilin (-Q)).Nondegenerate ↔
      (QuadraticMap.polarBilin Q).Nondegenerate := by
    simp only [LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero, hdet, ne_eq,
      mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
  by_cases hQ : (QuadraticMap.polarBilin Q).Nondegenerate
  swap
  · rw [weilIndex_eq_zero_of_not_nondegenerate hQ,
      weilIndex_eq_zero_of_not_nondegenerate (hQn.not.mpr hQ), map_zero]
  have habs : normalizedAbsoluteValue K
      (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin (-Q))).det =
      normalizedAbsoluteValue K
        (LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det := by
    have hm1 : normalizedAbsoluteValue K (-1) = 1 := by simp
    rw [hdet, map_mul, map_pow, hm1, one_pow, one_mul]
  have hG : ∀ m, ψ.quadraticGaussIntegral (-Q) m = conj (ψ.quadraticGaussIntegral Q m) := by
    intro m
    simp only [quadraticGaussIntegral_def, _root_.neg_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
    exact integral_conj
  obtain ⟨m₀, hm₀⟩ := exists_weilIndex_eq hψ h1 hQ
  obtain ⟨m₁, hm₁⟩ := exists_weilIndex_eq hψ h1 (hQn.mpr hQ)
  rw [hm₁ (min m₀ m₁) (min_le_right _ _), hm₀ (min m₀ m₁) (min_le_left _ _), hG, habs, map_mul,
    Complex.conj_ofReal]

end AddChar
