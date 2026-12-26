/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.ProductRandomization
public import TauCeti.Probability.RandomSums.FiniteSpace
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# The coordinate bijection for double random sums

An array of vectors gives both a random sum with independent entries and an iterated
random sum with independent row and column coefficients. The map between their finite
coefficient spaces that keeps the array fixed is a continuous linear equivalence
(`TauCeti.finiteCoefficientProdEquiv`). The iterated space carries the double random norm
by Fubini. The construction works for sign-symmetric probability laws with finite
nonzero scalar moment of order `p`, for `1 ≤ p ≤ ∞`, without completeness of the fibre.

The optimal uniform operator norms over all finite rectangles are exactly
`TauCeti.TypeCotype.alphaMinus` in the forward direction and
`TauCeti.TypeCotype.alphaPlus` in the reverse direction. Thus the comparison of the two
random norms measures uniform boundedness of these coordinate maps. Each individual map
and its inverse are continuous even if the corresponding supremum is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, Proposition 7.5.4, pp. 132–133.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  [ν.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)

/-- The norm of iterated synthesis, first within each row and then over the rows, is the
double random norm of the array. -/
theorem lawNorm_finiteCoefficientEquiv (x : ι × κ → E) :
    lawNorm ν p (fun i ↦ finiteCoefficientEquiv hν h0 (fun j ↦ x (i, j))) =
      doubleNorm ν p x := by
  let row : ι → κ → E := fun i j ↦ x (i, j)
  have hsum (a : ι → 𝕜) :
      ∑ i, a i • finiteCoefficientEquiv hν h0 (row i) =
        finiteCoefficientEquiv hν h0 (∑ i, a i • row i) := by
    rw [_root_.map_sum]
    simp only [map_smul]
  rw [lawNorm_def, doubleNorm_def,
    eLpNorm_prod_eq_eLpNorm_eLpNorm (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable,
    ← eLpNorm_eNorm _ (hν.sum_smul_pi _).aestronglyMeasurable]
  congr 1
  funext a
  rw [hsum, eNorm_finiteCoefficientEquiv, lawNorm_def]
  congr 1
  funext b
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_smul, row]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The coordinate bijection from the finite span of independent entry sums to the
iterated finite coefficient space. It preserves the vector attached to each pair of indices. -/
def finiteCoefficientProdEquiv (hν : MemLp id p ν) (h0 : eLpNorm id p ν ≠ 0)
    (ι κ E : Type*) [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    finiteCoefficientSpace hν (ι × κ) E ≃L[𝕜]
      finiteCoefficientSpace hν ι (finiteCoefficientSpace hν κ E) where
  toLinearEquiv := (finiteCoefficientEquiv hν h0).symm.trans <|
    (LinearEquiv.curry 𝕜 E ι κ).trans <|
      (LinearEquiv.piCongrRight fun _ ↦ finiteCoefficientEquiv hν h0).trans
        (finiteCoefficientEquiv hν h0)
  continuous_toFun := by
    refine (continuous_finiteCoefficientEquiv hν h0).comp ?_
    refine continuous_pi fun i ↦ (continuous_finiteCoefficientEquiv hν h0).comp ?_
    exact continuous_pi fun j ↦ (continuous_apply (i, j)).comp
      (continuous_finiteCoefficientEquiv_symm hν h0)
  continuous_invFun := by
    refine (continuous_finiteCoefficientEquiv hν h0).comp ?_
    exact continuous_pi fun ij ↦ (continuous_apply ij.2).comp <|
      (continuous_finiteCoefficientEquiv_symm hν h0).comp <|
        (continuous_apply ij.1).comp (continuous_finiteCoefficientEquiv_symm hν h0)

/-- Independent entry synthesis is sent to iterated synthesis of the same array. -/
@[simp]
theorem finiteCoefficientProdEquiv_apply (x : ι × κ → E) :
    finiteCoefficientProdEquiv hν h0 ι κ E (finiteCoefficientEquiv hν h0 x) =
      finiteCoefficientEquiv hν h0 (fun i ↦ finiteCoefficientEquiv hν h0 (fun j ↦ x (i, j))) := by
  -- The defining composition first recovers the array, then synthesizes its rows.
  exact congrArg (fun y : ι × κ → E ↦ finiteCoefficientEquiv hν h0
    fun i ↦ finiteCoefficientEquiv hν h0 fun j ↦ y (i, j))
    ((finiteCoefficientEquiv hν h0).symm_apply_apply x)

/-- The inverse sends iterated synthesis to independent entry synthesis. -/
@[simp]
theorem finiteCoefficientProdEquiv_symm_apply (x : ι → κ → E) :
    (finiteCoefficientProdEquiv hν h0 ι κ E).symm
      (finiteCoefficientEquiv hν h0 fun i ↦ finiteCoefficientEquiv hν h0 (x i)) =
        finiteCoefficientEquiv hν h0 (Function.uncurry x) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, finiteCoefficientProdEquiv_apply]
  simp only [Function.uncurry_apply_pair]

namespace TypeCotype

/-- The optimal uniform bound on the coordinate maps from independent entry sums to
iterated sums is the comparison constant `αₚ⁻`. -/
theorem alphaMinus_eq_iSup_eNorm_finiteCoefficientProdEquiv :
    alphaMinus E ν p = ⨆ (k : ℕ) (l : ℕ),
      ‖(finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E).toContinuousLinearMap‖ₑ := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rcases eq_or_ne C ∞ with rfl | hC
  · simp
  simp only [alphaMinus_def, iSup_le_iff, ContinuousLinearMap.opENorm_le_iff]
  refine forall_congr' fun k ↦ forall_congr' fun l ↦ ?_
  rw [(finiteCoefficientEquiv (ι := Fin k × Fin l) (X := E) hν h0).surjective.forall]
  simp only [ContinuousLinearEquiv.coe_coe, finiteCoefficientProdEquiv_apply,
    lawNorm_finiteCoefficientEquiv, eNorm_finiteCoefficientEquiv]
  exact forall_congr' fun x ↦ ENNReal.div_le_iff_le_mul (.inr hC) (.inl (hν.lawNorm_ne_top x))

/-- The optimal uniform bound on the inverse coordinate maps from iterated sums to
independent entry sums is the comparison constant `αₚ⁺`. -/
theorem alphaPlus_eq_iSup_eNorm_finiteCoefficientProdEquiv_symm :
    alphaPlus E ν p = ⨆ (k : ℕ) (l : ℕ),
      ‖(finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E).symm.toContinuousLinearMap‖ₑ := by
  refine eq_of_forall_ge_iff fun C ↦ ?_
  rcases eq_or_ne C ∞ with rfl | hC
  · simp
  simp only [alphaPlus_def, iSup_le_iff, ContinuousLinearMap.opENorm_le_iff]
  refine forall_congr' fun k ↦ forall_congr' fun l ↦ ?_
  let e := finiteCoefficientProdEquiv hν h0 (Fin k) (Fin l) E
  rw [e.surjective.forall,
    (finiteCoefficientEquiv (ι := Fin k × Fin l) (X := E) hν h0).surjective.forall]
  simp only [e, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  simp only [finiteCoefficientProdEquiv_apply, eNorm_finiteCoefficientEquiv,
    lawNorm_finiteCoefficientEquiv]
  refine forall_congr' fun x ↦ ENNReal.div_le_iff_le_mul (.inr hC) (.inl ?_)
  rw [← lawNorm_finiteCoefficientEquiv hν h0]
  exact hν.lawNorm_ne_top _

end TypeCotype

end TauCeti
