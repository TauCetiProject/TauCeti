/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CountBasis
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.ChangeOfMeasure

/-!
# Examples: transported kernels on two and three points

* For the cycle `φ` with `φ 0 = 1`, `φ 1 = 2`, `φ 2 = 0` on three points with counting measure and
  `C f = f ∘ φ`, conjugation by `C` takes the matrix unit `E₀₁` to `E₂₀`
  (`TauCeti.Examples.ChangeOfMeasure.kernel_cycle`), whereas composing the kernel with `φ⁻¹` would
  give `E₁₂`.
* For the point mass at `0` and counting measure on two points, the isometry
  `U : L²(δ₀) → L²(count)` is not onto: `U U†` restricts a function to `{0}`
  (`TauCeti.Examples.ChangeOfMeasure.coeFn_rnDerivL2Isometry_dirac_apply_adjoint_apply`).
* For the trivial σ-algebra on two points with counting measure, the compression of `E₀₀` to the
  constants has the constant kernel `1 / 4`
  (`TauCeti.Examples.ChangeOfMeasure.kernel_compression_bot`), the mean of the four entries.
-/

public section

noncomputable section

open ContinuousLinearMap MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProduct

namespace TauCeti.Examples.ChangeOfMeasure

/-- The matrix unit `E_{ij}`, as the operator with kernel `(x, y) ↦ 1` at `(i, j)` and `0`
elsewhere. -/
def matrixUnit {n : ℕ} (i j : Fin n) :
    SchattenClass ℂ 2 (Lp ℂ 2 (Measure.count : Measure (Fin n)))
      (Lp ℂ 2 (Measure.count : Measure (Fin n))) :=
  integralOperatorL2S2 _ _ (prodMul (L2.countHilbertBasis ℂ _ i) (L2.countHilbertBasis ℂ _ j))

/-- Points of a product of two counting measures are not null. -/
private theorem forall_of_ae_count_prod {n : ℕ} {P : Fin n × Fin n → Prop}
    (h : ∀ᵐ z ∂(Measure.count : Measure (Fin n)).prod (Measure.count : Measure (Fin n)), P z)
    (z : Fin n × Fin n) : P z := by
  by_contra hz
  have h0 := measure_mono_null (Set.singleton_subset_iff.2 hz) h
  obtain ⟨x, y⟩ := z
  simp [← Set.singleton_prod_singleton, Measure.prod_prod] at h0

/-- The kernel of `E_{ij}` is the indicator of `(i, j)`. -/
theorem kernel_matrixUnit {n : ℕ} (i j x y : Fin n) :
    SchattenClass.kernel (matrixUnit i j) (x, y) = if x = i ∧ y = j then 1 else 0 := by
  rw [matrixUnit, SchattenClass.kernel_integralOperatorL2S2,
    forall_of_ae_count_prod (coeFn_prodMul (L2.countHilbertBasis ℂ _ i)
      (L2.countHilbertBasis ℂ _ j)) (x, y)]
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [hx, hy]

/-- The cycle `0 ↦ 1 ↦ 2 ↦ 0` preserves counting measure. -/
theorem measurePreserving_finRotate :
    MeasurePreserving (finRotate 3) (Measure.count : Measure (Fin 3)) Measure.count :=
  ⟨.of_discrete, Measure.ext_of_singleton fun i ↦ by
    rw [Measure.map_apply .of_discrete (measurableSet_singleton i), Measure.count_singleton,
      ← Equiv.image_symm_eq_preimage, Set.image_singleton, Measure.count_singleton]⟩

/-- **Direction of the composition.** With `C f = f ∘ φ` for the cycle `φ`, conjugation takes
`E₀₁` to `E₂₀`. -/
theorem kernel_cycle (x y : Fin 3) :
    SchattenClass.kernel (SchattenClass.compCompₗ
        (compMeasurePreservingₗᵢ ℂ _ measurePreserving_finRotate).toContinuousLinearMap
        ((compMeasurePreservingₗᵢ ℂ _ measurePreserving_finRotate).toContinuousLinearMap†)
        (matrixUnit 0 1)) (x, y) = if x = 2 ∧ y = 0 then 1 else 0 := by
  rw [forall_of_ae_count_prod (SchattenClass.kernel_compCompₗ_compMeasurePreservingₗᵢ
    measurePreserving_finRotate measurePreserving_finRotate (matrixUnit 0 1)) (x, y)]
  dsimp only
  rw [kernel_matrixUnit]
  congr 1
  revert x y
  decide

/-- The point mass at `0` is absolutely continuous for counting measure on two points. -/
theorem dirac_absolutelyContinuous_count :
    Measure.dirac (0 : Fin 2) ≪ (Measure.count : Measure (Fin 2)) := fun s hs ↦ by
  rw [Measure.count_eq_zero_iff.1 hs, measure_empty]

/-- The density of the point mass at `0` for counting measure is the indicator of `0`. -/
theorem rnDeriv_dirac_count (x : Fin 2) :
    (Measure.dirac (0 : Fin 2)).rnDeriv Measure.count x = if x = 0 then 1 else 0 := by
  have h := congrArg (fun μ : Measure (Fin 2) ↦ μ {x})
    (Measure.withDensity_rnDeriv_eq _ _ dirac_absolutelyContinuous_count)
  simp only [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one] at h
  rw [h, Measure.dirac_apply' _ (measurableSet_singleton x)]
  simp [Set.indicator_apply, eq_comm]

/-- **An isometry that is not unitary.** For the point mass at `0` and counting measure on two
points, the projection `U U†` restricts a function to `{0}`. -/
theorem coeFn_rnDerivL2Isometry_dirac_apply_adjoint_apply
    (f : Lp ℂ 2 (Measure.count : Measure (Fin 2))) (x : Fin 2) :
    rnDerivL2Isometry ℂ dirac_absolutelyContinuous_count
      (((rnDerivL2Isometry ℂ dirac_absolutelyContinuous_count).toContinuousLinearMap†) f) x =
      if x = 0 then f 0 else 0 := by
  rw [Measure.ae_count_iff.1 (coeFn_rnDerivL2Isometry_apply_adjoint_apply ℂ
    dirac_absolutelyContinuous_count f) x]
  by_cases hx : x = 0 <;> simp [rnDeriv_dirac_count, hx]

/-- For the trivial σ-algebra on the product of two points with itself, the conditional expectation
of a kernel is the mean of its four entries. -/
private theorem condExpL2_bot_apply {m : MeasurableSpace (Fin 2 × Fin 2)}
    (hm : m ≤ Prod.instMeasurableSpace) (hbot : m = ⊥)
    (K : Lp ℂ 2 ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))))
    (z : Fin 2 × Fin 2) :
    (condExpL2 ℂ ℂ hm K : Lp ℂ 2 ((Measure.count : Measure (Fin 2)).prod Measure.count)) z =
      4⁻¹ * (K (0, 0) + K (0, 1) + (K (1, 0) + K (1, 1))) := by
  subst hbot
  have h := (Lp.memLp K).condExpL2_ae_eq_condExp (𝕜 := ℂ) hm
  rw [Lp.toLp_coeFn] at h
  rw [forall_of_ae_count_prod h z, condExp_bot',
    integral_prod _ ((Lp.memLp K).integrable one_le_two)]
  have hvol : ((Measure.count : Measure (Fin 2)).prod (Measure.count : Measure (Fin 2))).real
      Set.univ = 4 := by
    rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [Measure.count_univ]
    norm_num
  simp [hvol, integral_count, Fin.sum_univ_two, mul_add]

/-- The inclusion into `L²` of two points of the classes measurable for the trivial σ-algebra. -/
abbrev constantsInclusion : Lp ℂ 2 ((Measure.count : Measure (Fin 2)).trim bot_le) →ₗᵢ[ℂ]
    Lp ℂ 2 (Measure.count : Measure (Fin 2)) :=
  trimInclusion ℂ bot_le

/-- **Compression to the constants.** For the trivial σ-algebra on two points with counting
measure, the compression `V† E₀₀ V` has the constant kernel `1 / 4`. -/
theorem kernel_compression_bot (x y : Fin 2) :
    SchattenClass.kernel (SchattenClass.compCompₗ
        (constantsInclusion.toContinuousLinearMap†) constantsInclusion.toContinuousLinearMap
        (matrixUnit (0 : Fin 2) 0)) (x, y) = 1 / 4 := by
  rw [forall_of_ae_count_prod (SchattenClass.kernel_compCompₗ_adjoint_left_trimInclusion
    bot_le bot_le (matrixUnit (0 : Fin 2) 0)) (x, y)]
  rw [condExpL2_bot_apply _ (by simp [MeasurableSpace.prod, MeasurableSpace.comap_bot])]
  simp [kernel_matrixUnit]

end TauCeti.Examples.ChangeOfMeasure
