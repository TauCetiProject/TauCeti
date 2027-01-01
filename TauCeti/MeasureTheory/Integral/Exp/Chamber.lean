/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exponential integrals over simplicial chambers

Let `V` be a finite-dimensional real vector space with a Haar measure `μ`, and let `β₁, …, βᵣ` be a
basis of its dual. For real numbers `tᵢ` the chamber `{v | ∀ i, tᵢ < βᵢ(v)}` is the image of a
product of half-lines, and for `cᵢ > 0` the function `exp(-∑ cᵢ βᵢ(v))` is integrable over it, with
integral

`J * ∏ i, exp(-cᵢ tᵢ) / cᵢ`.

The constant `J > 0` is the volume of the box `{v | ∀ i, 0 ≤ βᵢ(v) ≤ 1}`; it compares `μ` with
Lebesgue measure in the coordinates `βᵢ`. If `V = 0` the chamber is the point, and the integral is
its mass.

In reduction theory `βᵢ` are the simple roots of a maximal split torus, `V` is the Lie algebra of
the torus modulo the centre, and `∑ cᵢ βᵢ = 2ρ` is the sum of the positive roots. The integral then
bounds the volume of a Siegel set.

## Main results

* `MeasureTheory.integrableOn_exp_neg_sum_basis`: integrability over the chamber.
* `MeasureTheory.setIntegral_exp_neg_sum_basis`: the value of the integral.
* `MeasureTheory.measureReal_setOf_forall_basis_mem_Icc_pos`: the constant `J` is positive.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Section 5.
-/

public section

open MeasureTheory Measure Set Module

namespace MeasureTheory

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [MeasurableSpace V] [BorelSpace V]

/-- The functionals `β i` are the coordinates of a linear equivalence `V ≃ (ι → ℝ)`. -/
private theorem exists_linearEquiv_apply_eq {ι V : Type*} [AddCommGroup V] [Module ℝ V] [Finite ι]
    (β : Basis ι ℝ (Dual ℝ V)) : ∃ e : V ≃ₗ[ℝ] (ι → ℝ), ∀ v i, e v i = β i v := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Finite ℝ (Dual ℝ V) := .of_basis β
  have : FiniteDimensional ℝ V := finite_dual_iff ℝ |>.1 this
  exact ⟨(β.dualBasis.map (evalEquiv ℝ V).symm).equivFun, fun v i ↦ by simp⟩

/-- If `V` is Hausdorff, the functionals `β i` are the coordinates of a linear homeomorphism. -/
private theorem exists_continuousLinearEquiv_apply_eq {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [Finite ι]
    (β : Basis ι ℝ (Dual ℝ V)) : ∃ e : V ≃L[ℝ] (ι → ℝ), ∀ v i, e v i = β i v := by
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq β
  have : FiniteDimensional ℝ V := Module.Finite.equiv e.symm
  exact ⟨e.toContinuousLinearEquiv, he⟩

/-- In the coordinates `β i`, an additive Haar measure is Lebesgue measure times the volume of the
unit box. -/
private theorem map_eq_smul_volume {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    {β : Basis ι ℝ (Dual ℝ V)} {e : V ≃L[ℝ] (ι → ℝ)} (he : ∀ v i, e v i = β i v) :
    μ.map e = μ {v | ∀ i, β i v ∈ Icc 0 1} • volume := by
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  rw [addHaarMeasure_unique (μ.map e) (TopologicalSpace.PositiveCompacts.piIcc01 ι),
    addHaarMeasure_eq_volume_pi, map_apply e.continuous.measurable
      (TopologicalSpace.PositiveCompacts.isCompact _).measurableSet]
  congr 2
  ext v
  simp [← he, TopologicalSpace.PositiveCompacts.piIcc01, Pi.le_def, forall_and]

/-- The unit box of `β` is compact: it is the image of the unit cube under a linear map. -/
private theorem isCompact_setOf_forall_basis_mem_Icc {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [Finite ι]
    (β : Basis ι ℝ (Dual ℝ V)) : IsCompact {v | ∀ i, β i v ∈ Icc (0 : ℝ) 1} := by
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq β
  have h : {v | ∀ i, β i v ∈ Icc (0 : ℝ) 1} = e.symm '' Icc 0 1 := by
    ext v
    simp [← he, e.symm.image_eq_preimage_symm, Pi.le_def, forall_and]
  exact h ▸ isCompact_Icc.image e.symm.toLinearMap.continuous_on_pi

omit [Fintype ι] [T2Space V] in
/-- The box `{v | ∀ i, 0 ≤ βᵢ(v) ≤ 1}` of a basis `β` of the dual space has positive volume: its
translates by the integral points cover the space. -/
theorem measureReal_setOf_forall_basis_mem_Icc_pos [Finite ι] (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) : 0 < μ.real {v | ∀ i, β i v ∈ Icc 0 1} := by
  obtain ⟨e, he⟩ := exists_linearEquiv_apply_eq β
  refine ENNReal.toReal_pos (fun h₀ ↦ ?_) (isCompact_setOf_forall_basis_mem_Icc β).measure_ne_top
  -- Otherwise the translates by the vectors with coordinates `n i : ℤ` are null sets too.
  have h (n : ι → ℤ) : μ {v | ∀ i, β i v - n i ∈ Icc 0 1} = 0 := by
    rw [← h₀, ← measure_preimage_add μ (e.symm fun i ↦ -(n i : ℝ)) {v | ∀ i, β i v ∈ Icc 0 1}]
    congr! 4 with v i
    simp [← he, sub_eq_neg_add]
  refine isOpen_univ.measure_ne_zero μ univ_nonempty <| measure_mono_null (fun v _ ↦ ?_) <|
    measure_iUnion_null h
  exact mem_iUnion.2 ⟨fun i ↦ ⌊β i v⌋, fun i ↦
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

/-- A chamber is a product of half-lines in the coordinates `β i`. -/
private theorem setOf_forall_lt_eq_preimage {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {β : Basis ι ℝ (Dual ℝ V)} {e : V ≃L[ℝ] (ι → ℝ)}
    (he : ∀ v i, e v i = β i v) (t : ι → ℝ) :
    {v | ∀ i, t i < β i v} = e ⁻¹' univ.pi fun i ↦ Ioi (t i) := by
  ext v
  simp [he, Set.mem_pi]

/-- The exponential of `-∑ cᵢ βᵢ` is a product of functions of one coordinate. -/
private theorem exp_neg_sum_eq_prod {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {β : Basis ι ℝ (Dual ℝ V)} {e : V ≃L[ℝ] (ι → ℝ)}
    (he : ∀ v i, e v i = β i v) (c : ι → ℝ) :
    (fun v ↦ Real.exp (-∑ i, c i * β i v)) =
      (fun x ↦ ∏ i, Real.exp (-c i * x i)) ∘ e := by
  ext v
  simp [he, ← Real.exp_sum]

/-- **Exponential integrability on a chamber.** If `β` is a basis of the dual of `V` and all `cᵢ`
are positive, then `exp(-∑ cᵢ βᵢ)` is integrable over `{v | ∀ i, tᵢ < βᵢ(v)}`. -/
theorem integrableOn_exp_neg_sum_basis (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (t : ι → ℝ) :
    IntegrableOn (fun v ↦ Real.exp (-∑ i, c i * β i v)) {v | ∀ i, t i < β i v} μ := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_apply_eq β
  have h_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have h_vol : IntegrableOn (fun x : ι → ℝ ↦ ∏ i, Real.exp (-c i * x i))
      (univ.pi fun i ↦ Ioi (t i)) := by
    unfold IntegrableOn
    rw [volume_pi, restrict_pi_pi]
    exact .fintype_prod fun i ↦ integrableOn_exp_mul_Ioi (neg_neg_of_pos (hc i)) (t i)
  rw [exp_neg_sum_eq_prod he, setOf_forall_lt_eq_preimage he, ← h_emb.integrableOn_map_iff,
    map_eq_smul_volume μ he]
  unfold IntegrableOn at h_vol ⊢
  rw [Measure.restrict_smul]
  exact h_vol.smul_measure (isCompact_setOf_forall_basis_mem_Icc β).measure_ne_top

/-- **The exponential integral over a chamber.** The integral of `exp(-∑ cᵢ βᵢ)` over
`{v | ∀ i, tᵢ < βᵢ(v)}` is `J * ∏ i, exp(-cᵢ tᵢ) / cᵢ`, where `J` is the volume of the box
`{v | ∀ i, 0 ≤ βᵢ(v) ≤ 1}`. If some `cᵢ` is zero, both sides are zero: the function is then not
integrable, and the quotient is a division by zero. -/
theorem setIntegral_exp_neg_sum_basis (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (t : ι → ℝ) :
    ∫ v in {v | ∀ i, t i < β i v}, Real.exp (-∑ i, c i * β i v) ∂μ =
      μ.real {v | ∀ i, β i v ∈ Icc 0 1} * ∏ i, Real.exp (-(c i * t i)) / c i := by
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv_apply_eq β
  have h_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [exp_neg_sum_eq_prod he, setOf_forall_lt_eq_preimage he]
  simp only [Function.comp_def]
  rw [← h_emb.setIntegral_map (fun x ↦ ∏ i, Real.exp (-c i * x i)), map_eq_smul_volume μ he,
    Measure.restrict_smul, integral_smul_measure, volume_pi, restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (-c i * x)), smul_eq_mul, measureReal_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases (hc i).eq_or_lt with h | h
  · simp [← h, measureReal_def]
  · rw [integral_exp_mul_Ioi (neg_neg_of_pos h)]
    simp

end MeasureTheory
