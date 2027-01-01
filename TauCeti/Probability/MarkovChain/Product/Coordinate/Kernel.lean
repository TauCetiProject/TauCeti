/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The coordinate-update kernel on a finite product

On a finite product of countable state spaces, the coordinate kernel updates coordinate `i`
with the kernel `κ i` at rate `w i`, keeping the other coordinates fixed. If every `π i` is a
σ-finite invariant measure for `κ i`, and the rates sum to one, the product measure `Measure.pi π`
is invariant (`ProbabilityTheory.Kernel.invariant_coordinateKernel`). This covers the kernels that
replace the coordinate by an independent draw from a probability measure `π i`. If every `κ i`
satisfies detailed balance with respect to a measure `π i`, then so does the coordinate kernel with
respect to `Measure.pi π`, for all rates
(`ProbabilityTheory.Kernel.isReversible_coordinateKernel`).

Under a product of probability measures on finite factors, the Dirichlet form of the coordinate
kernel is the weighted sum of the mean Dirichlet forms of its coordinate sections; for a function
of one coordinate it is the rate-scaled Dirichlet form of that factor.

## References

* P. Diaconis and L. Saloff-Coste, [*Logarithmic Sobolev inequalities for finite Markov
  chains*][diaconis-saloff-coste], Ann. Appl. Probab. 6 (1996), product lemma.
* C. Defant, [CycleCutoff tensorization][cyclecutoff], the finite uniform case.

[cyclecutoff]: https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiTensorization.lean#L97-L212
[diaconis-saloff-coste]: https://doi.org/10.1214/aoap/1034968224
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]

section Countable

variable [∀ i, Countable (T i)]

private def updateKernel (i : ι) (κ : Kernel (T i) (T i)) :
    Kernel (∀ i, T i) (∀ i, T i) :=
  Kernel.ofFunOfCountable fun x ↦ (κ (x i)).map (Function.update x i)

private theorem updateKernel_apply (i : ι) (κ : Kernel (T i) (T i)) (x : ∀ i, T i) :
    updateKernel i κ x = (κ (x i)).map (Function.update x i) := rfl

/-- At each step, the kernel updates coordinate `i` using `κ i` at rate `w i`, keeping all
other coordinates fixed. -/
def coordinateKernel (w : ι → ℝ≥0) (κ : ∀ i, Kernel (T i) (T i)) :
    Kernel (∀ i, T i) (∀ i, T i) :=
  Kernel.ofFunOfCountable fun x ↦ ∑ i, (w i : ℝ≥0∞) • updateKernel i (κ i) x

/-- The row of the coordinate kernel is the weighted sum of the mapped coordinate rows. -/
@[simp]
theorem coordinateKernel_apply (w : ι → ℝ≥0) (κ : ∀ i, Kernel (T i) (T i)) (x : ∀ i, T i) :
    coordinateKernel w κ x =
      ∑ i, (w i : ℝ≥0∞) • (κ i (x i)).map (Function.update x i) := (rfl)

private theorem coordinateKernel_apply_univ (w : ι → ℝ≥0) (κ : ∀ i, Kernel (T i) (T i))
    (x : ∀ i, T i) :
    coordinateKernel w κ x Set.univ = ∑ i, (w i : ℝ≥0∞) * κ i (x i) Set.univ := by
  simp only [coordinateKernel_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_update x) MeasurableSet.univ, Set.preimage_univ]

private instance (i : ι) (κ : Kernel (T i) (T i)) [IsFiniteKernel κ] :
    IsFiniteKernel (updateKernel i κ) := by
  refine ⟨κ.bound, κ.bound_lt_top, fun x ↦ ?_⟩
  rw [updateKernel_apply, Measure.map_apply (measurable_update x) MeasurableSet.univ,
    Set.preimage_univ]
  exact κ.measure_le_bound _ _

/-- A weighted coordinate kernel of finite kernels is finite. -/
instance (w : ι → ℝ≥0) (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)] :
    IsFiniteKernel (coordinateKernel w κ) := by
  refine ⟨∑ i, (w i : ℝ≥0∞) * (κ i).bound, ?_, fun x ↦ ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun i _ ↦
      ENNReal.mul_lt_top ENNReal.coe_lt_top (κ i).bound_lt_top
  · rw [coordinateKernel_apply_univ]
    exact Finset.sum_le_sum fun i _ ↦ by
      gcongr
      exact (κ i).measure_le_bound _ _

/-- If the weights sum to one, coordinate updates of Markov kernels form a Markov kernel. -/
theorem isMarkovKernel_coordinateKernel (w : ι → ℝ≥0) (κ : ∀ i, Kernel (T i) (T i))
    [∀ i, IsMarkovKernel (κ i)] (hw : ∑ i, w i = 1) :
    IsMarkovKernel (coordinateKernel w κ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [coordinateKernel_apply_univ, measure_univ, mul_one, ← ENNReal.ofNNReal_finsetSum,
    hw, ENNReal.coe_one]

/-- If every `π i` is invariant for `κ i` and the weights sum to one, the product measure is
invariant under updating its coordinates one at a time. In particular, for `κ i` the constant kernel
at a probability measure `π i`, it is invariant under refreshing its coordinates one at a time by
independent draws from its factors. -/
theorem invariant_coordinateKernel {w : ι → ℝ≥0} {κ : ∀ i, Kernel (T i) (T i)}
    {π : ∀ i, Measure (T i)} [∀ i, SigmaFinite (π i)] (hκ : ∀ i, (κ i).Invariant (π i))
    (hw : ∑ i, w i = 1) : (coordinateKernel w κ).Invariant (Measure.pi π) := by
  refine Measure.ext fun B hB ↦ ?_
  -- Split off the coordinate `i` and integrate over it first, with the others fixed.
  have hstep (i : ι) :
      ∫⁻ x, (κ i (x i)).map (Function.update x i) B ∂Measure.pi π = Measure.pi π B := by
    let e := MeasurableEquiv.piSplitAt i T
    have he := (TauCeti.measurePreserving_piSplitAt π i).symm e
    rw [← he.lintegral_comp .of_discrete, ← he.measure_preimage hB.nullMeasurableSet,
      MeasureTheory.lintegral_prod_symm _ Measurable.of_discrete.aemeasurable,
      Measure.prod_apply_symm (e.symm.measurable hB)]
    refine lintegral_congr fun y ↦ ?_
    have hrow (a : T i) : (κ i (e.symm (a, y) i)).map (Function.update (e.symm (a, y)) i) B =
        κ i a ((fun b ↦ (b, y)) ⁻¹' (e.symm ⁻¹' B)) := by
      rw [Measure.map_apply (measurable_update _) hB, MeasurableEquiv.piSplitAt_symm_apply_self]
      congr 1 with b
      simp only [Set.mem_preimage, MeasurableEquiv.update_piSplitAt_symm, e]
    simp_rw [hrow]
    rw [← Measure.bind_apply .of_discrete (Kernel.aemeasurable _), (hκ i).def]
  rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
  simp only [coordinateKernel_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [lintegral_finsetSum _ fun _ _ ↦ .of_discrete]
  simp_rw [lintegral_const_mul _ (Measurable.of_discrete), hstep]
  rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one, one_mul]

/-- If every `κ i` satisfies detailed balance with respect to `π i`, then the kernel that updates
one coordinate at a time satisfies detailed balance with respect to the product measure. The rates
need not sum to one, and the measures `π i` are arbitrary. -/
theorem isReversible_coordinateKernel (w : ι → ℝ≥0) {κ : ∀ i, Kernel (T i) (T i)}
    {π : ∀ i, Measure (T i)} (hκ : ∀ i, (κ i).IsReversible (π i)) :
    (coordinateKernel w κ).IsReversible (Measure.pi π) := by
  refine isReversible_iff_singleton.2 fun x y ↦ ?_
  simp only [coordinateKernel_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum, Measure.map_apply (measurable_update _) (measurableSet_singleton _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, mul_left_comm (Measure.pi π {y})]
  congr 1
  by_cases h : ∃ b, Function.update x i b = y
  · -- The states agree off the coordinate `i`: use detailed balance for `κ i`.
    obtain ⟨b, rfl⟩ := h
    have hpre (a : T i) : Function.update x i ⁻¹' {Function.update x i a} = {a} := by
      rw [← Set.image_singleton, (Function.update_injective x i).preimage_image]
    have hmass (a : T i) : Measure.pi π {Function.update x i a} =
        π i {a} * ∏ j ∈ univ \ {i}, π j {x j} := by
      rw [TauCeti.pi_singleton, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i),
        Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (by simpa using hj)]
    have hpre_self := hpre (x i)
    have hmass_self := hmass (x i)
    rw [Function.update_eq_self] at hpre_self hmass_self
    have hidem : Function.update (Function.update x i b) i = Function.update x i :=
      funext fun a ↦ Function.update_idem b a x
    simp only [hidem, Function.update_self, hpre, hpre_self, hmass, hmass_self]
    rw [mul_right_comm, isReversible_iff_singleton.1 (hκ i) (x i) b, mul_right_comm]
  · -- Otherwise no update of the coordinate `i` moves one state to the other.
    have hxy : Function.update x i ⁻¹' {y} = ∅ := Set.preimage_singleton_eq_empty.2 h
    have hyx : Function.update y i ⁻¹' {x} = ∅ :=
      Set.preimage_singleton_eq_empty.2 fun ⟨b, hb⟩ ↦
        h ⟨y i, by rw [← hb, Function.update_idem, Function.update_eq_self]⟩
    rw [hxy, hyx, measure_empty, measure_empty, mul_zero, mul_zero]

end Countable

variable [∀ i, Fintype (T i)]

private theorem dirichletForm_updateKernel (i : ι) (κ : Kernel (T i) (T i)) [IsFiniteKernel κ]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] (f : (∀ i, T i) → ℝ) :
    (updateKernel i κ).dirichletForm (Measure.pi π) f =
      ∑ x, (Measure.pi π).real {x} * κ.dirichletForm (π i) (fun y ↦ f (Function.update x i y)) := by
  let energy (x : ∀ i, T i) := (∫ y, (f x - f (Function.update x i y)) ^ 2 ∂κ (x i)) / 2
  have hrow (x : ∀ i, T i) :
      ∑ y, (f x - f y) ^ 2 * (Measure.pi π).real {x} * (updateKernel i κ x).real {y} =
        (Measure.pi π).real {x} * ∫ y, (f x - f (Function.update x i y)) ^ 2 ∂κ (x i) := by
    have hmap : MeasurableEmbedding (Function.update x i) :=
      ⟨Function.update_injective x i, measurable_update x,
        fun s _ ↦ (Set.toFinite _).measurableSet⟩
    rw [← hmap.integral_map (fun y ↦ (f x - f y) ^ 2), ← updateKernel_apply,
      integral_fintype Integrable.of_finite,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [smul_eq_mul]; ring
  have hsection (x : ∀ i, T i) :
      (∫ a, energy (Function.update x i a) ∂π i) =
        κ.dirichletForm (π i) (fun y ↦ f (Function.update x i y)) := by
    simp only [energy, integral_fintype Integrable.of_finite, Function.update_self,
      Function.update_idem, dirichletForm_def, smul_eq_mul, ← mul_div_assoc, Finset.sum_div,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  calc
    _ = ∫ x, energy x ∂Measure.pi π := by
      simp only [dirichletForm_def, hrow, integral_fintype Integrable.of_finite, energy,
        smul_eq_mul, Finset.sum_div, mul_div_assoc]
    _ = ∫ x, (∫ a, energy (Function.update x i a) ∂π i) ∂Measure.pi π :=
      (TauCeti.integral_integral_update_pi π i Integrable.of_finite).symm
    _ = _ := by simp only [hsection, integral_fintype Integrable.of_finite, smul_eq_mul]

/-- The Dirichlet form of the coordinate kernel under the product law is the weighted sum of
the mean Dirichlet forms of its coordinate sections. -/
theorem dirichletForm_coordinateKernel (w : ι → ℝ≥0) (κ : ∀ i, Kernel (T i) (T i))
    [∀ i, IsFiniteKernel (κ i)] (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]
    (f : (∀ i, T i) → ℝ) :
    (coordinateKernel w κ).dirichletForm (Measure.pi π) f =
      ∑ i, (w i : ℝ) * ∑ x, (Measure.pi π).real {x} *
        (κ i).dirichletForm (π i) (fun y ↦ f (Function.update x i y)) := by
  rw [dirichletForm_of_apply_eq_sum_smul _ _ _ Finset.univ w (fun i ↦ updateKernel i (κ i))
    (fun x ↦ by simp only [coordinateKernel_apply, updateKernel_apply])]
  simp_rw [dirichletForm_updateKernel]

/-- For a function of coordinate `i` alone, the product Dirichlet form equals the marginal
Dirichlet form multiplied by the update rate `w i`. -/
theorem dirichletForm_coordinateKernel_comp_eval (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] (i : ι) (g : T i → ℝ) :
    (coordinateKernel w κ).dirichletForm (Measure.pi π) (fun x ↦ g (x i)) =
      (w i : ℝ) * (κ i).dirichletForm (π i) g := by
  rw [dirichletForm_coordinateKernel, Finset.sum_eq_single i]
  · simp only [Function.update_self, ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ, one_mul]
  · intro j _ hji
    simp [Function.update_of_ne hji.symm]
  · simp

end ProbabilityTheory.Kernel
