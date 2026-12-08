/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.Probability.MarkovChain.LogSobolev
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Logarithmic Sobolev tensorization for coordinate updates

The Dirichlet form of a weighted coordinate update on a finite product is the weighted sum of
the mean Dirichlet forms of its coordinate sections. Entropy subadditivity then transports
the section inequalities to the product. Testing a function of one coordinate gives the converse.
So when no factor law is a point mass, the logarithmic Sobolev constant of the coordinate kernel
is the least of the rate-scaled factor constants.

## References

* P. Diaconis and L. Saloff-Coste, [*Logarithmic Sobolev inequalities for finite Markov
  chains*][diaconis-saloff-coste], Ann. Appl. Probab. 6 (1996), product lemma.
* D. Aldous and J. Fill, [*Reversible Markov Chains and Random Walks on Graphs*][aldous-fill],
  Chapter 8, Lemma 8.35 and Theorem 8.36.
* C. Defant, [CycleCutoff tensorization][cyclecutoff], the finite uniform case.

[cyclecutoff]: https://github.com/AxiomMath/CycleCutoff/blob/4e849131d4de455192aaae9ef510b90a1e81fb2b/CycleCutoff/Generator/LsiTensorization.lean#L97-L212
[diaconis-saloff-coste]: https://doi.org/10.1214/aoap/1034968224
[aldous-fill]: https://www.stat.berkeley.edu/~aldous/RWG/book.pdf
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

/-- A common lower bound for the rate-scaled coordinate logarithmic Sobolev inequalities
is also a lower bound for their product. -/
theorem mul_entropy_sq_le_dirichletForm_coordinateKernel (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] {c : ℝ}
    (hκ : ∀ i (g : T i → ℝ), c * (π i).entropy (fun x ↦ g x ^ 2) ≤
      (w i : ℝ) * (κ i).dirichletForm (π i) g) (f : (∀ i, T i) → ℝ) :
    c * (Measure.pi π).entropy (fun x ↦ f x ^ 2) ≤
      (coordinateKernel w κ).dirichletForm (Measure.pi π) f := by
  have hnonneg : 0 ≤ᵐ[Measure.pi π] fun x ↦ f x ^ 2 := ae_of_all _ fun x ↦ sq_nonneg (f x)
  rcases le_or_gt 0 c with hc | hc
  · have h := TauCeti.entropy_pi_le_sum_integral π hnonneg
      Integrable.of_finite.aestronglyMeasurable Integrable.of_finite
    apply (mul_le_mul_of_nonneg_left h hc).trans
    simp only [dirichletForm_coordinateKernel, TauCeti.entropyAlong_def,
      integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
    calc
      _ = (Measure.pi π).real {x} * (c * (π i).entropy (fun y ↦ f (Function.update x i y) ^ 2)) :=
        by ring
      _ ≤ (Measure.pi π).real {x} * ((w i : ℝ) *
          (κ i).dirichletForm (π i) (fun y ↦ f (Function.update x i y))) :=
        mul_le_mul_of_nonneg_left (hκ i _) measureReal_nonneg
      _ = _ := by ring
  · have h := (Measure.pi π).entropy_nonneg hnonneg Integrable.of_finite Integrable.of_finite
    exact (mul_nonpos_of_nonpos_of_nonneg hc.le h).trans (dirichletForm_nonneg _ _ _)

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

/-- Under a product of probability measures, the product logarithmic Sobolev inequality at a
given constant is equivalent to all coordinate inequalities at that constant after scaling
their rates. -/
theorem forall_mul_entropy_sq_le_dirichletForm_coordinateKernel_iff (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] (c : ℝ) :
    (∀ f : (∀ i, T i) → ℝ, c * (Measure.pi π).entropy (fun x ↦ f x ^ 2) ≤
      (coordinateKernel w κ).dirichletForm (Measure.pi π) f) ↔
    (∀ i (g : T i → ℝ), c * (π i).entropy (fun x ↦ g x ^ 2) ≤
      (w i : ℝ) * (κ i).dirichletForm (π i) g) := by
  refine ⟨fun h i g ↦ ?_, fun h f ↦ mul_entropy_sq_le_dirichletForm_coordinateKernel w κ π h f⟩
  have he := (measurePreserving_eval π i).entropy_comp
    (measurable_of_finite (fun a ↦ g a ^ 2)).aemeasurable
  have hg := h (fun x ↦ g (x i))
  rw [he, dirichletForm_coordinateKernel_comp_eval] at hg
  exact hg

/-- Under a product of probability measures none of which is a point mass, the logarithmic
Sobolev constant of the coordinate kernel is the least of the rate-scaled factor constants
`w i * α i`. For an empty index type both sides are zero. -/
theorem logSobolevConstant_coordinateKernel (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]
    (hπ : ∀ i x, (π i).real {x} < 1) :
    (coordinateKernel w κ).logSobolevConstant (Measure.pi π) =
      ⨅ i, (w i : ℝ) * (κ i).logSobolevConstant (π i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iInf_of_isEmpty, logSobolevConstant_eq_zero_of_subsingleton]
  have hent (i : ι) (g : T i → ℝ) :
      (Measure.pi π).entropy (fun x ↦ g (x i) ^ 2) = (π i).entropy (fun y ↦ g y ^ 2) :=
    (measurePreserving_eval π i).entropy_comp
      (measurable_of_finite (fun a ↦ g a ^ 2)).aemeasurable
  have hex (i : ι) := (π i).exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one (hπ i)
  refine le_antisymm (le_ciInf fun i ↦ ?_) ?_
  · -- Functions of coordinate `i` alone bound the product constant by `w i * α i`.
    rw [logSobolevConstant_def (κ i), ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (w i).coe_nonneg]
    obtain ⟨g, hg⟩ := hex i
    refine le_csInf ⟨_, Set.smul_mem_smul_set ⟨g, hg, rfl⟩⟩ ?_
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have h := (coordinateKernel w κ).logSobolevConstant_le_dirichletForm_div_entropy_sq
      (Measure.pi π) (f := fun x ↦ g (x i)) (by rwa [hent])
    rwa [hent, dirichletForm_coordinateKernel_comp_eval, mul_div_assoc] at h
  · -- The least rate-scaled factor constant satisfies every coordinate inequality.
    obtain ⟨i⟩ := hι
    obtain ⟨g, hg⟩ := hex i
    refine le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm _ _
      ⟨fun x ↦ g (x i), by rwa [hent]⟩ (mul_entropy_sq_le_dirichletForm_coordinateKernel w κ π
        fun j g ↦ ?_)
    calc _ ≤ (w j : ℝ) * (κ j).logSobolevConstant (π j) * (π j).entropy (fun x ↦ g x ^ 2) :=
          mul_le_mul_of_nonneg_right (ciInf_le (Set.finite_range _).bddBelow j)
            ((π j).entropy_sq_nonneg_finite g)
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((κ j).logSobolevConstant_mul_entropy_sq_le_dirichletForm (π j) g) (w j).coe_nonneg

end ProbabilityTheory.Kernel
