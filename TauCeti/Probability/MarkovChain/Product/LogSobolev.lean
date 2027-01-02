/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.Probability.MarkovChain.LogSobolev.Basic
public import TauCeti.Probability.MarkovChain.Product.Coordinate.Kernel
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Logarithmic Sobolev tensorization for coordinate updates

The Dirichlet form of a weighted coordinate update on a finite product is the weighted sum of
the mean Dirichlet forms of its coordinate sections (see
`TauCeti.Probability.MarkovChain.Product.Coordinate.Kernel`). Entropy subadditivity then transports
the section inequalities to the product. Testing a function of one coordinate gives the converse.
So the logarithmic Sobolev constant of the coordinate kernel is the least of the rate-scaled factor
constants over the coordinates whose law is not a point mass.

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
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] [∀ i, Fintype (T i)]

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

/-- Under a product of probability measures, the logarithmic Sobolev constant of the coordinate
kernel is the least of the rate-scaled factor constants `w i * α i` over the coordinates `i` whose
law is not a point mass. The other coordinates are almost surely constant and play no role. If every
law is a point mass, both sides are zero. -/
theorem logSobolevConstant_coordinateKernel_eq_iInf_subtype (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] :
    (coordinateKernel w κ).logSobolevConstant (Measure.pi π) =
      ⨅ i : {i // ∀ x, (π i).real {x} < 1}, (w i : ℝ) * (κ i).logSobolevConstant (π i) := by
  have hdirac (i : ι) (hi : ¬ ∀ x, (π i).real {x} < 1) : ∃ x, π i = Measure.dirac x := by
    push Not at hi
    exact hi.imp fun x hx ↦
      Measure.eq_dirac_of_measureReal_singleton_eq_one (measureReal_le_one.antisymm hx)
  rcases isEmpty_or_nonempty {i // ∀ x, (π i).real {x} < 1} with hι | hι
  · choose x hx using fun i ↦ hdirac i fun hi ↦ hι.false ⟨i, hi⟩
    obtain rfl : π = fun i ↦ Measure.dirac (x i) := funext hx
    rw [Real.iInf_of_isEmpty, Measure.pi_dirac, logSobolevConstant_dirac]
  have hent (i : ι) (g : T i → ℝ) :
      (Measure.pi π).entropy (fun x ↦ g (x i) ^ 2) = (π i).entropy (fun y ↦ g y ^ 2) :=
    (measurePreserving_eval π i).entropy_comp
      (measurable_of_finite (fun a ↦ g a ^ 2)).aemeasurable
  have hex (i : {i // ∀ x, (π i).real {x} < 1}) :=
    (π i).exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one i.property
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
    by_cases hj : ∀ x, (π j).real {x} < 1
    · calc _ ≤ (w j : ℝ) * (κ j).logSobolevConstant (π j) * (π j).entropy (fun x ↦ g x ^ 2) :=
            mul_le_mul_of_nonneg_right
              (ciInf_le (Set.finite_range _).bddBelow (⟨j, hj⟩ : {i // ∀ x, (π i).real {x} < 1}))
              ((π j).entropy_sq_nonneg_finite g)
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              ((κ j).logSobolevConstant_mul_entropy_sq_le_dirichletForm (π j) g) (w j).coe_nonneg
    · -- Entropy vanishes under a point mass.
      obtain ⟨x, hx⟩ := hdirac j hj
      rw [hx, Measure.entropy_dirac, mul_zero]
      exact mul_nonneg (w j).coe_nonneg (dirichletForm_nonneg _ _ _)

/-- Under a product of probability measures none of which is a point mass, the logarithmic
Sobolev constant of the coordinate kernel is the least of the rate-scaled factor constants
`w i * α i`. For an empty index type both sides are zero. -/
theorem logSobolevConstant_coordinateKernel (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]
    (hπ : ∀ i x, (π i).real {x} < 1) :
    (coordinateKernel w κ).logSobolevConstant (Measure.pi π) =
      ⨅ i, (w i : ℝ) * (κ i).logSobolevConstant (π i) := by
  rw [logSobolevConstant_coordinateKernel_eq_iInf_subtype]
  exact (Equiv.subtypeUnivEquiv hπ).iInf_congr fun _ ↦ rfl

end ProbabilityTheory.Kernel
