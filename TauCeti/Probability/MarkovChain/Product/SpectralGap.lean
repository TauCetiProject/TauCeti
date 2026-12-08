/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Product.LogSobolev
import TauCeti.Probability.Concentration.EfronStein

/-!
# The spectral gap of a coordinate-update chain

Under a product of probability measures, the Poincaré inequality tensorizes over weighted
coordinate updates: the Efron–Stein inequality bounds the variance on the product by the
average coordinate variances, and the Dirichlet form of the coordinate kernel splits into the
rate-weighted average coordinate forms. Functions of one coordinate give the converse. So when
no factor law is a point mass, the spectral gap of the coordinate kernel is the least of the
rate-scaled factor gaps `w i * γ i`.

## References

* P. Diaconis and L. Saloff-Coste, [*Logarithmic Sobolev inequalities for finite Markov
  chains*][diaconis-saloff-coste], Ann. Appl. Probab. 6 (1996), product lemma.
* D. Aldous and J. Fill, [*Reversible Markov Chains and Random Walks on Graphs*][aldous-fill],
  Chapter 8, Lemma 8.35 and Theorem 8.36.

[diaconis-saloff-coste]: https://doi.org/10.1214/aoap/1034968224
[aldous-fill]: https://www.stat.berkeley.edu/~aldous/RWG/book.pdf
-/

public section

open MeasureTheory
open scoped NNReal Pointwise

namespace ProbabilityTheory.Kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*}
  [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] [∀ i, Fintype (T i)]

/-- Under a product of probability measures, a common lower bound for the rate-scaled
coordinate Poincaré inequalities is also a lower bound for their product. -/
theorem mul_variance_le_dirichletForm_coordinateKernel (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)] {c : ℝ}
    (hκ : ∀ i (g : T i → ℝ), c * Var[g; π i] ≤ (w i : ℝ) * (κ i).dirichletForm (π i) g)
    (f : (∀ i, T i) → ℝ) :
    c * Var[f; Measure.pi π] ≤ (coordinateKernel w κ).dirichletForm (Measure.pi π) f := by
  rcases lt_or_ge c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (variance_nonneg f _)).trans
      (dirichletForm_nonneg _ _ _)
  refine (mul_le_mul_of_nonneg_left
    (TauCeti.Probability.variance_pi_le_sum_integral_variance π f) hc).trans ?_
  simp only [dirichletForm_coordinateKernel, integral_fintype Integrable.of_finite, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
  calc
    _ = (Measure.pi π).real {x} * (c * Var[fun y ↦ f (Function.update x i y); π i]) := by ring
    _ ≤ (Measure.pi π).real {x} * ((w i : ℝ) *
        (κ i).dirichletForm (π i) (fun y ↦ f (Function.update x i y))) :=
      mul_le_mul_of_nonneg_left (hκ i _) measureReal_nonneg
    _ = _ := by ring

/-- Under a product of probability measures none of which is a point mass, the spectral gap of
the coordinate kernel is the least of the rate-scaled factor gaps `w i * γ i`. For an empty
index type both sides are zero. -/
theorem spectralGap_coordinateKernel (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)]
    (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]
    (hπ : ∀ i x, (π i).real {x} < 1) :
    (coordinateKernel w κ).spectralGap (Measure.pi π) =
      ⨅ i, (w i : ℝ) * (κ i).spectralGap (π i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iInf_of_isEmpty]
    refine spectralGap_eq_zero_of_forall_variance_eq_zero fun f ↦ ?_
    have hf : f = fun _ ↦ f default := funext fun x ↦ congrArg f (Subsingleton.elim _ _)
    rw [hf]
    simp [variance_eq_sub (memLp_const _)]
  have hvar (i : ι) (g : T i → ℝ) : Var[fun x ↦ g (x i); Measure.pi π] = Var[g; π i] :=
    (measurePreserving_eval π i).variance_fun_comp (measurable_of_finite g).aemeasurable
  -- The indicator of a state of mass strictly between `0` and `1` has nonzero variance.
  have hex (i : ι) : ∃ g : T i → ℝ, Var[g; π i] ≠ 0 := by
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := fun x ↦ (π i).real {x}) (by simp [sum_measureReal_singleton])
    refine ⟨({x} : Set (T i)).indicator 1, ?_⟩
    rw [TauCeti.variance_indicator_one (measurableSet_singleton x)]
    exact mul_ne_zero hx (sub_ne_zero.mpr (hπ i x).ne')
  refine le_antisymm (le_ciInf fun i ↦ ?_) ?_
  · -- Functions of coordinate `i` alone bound the product gap by `w i * γ i`.
    rw [spectralGap_def (κ i), ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (w i).coe_nonneg]
    obtain ⟨g, hg⟩ := hex i
    refine le_csInf ⟨_, Set.smul_mem_smul_set ⟨g, hg, rfl⟩⟩ ?_
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have h := spectralGap_le_dirichletForm_div_variance (κ := coordinateKernel w κ)
      (π := Measure.pi π) (f := fun x ↦ g (x i)) (by rwa [hvar])
    rwa [hvar, dirichletForm_coordinateKernel_comp_eval, mul_div_assoc] at h
  · -- The least rate-scaled factor gap satisfies every coordinate Poincaré inequality.
    obtain ⟨i⟩ := hι
    obtain ⟨g, hg⟩ := hex i
    refine le_spectralGap ⟨fun x ↦ g (x i), by rwa [hvar]⟩ fun f hf ↦
      (le_div_iff₀ ((variance_nonneg f _).lt_of_ne' hf)).mpr
        (mul_variance_le_dirichletForm_coordinateKernel w κ π (fun j g ↦ ?_) f)
    calc _ ≤ (w j : ℝ) * (κ j).spectralGap (π j) * Var[g; π j] :=
          mul_le_mul_of_nonneg_right (ciInf_le (Set.finite_range _).bddBelow j)
            (variance_nonneg g _)
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (spectralGap_mul_variance_le_dirichletForm g)
            (w j).coe_nonneg

end ProbabilityTheory.Kernel
