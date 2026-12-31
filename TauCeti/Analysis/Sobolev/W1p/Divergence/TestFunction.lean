/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Divergence.Zero
public import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Divergence of test fields in the zero-boundary Sobolev space

Embedding each component of a test field into the Sobolev space preserves divergence.
The gradient estimate transfers bounds on the classical derivative to the Sobolev components.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions ENNReal

namespace TauCeti.W1p0

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The coordinate functions of a test vector field belong to the zero-boundary
space. Their divergence agrees with the classical one and their gradient norms are
controlled by the Lᵖ norm of the Fréchet derivative in operator norm. -/
theorem _root_.TestFunction.exists_divergenceL_eq_testFunctionLp (w : 𝓓(Ω, X)) :
    ∃ v : ι → W1p0 μ Ω p,
      divergenceL v = testFunctionLp p (TestFunction.divergenceCLM w) ∧
      ∀ i, W1p.value (v i : W1p μ Ω p) =ᵐ[μ.restrict Ω] (fun x ↦ w x i) ∧
        ‖W1p.gradient (v i : W1p μ Ω p)‖ₑ ≤ eLpNorm (fderiv ℝ (w : X → X)) p μ := by
  classical
  let f (i : ι) := TestFunction.postcompCLM (EuclideanSpace.proj (ι := ι) (𝕜 := ℝ) i) w
  have hf (i : ι) : ⇑(f i) = fun x ↦ w x i := by
    ext x
    simp [f, TestFunction.postcompCLM_apply, EuclideanSpace.proj]
  let v (i : ι) : W1p0 μ Ω p :=
    ⟨W1p.ofTestFunctionₗ μ Ω p (f i), W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
  have hg (i) : W1p.gradient (v i : W1p μ Ω p) =
      gradientTestFunctionLp (mu := μ) p (f i) := W1p.gradient_ofTestFunctionₗ _
  refine ⟨v, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [divergenceL_apply]
    refine Lp.ext ((W1p.coeFn_divergenceL _).trans ?_)
    refine Filter.EventuallyEq.trans ?_ (Filter.EventuallyEq.symm (testFunctionLp_apply_ae p _))
    filter_upwards [ae_all_iff.mpr fun i ↦ gradientTestFunctionLp_apply_ae (mu := μ) p (f i)]
      with x hx
    rw [TestFunction.divergenceCLM_apply, trace_fderiv_eq_sum_fderiv_apply_single
      (w.contDiff.differentiable (by simp) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg, hx, hf, gradient_apply_eq_fderiv_apply_single]
  · rw [← hf]
    exact W1p.value_ofTestFunctionₗ_ae _
  · rw [hg, Lp.eNorm_def, eLpNorm_congr_ae (gradientTestFunctionLp_apply_ae p (f i)), hf]
    exact (eLpNorm_restrict_le _ _ _ _).trans (eLpNorm_gradient_piLp_apply_le_eLpNorm_fderiv
      (Filter.Eventually.of_forall (w.contDiff.differentiable (by simp))) p i)

end TauCeti.W1p0
