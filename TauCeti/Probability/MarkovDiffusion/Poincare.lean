/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovDiffusion.DirichletForm
public import TauCeti.Probability.Moments.Variance

/-!
# Poincaré inequalities on the closed form domain

The Poincaré inequality of a diffusion triple is initially an inequality on its test algebra:
`Var_μ(f) ≤ C ℰ(f, f)`. Since the test algebra is a form core and variance is continuous for
`L²` convergence, this is equivalent to the same inequality on the domain of the closed
Dirichlet form (`TauCeti.DiffusionTriple.poincareInequality_iff_closedDirichletForm`).

For `C > 0`, it is also equivalent to the spectral-gap bound
`C⁻¹ ‖u - ∫ u dμ‖₂² ≤ ℰ(u, u)` on that domain
(`TauCeti.DiffusionTriple.poincareInequality_iff_spectralGap`). These characterizations require
only finite measure, which for a diffusion triple is a probability measure. They require neither
conservativeness nor essential self-adjointness; in particular, the constant function need not
belong to the form domain. Centering in the spectral-gap bound takes place in `L²(μ)`.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definition 4.2.1 and
  Theorem 4.2.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E} {C C' : ℝ}

/-- The **Poincaré inequality** with constant `C` on the test algebra of a diffusion triple:
`Var_μ(f) ≤ C ℰ(f, f)` for every test function `f`. For finite measure the measure of a
diffusion triple is a probability measure, so the integral used in the variance is its mean. -/
def PoincareInequality (T : DiffusionTriple E) (C : ℝ) : Prop :=
  ∀ f : T.A₀, variance (f : E → ℝ) T.μ ≤ C * T.dirichletForm f f

/-- The defining condition for the Poincaré inequality of a diffusion triple. -/
theorem poincareInequality_def :
    T.PoincareInequality C ↔
      ∀ f : T.A₀, variance (f : E → ℝ) T.μ ≤ C * T.dirichletForm f f :=
  Iff.rfl

/-- Apply a Poincaré inequality to a test function. -/
theorem PoincareInequality.apply (h : T.PoincareInequality C) (f : T.A₀) :
    variance (f : E → ℝ) T.μ ≤ C * T.dirichletForm f f :=
  h f

/-- Increasing the constant preserves the Poincaré inequality. -/
theorem PoincareInequality.mono (h : T.PoincareInequality C) (hC : C ≤ C') :
    T.PoincareInequality C' := by
  intro f
  exact (h.apply f).trans (mul_le_mul_of_nonneg_right hC (T.isNonneg_dirichletForm.nonneg f))

variable [IsFiniteMeasure T.μ]

/-- The Poincaré inequality on the test algebra is equivalent to the same inequality on
the domain of the closed Dirichlet form, with no positivity assumption on the constant. -/
theorem poincareInequality_iff_closedDirichletForm :
    T.PoincareInequality C ↔
      ∀ u : T.closedDirichletForm.domain,
        variance (u : E → ℝ) T.μ ≤ C * T.closedDirichletForm.form u u := by
  constructor
  · intro h u
    obtain ⟨f, hfu, hf⟩ := mem_domain_closedDirichletForm_iff.mp u.property
    have hdist : Tendsto (fun n ↦ eLpNorm ((f n : E → ℝ) - (u : E → ℝ)) 2 T.μ)
        atTop (𝓝 0) := by
      have hd := tendsto_iff_edist_tendsto_0.mp hfu
      simpa only [Lp.edist_def, eLpNorm_congr_ae ((coeFn_toL2 _).sub EventuallyEq.rfl)] using hd
    have hvar := tendsto_variance_of_tendsto_eLpNorm_sub (Lp.memLp (u : Lp ℝ 2 T.μ))
      (fun n ↦ memLp_two_of_mem (f n).property) hdist
    have hform := tendsto_dirichletForm_closedDirichletForm_form hfu hf hfu hf
    exact le_of_tendsto_of_tendsto hvar (hform.const_mul C)
      (Eventually.of_forall fun n ↦ h.apply (f n))
  · intro h f
    have hf := h ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩
    rwa [closedDirichletForm_form_toL2, variance_congr (coeFn_toL2 f)] at hf

/-- For a positive constant, the Poincaré inequality is equivalent to a spectral-gap bound
on the closed form domain. The centered vector is an `L²` vector; it need not lie in the
form domain. -/
theorem poincareInequality_iff_spectralGap (hC : 0 < C) :
    T.PoincareInequality C ↔
      ∀ u : T.closedDirichletForm.domain,
        C⁻¹ * ‖(u : Lp ℝ 2 T.μ) - Lp.const 2 T.μ (∫ x, (u : E → ℝ) x ∂T.μ)‖ ^ 2 ≤
          T.closedDirichletForm.form u u := by
  rw [poincareInequality_iff_closedDirichletForm]
  refine forall_congr' fun u ↦ ?_
  rw [variance_eq_norm_sub_const_sq, ← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]

end TauCeti.DiffusionTriple
