/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.BFGS.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.Hessian

/-!
# Global convergence of the BFGS method

Under the lower half of Nocedal–Wright's Assumption 6.1, a convex initial sublevel set on which
the Hessian of a `C²` function `f` is bounded below by `m > 0`, the function is `m`-strongly
convex there. The steps satisfy `m ‖s‖² ≤ ⟪s, y⟫`, the sublevel set is compact (which makes
`∇ f` Lipschitz on it), and `f` has a global minimizer `x⋆`. The liminf theorem
`TauCeti.IsBFGSRun.frequently_norm_gradient_lt` then gives `liminf ‖∇ f (x k)‖ = 0`.
Together with monotonicity of the objective values, the Polyak–Łojasiewicz inequality
`2 m (f x - f x⋆) ≤ ‖∇ f x‖²` gives `f (x k) → f x⋆`, and strong convexity gives `x k → x⋆`.
No upper bound on the Hessian is needed.

## Main statements

* `TauCeti.IsBFGSRun.tendsto_isMin_of_strongConvexOn` gives convergence for differentiable
  objectives with strong convexity and locally Lipschitz gradient on the initial sublevel set.

* `TauCeti.IsBFGSRun.tendsto_isMin`: for `0 < c₁` and `c₂ < 1`, if `f` is `C²` and its Hessian is
  bounded below by `m > 0` on its convex initial sublevel set, the iterates converge to the global
  minimizer of `f`.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, §6.4:
  Assumption 6.1, p. 153, and Theorem 6.5 with its proof, p. 154.
-/

public section

open Filter Topology
open scoped Gradient InnerProductSpace

namespace TauCeti

open Matrix

namespace IsBFGSRun

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} {c₁ c₂ : ℝ}
  {x : ℕ → EuclideanSpace ℝ ι} {B : ℕ → Matrix ι ι ℝ} {α : ℕ → ℝ}

/-- BFGS with Wolfe steps converges to a global minimizer if the differentiable objective
is strongly convex with positive modulus on its initial sublevel set and its gradient is
locally Lipschitz there. -/
theorem tendsto_isMin_of_strongConvexOn (hrun : IsBFGSRun f c₁ c₂ x B α)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hdf : Differentiable ℝ f) {m : ℝ} (hm : 0 < m)
    (hsc : StrongConvexOn {y | f y ≤ f (x 0)} m f)
    (hg : LocallyLipschitzOn {y | f y ≤ f (x 0)} (∇ f)) :
    ∃ xs, (∀ y, f xs ≤ f y) ∧ Tendsto x atTop (𝓝 xs) := by
  set S := {y | f y ≤ f (x 0)}
  obtain ⟨xs, hxs, -⟩ :=
    hsc.existsUnique_isMinOn_univ hm hdf.continuous.lowerSemicontinuous ⟨x 0, le_rfl⟩
  have hmin := isMinOn_univ_iff.mp hxs
  have hminS : IsMinOn f S xs := hxs.of_subset (Set.subset_univ S)
  have hxsS : xs ∈ S := hmin (x 0)
  -- Sufficient decrease keeps the run in `S`, along which `f` decreases.
  have hp (k : ℕ) : ⟪∇ f (x k), bfgsDirection (B k) (∇ f (x k))⟫_ℝ ≤ 0 := by
    by_cases h : ∇ f (x k) = 0
    · rw [h, inner_zero_left]
    · exact ((hrun.posDef hc₂ k).inner_bfgsDirection_neg h).le
  have hanti := antitone_apply_of_isWolfeStep hc₁.le hp hrun.wolfe hrun.step
  have hmem (k : ℕ) : x k ∈ S := hanti (Nat.zero_le k)
  -- `S` is compact, so `∇ f` is Lipschitz on it.
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le hdf.continuous continuous_const)
    (by simpa only [S, Set.mem_ofPred_eq, and_self] using
      (hsc.hasBoundedSublevelsOn hm hminS.bddBelow).isBounded_sublevel (f (x 0)))
  obtain ⟨C, hlip⟩ := hg.exists_lipschitzOnWith_of_compact hcpt
  have hmk (k : ℕ) :
      m * ‖x (k + 1) - x k‖ ^ 2 ≤ ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ := by
    rw [real_inner_comm]
    exact hsc.le_inner_gradient_sub_of_differentiableAt (hmem _) (hmem _) (hdf _) (hdf _)
  -- Monotonicity and the Polyak–Łojasiewicz inequality give `f (x k) → f xs`, hence `x k → xs`.
  refine ⟨xs, hmin, hsc.tendsto_of_tendsto_comp hm hxsS hminS (.of_forall hmem) ?_⟩
  refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans_le (hmin _), fun a ha ↦ ?_⟩
  have hε : 0 < √(2 * m * (a - f xs)) := Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨k, hk⟩ := (hrun.frequently_norm_gradient_lt hc₁ hc₂
    hminS.bddBelow hlip hm hmk hε).exists
  have hpl := hsc.mul_sub_le_norm_sq_of_hasFDerivWithinAt hm.le (hmem k) hxsS
    (hdf _).hasFDerivAt.hasFDerivWithinAt
  rw [← norm_gradient_eq_norm_fderiv] at hpl
  have hsq := (Real.lt_sqrt (norm_nonneg _)).mp hk
  have hk' : f (x k) < a := by nlinarith
  exact eventually_atTop.2 ⟨k, fun j hj ↦ (hanti hj).trans_lt hk'⟩

/-- **Global convergence of BFGS** (Nocedal–Wright, Theorem 6.5, under the lower half of
Assumption 6.1). Let `f` be `C²`, let the initial sublevel set `{y | f y ≤ f (x 0)}` be convex with
`m ‖z‖² ≤ ⟪D(∇ f)(y) z, z⟫` for some `m > 0` at each of its points, and let the steps of a BFGS run
satisfy the Wolfe conditions with `0 < c₁` and `c₂ < 1`. Then `f` has a global minimizer `x⋆` and
the iterates converge to it. No upper bound on the Hessian is assumed. -/
theorem tendsto_isMin (hrun : IsBFGSRun f c₁ c₂ x B α) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hf : ContDiff ℝ 2 f) (hconv : Convex ℝ {y | f y ≤ f (x 0)}) {m : ℝ} (hm : 0 < m)
    (hH : ∀ y, f y ≤ f (x 0) → ∀ z, m * ‖z‖ ^ 2 ≤ ⟪fderiv ℝ (∇ f) y z, z⟫_ℝ) :
    ∃ xs, (∀ y, f xs ≤ f y) ∧ Tendsto x atTop (𝓝 xs) := by
  set S := {y | f y ≤ f (x 0)}
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hg : ContDiff ℝ 1 (∇ f) := hf.gradient_right le_rfl
  have hdg : Differentiable ℝ (∇ f) := hg.differentiable one_ne_zero
  have hsc : StrongConvexOn S m f := hconv.strongConvexOn_of_hasFDerivAt_gradient
    (fun y _ ↦ hdf y) (fun y _ ↦ (hdg y).hasFDerivAt) hH
  exact hrun.tendsto_isMin_of_strongConvexOn hc₁ hc₂ hdf hm hsc
    (hg.contDiffOn.locallyLipschitzOn hconv)

end IsBFGSRun

end TauCeti
