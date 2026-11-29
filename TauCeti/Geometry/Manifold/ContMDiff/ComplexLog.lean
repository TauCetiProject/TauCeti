/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Continuous complex logarithms of functions on manifolds are smooth

Let `f : M → ℂ` be `C^n` on a manifold over a field `𝕜` acting on `ℂ` (for instance `ℝ` or `ℂ`).
A continuous logarithm `w` of `f`, that is a continuous `w` with `exp ∘ w = f`, is again `C^n`:
near each point it is a constant plus the principal logarithm of `f` divided by a constant
(`TauCeti.eventuallyEq_add_log_div_exp`). This is the manifold version of the local argument
behind `TauCeti.exists_contDiffOn_eqOn_exp_comp` on open subsets of `ℂ`.

## Main results

* `ContMDiffAt.of_continuousAt_of_exp_eq`: a logarithm of `f` near a point, continuous there, is
  `C^n` at that point when `f` is.
* `ContMDiff.of_continuous_of_exp_eq`: a continuous logarithm of a `C^n` function is `C^n`.
-/

public section

open Filter Complex
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : WithTop ℕ∞} {f w : M → ℂ}

/-- A logarithm `w` of `f` near `x`, continuous at `x`, is `C^n` at `x` when `f` is: near `x` it is
the constant `w x` plus the principal logarithm of `f / exp (w x)`
(`TauCeti.eventuallyEq_add_log_div_exp`). -/
theorem ContMDiffAt.of_continuousAt_of_exp_eq {x : M} (hf : ContMDiffAt I 𝓘(𝕜, ℂ) n f x)
    (hw : ContinuousAt w x) (hexp : ∀ᶠ y in 𝓝 x, exp (w y) = f y) :
    ContMDiffAt I 𝓘(𝕜, ℂ) n w x := by
  -- The principal logarithm is smooth at `f x / exp (w x) = 1`.
  have hlog : ContDiffAt 𝕜 n (fun z ↦ w x + log z) (f x / exp (w x)) := by
    rw [← hexp.self_of_nhds, div_self (Complex.exp_ne_zero _)]
    exact contDiffAt_const.add (ContDiffAt.restrict_scalars 𝕜 (contDiffAt_log one_mem_slitPlane))
  have hdiv : ContMDiffAt I 𝓘(𝕜, ℂ) n (fun y ↦ f y / exp (w x)) x :=
    (contDiff_id.div_const _).contDiffAt.comp_contMDiffAt hf
  exact (hlog.comp_contMDiffAt (f := fun y ↦ f y / exp (w x)) hdiv).congr_of_eventuallyEq
    (TauCeti.eventuallyEq_add_log_div_exp hw hexp)

/-- A continuous logarithm of a `C^n` function on a manifold is `C^n`
(`ContMDiffAt.of_continuousAt_of_exp_eq` at each point). -/
theorem ContMDiff.of_continuous_of_exp_eq (hf : ContMDiff I 𝓘(𝕜, ℂ) n f) (hw : Continuous w)
    (hexp : ∀ x, exp (w x) = f x) : ContMDiff I 𝓘(𝕜, ℂ) n w := fun x ↦
  (hf x).of_continuousAt_of_exp_eq hw.continuousAt (Eventually.of_forall hexp)
