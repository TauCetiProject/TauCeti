/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Polynomial.SimpleRoots.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Ordering the points of a family of unordered tuples

Near an unordered tuple of distinct points of a complete algebraically closed field, the points of
the tuple are analytic functions of its elementary symmetric coordinates
(`Sym.exists_analyticAt_coeffEquiv_symm_eq_ofFn`). This file gives two consequences for a family of
unordered tuples: its points form sheets as regular as its coordinates on a neighbourhood of a tuple
of distinct points, and a continuous ordering of its points is differentiable at a parameter where
the points are distinct and its coordinates are differentiable.

## Main results

* `Sym.exists_analyticOnNhd_ofFn_eq`: an analytic ordering of the points on an open set of
  coordinates.
* `Sym.differentiableAt_of_coeffEquiv_ofFn`: a continuous family of ordered tuples is
  differentiable at a parameter where its points are distinct and the coordinates of the unordered
  tuples are differentiable.
-/

public section

open Filter Set
open scoped Topology

namespace Sym

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsAlgClosed 𝕜] {n : ℕ}

/-- **An analytic ordering near a tuple of distinct points.** The elementary symmetric coordinates
of a tuple `z` of distinct points have an open neighbourhood `U` on which the unordered tuples are
`Sym.ofFn (Ψ c)` for an analytic function `Ψ` with value `z` at the coordinates of `z`. -/
theorem exists_analyticOnNhd_ofFn_eq {z : Fin n → 𝕜} (hz : Function.Injective z) :
    ∃ (U : Set (Fin n → 𝕜)) (Ψ : (Fin n → 𝕜) → Fin n → 𝕜), IsOpen U ∧
      coeffEquiv 𝕜 n (Sym.ofFn z) ∈ U ∧ Ψ (coeffEquiv 𝕜 n (Sym.ofFn z)) = z ∧
      AnalyticOnNhd 𝕜 Ψ U ∧ ∀ s, coeffEquiv 𝕜 n s ∈ U → s = Sym.ofFn (Ψ (coeffEquiv 𝕜 n s)) := by
  obtain ⟨Ψ, hΨ₀, hΨa, hΨ⟩ := exists_analyticAt_coeffEquiv_symm_eq_ofFn hz
    (Equiv.symm_apply_apply (coeffEquiv 𝕜 n) (Sym.ofFn z))
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.mem_nhds_iff.1 (hΨa.eventually_analyticAt.and hΨ)
  exact ⟨U, Ψ, hUo, hzU, hΨ₀, fun c hc ↦ (hU hc).1, fun s hs ↦ by
    simpa using (hU hs).2⟩

/-- **A continuous ordering is differentiable.** If a family `p` of ordered tuples is continuous at
`x`, the points of `p x` are distinct and the elementary symmetric coordinates of the unordered
tuples are differentiable at `x`, then `p` is differentiable at `x`. -/
theorem differentiableAt_of_coeffEquiv_ofFn {𝕜₀ E : Type*} [NontriviallyNormedField 𝕜₀]
    [NormedAlgebra 𝕜₀ 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜₀ E] {p : E → Fin n → 𝕜} {x : E}
    (hp : ContinuousAt p x) (hx : Function.Injective (p x))
    (h : DifferentiableAt 𝕜₀ (fun y ↦ coeffEquiv 𝕜 n (Sym.ofFn (p y))) x) :
    DifferentiableAt 𝕜₀ p x := by
  obtain ⟨Ψ, -, hΨa, hΨ, -⟩ := exists_analyticAt_coeffEquiv_ofFn_localInverse hx
  refine ((hΨa.differentiableAt.restrictScalars 𝕜₀).comp x h).congr_of_eventuallyEq ?_
  filter_upwards [hp.eventually hΨ] with y hy using hy.symm

end Sym
