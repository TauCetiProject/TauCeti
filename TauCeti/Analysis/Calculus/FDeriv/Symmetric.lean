/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# Symmetry of the second derivative of a local left inverse

In a nontrivial codomain the left inverse has nonzero derivative. Continuity of
the derivative then gives differentiability throughout a neighbourhood, so the
usual symmetry theorem applies.
-/

public section

open Filter Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}

/-- If `g` locally undoes `f` and both are differentiable at the corresponding points,
differentiability of `Dg` there suffices for symmetry of the second derivative of `g`. -/
theorem isSymmSndFDerivAt_of_eventually_leftInverse {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g (f q)) (hA : DifferentiableAt ℝ (fderiv ℝ g) (f q))
    (hi : g ∘ f =ᶠ[𝓝 q] id) : IsSymmSndFDerivAt ℝ g (f q) := by
  intro v w
  cases subsingleton_or_nontrivial E with
  | inl h => exact h.elim _ _
  | inr h =>
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hn : fderiv ℝ g (f q) ≠ 0 := by
      have hc : fderiv ℝ g (f q) (fderiv ℝ f q u) = u :=
        fderiv_apply_fderiv_of_eventually_leftInverse hf hg hi u
      intro he
      exact hu (hc.symm.trans (by rw [he]; rfl))
    have hd : ∀ᶠ y in 𝓝 (f q), HasFDerivAt g (fderiv ℝ g y) y := by
      filter_upwards [hA.continuousAt.eventually_ne hn] with y hy
      exact (differentiableAt_of_fderiv_ne_zero hy).hasFDerivAt
    exact second_derivative_symmetric_of_eventually_of_real hd hA.hasFDerivAt v w

end TauCeti
