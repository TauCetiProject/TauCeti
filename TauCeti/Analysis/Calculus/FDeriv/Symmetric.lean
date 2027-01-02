/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Equiv.LocalInverse

/-!
# Symmetry of the second derivative of a local left inverse

Suppose `g` is a local left inverse of `f` near `q`, with `f` differentiable at `q`
and `g` differentiable at `f q`. The chain rule makes `Dg(f q)` nonzero if the
codomain of `g` is nontrivial. If `Dg` is differentiable at `f q`, it is continuous
there and stays nonzero nearby. Thus `g` is differentiable throughout a neighbourhood
and its second derivative at `f q` is symmetric over the real or complex numbers.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {g : F → E}

/-- If `g` locally undoes `f` and both are differentiable at the corresponding points,
differentiability of `Dg` there suffices for symmetry of the second derivative of `g`. -/
theorem _root_.DifferentiableAt.isSymmSndFDerivAt_of_eventually_leftInverse {q : E}
    (hf : DifferentiableAt 𝕜 f q) (hg : DifferentiableAt 𝕜 g (f q))
    (hA : DifferentiableAt 𝕜 (fderiv 𝕜 g) (f q))
    (hi : g ∘ f =ᶠ[𝓝 q] id) : IsSymmSndFDerivAt 𝕜 g (f q) := by
  intro v w
  cases subsingleton_or_nontrivial E with
  | inl h => exact h.elim _ _
  | inr h =>
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hn : fderiv 𝕜 g (f q) ≠ 0 := by
      have hc := hf.fderiv_apply_fderiv_of_eventually_leftInverse hg hi u
      intro he
      exact hu (by simpa [he] using hc.symm)
    have hd : ∀ᶠ y in 𝓝 (f q), HasFDerivAt g (fderiv 𝕜 g y) y := by
      filter_upwards [hA.continuousAt.eventually_ne hn] with y hy
      exact (differentiableAt_of_fderiv_ne_zero hy).hasFDerivAt
    exact second_derivative_symmetric_of_eventually hd hA.hasFDerivAt v w

end TauCeti
