/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# The jet of a composition along a curve depends only on the jet of the curve

If two curves `f₁` and `f₂` have the same derivatives of all orders `k ≤ m` at `x`, and `g` is `C^m`
at their common value there, then the derivatives of order `m` of `g ∘ f₁` and `g ∘ f₂` at `x` agree
(`ContDiffAt.iteratedDeriv_comp_congr`). By Faà di Bruno's formula both are the same expression in
the derivatives of `g` and of the curve.
-/

public section

variable {𝕜 F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Compositions with curves of equal jets have equal jets.** If the curves `f₁` and `f₂` have
the same derivatives of all orders `k ≤ m` at `x`, and `g` is `C^m` at `f₁ x`, then the derivatives
of order `m` of `g ∘ f₁` and `g ∘ f₂` at `x` are equal. -/
theorem ContDiffAt.iteratedDeriv_comp_congr {g : F → G} {f₁ f₂ : 𝕜 → F} {x : 𝕜} {m : ℕ}
    (hg : ContDiffAt 𝕜 m g (f₁ x)) (h₁ : ContDiffAt 𝕜 m f₁ x) (h₂ : ContDiffAt 𝕜 m f₂ x)
    (h : ∀ k ≤ m, iteratedDeriv k f₁ x = iteratedDeriv k f₂ x) :
    iteratedDeriv m (g ∘ f₁) x = iteratedDeriv m (g ∘ f₂) x := by
  have h0 : f₁ x = f₂ x := by simpa using h 0 (Nat.zero_le m)
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hg h₁ le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (h0 ▸ hg) h₂ le_rfl, h0]
  simp only [h _ (OrderedFinpartition.partSize_le _ _)]
