/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContDiff.UniformOn.CompactSupport

/-!
# Uniformly smooth families from smooth families of compact support

Let `f p : E → F` be a smooth family of maps on a finite-dimensional space `E`, with parameter `p`
in a finite-dimensional space `P`, and suppose that all the `f p` vanish off one compact set. Let
the parameter `p = ρ t` and the base point `w t` be bounded continuous functions of a point `t` of a
topological space `α`. Then the family `y ↦ f (ρ t) (w t + y)` is smooth in `y` uniformly in `t`:
as a map of `y` into the bounded continuous functions of `t`, it is Lipschitz and uniformly `C^n`
for every `n` (`TauCeti.UniformContDiffOn`).

These are the hypotheses under which the superposition operator `ξ ↦ (t ↦ f (ρ t) (w t + ξ t))` is
smooth of every order on bounded continuous functions
(`BoundedContinuousFunction.contDiff_diagCLM_comp`). No compactness of `α` is involved: the
parameters `ρ t` are bounded, so they stay in a compact subset of `P`.

## Main results

* `BoundedContinuousFunction.exists_uniformContDiffOn_apply_eq_of_forall_notMem`: the bundled
  family is Lipschitz and uniformly `C^n` for every `n`.
-/

public section

open Function Metric Set
open scoped BoundedContinuousFunction ContDiff NNReal

namespace BoundedContinuousFunction

/-- **Smooth families of compact support are uniformly smooth along bounded functions.** Let `f p y`
be smooth in `(p, y)` and vanish for `y` off a compact set `S`, and let `ρ` and `w` be bounded and
continuous on `α`. Then `y ↦ (t ↦ f (ρ t) (w t + y))` defines a map from `E` to the bounded
continuous functions on `α` that is Lipschitz and uniformly `C^n` for every `n`. -/
theorem exists_uniformContDiffOn_apply_eq_of_forall_notMem {α P E F : Type*} [TopologicalSpace α]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → E → F}
    (hf : ContDiff ℝ ∞ (uncurry f)) {S : Set E} (hS : IsCompact S)
    (hfS : ∀ p, ∀ y ∉ S, f p y = 0) (ρ : α →ᵇ P) (w : α →ᵇ E) :
    ∃ G : E → α →ᵇ F, (∀ y t, G y t = f (ρ t) (w t + y)) ∧ (∃ C : ℝ≥0, LipschitzWith C G) ∧
      ∀ n : ℕ, TauCeti.UniformContDiffOn ℝ n G univ := by
  -- The family is a smooth function of `y` and of the bounded function `(ρ, w)`.
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_apply_eq
    (G := fun q : E × P × E ↦ f q.2.1 (q.2.2 + q.1))
    (hf.comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.add contDiff_fst)))
    (ρ := fun t ↦ (ρ t, w t)) (ρ.continuous.prodMk w.continuous) (R := max ‖ρ‖ ‖w‖)
    fun t ↦ max_le_max (ρ.norm_coe_le_norm t) (w.norm_coe_le_norm t)
  -- It vanishes for `y` so large that `w t + y` cannot lie in `S`.
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  have hGc : HasCompactSupport G := .intro (isCompact_closedBall 0 (r + ‖w‖)) fun y hy ↦ by
    ext t
    rw [hGf, hfS _ _ fun h ↦ hy ?_, zero_apply]
    have h₁ := mem_closedBall_zero_iff.1 (hr h)
    have h₂ := norm_sub_le (w t + y) (w t)
    rw [add_sub_cancel_left] at h₂
    exact mem_closedBall_zero_iff.2 (h₂.trans (add_le_add h₁ (w.norm_coe_le_norm t)))
  exact ⟨G, hGf, hG.lipschitzWith_of_hasCompactSupport hGc (by simp), fun n ↦
    (hG.of_le (by exact_mod_cast le_top)).uniformContDiffOn_univ_of_hasCompactSupport hGc⟩

end BoundedContinuousFunction
