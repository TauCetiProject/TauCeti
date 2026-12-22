/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Families of regular levels of a Morse function

The spaces of broken trajectories of a Morse function `f` are recorded on a countable family of
levels `c i` that avoid the critical values of `f` and are dense between any two of them
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`). For a Morse function on a compact
manifold such a family exists: the rationals that are not critical values, given by
`TauCeti.IsMorse.exists_countable_dense_forall_apply_notMem`.

## Main declarations

* `TauCeti.IsMorse.exists_levels`: a countable family of levels avoiding the critical values and
  dense between them.
-/

public section

open Set

namespace TauCeti

/-- **Levels for the trajectory spaces.** For a Morse function on a compact manifold, some countable
family of levels `c` avoids the critical values and is dense between any two of them, as the
trajectory spaces `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace` require: the
rationals that are not critical values
(`TauCeti.IsMorse.exists_countable_dense_forall_apply_notMem`). -/
theorem IsMorse.exists_levels {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [CompactSpace M] {f : M → ℝ} (hf : IsMorse I f) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → ℝ), (∀ i (x : criticalPoints I f), c i ≠ f x) ∧
      ∀ x y : criticalPoints I f, Ioo (f y) (f x) ⊆ closure (range c) := by
  obtain ⟨L, hLc, hLd, hL⟩ := hf.exists_countable_dense_forall_apply_notMem
  refine ⟨L, hLc.to_subtype, Subtype.val, fun i x h ↦ hL x x.property (h ▸ i.property),
    fun _ _ ↦ ?_⟩
  rw [Subtype.range_coe, hLd.closure_eq]
  exact subset_univ _

end TauCeti
