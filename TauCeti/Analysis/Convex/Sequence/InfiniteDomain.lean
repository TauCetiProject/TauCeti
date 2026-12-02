/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Face
public import Mathlib.Data.EReal.Basic

/-!
# Finite faces of convex sequences with infinite domain

`IsConvexSeq.isFiniteFace_iff_lt_iSup_unitSlope` characterizes the slopes with a finite face
in terms of the supremum of slopes on `finiteEdges`, using the strict slope bounds for
`IsFiniteFace` and `IsConvexSeq.exists_isFiniteFace_of_lt_unitSlope`.
-/

public section

namespace TauCeti

/-- For a convex sequence with infinitely many finite heights, a slope `σ` has a finite face
if and only if it is strictly below the supremum of the finite unit slopes in `EReal`.
The supremum is allowed to be `⊤`. -/
theorem IsConvexSeq.isFiniteFace_iff_lt_iSup_unitSlope {h : ℕ → WithTop ℝ}
    (hh : IsConvexSeq h) (hinf : {n | h n ≠ ⊤}.Infinite) {σ : ℝ} :
    (∃ l u, IsFiniteFace h σ l u) ↔ (σ : EReal) < ⨆ i : finiteEdges h, (unitSlope h i : EReal) := by
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨l, u, hf⟩
    obtain ⟨n, hn, hun⟩ := hinf.exists_gt u
    have hu : u ∈ finiteEdges h :=
      mem_finiteEdges.mpr ⟨hf.right_ne_top,
        hh.ne_top_of_le_of_le hf.right_ne_top hn (Nat.le_succ u) hun⟩
    exact ⟨⟨u, hu⟩, EReal.coe_lt_coe_iff.mpr (hf.lt_unitSlope hh hu le_rfl)⟩
  · rintro ⟨i, hi⟩
    have hσ : σ < unitSlope h i := EReal.coe_lt_coe_iff.mp hi
    obtain ⟨l, u, hf, _⟩ := hh.exists_isFiniteFace_of_lt_unitSlope i.property hσ
    exact ⟨l, u, hf⟩

end TauCeti
