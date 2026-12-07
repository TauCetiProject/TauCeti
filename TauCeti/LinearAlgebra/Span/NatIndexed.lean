/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Directed

/-!
# Spans of sequences

An element of the span of a sequence `g : ℕ → M` already lies in the span of finitely many of its
first terms (`Submodule.exists_mem_span_image_Iio_of_mem_span_range`).
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An element of the span of the sequence `g` lies in the span of `g 0, …, g (N - 1)` for some
`N`. -/
theorem exists_mem_span_image_Iio_of_mem_span_range {g : ℕ → M} {f : M}
    (hf : f ∈ span R (Set.range g)) : ∃ N, f ∈ span R (g '' Set.Iio N) := by
  have hrange : Set.range g = ⋃ N, g '' Set.Iio N := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨n, hn⟩ => ⟨n + 1, n, n.lt_succ_self, hn⟩, fun ⟨_, n, _, hn⟩ => ⟨n, hn⟩⟩
  rw [hrange, span_iUnion, mem_iSup_of_directed] at hf
  · exact hf
  · exact Monotone.directed_le fun N N' h => span_mono (Set.image_mono (Set.Iio_subset_Iio h))

end Submodule
