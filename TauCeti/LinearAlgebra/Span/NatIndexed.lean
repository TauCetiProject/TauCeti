/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Directed

/-!
# Spans of sequences

An element of the span of a sequence `g : ℕ → M` already lies in the span of finitely many of its
first terms (`Submodule.exists_mem_span_image_Iio_of_mem_span_range`). Finitely many elements of the
span are linear combinations of common first terms
(`Submodule.exists_forall_eq_sum_fin_smul_of_forall_mem_span_range`).

The span of the first `n + 1` terms is the span of the first `n` terms with `g n` adjoined
(`Submodule.span_image_Iio_succ`), and the span of the first `n` terms has rank at most `n`
(`Submodule.rank_span_image_Iio_le`).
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

/-- Finitely many elements of the span of the sequence `g` are linear combinations of
`g 0, …, g (N - 1)` for a common `N`. -/
theorem exists_forall_eq_sum_fin_smul_of_forall_mem_span_range {ι : Type*} [Finite ι] {g : ℕ → M}
    {f : ι → M} (hf : ∀ i, f i ∈ span R (Set.range g)) :
    ∃ (N : ℕ) (c : ι → Fin N → R), ∀ i, f i = ∑ j, c i j • g j := by
  choose n hn using fun i ↦ exists_mem_span_image_Iio_of_mem_span_range (hf i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  have hrange : Set.range (fun j : Fin N ↦ g j) = g '' Set.Iio N := by
    rw [Set.range_comp' g, Fin.range_val]
  have hfN (i : ι) : f i ∈ span R (Set.range fun j : Fin N ↦ g j) :=
    hrange ▸ span_mono (Set.image_mono (Set.Iio_subset_Iio (hN ⟨i, rfl⟩))) (hn i)
  choose c hc using fun i ↦ (mem_span_range_iff_exists_fun R).1 (hfN i)
  exact ⟨N, c, fun i ↦ (hc i).symm⟩

/-- The span of `g 0, …, g n` is the span of `g 0, …, g (n - 1)` with `g n` adjoined. -/
theorem span_image_Iio_succ (g : ℕ → M) (n : ℕ) :
    span R (g '' Set.Iio (n + 1)) = span R (g '' Set.Iio n) ⊔ R ∙ g n := by
  rw [← Order.succ_eq_add_one, Order.Iio_succ_eq_insert, Set.image_insert_eq, span_insert,
    sup_comm]

/-- The span of `g 0, …, g (n - 1)` has rank at most `n`. -/
theorem rank_span_image_Iio_le [StrongRankCondition R] (g : ℕ → M) (n : ℕ) :
    Module.rank R (span R (g '' Set.Iio n)) ≤ n := by
  classical
  rw [← Finset.coe_range, ← Finset.coe_image]
  exact (rank_span_finset_le _).trans
    (Nat.cast_le.2 (Finset.card_image_le.trans (Finset.card_range n).le))

end Submodule
