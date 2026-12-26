/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension

/-!
# Hilbert bases with prescribed vectors

By Zorn's lemma, every orthonormal set of a Hilbert space extends to a Hilbert basis
(`Orthonormal.exists_hilbertBasis_extension`). Applied to a single unit vector `x`, this gives a
Hilbert basis containing `x` (`TauCeti.exists_hilbertBasis_apply_eq`).

In a separable space one can instead prescribe where the whole basis lies: Gram–Schmidt
orthonormalisation of a dense sequence of a dense subspace `S` gives a Hilbert basis of vectors of
`S` (`TauCeti.exists_hilbertBasis_nat_mem_of_dense`). For instance `L²` spaces have orthonormal
bases of bounded functions.
-/

public section

open InnerProductSpace Set Submodule TopologicalSpace

namespace TauCeti

variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Every unit vector belongs to a Hilbert basis. -/
theorem exists_hilbertBasis_apply_eq {x : E} (hx : ‖x‖ = 1) :
    ∃ (w : Set E) (b : HilbertBasis w 𝕜 E) (i : w), b i = x := by
  have hs : Orthonormal 𝕜 ((↑) : ({x} : Set E) → E) :=
    orthonormal_subsingleton_iff.2 fun ⟨_, h⟩ ↦ h ▸ hx
  obtain ⟨w, b, hw, hb⟩ := hs.exists_hilbertBasis_extension
  exact ⟨w, b, ⟨x, hw rfl⟩, by rw [hb]⟩

variable {𝕜} in
/-- A dense subspace of a separable infinite-dimensional Hilbert space contains a Hilbert basis of
the whole space, indexed by `ℕ`. -/
theorem exists_hilbertBasis_nat_mem_of_dense [SeparableSpace E] (hE : ¬ FiniteDimensional 𝕜 E)
    {S : Submodule 𝕜 E} (hS : Dense (S : Set E)) :
    ∃ b : HilbertBasis ℕ 𝕜 E, ∀ n, b n ∈ S := by
  have := UniformSpace.secondCountable_of_separable E
  obtain ⟨f, hf⟩ := exists_dense_seq S
  set g := gramSchmidtNormed 𝕜 fun n ↦ (f n : E)
  have hspan : span 𝕜 (range fun i : {i | g i ≠ 0} ↦ g i) = span 𝕜 (range fun n ↦ (f n : E)) := by
    rw [← span_gramSchmidt 𝕜 fun n ↦ (f n : E), ← span_gramSchmidtNormed_range,
      ← span_sdiff_singleton_zero (s := range g)]
    congr 1
    ext x
    simp only [mem_range, Subtype.exists, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    grind
  have hdense : Dense (range fun n ↦ (f n : E)) := by
    simpa [DenseRange, Function.comp_def] using
      hS.denseRange_subtypeVal.comp hf continuous_subtypeVal
  let b := HilbertBasis.mk (gramSchmidtNormed_orthonormal' fun n ↦ (f n : E)) <| by
    rw [hspan, ← SetLike.coe_subset_coe, topologicalClosure_coe]
    exact fun x _ ↦ closure_mono subset_span (hdense x)
  obtain ⟨e⟩ := b.nonempty_equiv_nat hE
  refine ⟨b.reindex e, fun n ↦ ?_⟩
  rw [b.reindex_apply, HilbertBasis.coe_mk]
  have hle : span 𝕜 (range fun n ↦ (f n : E)) ≤ S :=
    span_le.2 (range_subset_iff.2 fun n ↦ (f n).property)
  exact hle (hspan ▸ subset_span (mem_range_self _))

end TauCeti
