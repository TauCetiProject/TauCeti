/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# The support of a pushed-forward finitely supported function

If `w = v.embDomain f` is the pushforward of `v : α →₀ M` along an embedding `f : α ↪ β`, then
every point of the support of `w` lies in the range of `f` (`Finsupp.mem_range_embDomain_iff`).
Inverting `f` there embeds the support of `w` back into `α`
(`Finsupp.supportEmbeddingOfEmbDomain`), and pushing the restriction of `w` to its support forward
along this embedding recovers `v` (`Finsupp.embDomain_subtypeDomain_supportEmbeddingOfEmbDomain`).
This compares a finitely supported function on a large type with the same function on any type
embedded in it whose image contains its support.
-/

public section

noncomputable section

namespace Finsupp

variable {α β M : Type*} [AddCommMonoid M] {f : α ↪ β} {v : α →₀ M} {w : β →₀ M}

/-- For `v.embDomain f = w`, the embedding of the support of `w` into `α` inverting `f`. -/
def supportEmbeddingOfEmbDomain (h : v.embDomain f = w) : w.support ↪ α where
  toFun b := (Equiv.ofInjective f f.injective).symm
    ⟨b, (mem_range_embDomain_iff f w).mp ⟨v, h⟩ b.property⟩
  inj' b b' hbb' := Subtype.ext <| by
    simpa only [Equiv.apply_ofInjective_symm] using congrArg f hbb'

@[simp]
theorem apply_supportEmbeddingOfEmbDomain (h : v.embDomain f = w) (b : w.support) :
    f (supportEmbeddingOfEmbDomain h b) = b :=
  Equiv.apply_ofInjective_symm f.injective _

/-- Pushing the restriction of `w = v.embDomain f` to its support forward along
`supportEmbeddingOfEmbDomain` recovers `v`. -/
theorem embDomain_subtypeDomain_supportEmbeddingOfEmbDomain (h : v.embDomain f = w) :
    (w.subtypeDomain (· ∈ w.support)).embDomain (supportEmbeddingOfEmbDomain h) = v := by
  ext a
  by_cases ha : ∃ b, supportEmbeddingOfEmbDomain h b = a
  · obtain ⟨b, rfl⟩ := ha
    rw [embDomain_apply_self, subtypeDomain_apply]
    conv_lhs => rw [← apply_supportEmbeddingOfEmbDomain h b]
    generalize supportEmbeddingOfEmbDomain h b = a
    subst h
    exact embDomain_apply_self f v a
  · simp only [embDomain_apply, ha, dite_false]
    rw [eq_comm, ← notMem_support_iff]
    intro hva
    have hfa : f a ∈ w.support := by
      rw [← h, support_embDomain]
      exact Finset.mem_map_of_mem f hva
    exact ha ⟨⟨f a, hfa⟩, f.injective (apply_supportEmbeddingOfEmbDomain h _)⟩

end Finsupp
