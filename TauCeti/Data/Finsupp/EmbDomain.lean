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
every point of the support of `w` lies in the range of `f` (`Finsupp.support_embDomain`).
Inverting `f` there embeds the support of `w` back into `α`
(`Finsupp.supportEmbeddingOfEmbDomain`), and pushing the restriction of `w` to its support forward
along this embedding recovers `v` (`Finsupp.embDomain_subtypeDomain_supportEmbeddingOfEmbDomain`).
This compares a finitely supported function on a large type with the same function on any type
embedded in it whose image contains its support.
-/

public section

noncomputable section

namespace Finsupp

variable {α β M : Type*} [Zero M] {f : α ↪ β} {v : α →₀ M} {w : β →₀ M}

/-- A point in the support of a pushforward along an embedding lies in its range. -/
theorem exists_eq_of_mem_support_embDomain {b : β} (hb : b ∈ (v.embDomain f).support) :
    ∃ a, f a = b := by
  rw [support_embDomain, Finset.mem_map] at hb
  obtain ⟨a, -, ha⟩ := hb
  exact ⟨a, ha⟩

/-- For `v.embDomain f = w`, the embedding of the support of `w` into `α` inverting `f`. -/
def supportEmbeddingOfEmbDomain (h : v.embDomain f = w) : w.support ↪ α where
  toFun b := (Equiv.ofInjective f f.injective).symm
    ⟨b, exists_eq_of_mem_support_embDomain (by rw [h]; exact b.property)⟩
  inj' b b' hbb' := Subtype.ext <| by
    simpa only [Equiv.apply_ofInjective_symm] using congrArg f hbb'

@[simp]
theorem apply_supportEmbeddingOfEmbDomain (h : v.embDomain f = w) (b : w.support) :
    f (supportEmbeddingOfEmbDomain h b) = b :=
  Equiv.apply_ofInjective_symm f.injective _

/-- Functions agreeing along `f` also agree along its inverse on the support. -/
theorem apply_supportEmbeddingOfEmbDomain_of_comp_eq {γ : Type*}
    (h : v.embDomain f = w) {g : β → γ} {g' : α → γ}
    (hg : ∀ a, g (f a) = g' a) (b : w.support) :
    g' (supportEmbeddingOfEmbDomain h b) = g b := by
  rw [← hg, apply_supportEmbeddingOfEmbDomain]

/-- A lift of a function into the support agrees with the inverse support embedding. -/
theorem supportEmbeddingOfEmbDomain_comp_eq_of_comp_eq {ι : Type*}
    (h : v.embDomain f = w) {i : ι → w.support} {j : ι → α}
    (hij : f ∘ j = Subtype.val ∘ i) : supportEmbeddingOfEmbDomain h ∘ i = j := by
  funext r
  apply f.injective
  simpa using (congrFun hij r).symm

/-- Pushing the restriction of `w = v.embDomain f` to its support forward along
`supportEmbeddingOfEmbDomain` recovers `v`. -/
theorem embDomain_subtypeDomain_supportEmbeddingOfEmbDomain (h : v.embDomain f = w) :
    (w.subtypeDomain (· ∈ w.support)).embDomain (supportEmbeddingOfEmbDomain h) = v := by
  classical
  apply embDomain_injective f
  have hf : (supportEmbeddingOfEmbDomain h).trans f = Function.Embedding.subtype _ :=
    Function.Embedding.ext (apply_supportEmbeddingOfEmbDomain h)
  calc
    _ = (w.subtypeDomain (· ∈ w.support)).embDomain
        ((supportEmbeddingOfEmbDomain h).trans f) := by
      ext b
      simp only [embDomain_apply, Function.Embedding.trans_apply]
      split_ifs <;> grind
    _ = w := by
      rw [hf, ← extendDomain_eq_embDomain_subtype]
      exact extendDomain_subtypeDomain w (fun _ ha => ha)
    _ = v.embDomain f := h.symm

end Finsupp
