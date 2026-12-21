/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import TauCeti.Data.List.Finite

/-!
# Weighted words in the simple roots

For a Cartan datum `D` with simple roots `αᵢ`, a word `[(i₁, n₁), …, (iₖ, nₖ)]` with exponents
`nⱼ ∈ ℕ` has the weight `n₁ α_(i₁) + ⋯ + nₖ α_(iₖ)`. As the simple roots are linearly independent,
the weight determines the total exponent of each index. So, among the words with positive exponents,

* only finitely many have a given weight (`CartanDatum.finite_setOf_sum_map_smul_root_eq`);
* only the empty word has weight zero (`CartanDatum.sum_map_smul_root_eq_zero_iff`).

These words index the monomials `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ)` in the divided powers of a quantized
enveloping algebra.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- The content `Σⱼ single iⱼ nⱼ` of the word `[(i₁, n₁), …, (iₖ, nₖ)]`. -/
private noncomputable def content (l : List (ι × ℕ)) : ι →₀ ℕ :=
  (l.map fun p => Finsupp.single p.1 p.2).sum

private theorem linearCombination_content (l : List (ι × ℕ)) :
    Finsupp.linearCombination ℕ D.root (content l) = (l.map fun p => p.2 • D.root p.1).sum := by
  simp [content, map_list_sum, Function.comp_def]

private theorem degree_content (l : List (ι × ℕ)) :
    (content l).degree = (l.map Prod.snd).sum := by
  simp [content, map_list_sum, Function.comp_def]

/-- Words of the same weight have the same content. -/
private theorem content_eq_of_sum_eq {l l' : List (ι × ℕ)}
    (h : (l.map fun p => p.2 • D.root p.1).sum = (l'.map fun p => p.2 • D.root p.1).sum) :
    content l = content l' :=
  D.linearIndependent_root.restrict_scalars' ℕ (by simpa [linearCombination_content] using h)

/-- There are finitely many words with positive exponents of a given weight. -/
theorem finite_setOf_sum_map_smul_root_eq (β : X) :
    {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧
      (l.map fun p => p.2 • D.root p.1).sum = β}.Finite := by
  rcases Set.eq_empty_or_nonempty {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧
    (l.map fun p => p.2 • D.root p.1).sum = β} with h | ⟨l₀, -, hl₀⟩
  · rw [h]; exact Set.finite_empty
  -- All such words have the content `c` of `l₀`, which bounds their letters and exponents.
  set c := content l₀
  refine (finite_setOf_sum_map_le_nat (s := {p : ι × ℕ | p.1 ∈ c.support ∧ 0 < p.2}) Prod.snd
    c.degree (fun p hp => hp.2) (((c.support ×ˢ Finset.range (c.degree + 1)).finite_toSet).subset
      fun p hp => ?_)).subset fun l hl => ?_
  · simpa [Nat.lt_succ_iff] using And.intro (Finsupp.mem_support_iff.mp hp.1.1) hp.2
  · have hc : content l = c := D.content_eq_of_sum_eq (hl.2.trans hl₀.symm)
    refine ⟨fun p hp => ⟨?_, hl.1 p hp⟩, by rw [← degree_content, hc]⟩
    have h1 : Finsupp.single p.1 p.2 ≤ c :=
      hc ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h2 := h1 p.1
    rw [Finsupp.single_eq_same] at h2
    exact Finsupp.mem_support_iff.mpr ((hl.1 p hp).trans_le h2).ne'

/-- A word with positive exponents has weight zero exactly when it is empty. -/
theorem sum_map_smul_root_eq_zero_iff {l : List (ι × ℕ)} (hl : ∀ p ∈ l, 0 < p.2) :
    (l.map fun p => p.2 • D.root p.1).sum = 0 ↔ l = [] := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have hs : (l.map Prod.snd).sum = 0 := by
    rw [← degree_content, D.content_eq_of_sum_eq (l' := []) (by simpa using h)]
    simp [content]
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => (hl p hp).ne' ?_
  exact List.sum_eq_zero_iff.mp hs _ (List.mem_map_of_mem hp)

end TauCeti.CartanDatum
