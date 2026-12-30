/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Content
public import TauCeti.GroupTheory.Perm.Parabolic

/-!
# Shuffles of words with prescribed content

Every word of content `β + ν` is a shuffle of a word of content `β` and one of content `ν`.
When their supports are disjoint, the letters of the shuffled word determine the shuffle.
We use the minimal coset representatives for the two-block parabolic subgroup, so that
the order within each word is preserved.
-/

public section

open Sym (append_mem_support_iff content content_append content_comp_perm content_eq_content_iff
  exists_content_iff)

namespace TauCeti

variable {I : Type*} {n m : ℕ} {β ν : I →₀ ℕ}

/-- **A word of content `β + ν` is a shuffled concatenation.** If `β` has degree `n`, every word
of length `n + m` with that content is `(ij) ∘ u⁻¹` for words `i` and `j` of contents `β` and `ν`
and an `(n, m)`-shuffle `u`. -/
theorem exists_append_comp_symm_eq (hβ : β.degree = n) {q : Fin (n + m) → I}
    (hq : content q = β + ν) :
    ∃ i : Fin n → I, ∃ j : Fin m → I, ∃ u : Equiv.Perm (Fin (n + m)),
      content i = β ∧ content j = ν ∧
        (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u ∧
          Fin.append i j ∘ u.symm = q := by
  have hν : ν.degree = m := by
    simpa [hβ] using (congrArg Finsupp.degree hq).symm
  obtain ⟨i, rfl⟩ := exists_content_iff.mpr hβ
  obtain ⟨j, rfl⟩ := exists_content_iff.mpr hν
  obtain ⟨w, rfl⟩ := content_eq_content_iff.mp (hq.trans (content_append i j).symm)
  -- Factor `w⁻¹ = u (σ ⊕ τ)` and absorb the block permutation into `i` and `j`.
  obtain ⟨⟨u, σ, τ⟩, huw⟩ := (minimalCosetRepProdFinSumPermEquiv n m).surjective w⁻¹
  rw [minimalCosetRepProdFinSumPermEquiv_apply] at huw
  refine ⟨i ∘ ⇑σ⁻¹, j ∘ ⇑τ⁻¹, u, content_comp_perm i _, content_comp_perm j _, u.property, ?_⟩
  have hw : w = Equiv.Perm.finSumPerm σ⁻¹ τ⁻¹ * u.val⁻¹ := by
    rw [← inv_inv w, ← huw, mul_inv_rev, Equiv.Perm.finSumPerm_inv]
  rw [← Fin.append_comp_finSumPerm, hw, Function.comp_assoc, ← Equiv.Perm.inv_def,
    ← Equiv.Perm.coe_mul]

/-- **For disjoint contents the word determines the shuffle.** If two shuffles of
concatenations yield the same word, and their first blocks have the same content disjoint
from that of the second block, then the shuffles coincide. -/
theorem eq_of_append_comp_symm_eq (hβν : Disjoint β.support ν.support)
    {u v : Equiv.Perm (Fin (n + m))}
    (hu : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) u)
    (hv : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) v)
    {i i' : Fin n → I} {j j' : Fin m → I} (hi : content i = β) (hj : content j = ν)
    (hi' : content i' = β)
    (h : Fin.append i j ∘ u.symm = Fin.append i' j' ∘ v.symm) : u = v := by
  have hj' : content j' = ν := by
    simpa [hi, hj, hi'] using (congrArg content h).symm
  refine eq_of_isMinimalCosetRep_blockParabolicSet hu hv fun x ↦ ?_
  rw [← append_mem_support_iff hβν hi hj, ← append_mem_support_iff hβν hi' hj']
  exact iff_of_eq (congrArg (· ∈ β.support) (congrFun h x))

end TauCeti
