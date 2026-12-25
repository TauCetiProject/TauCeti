/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.Data.Sym.Basic

/-!
# Letter counts of words

The content of a word records the number of occurrences of each letter, independently of
the order of the positions. Over a linearly ordered alphabet, sorting gives a unique
monotone word with any prescribed multiplicities of the right total degree.
-/

public section

namespace Sym

variable {I : Type*} {n : ℕ}

/-- The multiplicities of letters in a word. -/
noncomputable def content (i : Fin n → I) : I →₀ ℕ :=
  ∑ t, Finsupp.single (i t) 1

/-- Express the content as a sum over positions. -/
theorem content_def (i : Fin n → I) : content i = ∑ t, Finsupp.single (i t) 1 := (rfl)

open scoped Finset in
/-- Each component counts positions carrying the specified letter. -/
theorem content_apply [DecidableEq I] (i : Fin n → I) (c : I) :
    content i c = #{t | i t = c} :=
  Finsupp.sum_single_one_apply (R := ℕ) Finset.univ i c

/-- The content of a word is a weak composition of its length. -/
@[simp]
theorem degree_content (i : Fin n → I) : (content i).degree = n := by
  simp [content]

/-- The content is the frequency function of the multiset of letters. -/
theorem content_eq_toFinsupp [DecidableEq I] (i : Fin n → I) :
    content i = (Finset.univ.val.map i).toFinsupp := by
  rw [content, ← Finsupp.toMultiset_sum_single_one, Finsupp.toMultiset_toFinsupp]

variable {ι : Type*}

/-- Every weak composition of a natural number has a unique sorted representative. -/
theorem existsUnique_monotone_content [LinearOrder ι] {α : ι →₀ ℕ} (hα : α.degree = n) :
    ∃! I : Fin n → ι, Monotone I ∧ content I = α := by
  obtain ⟨J, hJ⟩ := (Finsupp.exists_sum_single_eq_iff (ι := Fin n) α).mpr
    (hα.trans (Fintype.card_fin n).symm)
  obtain ⟨I, hi, he⟩ := Sym.exists_monotone_ofFn_eq (Sym.ofFn J)
  have hc : content I = α := (Sym.sum_single_eq_sum_single_iff.mpr he).trans hJ
  exact ⟨I, ⟨hi, hc⟩, fun K hk ↦ Sym.ofFn_injOn_monotone hk.1 hi
    (Sym.sum_single_eq_sum_single_iff.mp (hk.2.trans hc.symm))⟩

end Sym
