/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Finsupp.Multiset
public import TauCeti.Data.Sym.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Letter counts of words

The content of a word records the number of occurrences of each letter, independently of
the order of the positions. Two words have equal content exactly when one is a permutation
of the other. Concatenation adds contents, and relabelling letters pushes content forward.
Over a linearly ordered alphabet, sorting gives a unique monotone word with any prescribed
multiplicities of the right total degree.
-/

public section

namespace Sym

variable {I J : Type*} {n m : ℕ}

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

/-- Permuting the positions of a word does not change its content. -/
@[simp]
theorem content_comp_perm (i : Fin n → I) (w : Equiv.Perm (Fin n)) :
    content (i ∘ w) = content i :=
  sum_single_eq_sum_single_iff.mpr (ofFn_comp_perm w i)

/-- Two words have the same content exactly when they differ by a permutation of the
positions. -/
theorem content_eq_content_iff {i j : Fin n → I} :
    content i = content j ↔ ∃ w : Equiv.Perm (Fin n), i = j ∘ w := by
  rw [eq_comm, content_def, content_def, sum_single_eq_sum_single_iff, ofFn_eq_ofFn_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- A content is represented by a word of length `n` exactly when its degree is `n`. -/
@[simp]
theorem exists_content_iff {ν : I →₀ ℕ} :
    (∃ i : Fin n → I, content i = ν) ↔ ν.degree = n := by
  simpa only [content_def, Fintype.card_fin] using
    Finsupp.exists_sum_single_eq_iff (ι := Fin n) ν

variable {ι : Type*}

/-- Every weak composition of a natural number has a unique sorted representative. -/
theorem existsUnique_monotone_content [LinearOrder ι] {α : ι →₀ ℕ} (hα : α.degree = n) :
    ∃! I : Fin n → ι, Monotone I ∧ content I = α := by
  obtain ⟨J, hJ⟩ := exists_content_iff.mpr hα
  obtain ⟨I, hi, he⟩ := Sym.exists_monotone_ofFn_eq (Sym.ofFn J)
  have hc : content I = α := (Sym.sum_single_eq_sum_single_iff.mpr he).trans hJ
  exact ⟨I, ⟨hi, hc⟩, fun K hk ↦ Sym.ofFn_injOn_monotone hk.1 hi
    (Sym.sum_single_eq_sum_single_iff.mp (hk.2.trans hc.symm))⟩

/-! ### Multiplicities and support -/

/-- The constant word counts `n` occurrences of its only letter. -/
@[simp]
theorem content_const (c : I) : content (fun _ : Fin n => c) = Finsupp.single c n := by
  simp [content_def, Finsupp.smul_single]

/-- The letters occurring in a word form the support of its content. -/
@[simp]
theorem support_content [DecidableEq I] (i : Fin n → I) :
    (content i).support = Finset.univ.image i := by
  ext c
  rw [Finsupp.mem_support_iff, content_def, Finsupp.sum_single_one_apply_ne_zero_iff,
    Finset.mem_image]

/-- Summing a function of the letters counts each letter with its content multiplicity. -/
theorem sum_comp_eq_weight_of_content_eq {M : Type*} [AddCommMonoid M]
    {β : I →₀ ℕ} {i : Fin n → I} (hi : content i = β) (f : I → M) :
    ∑ r, f (i r) = Finsupp.weight f β := by
  simp [← hi, content_def, map_sum, Finsupp.weight_single]

/-- A word supported on a single letter `c` has all its entries equal to `c`. -/
theorem apply_eq_of_content_eq_single {i : Fin n → I} {c : I} {m : ℕ}
    (h : content i = Finsupp.single c m) (r : Fin n) : i r = c := by
  classical
  have hr : i r ∈ (content i).support := by simp
  rw [h] at hr
  exact Finset.mem_singleton.1 (Finsupp.support_single_subset hr)

/-- A word of length `n` counts `n` copies of `c` alone exactly when it is constant with
value `c`, including when the word is empty. -/
@[simp]
theorem content_eq_single_iff (i : Fin n → I) (c : I) :
    content i = Finsupp.single c n ↔ i = fun _ => c := by
  refine ⟨fun h ↦ funext (apply_eq_of_content_eq_single h), ?_⟩
  rintro rfl
  exact content_const c

/-- The initial block of a constant word counts the same letter with its own length. -/
theorem content_castAdd_eq_single (c : I) (m p : ℕ)
    (j : Fin ((Finsupp.single c m).degree + (Finsupp.single c p).degree) → I)
    (hj : content j = Finsupp.single c m + Finsupp.single c p) :
    content (fun r : Fin (Finsupp.single c m).degree ↦ j (Fin.castAdd _ r)) =
      Finsupp.single c m := by
  rw [← Finsupp.single_add] at hj
  simp only [apply_eq_of_content_eq_single hj, content_const, Finsupp.degree_single]

/-! ### Concatenation and blocks -/

/-- Concatenating words adds their contents. -/
@[simp]
theorem content_append (i : Fin n → I) (j : Fin m → I) :
    content (Fin.append i j) = content i + content j := by
  simp [content_def, Fin.sum_univ_add]

variable {β ν : I →₀ ℕ} in
/-- If two words have disjoint supports, the letters in the support of the first word
occur precisely in the initial block of their concatenation. -/
theorem append_mem_support_iff (hβν : Disjoint β.support ν.support) {i : Fin n → I}
    {j : Fin m → I} (hi : content i = β) (hj : content j = ν) (x : Fin (n + m)) :
    Fin.append i j x ∈ β.support ↔ (x : ℕ) < n := by
  classical
  subst hi hj
  induction x using Fin.addCases with
  | left x => simp [support_content]
  | right x =>
    have hx : j x ∈ (content j).support := by simp [support_content]
    simpa only [Fin.append_right, Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right n x),
      iff_false] using Finset.disjoint_right.mp hβν hx

/-- The content of a block of `p + q` consecutive positions is the sum of the contents of its
first `p` and last `q` positions. -/
theorem content_block_add {N : ℕ} (l : Fin N → I) (a p q : ℕ) (h : a + (p + q) ≤ N) :
    content (fun r : Fin (p + q) ↦ l ⟨a + r, by omega⟩) =
      content (fun r : Fin p ↦ l ⟨a + r, by omega⟩) +
        content (fun r : Fin q ↦ l ⟨a + p + r, by omega⟩) := by
  rw [← content_append]
  congr 1
  rw [← Fin.append_castAdd_natAdd (f := fun r : Fin (p + q) ↦ l ⟨a + r, by omega⟩)]
  simp [Nat.add_assoc]

/-- The block conditions behind the transitivity of restriction: a sequence has contents `β`, `ν`
on its first two blocks and `β + ν`, `μ` on the first `n₁ + n₂` and last `n₃` positions exactly
when it has contents `β`, `ν + μ`, provided every sequence of content `ν + μ` starts with one of
content `ν`. -/
theorem content_blocks_iff {n₁ n₂ n₃ : ℕ} (β ν μ : I →₀ ℕ)
    (hνμ : ∀ j : Fin (n₂ + n₃) → I, content j = ν + μ →
      content (fun r : Fin n₂ ↦ j (Fin.castAdd n₃ r)) = ν) (l : Fin (n₁ + n₂ + n₃) → I) :
    ((content (fun r : Fin n₁ ↦ l ⟨r, by omega⟩) = β ∧
        content (fun r : Fin n₂ ↦ l ⟨n₁ + r, by omega⟩) = ν) ∧
      (content (fun r : Fin (n₁ + n₂) ↦ l ⟨r, by omega⟩) = β + ν ∧
        content (fun r : Fin n₃ ↦ l ⟨n₁ + n₂ + r, by omega⟩) = μ)) ↔
      content (fun r : Fin n₁ ↦ l ⟨r, by omega⟩) = β ∧
        content (fun r : Fin (n₂ + n₃) ↦ l ⟨n₁ + r, by omega⟩) = ν + μ := by
  have h12 := content_block_add l 0 n₁ n₂ (by omega)
  have h23 := content_block_add l n₁ n₂ n₃ (by omega)
  simp only [Nat.zero_add] at h12
  rw [h12, h23]
  constructor
  · rintro ⟨⟨hβ, hν⟩, -, hμ⟩
    exact ⟨hβ, by rw [hν, hμ]⟩
  · rintro ⟨hβ, hνμ'⟩
    have hν : content (fun r : Fin n₂ ↦ l ⟨n₁ + r, by omega⟩) = ν := by
      have := hνμ _ (h23 ▸ hνμ')
      simpa using this
    refine ⟨⟨hβ, hν⟩, by rw [hβ, hν], ?_⟩
    rw [hν] at hνμ'
    exact add_left_cancel hνμ'

/-! ### Relabelling -/

/-- Applying a map to the letters of a word pushes its content forward. -/
theorem content_comp (g : I → J) (i : Fin n → I) :
    content (g ∘ i) = (content i).mapDomain g := by
  simp [content_def, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

/-- Composing a word with an embedding of alphabets pushes its content forward. -/
theorem content_comp_embedding (f : I ↪ J) (i : Fin n → I) :
    content (f ∘ i) = (content i).embDomain f := by
  rw [Finsupp.embDomain_eq_mapDomain, content_comp]

/-- Relabelling the letters of a word relabels its content. -/
theorem content_comp_equiv (σ : I ≃ J) (i : Fin n → I) :
    content (σ ∘ i) = (content i).equivMapDomain σ := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, content_comp]

/-- A word whose content is pushed forward along an embedding of alphabets factors through
the embedding by a word of the original content. -/
theorem exists_comp_eq_of_content_eq_embDomain (f : J ↪ I) {i : Fin n → I} {ν : J →₀ ℕ}
    (h : content i = ν.embDomain f) : ∃ j : Fin n → J, f ∘ j = i ∧ content j = ν := by
  classical
  have hr : Set.range i ⊆ Set.range f := by
    rintro _ ⟨r, rfl⟩
    apply Finset.coe_map_subset_range f ν.support
    rw [← Finsupp.support_embDomain, ← h, support_content]
    exact Finset.mem_image_of_mem i (Finset.mem_univ r)
  obtain ⟨j, hj⟩ := Set.range_subset_range_iff_exists_comp.mp hr
  have hfj := hj.symm
  refine ⟨j, hfj, Finsupp.embDomain_injective f ?_⟩
  rw [← content_comp_embedding, hfj, h]

end Sym
