/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Data.Finsupp.DividedPowerWord
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Data.List.Finite

/-!
# Words with exponents along a linearly independent family

For a family `v` of vectors, a word `[(i₁, n₁), …, (iₖ, nₖ)]` with exponents `nⱼ ∈ ℕ` has the
weighted sum `n₁ v_(i₁) + ⋯ + nₖ v_(iₖ)`. If `v` is linearly independent over a semiring of
characteristic zero, this sum determines the total exponent of each index, that is, the content
`TauCeti.dividedPowerWordContent` of the word
(`LinearIndependent.dividedPowerWordContent_eq_of_sum_map_nsmul_eq`). So, among the words with
positive exponents,

* only finitely many have a given weighted sum
  (`LinearIndependent.finite_setOf_sum_map_nsmul_eq`);
* only the empty word has weighted sum zero (`LinearIndependent.sum_map_nsmul_eq_zero_iff`).

The results for words without exponents, which are sums along lists of indices, are in
`TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination`. For the simple roots of a Cartan
datum, the words with exponents index the monomials `F_(i₁)^(n₁) ⋯ F_(iₖ)^(nₖ)` in the divided
powers of a quantized enveloping algebra.
-/

public section

open TauCeti

namespace LinearIndependent

variable {ι R M : Type*} [Semiring R] [CharZero R] [AddCommMonoid M] [Module R M] {v : ι → M}

/-- For a family linearly independent over a semiring of characteristic zero, two words with
exponents which have the same weighted sum have the same content. -/
theorem dividedPowerWordContent_eq_of_sum_map_nsmul_eq (hv : LinearIndependent R v)
    {l l' : List (ι × ℕ)}
    (h : (l.map fun p => p.2 • v p.1).sum = (l'.map fun p => p.2 • v p.1).sum) :
    dividedPowerWordContent l = dividedPowerWordContent l' :=
  (hv.restrict_scalars (R := ℕ)
      (by simpa only [nsmul_one] using Nat.cast_injective)).finsuppLinearCombination_injective
    (by simpa [linearCombination_dividedPowerWordContent] using h)

/-- For a family linearly independent over a semiring of characteristic zero, there are finitely
many words with positive exponents of a given weighted sum. The index type may be infinite. -/
theorem finite_setOf_sum_map_nsmul_eq (hv : LinearIndependent R v) (x : M) :
    {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧ (l.map fun p => p.2 • v p.1).sum = x}.Finite := by
  rcases Set.eq_empty_or_nonempty {l : List (ι × ℕ) | (∀ p ∈ l, 0 < p.2) ∧
    (l.map fun p => p.2 • v p.1).sum = x} with h | ⟨l₀, -, hl₀⟩
  · rw [h]; exact Set.finite_empty
  -- All such words have the content `c` of `l₀`, which bounds their letters and exponents.
  set c := dividedPowerWordContent l₀
  refine (finite_setOf_sum_map_le_nat (s := {p : ι × ℕ | p.1 ∈ c.support ∧ 0 < p.2}) Prod.snd
    c.degree (fun p hp => hp.2) (((c.support ×ˢ Finset.range (c.degree + 1)).finite_toSet).subset
      fun p hp => ?_)).subset fun l hl => ?_
  · simpa [Nat.lt_succ_iff] using And.intro (Finsupp.mem_support_iff.mp hp.1.1) hp.2
  · have hc : dividedPowerWordContent l = c :=
      hv.dividedPowerWordContent_eq_of_sum_map_nsmul_eq (hl.2.trans hl₀.symm)
    refine ⟨fun p hp => ⟨?_, hl.1 p hp⟩, by
      rw [← dividedPowerWordLength_def, ← degree_dividedPowerWordContent, hc]⟩
    have h1 : Finsupp.single p.1 p.2 ≤ c := by
      rw [← hc, dividedPowerWordContent_def]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have h2 := h1 p.1
    rw [Finsupp.single_eq_same] at h2
    exact Finsupp.mem_support_iff.mpr ((hl.1 p hp).trans_le h2).ne'

/-- For a family linearly independent over a semiring of characteristic zero, a word with positive
exponents has weighted sum zero exactly when it is empty. -/
theorem sum_map_nsmul_eq_zero_iff (hv : LinearIndependent R v) {l : List (ι × ℕ)}
    (hl : ∀ p ∈ l, 0 < p.2) : (l.map fun p => p.2 • v p.1).sum = 0 ↔ l = [] := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have hs : (l.map Prod.snd).sum = 0 := by
    rw [← dividedPowerWordLength_def, ← degree_dividedPowerWordContent,
      hv.dividedPowerWordContent_eq_of_sum_map_nsmul_eq (l' := []) (by simpa using h)]
    simp
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => (hl p hp).ne' ?_
  exact List.sum_eq_zero_iff.mp hs _ (List.mem_map_of_mem hp)

end LinearIndependent
