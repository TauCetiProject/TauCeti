/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Penultimate.Chain
public import TauCeti.Order.Interval.Set.GreedyCover

/-!
# The penultimate-minimum theorem

Let `K` be a number field and `L v` a system of linear forms on `ι → K` linearly independent at
every infinite place and every place of `S₀`, and `c` exponents of negative weight. The
penultimate-minimum theorem (Bombieri–Gubler, Theorem 7.5.13) says that the spans
`V(Q) = approxSpan S₀ L c Q` of the approximation domains that are hyperplanes form a finite set
(`TauCeti.NumberField.finite_setOf_approxSpan`).

It is read off from its *interval form*
(`TauCeti.NumberField.exists_ne_top_forall_approxSpan_eq_or_mem_Ico`): when
`approxWeight S₀ c ≤ -ε`, `approxAbsWeight S₀ c ≤ A` and the chain length `m + 1` and the ratio
`σ` satisfy the conditions of the chain contradiction, there is a proper subspace `W₀` such that
above every large threshold `q` the levels `Q` at which `V(Q)` is a hyperplane other than `W₀`
have `log Q` in at most `m` windows `[t, 4 σ⁻¹ t)` with `q ≤ t`. The cover is the greedy one of
`Set.exists_forall_mem_Ico_of_not_exists_chain`, applied to the absence of long chains
(`TauCeti.NumberField.exists_ne_top_not_exists_chain_approxSpan`). The window count `m` and the
ratio `σ` see `c` only through `ε` and `A` and the forms only through `card ι` and
`formCount S₀ L`, not through the number of places.

Finitely many windows bound the levels of the hyperplanes other than `W₀`, and only finitely many
spans arise from a bounded interval of levels (`TauCeti.NumberField.finite_image_approxSpan`).

## Main results

* `TauCeti.NumberField.exists_ne_top_forall_approxSpan_eq_or_mem_Ico`: the interval form.
* `TauCeti.NumberField.exists_chain_parameters`: a window count and ratio for the interval form
  that serve every system with a bounded number of forms.
* `TauCeti.NumberField.finite_setOf_approxSpan`: the hyperplane spans of the
  approximation domains are finitely many.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.5.13.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the absolute subspace theorem*,
  J. reine angew. Math. 548 (2002), 21–127, Lemmas 12.3–12.4, for a window count and ratio that
  depend on the forms only through their number.
-/

public section

open Finset Module NumberField Submodule

namespace TauCeti.NumberField

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

/-- **The penultimate-minimum theorem, interval form** (Bombieri–Gubler, Theorem 7.5.13). Let
the forms `L v` be linearly independent at every infinite place and every place of `S₀`, and let
`approxWeight S₀ c ≤ -ε` and `approxAbsWeight S₀ c ≤ A`. Let `η`, `σ` and `m` satisfy
`4 log (2 formCount S₀ L) < card ι (card ι + 1) η² (m + 1)`, `4 card ι (card ι - 1) η A ≤ ε`,
`0 < σ ≤ 1 / 2` and `4 σ ^ (1 / 2 ^ m) < η`. Then there are a proper subspace `W₀` and a level
`q₀` such that for every `q ≥ q₀` at most `m` windows `[t, 4 σ⁻¹ t)` with `q ≤ t` contain
`log Q` for every level `Q ≥ 1` with `q ≤ log Q` whose span `approxSpan S₀ L c Q` is a
hyperplane other than `W₀`. -/
theorem exists_ne_top_forall_approxSpan_eq_or_mem_Ico [Nontrivial ι]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    {ε A : ℝ} (hε : 0 < ε) (hc : approxWeight S₀ c ≤ -ε) (hA : approxAbsWeight S₀ c ≤ A)
    {m : ℕ} {η σ : ℝ}
    (hm : 4 * Real.log (2 * formCount S₀ L) <
      Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1))
    (hηA : 4 * Fintype.card ι * (Fintype.card ι - 1) * η * A ≤ ε)
    (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2) (hση : 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η) :
    ∃ W₀ : Submodule K (ι → K), W₀ ≠ ⊤ ∧ ∃ q₀ : ℝ, ∀ q, q₀ ≤ q →
      ∃ T : Finset ℝ, #T ≤ m ∧ (∀ t ∈ T, q ≤ t) ∧
        ∀ Q, 1 ≤ Q → q ≤ Real.log Q → finrank K (approxSpan S₀ L c Q) + 1 = Fintype.card ι →
          approxSpan S₀ L c Q = W₀ ∨ ∃ t ∈ T, Real.log Q ∈ Set.Ico t (4 / σ * t) := by
  obtain ⟨W₀, hW₀, q₀, hq₀⟩ := exists_ne_top_not_exists_chain_approxSpan hLInf hLFin hε hc hA
    hm hηA hσ₀ hσ hση
  refine ⟨W₀, hW₀, max q₀ 1, fun q hq ↦ ?_⟩
  -- The logarithms of the levels above `q` whose spans are hyperplanes other than `W₀`.
  let s : Set ℝ := {a | ∃ Q, 1 ≤ Q ∧ q ≤ Real.log Q ∧
    finrank K (approxSpan S₀ L c Q) + 1 = Fintype.card ι ∧ approxSpan S₀ L c Q ≠ W₀ ∧
    Real.log Q = a}
  have hs : s ⊆ Set.Ici q := by
    rintro _ ⟨Q, -, hQ, -, -, rfl⟩
    exact hQ
  have hchain : ¬∃ a : Fin (m + 1) → ℝ, (∀ i, a i ∈ s) ∧
      ∀ i : Fin m, 2 / σ * a i.castSucc ≤ a i.succ := by
    rintro ⟨a, ha, hchain⟩
    choose Q hQ1 hQq hrank hne hQa using ha
    refine hq₀ ⟨Q, fun h ↦ ⟨hQ1 h, (le_max_left _ _).trans (hq.trans (hQq h)), hrank h,
      hne h⟩, fun i ↦ ?_⟩
    rw [hQa, hQa]
    exact hchain i
  obtain ⟨T, hTcard, hTq, hT⟩ := Set.exists_forall_mem_Ico_of_not_exists_chain
    (zero_lt_one.trans_le ((le_max_right _ _).trans hq)) hs
    (div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 4) hσ₀) hchain
  refine ⟨T, hTcard, hTq, fun Q hQ1 hQq hrank ↦ ?_⟩
  by_cases hne : approxSpan S₀ L c Q = W₀
  · exact Or.inl hne
  · exact Or.inr (hT _ ⟨Q, hQ1, hQq, hrank, hne, rfl⟩)

variable (ι) in
/-- **Parameters for the chain contradiction.** For `ε > 0`, `A ≥ 0`, a nontrivial `ι` and a bound
`F` on the number of forms, there are `η`, a chain length `m + 1` and a ratio `σ` satisfying the
conditions of `TauCeti.NumberField.exists_ne_top_forall_approxSpan_eq_or_mem_Ico` for every system
with at most `F` forms: `4 log (2 F') < card ι (card ι + 1) η² (m + 1)` for every `F' ≤ F`,
`4 card ι (card ι - 1) η A ≤ ε`, `0 < σ ≤ 1 / 2` and `4 σ ^ (1 / 2 ^ m) < η`. One choice thus
serves all the systems whose `formCount` is at most `F`. -/
theorem exists_chain_parameters [Nontrivial ι] {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A)
    (F : ℕ) :
    ∃ m : ℕ, ∃ η σ : ℝ,
      (∀ F' : ℕ, F' ≤ F →
        4 * Real.log (2 * F') < Fintype.card ι * (Fintype.card ι + 1) * η ^ 2 * (m + 1)) ∧
      4 * Fintype.card ι * (Fintype.card ι - 1) * η * A ≤ ε ∧
      0 < σ ∧ σ ≤ 1 / 2 ∧ 4 * σ ^ ((1 : ℝ) / 2 ^ m) < η := by
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have hn : (2 : ℝ) ≤ n := by
    have : 2 ≤ Fintype.card ι := Fintype.one_lt_card
    simp only [n]
    exact_mod_cast this
  have hk : 0 < 4 * n * (n - 1) := by nlinarith
  set η := ε / (4 * n * (n - 1) * (A + 1))
  have hη : 0 < η := by positivity
  have hηA : 4 * n * (n - 1) * η * A ≤ ε := by
    have : 4 * n * (n - 1) * η * (A + 1) = ε := by
      calc 4 * n * (n - 1) * η * (A + 1) = η * (4 * n * (n - 1) * (A + 1)) := by ring
        _ = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  have hpos : 0 < n * (n + 1) * η ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.log (2 * F) / (n * (n + 1) * η ^ 2))
  refine ⟨m, η, min (1 / 2) ((η / 8) ^ 2 ^ m), fun F' hF' ↦ ?_, hηA, by positivity,
    min_le_left _ _, ?_⟩
  · rw [div_lt_iff₀ hpos] at hm
    -- The bound is monotone in the number of forms; no forms at all give `log 0 = 0`.
    rcases Nat.eq_zero_or_pos F' with rfl | hF'₀
    · simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      positivity
    have hlog : Real.log (2 * F') ≤ Real.log (2 * F) :=
      Real.log_le_log (by positivity) (by gcongr)
    nlinarith
  · have hroot : ((η / 8) ^ 2 ^ m) ^ ((1 : ℝ) / 2 ^ m) = η / 8 := by
      have := Real.pow_rpow_inv_natCast (x := η / 8) (n := 2 ^ m) (by positivity)
        (pow_ne_zero _ two_ne_zero)
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← one_div] at this
    have hle := Real.rpow_le_rpow (by positivity) (min_le_right (1 / 2) ((η / 8) ^ 2 ^ m))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ m)
    rw [hroot] at hle
    linarith

/-- **The penultimate-minimum theorem** (Bombieri–Gubler, Theorem 7.5.13). For forms `L v`
linearly independent at every infinite place and every place of `S₀`, and exponents `c` of
negative weight, the spans `approxSpan S₀ L c Q` at the levels `Q ≥ 1` at which they have
dimension `card ι - 1` form a finite set. -/
theorem finite_setOf_approxSpan {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight S₀ c < 0) :
    {V : Submodule K (ι → K) |
      ∃ Q, 1 ≤ Q ∧ finrank K V = Fintype.card ι - 1 ∧ approxSpan S₀ L c Q = V}.Finite := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · -- In dimension at most one the spans of dimension `card ι - 1 = 0` are `⊥`.
    refine (Set.finite_singleton ⊥).subset ?_
    rintro _ ⟨Q, -, hQ, rfl⟩
    have : Fintype.card ι - 1 = 0 := by
      have := Fintype.card_le_one_iff_subsingleton.2 hι
      omega
    exact Set.mem_singleton_iff.2 (Submodule.finrank_eq_zero.1 (hQ.trans this))
  obtain ⟨m, η, σ, hm, hηA, hσ₀, hσ, hση⟩ := exists_chain_parameters ι (neg_pos.2 hc)
    (approxAbsWeight_nonneg S₀ c) (formCount S₀ L)
  obtain ⟨W₀, -, q₀, hq₀⟩ := exists_ne_top_forall_approxSpan_eq_or_mem_Ico hLInf hLFin
    (neg_pos.2 hc) (neg_neg _).ge le_rfl (hm _ le_rfl) hηA hσ₀ hσ hση
  obtain ⟨T, -, hTq, hT⟩ := hq₀ (max q₀ 0) (le_max_left _ _)
  -- Every level at which the span is a hyperplane other than `W₀` has `log Q ≤ B`.
  set B := max q₀ 0 + ∑ t ∈ T, 4 / σ * t
  have hTB (t : ℝ) (ht : t ∈ T) : 4 / σ * t ≤ B := by
    have h0 (t' : ℝ) (ht' : t' ∈ T) : 0 ≤ 4 / σ * t' :=
      mul_nonneg (by positivity) ((le_max_right _ _).trans (hTq t' ht'))
    linarith [single_le_sum h0 ht, le_max_right q₀ 0]
  refine ((finite_image_approxSpan hLInf hLFin c (Q₂ := Real.exp B) zero_lt_one).insert W₀).subset
    ?_
  rintro _ ⟨Q, hQ1, hrank, rfl⟩
  have hrank' : finrank K (approxSpan S₀ L c Q) + 1 = Fintype.card ι := by
    have := Fintype.one_lt_card (α := ι)
    omega
  have hlog : approxSpan S₀ L c Q = W₀ ∨ Real.log Q ≤ B := by
    rcases le_or_gt (max q₀ 0) (Real.log Q) with hq | hq
    · obtain h | ⟨t, ht, -, hlt⟩ := hT Q hQ1 hq hrank'
      · exact Or.inl h
      · exact Or.inr (hlt.le.trans (hTB t ht))
    · refine Or.inr (hq.le.trans ?_)
      linarith [sum_nonneg fun t' ht' ↦
        mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / σ) ((le_max_right q₀ 0).trans (hTq t' ht'))]
  rcases hlog with h | h
  · exact Set.mem_insert_iff.2 (Or.inl h)
  · exact Set.mem_insert_of_mem _
      ⟨Q, ⟨hQ1, (Real.log_le_iff_le_exp (zero_lt_one.trans_le hQ1)).1 h⟩, rfl⟩

end TauCeti.NumberField
