/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.SumConditioning

/-!
# Deleting the largest letter of a word

For a nonempty word `w : Fin (n + 1) → α` over a linear order, `firstMax w` is the least index
of a largest letter, and `swapDrop w : Fin n → α` exchanges that letter with the last one and
then discards the last position. The residual word keeps every other letter in its original
place, except that the former last letter takes the place of the removed one. Its letters are
those of `w` with exactly one copy of the largest letter removed.

For words of independent letters of law `μ` on `ℕ` conditioned on their sum `s`, the residual
word on the event of a unique maximum has an exact law: the conditioned probability that the
residual word is `u` and that the maximum is unique is `residualWeight μ s u` times the
unconditioned probability of `u`. Here `residualWeight μ s u` is the relative mass that the
missing letter `d = s - ∑ i, u i` contributes when it is strictly larger than every letter of
`u`. The location of the removed letter is uniform on this event and independent of `u`. This
exact identity is the starting point for comparing the conditioned residual word with an
independent sample in total variation.

## Main definitions

* `TauCeti.Condensation.firstMax w`: the least index of a largest letter of a nonempty word.
* `TauCeti.Condensation.swapDrop w`: exchange the letter at `firstMax w` with the last letter,
  then drop the last position. A word of length `n` goes to a word of length `n - 1`, and the
  empty word goes to the empty word.
* `TauCeti.Condensation.residualWeight μ s u`: the relative mass
  `(r + 1) * μ.real {s - ∑ i, u i} / sumMass μ (r + 1) s` of a residual word `u` of length
  `r`, when every letter of `u` is smaller than `s - ∑ i, u i`, and `0` otherwise.

## Main statements

* `TauCeti.Condensation.firstMax_eq_iff`: `firstMax w = i` exactly when `w i` is a largest
  letter and every earlier letter is strictly smaller.
* `TauCeti.Condensation.cons_map_swapDrop`: the letters of `swapDrop w` together with
  `w (firstMax w)` are the letters of `w`, counted with multiplicity.
* `TauCeti.Condensation.existsUnique_le_iff_swapDrop_lt`: the maximum of `w` is attained only
  once exactly when every letter of `swapDrop w` is smaller than `w (firstMax w)`.
* `TauCeti.Condensation.sumCond_real_firstMax_swapDrop_unique`: the joint law of the position
  of the maximum and the residual word on the event of a unique maximum.
* `TauCeti.Condensation.sumCond_real_swapDrop_unique`: the exact identity
  `(sumCond μ n s).real {w | swapDrop w = u ∧ ∃! i, ∀ j, w j ≤ w i} =
    residualWeight μ s u * (wordLaw μ (n - 1)).real {u}`.

## References

* I. Armendáriz and M. Loulakis, *Conditional distribution of heavy tailed random variables on
  large deviations of their sum*, arXiv:0912.1516v4 (2011), (3.4)-(3.5), p. 6. The identity here
  is the exact form, on the event of a unique maximum, of their description of the law of the
  word with its largest letter deleted.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Condensation

/-! ### The first largest letter -/

section FirstMax

variable {α : Type*} [LinearOrder α] {n : ℕ}

private theorem nonempty_filter_isMax (w : Fin (n + 1) → α) :
    ({i | ∀ j, w j ≤ w i} : Finset (Fin (n + 1))).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j ↦ hi j (Finset.mem_univ _)⟩⟩

/-- The least index of a largest letter of a nonempty word. -/
def firstMax (w : Fin (n + 1) → α) : Fin (n + 1) :=
  ({i | ∀ j, w j ≤ w i} : Finset (Fin (n + 1))).min' (nonempty_filter_isMax w)

/-- The letter at `firstMax w` is a largest letter of `w`. -/
theorem apply_le_apply_firstMax (w : Fin (n + 1) → α) (j : Fin (n + 1)) :
    w j ≤ w (firstMax w) :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (nonempty_filter_isMax w))).2 j

/-- `firstMax w` is at most every index of a largest letter. -/
theorem firstMax_le {w : Fin (n + 1) → α} {i : Fin (n + 1)} (h : ∀ j, w j ≤ w i) :
    firstMax w ≤ i :=
  Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- Every letter before `firstMax w` is strictly smaller than the largest letter. -/
theorem apply_lt_apply_firstMax {w : Fin (n + 1) → α} {j : Fin (n + 1)} (h : j < firstMax w) :
    w j < w (firstMax w) := by
  refine lt_of_not_ge fun hj ↦ h.not_ge (firstMax_le fun l ↦ ?_)
  exact (apply_le_apply_firstMax w l).trans hj

/-- `firstMax w = i` exactly when `w i` is a largest letter and every earlier letter is strictly
smaller. -/
theorem firstMax_eq_iff {w : Fin (n + 1) → α} {i : Fin (n + 1)} :
    firstMax w = i ↔ (∀ j, w j ≤ w i) ∧ ∀ j < i, w j < w i := by
  constructor
  · rintro rfl
    exact ⟨apply_le_apply_firstMax w, fun _ ↦ apply_lt_apply_firstMax⟩
  · rintro ⟨hi, hlt⟩
    refine le_antisymm (firstMax_le hi) (not_lt.1 fun h ↦ ?_)
    exact (hlt _ h).not_ge (apply_le_apply_firstMax w i)

/-- If `w i` is larger than every other letter, then `firstMax w = i`. -/
theorem firstMax_eq_of_lt {w : Fin (n + 1) → α} {i : Fin (n + 1)}
    (h : ∀ j, j ≠ i → w j < w i) : firstMax w = i := by
  have hle (j : Fin (n + 1)) : w j ≤ w i := by
    rcases eq_or_ne j i with rfl | hj
    exacts [le_rfl, (h j hj).le]
  exact firstMax_eq_iff.2 ⟨hle, fun j hj ↦ h j hj.ne⟩

end FirstMax

/-! ### Deleting the first largest letter -/

section SwapDrop

variable {α : Type*} [LinearOrder α]

/-- Exchange the first largest letter of a word with its last letter, then drop the last position.
A word of length `n` goes to a word of length `n - 1`, and the empty word goes to the empty
word. -/
def swapDrop : {n : ℕ} → (Fin n → α) → Fin (n - 1) → α
  | 0, _ => fun i ↦ i.elim0
  | n + 1, w => Fin.init (w ∘ Equiv.swap (firstMax w) (Fin.last n))

/- With two largest letters the first one is removed, and the last letter takes its place:
deleting in place would give `![1, 4, 2]`, and using the last largest letter `![4, 1, 2]`. -/
example : swapDrop ![4, 1, 4, 2] = ![2, 1, 4] := by decide

variable {n : ℕ}

theorem swapDrop_succ (w : Fin (n + 1) → α) :
    swapDrop w = Fin.init (w ∘ Equiv.swap (firstMax w) (Fin.last n)) :=
  (rfl)

/-- The letter of `swapDrop w` at `i` is the letter of `w` at the index that the exchange of
`firstMax w` with the last position moves to `i`. -/
theorem swapDrop_apply (w : Fin (n + 1) → α) (i : Fin n) :
    (swapDrop w : Fin n → α) i = w (Equiv.swap (firstMax w) (Fin.last n) i.castSucc) :=
  (rfl)

/-- An index `l ≠ j` is not moved to the last position by the exchange of `j` with it. -/
private theorem exists_castSucc_eq_swap {j l : Fin (n + 1)} (h : l ≠ j) :
    ∃ i : Fin n, i.castSucc = Equiv.swap j (Fin.last n) l :=
  Fin.exists_castSucc_eq.2 fun hl ↦ h <| by
    rwa [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hl

/-- Undo `swapDrop`: putting the removed letter back at the end and exchanging the last position
with position `firstMax w` recovers the word. -/
@[simp]
theorem snoc_swapDrop_comp_swap (w : Fin (n + 1) → α) :
    Fin.snoc (α := fun _ ↦ α) (swapDrop w : Fin n → α) (w (firstMax w)) ∘
      Equiv.swap (firstMax w) (Fin.last n) = w := by
  have h : w (firstMax w) = (w ∘ Equiv.swap (firstMax w) (Fin.last n)) (Fin.last n) := by
    simp
  rw [h, swapDrop_succ,
    Fin.snoc_init_self (α := fun _ ↦ α) (w ∘ Equiv.swap (firstMax w) (Fin.last n)),
    Function.comp_assoc,
    Function.Involutive.comp_self (Equiv.swap_apply_self _ _), Function.comp_id]

/-- Each letter of `swapDrop w` is the letter of `w` at an index other than `firstMax w`. -/
theorem exists_swapDrop_eq (w : Fin (n + 1) → α) (i : Fin n) :
    ∃ j, j ≠ firstMax w ∧ (swapDrop w : Fin n → α) i = w j := by
  refine ⟨Equiv.swap (firstMax w) (Fin.last n) i.castSucc, fun h ↦ ?_, swapDrop_apply w i⟩
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
  exact Fin.castSucc_ne_last i h

/-- The letters of `swapDrop w`, together with the removed letter `w (firstMax w)`, are the
letters of `w`, counted with multiplicity. -/
theorem cons_map_swapDrop (w : Fin (n + 1) → α) :
    w (firstMax w) ::ₘ Finset.univ.val.map (swapDrop w : Fin n → α) =
      Finset.univ.val.map w := by
  conv_rhs => rw [← snoc_swapDrop_comp_swap w, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ', List.concat_eq_append,
    ← Multiset.coe_add, Multiset.add_comm]
  simp

/-- The sum of the letters of `swapDrop w` and the removed letter is the sum of the letters
of `w`. -/
theorem sum_swapDrop_add [AddCommMonoid α] (w : Fin (n + 1) → α) :
    ∑ i, (swapDrop w : Fin n → α) i + w (firstMax w) = ∑ i, w i := by
  have h := congrArg Multiset.sum (cons_map_swapDrop w)
  rw [Multiset.sum_cons, add_comm] at h
  exact h

/-- The removed letter of a word over `ℕ` is its sum minus the sum of the residual word. -/
theorem apply_firstMax_eq_sum_sub_sum (w : Fin (n + 1) → ℕ) :
    w (firstMax w) = ∑ i, w i - ∑ i, (swapDrop w : Fin n → ℕ) i := by
  rw [← sum_swapDrop_add w, Nat.add_sub_cancel_left]

/-- The maximum of `w` is attained only once exactly when every letter of `swapDrop w` is smaller
than the removed letter. -/
theorem existsUnique_le_iff_swapDrop_lt (w : Fin (n + 1) → α) :
    (∃! i, ∀ j, w j ≤ w i) ↔ ∀ i, (swapDrop w : Fin n → α) i < w (firstMax w) := by
  constructor
  · rintro ⟨m, -, hm⟩ i
    obtain ⟨j, hj, hij⟩ := exists_swapDrop_eq w i
    rw [hij]
    refine lt_of_le_of_ne (apply_le_apply_firstMax w j) fun h ↦ hj ?_
    rw [hm j fun l ↦ h ▸ apply_le_apply_firstMax w l,
      hm _ (apply_le_apply_firstMax w)]
  · intro h
    refine ⟨firstMax w, apply_le_apply_firstMax w, fun j hj ↦ ?_⟩
    by_contra hne
    -- The index `j ≠ firstMax w` is moved by the swap to an index of the residual word.
    obtain ⟨i, hi⟩ := exists_castSucc_eq_swap hne
    have hwi : (swapDrop w : Fin n → α) i = w j := by
      rw [swapDrop_apply, hi, Equiv.swap_apply_self]
    exact (h i).not_ge (hwi ▸ hj (firstMax w))

variable {u : Fin n → α} {d : α}

/-- If `d` is larger than every letter of `u`, then in the word obtained by appending `d` to `u`
and exchanging it with the letter at `j`, the largest letter is at `j`. -/
theorem firstMax_snoc_comp_swap (h : ∀ i, u i < d) (j : Fin (n + 1)) :
    firstMax (Fin.snoc (α := fun _ ↦ α) u d ∘ Equiv.swap j (Fin.last n)) = j := by
  refine firstMax_eq_of_lt fun l hl ↦ ?_
  simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.snoc_last]
  obtain ⟨i, hi⟩ := exists_castSucc_eq_swap hl
  rw [← hi, Fin.snoc_castSucc]
  exact h i

/-- Deleting the largest letter recovers `u` from the word obtained by appending a larger letter
`d` to `u` and exchanging it with the letter at `j`. -/
theorem swapDrop_snoc_comp_swap (h : ∀ i, u i < d) (j : Fin (n + 1)) :
    (swapDrop (Fin.snoc (α := fun _ ↦ α) u d ∘ Equiv.swap j (Fin.last n)) : Fin n → α) = u := by
  rw [swapDrop_succ, firstMax_snoc_comp_swap h, Function.comp_assoc,
    Function.Involutive.comp_self (Equiv.swap_apply_self _ _), Function.comp_id, Fin.init_snoc]

end SwapDrop

/-- `swapDrop` is measurable for words over a countable space with measurable singletons. -/
theorem measurable_swapDrop {α : Type*} [LinearOrder α] [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {n : ℕ} :
    Measurable (swapDrop : (Fin n → α) → Fin (n - 1) → α) :=
  measurable_of_countable _

/-! ### The residual word of a word conditioned on its sum -/

/-- The relative mass of the residual word `u` of length `r` on the event of a unique maximum,
for a word of `r + 1` letters of law `μ` conditioned on the sum `s`. When the missing letter
`s - ∑ i, u i` is larger than every letter of `u`, it is
`(r + 1) * μ.real {s - ∑ i, u i} / sumMass μ (r + 1) s`: each of the `r + 1` positions of the
missing letter contributes one word. Otherwise it is `0`. -/
noncomputable def residualWeight (μ : Measure ℕ) (s : ℕ) {r : ℕ} (u : Fin r → ℕ) : ℝ :=
  if ∑ i, u i ≤ s ∧ ∀ i, u i < s - ∑ j, u j then
    (r + 1) * μ.real {s - ∑ i, u i} / sumMass μ (r + 1) s
  else 0

theorem residualWeight_def (μ : Measure ℕ) (s : ℕ) {r : ℕ} (u : Fin r → ℕ) :
    residualWeight μ s u =
      if ∑ i, u i ≤ s ∧ ∀ i, u i < s - ∑ j, u j then
        (r + 1) * μ.real {s - ∑ i, u i} / sumMass μ (r + 1) s
      else 0 :=
  (rfl)

/-- When the missing letter `s - ∑ i, u i` is larger than every letter of `u`, the residual weight
is the relative mass `(r + 1) * μ.real {s - ∑ i, u i} / sumMass μ (r + 1) s`. The hypothesis
already forces `∑ i, u i ≤ s`. -/
theorem residualWeight_of_forall_lt (μ : Measure ℕ) {s r : ℕ} {u : Fin r → ℕ}
    (h : ∀ i, u i < s - ∑ j, u j) :
    residualWeight μ s u = (r + 1) * μ.real {s - ∑ i, u i} / sumMass μ (r + 1) s := by
  have hs : ∑ i, u i ≤ s := by
    cases r with
    | zero => simp
    | succ r => have := h 0; omega
  rw [residualWeight_def, ite_eq_left ⟨hs, h⟩]

/-- When some letter of `u` is at least the missing letter `s - ∑ i, u i`, the residual weight is
`0`. This includes the case `s < ∑ i, u i`, where the truncated difference is `0`. -/
theorem residualWeight_of_not_forall_lt (μ : Measure ℕ) {s r : ℕ} {u : Fin r → ℕ}
    (h : ¬ ∀ i, u i < s - ∑ j, u j) : residualWeight μ s u = 0 := by
  rw [residualWeight_def, ite_eq_right fun h' ↦ h h'.2]

/-- The residual weight vanishes everywhere when the conditioning event `∑ i, w i = s` is null. -/
theorem residualWeight_of_sumMass_eq_zero {μ : Measure ℕ} {s r : ℕ}
    (h : sumMass μ (r + 1) s = 0) (u : Fin r → ℕ) : residualWeight μ s u = 0 := by
  simp [residualWeight_def, h]

theorem residualWeight_nonneg (μ : Measure ℕ) (s : ℕ) {r : ℕ} (u : Fin r → ℕ) :
    0 ≤ residualWeight μ s u := by
  rw [residualWeight_def]
  split_ifs
  · rw [sumMass_def]
    exact div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) measureReal_nonneg
  · exact le_rfl

variable {μ : Measure ℕ} {r : ℕ}

/-- The words of sum `k` whose first largest letter is at `j`, whose residual word is `u` and
whose maximum is unique: the single word obtained by appending the missing letter `k - ∑ i, u i`
to `u` and exchanging it with the letter at `j` when that letter is larger than every letter of
`u`, and no word otherwise. -/
private theorem setOf_sum_inter_firstMax_swapDrop_unique (k : ℕ) (j : Fin (r + 1))
    (u : Fin r → ℕ) :
    {w : Fin (r + 1) → ℕ | ∑ i, w i = k} ∩
        {w | firstMax w = j ∧ swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} =
      if ∑ i, u i ≤ k ∧ ∀ i, u i < k - ∑ l, u l then
        {Fin.snoc (α := fun _ ↦ ℕ) u (k - ∑ i, u i) ∘ Equiv.swap j (Fin.last r)}
      else ∅ := by
  have hsum (w : Fin (r + 1) → ℕ) (hu : (swapDrop w : Fin r → ℕ) = u) :
      ∑ i, u i + w (firstMax w) = ∑ i, w i := hu ▸ sum_swapDrop_add w
  split_ifs with h
  · ext w
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hs, rfl, hu, -⟩
      have hd : w (firstMax w) = k - ∑ i, u i := by have := hsum w hu; omega
      rw [← hd, ← hu]
      exact (snoc_swapDrop_comp_swap w).symm
    · rintro rfl
      have hj := firstMax_snoc_comp_swap h.2 j
      have hu := swapDrop_snoc_comp_swap h.2 j
      have hd : (Fin.snoc (α := fun _ ↦ ℕ) u (k - ∑ i, u i) ∘ Equiv.swap j (Fin.last r))
          (firstMax (Fin.snoc (α := fun _ ↦ ℕ) u (k - ∑ i, u i) ∘
            Equiv.swap j (Fin.last r))) = k - ∑ i, u i := by
        simp [hj]
      refine ⟨?_, hj, hu, ?_⟩
      · rw [← hsum _ hu, hd]
        omega
      · rw [existsUnique_le_iff_swapDrop_lt, hu, hd]
        exact h.2
  · refine eq_empty_of_forall_notMem fun w hw ↦ h ?_
    simp only [mem_inter_iff, mem_ofPred_eq] at hw
    obtain ⟨hs, -, hu, huniq⟩ := hw
    rw [existsUnique_le_iff_swapDrop_lt, hu] at huniq
    have hd : w (firstMax w) = k - ∑ i, u i := by have := hsum w hu; omega
    exact ⟨by have := hsum w hu; omega, fun i ↦ hd ▸ huniq i⟩

/-- The conditioned mass, in `ℝ≥0∞`, of the words whose first largest letter is at `j`, whose
residual word is `u` and whose maximum is unique. It does not depend on `j`. -/
private theorem sumCond_firstMax_swapDrop_unique [SigmaFinite μ] (k : ℕ) (j : Fin (r + 1))
    (u : Fin r → ℕ) :
    sumCond μ (r + 1) k {w | firstMax w = j ∧ swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} =
      if ∑ i, u i ≤ k ∧ ∀ i, u i < k - ∑ l, u l then
        (wordLaw μ (r + 1) {w | ∑ i, w i = k})⁻¹ *
          (μ {k - ∑ i, u i} * wordLaw μ r {u})
      else 0 := by
  rw [sumCond_def, cond_apply .of_discrete, setOf_sum_inter_firstMax_swapDrop_unique]
  split_ifs
  · simp only [Measure.pi_singleton, Function.comp_apply]
    rw [Equiv.prod_comp (Equiv.swap j (Fin.last r))
      fun i ↦ μ {Fin.snoc (α := fun _ ↦ ℕ) u (k - ∑ i, u i) i}, Fin.prod_univ_castSucc]
    simp [mul_comm]
  · rw [measure_empty, mul_zero]

/-- Converting the conditioned mass of `sumCond_firstMax_swapDrop_unique` to `ℝ`: summed over the
`r + 1` positions of the maximum, it is `residualWeight μ k u * (wordLaw μ r).real {u}`. -/
private theorem mul_toReal_sumCond_firstMax_swapDrop_unique (k : ℕ) (u : Fin r → ℕ) :
    ((r : ℝ) + 1) * (if ∑ i, u i ≤ k ∧ ∀ i, u i < k - ∑ l, u l then
        (wordLaw μ (r + 1) {w | ∑ i, w i = k})⁻¹ *
          (μ {k - ∑ i, u i} * wordLaw μ r {u})
      else 0).toReal = residualWeight μ k u * (wordLaw μ r).real {u} := by
  rw [residualWeight_def]
  split_ifs
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      ← sumMass_eq_wordLaw_real]
    ring
  · simp

/-- The joint law of the position of the maximum and the residual word on the event of a unique
maximum: for a word of `r + 1` letters of law `μ` conditioned on the sum `k`, the probability that
the first largest letter is at `j`, that the residual word is `u` and that the maximum is unique is
`residualWeight μ k u * (wordLaw μ r).real {u} / (r + 1)`. On this event the position of the
maximum is uniform and independent of the residual word. -/
theorem sumCond_real_firstMax_swapDrop_unique [SigmaFinite μ] (k : ℕ) (j : Fin (r + 1))
    (u : Fin r → ℕ) :
    (sumCond μ (r + 1) k).real
        {w | firstMax w = j ∧ swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} =
      residualWeight μ k u * (wordLaw μ r).real {u} / (r + 1) := by
  rw [← mul_toReal_sumCond_firstMax_swapDrop_unique, measureReal_def,
    sumCond_firstMax_swapDrop_unique, mul_div_cancel_left₀ _ (by positivity)]

/-- The exact law of the residual word on the event of a unique maximum, for words of length
`r + 1`. -/
private theorem sumCond_succ_real_swapDrop_unique [SigmaFinite μ] (k : ℕ) (u : Fin r → ℕ) :
    (sumCond μ (r + 1) k).real {w | swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} =
      residualWeight μ k u * (wordLaw μ r).real {u} := by
  -- Split the event according to the position of the first largest letter.
  have hU : {w : Fin (r + 1) → ℕ | swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} =
      ⋃ j, {w | firstMax w = j ∧ swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} := by
    ext w
    simp
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin (r + 1) ↦
      {w : Fin (r + 1) → ℕ | firstMax w = j ∧ swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i}) :=
    fun j l hjl ↦ Set.disjoint_left.2 fun w hj hl ↦ hjl (hj.1.symm.trans hl.1)
  rw [measureReal_def, hU, measure_iUnion hdisj fun _ ↦ .of_discrete, tsum_fintype]
  simp only [sumCond_firstMax_swapDrop_unique, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, Nat.cast_add, Nat.cast_one]
  exact mul_toReal_sumCond_firstMax_swapDrop_unique k u

/-- The exact law of the residual word on the event of a unique maximum: for `0 < n`, the
probability under `sumCond μ n k` that the residual word `swapDrop w` is `u` and that the maximum
of `w` is attained only once is `residualWeight μ k u * (wordLaw μ (n - 1)).real {u}`. This
includes the case `sumMass μ n k = 0`, where both sides are `0`. -/
theorem sumCond_real_swapDrop_unique [SigmaFinite μ] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (u : Fin (n - 1) → ℕ) :
    (sumCond μ n k).real {w | swapDrop w = u ∧ ∃! i, ∀ l, w l ≤ w i} =
      residualWeight μ k u * (wordLaw μ (n - 1)).real {u} := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact sumCond_succ_real_swapDrop_unique k u

end TauCeti.Condensation
