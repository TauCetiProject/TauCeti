/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log

/-!
# Integers with restricted base-`b` digits

For a base `b : ℕ`, a digit set `D : Finset ℕ` with `∀ d ∈ D, d < b`, and a length `k : ℕ`,
`TauCeti.restrictedDigits b D k` is the finite set `𝒜_k(b, D)` of integers
`∑ i : Fin k, n i * b ^ (i : ℕ)` with every digit `n i ∈ D`. Leading zeros are allowed precisely
when `0 ∈ D`.

When `D = {0, …, b - 1} \ {a₀}` (`TauCeti.missingDigitSet b a₀`), these sets describe integers with
no base-`b` digit equal to `a₀` (`a₀ ∉ Nat.digits b n`): for `a₀ ≠ 0` they coincide with
`restrictedDigits b (missingDigitSet b a₀) k` on `[0, b ^ k)`, while for `a₀ = 0` the integers in
`[0, b ^ k)` with no digit `0` decompose as the disjoint union of `𝒜_j` for `0 ≤ j ≤ k`.

## Main definitions

* `TauCeti.restrictedDigits b D k`: integers representable by `k` base-`b` digits from `D`.
* `TauCeti.missingDigitSet b a₀`: the digit set `{0, …, b - 1} \ {a₀}`.

## Main results

* `TauCeti.card_restrictedDigits`: `#(restrictedDigits b D k) = D.card ^ k`.
* `TauCeti.restrictedDigits_subset_range`, `TauCeti.restrictedDigits_range`: `𝒜_k ⊆ [0, b ^ k)`,
  with equality when `D = range b`.
* `TauCeti.restrictedDigits_add`, `TauCeti.injOn_add_mul_pow`: self-similarity
  `𝒜_{j + k} = {m + b ^ j * r | m ∈ 𝒜_j, r ∈ 𝒜_k}` with unique representation.
* `TauCeti.mem_restrictedDigits_iff`: characterization via `Nat.digits b n`.
* `TauCeti.filter_notMem_digits_eq_restrictedDigits`,
  `TauCeti.filter_zero_notMem_digits_eq_biUnion`, `TauCeti.card_filter_zero_notMem_digits_mul`:
  exact structure and count of integers below `b ^ k` omitting a digit `a₀`.
* `TauCeti.card_missingDigit_bounds`: for `b ≥ 3`, `a₀ < b`, and `X ≥ 1`, the count of `n < X`
  with no base-`b` digit `a₀` lies between `X ^ σ / (b - 1)` and `((b - 1) ^ 2 / (b - 2)) * X ^ σ`
  for `σ = log (b - 1) / log b`.

## References

* J. Maynard, *Primes with restricted digits*, Inventiones Mathematicae **217** (2019), 127–218.
-/

public section

open Finset

namespace TauCeti

/-! ### Restricted digit sets -/

/-- The set `𝒜_k(b, D)` of integers `∑ i : Fin k, n i * b ^ (i : ℕ)` whose `k` base-`b` digits
all lie in `D`. Leading zeros are allowed if and only if `0 ∈ D`. -/
def restrictedDigits (b : ℕ) (D : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin k ↦ D).image fun n : Fin k → ℕ ↦ ∑ i : Fin k, n i * b ^ (i : ℕ)

/-- The definition of `restrictedDigits`. -/
theorem restrictedDigits_def (b : ℕ) (D : Finset ℕ) (k : ℕ) :
    restrictedDigits b D k =
      (Fintype.piFinset fun _ : Fin k ↦ D).image
        fun n : Fin k → ℕ ↦ ∑ i : Fin k, n i * b ^ (i : ℕ) :=
  (rfl)

/-- The base-`b` digit set `{0, …, b - 1} \ {a₀}` omitting the digit `a₀`. -/
def missingDigitSet (b a₀ : ℕ) : Finset ℕ :=
  (range b).erase a₀

/-- The definition of `missingDigitSet`. -/
theorem missingDigitSet_def (b a₀ : ℕ) : missingDigitSet b a₀ = (range b).erase a₀ :=
  (rfl)

/-- Membership in `missingDigitSet b a₀`. -/
@[simp]
theorem mem_missingDigitSet {b a₀ d : ℕ} : d ∈ missingDigitSet b a₀ ↔ d ≠ a₀ ∧ d < b := by
  simp [missingDigitSet_def]

/-- Every element of `missingDigitSet b a₀` is strictly less than `b`. -/
theorem lt_of_mem_missingDigitSet {b a₀ d : ℕ} (hd : d ∈ missingDigitSet b a₀) : d < b :=
  (mem_missingDigitSet.1 hd).2

/-- For `a₀ < b`, `missingDigitSet b a₀` has `b - 1` elements. -/
theorem card_missingDigitSet {b a₀ : ℕ} (ha : a₀ < b) : (missingDigitSet b a₀).card = b - 1 := by
  rw [missingDigitSet_def, card_erase_of_mem (mem_range.2 ha), card_range]

/-- Evaluating a `k`-tuple of base-`b` digits as `∑ i : Fin k, n i * b ^ (i : ℕ)` agrees with
`Nat.ofDigits b (List.ofFn n)`. -/
theorem sum_mul_pow_eq_ofDigits (b : ℕ) {k : ℕ} (n : Fin k → ℕ) :
    ∑ i : Fin k, n i * b ^ (i : ℕ) = Nat.ofDigits b (List.ofFn n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, Nat.ofDigits_cons, Fin.val_zero, pow_zero, mul_one]
    simp_rw [Fin.val_succ, pow_succ', mul_left_comm _ b, ← mul_sum]
    rw [ih]

/-- Base-`b` digit evaluation `(n_i) ↦ ∑ i, n i * b ^ i` is injective on digit tuples with all
entries strictly below `b`. -/
theorem injOn_sum_mul_pow (b k : ℕ) :
    Set.InjOn (fun n : Fin k → ℕ ↦ ∑ i : Fin k, n i * b ^ (i : ℕ))
      {n : Fin k → ℕ | ∀ i, n i < b} := by
  intro n₁ hn₁ n₂ hn₂ h
  rcases lt_or_ge b 2 with hb | hb
  · funext i
    have h1 := hn₁ i
    have h2 := hn₂ i
    omega
  · have hof : Nat.ofDigits b (List.ofFn n₁) = Nat.ofDigits b (List.ofFn n₂) := by
      rw [← sum_mul_pow_eq_ofDigits, ← sum_mul_pow_eq_ofDigits]
      exact h
    have hlist : List.ofFn n₁ = List.ofFn n₂ :=
      Nat.ofDigits_inj_of_len_eq hb (by simp)
        (fun d hd ↦ by rcases List.mem_ofFn.1 hd with ⟨i, rfl⟩; exact hn₁ i)
        (fun d hd ↦ by rcases List.mem_ofFn.1 hd with ⟨i, rfl⟩; exact hn₂ i) hof
    exact List.ofFn_injective hlist

/-- Membership in `restrictedDigits b D k`. -/
theorem mem_restrictedDigits {b : ℕ} {D : Finset ℕ} {k n : ℕ} :
    n ∈ restrictedDigits b D k ↔
      ∃ c : Fin k → ℕ, (∀ i, c i ∈ D) ∧ ∑ i : Fin k, c i * b ^ (i : ℕ) = n := by
  simp [restrictedDigits_def, Fintype.mem_piFinset]

/-- The zero-length restricted digit set is `{0}`. -/
@[simp]
theorem restrictedDigits_zero (b : ℕ) (D : Finset ℕ) : restrictedDigits b D 0 = {0} := by
  ext n
  simp only [mem_restrictedDigits, Finset.mem_singleton, Finset.univ_eq_empty, sum_empty,
    eq_comm]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, h⟩⟩

/-- For positive length `k`, an empty digit set produces an empty restricted digit set. -/
theorem restrictedDigits_empty (b : ℕ) {k : ℕ} (hk : k ≠ 0) : restrictedDigits b ∅ k = ∅ := by
  ext n
  simp only [mem_restrictedDigits, notMem_empty, iff_false, not_exists, not_and]
  intro c hc
  exact (hc ⟨0, Nat.pos_of_ne_zero hk⟩).elim

/-- `restrictedDigits` is monotone in the digit set `D`. -/
theorem restrictedDigits_mono {b : ℕ} {D₁ D₂ : Finset ℕ} (h : D₁ ⊆ D₂) (k : ℕ) :
    restrictedDigits b D₁ k ⊆ restrictedDigits b D₂ k := by
  intro n hn
  rcases mem_restrictedDigits.1 hn with ⟨c, hc, rfl⟩
  exact mem_restrictedDigits.2 ⟨c, fun i ↦ h (hc i), rfl⟩

/-- When all digits in `D` are less than `b`, `restrictedDigits b D k` has cardinality
`D.card ^ k`. -/
theorem card_restrictedDigits {b : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < b) (k : ℕ) :
    (restrictedDigits b D k).card = D.card ^ k := by
  rw [restrictedDigits_def, card_image_of_injOn]
  · simp [Fintype.card_piFinset]
  · intro c₁ hc₁ c₂ hc₂ h
    exact injOn_sum_mul_pow b k
      (fun i ↦ hD _ ((Fintype.mem_piFinset.1 hc₁) i))
      (fun i ↦ hD _ ((Fintype.mem_piFinset.1 hc₂) i)) h

/-- Every element of `restrictedDigits b D k` is strictly less than `b ^ k` when all digits in `D`
are below `b`. -/
theorem lt_pow_of_mem_restrictedDigits {b : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < b) {k n : ℕ}
    (hn : n ∈ restrictedDigits b D k) : n < b ^ k := by
  rcases mem_restrictedDigits.1 hn with ⟨c, hc, rfl⟩
  rcases lt_or_ge b 2 with hb | hb
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h0 : c ⟨0, Nat.pos_of_ne_zero hk⟩ < b := hD _ (hc _)
      rcases eq_or_ne b 0 with rfl | hb0
      · omega
      · have hb1 : b = 1 := by omega
        subst hb1
        have hcz : ∀ i, c i = 0 := fun i ↦ by have := hD _ (hc i); omega
        simp [hcz]
  · rw [sum_mul_pow_eq_ofDigits]
    have hlt := Nat.ofDigits_lt_base_pow_length (b := b) (l := List.ofFn c) hb fun d hd ↦ by
      rcases List.mem_ofFn.1 hd with ⟨i, rfl⟩
      exact hD _ (hc i)
    simpa using hlt

/-- When all digits in `D` are less than `b`, `restrictedDigits b D k ⊆ range (b ^ k)`. -/
theorem restrictedDigits_subset_range {b : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < b) (k : ℕ) :
    restrictedDigits b D k ⊆ range (b ^ k) :=
  fun _ hn ↦ mem_range.2 (lt_pow_of_mem_restrictedDigits hD hn)

/-- Allowing all digits `{0, …, b - 1}` yields the full interval `range (b ^ k)`. -/
theorem restrictedDigits_range (b k : ℕ) :
    restrictedDigits b (range b) k = range (b ^ k) := by
  have hD : ∀ d ∈ range b, d < b := fun _ hd ↦ mem_range.1 hd
  refine eq_of_subset_of_card_le (restrictedDigits_subset_range hD k) ?_
  rw [card_restrictedDigits hD, card_range, card_range]

/-! ### Self-similarity -/

/-- Self-similarity of restricted digit sets: `𝒜_{j + k}` is the image of `𝒜_j × 𝒜_k` under
`(m, r) ↦ m + b ^ j * r`. -/
theorem restrictedDigits_add (b : ℕ) (D : Finset ℕ) (j k : ℕ) :
    restrictedDigits b D (j + k) =
      (restrictedDigits b D j ×ˢ restrictedDigits b D k).image fun p ↦ p.1 + b ^ j * p.2 := by
  ext n
  simp only [mem_restrictedDigits, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ i : Fin j, c (Fin.castAdd k i) * b ^ (i : ℕ),
      ∑ i : Fin k, c (Fin.natAdd j i) * b ^ (i : ℕ),
      ⟨⟨fun i ↦ c (Fin.castAdd k i), fun i ↦ hc _, rfl⟩,
        ⟨fun i ↦ c (Fin.natAdd j i), fun i ↦ hc _, rfl⟩⟩, ?_⟩
    rw [Fin.sum_univ_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_natAdd, pow_add]
    ring
  · rintro ⟨m, r, ⟨⟨c₁, hc₁, rfl⟩, ⟨c₂, hc₂, rfl⟩⟩, rfl⟩
    refine ⟨Fin.append c₁ c₂, fun i ↦ Fin.addCases (fun a ↦ by simpa using hc₁ a)
      (fun a ↦ by simpa using hc₂ a) i, ?_⟩
    rw [Fin.sum_univ_add, mul_sum]
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    ring

/-- Unique decomposition in the self-similarity map: `m + b ^ j * r` is injective when `m < b ^ j`,
in particular on `𝒜_j × 𝒜_k`. -/
theorem injOn_add_mul_pow {b : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < b) (j k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + b ^ j * p.2)
      ↑(restrictedDigits b D j ×ˢ restrictedDigits b D k) := by
  rintro ⟨m₁, r₁⟩ h₁ ⟨m₂, r₂⟩ h₂ heq
  simp only [coe_product, Set.mem_prod, mem_coe] at h₁ h₂
  have hm₁ : m₁ < b ^ j := lt_pow_of_mem_restrictedDigits hD h₁.1
  have hm₂ : m₂ < b ^ j := lt_pow_of_mem_restrictedDigits hD h₂.1
  have hmod : m₁ = m₂ := by
    have := congrArg (· % b ^ j) heq
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm₁, Nat.mod_eq_of_lt hm₂] using this
  subst hmod
  have hpos : 0 < b ^ j := Nat.zero_lt_of_lt hm₁
  have hr : r₁ = r₂ := Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel heq)
  subst hr
  rfl

/-! ### Comparison with `Nat.digits` -/

private theorem mem_restrictedDigits_mp_of_two_le {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    (hD : ∀ d ∈ D, d < b) {k n : ℕ} (hn : n < b ^ k) (hmem : n ∈ restrictedDigits b D k) :
    (∀ d ∈ Nat.digits b n, d ∈ D) ∧ (0 ∈ D ∨ (Nat.digits b n).length = k) := by
  have hb1 : 1 < b := hb
  have hlen_le : (Nat.digits b n).length ≤ k := (Nat.digits_length_le_iff hb1 n).2 hn
  rcases mem_restrictedDigits.1 hmem with ⟨c, hc, rfl⟩
  have hof : Nat.ofDigits b (List.ofFn c) = ∑ i : Fin k, c i * b ^ (i : ℕ) :=
    (sum_mul_pow_eq_ofDigits b c).symm
  have heq_pad : List.ofFn c =
      Nat.digits b (Nat.ofDigits b (List.ofFn c)) ++
        List.replicate (k - (Nat.digits b (Nat.ofDigits b (List.ofFn c))).length) 0 := by
    have hlen2 : (Nat.digits b (Nat.ofDigits b (List.ofFn c))).length ≤ k := by rwa [hof]
    apply Nat.ofDigits_inj_of_len_eq hb1 (by simp [hlen2])
      (fun d hd ↦ by rcases List.mem_ofFn.1 hd with ⟨i, rfl⟩; exact hD _ (hc i))
      (fun d hd ↦ by
        rcases List.mem_append.1 hd with hd | hd
        · exact Nat.digits_lt_base hb1 hd
        · rw [List.eq_of_mem_replicate hd]; omega)
    rw [Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  rw [hof] at heq_pad
  refine ⟨fun d hd ↦ ?_, ?_⟩
  · have hd' : d ∈ List.ofFn c := by rw [heq_pad]; exact List.mem_append_left _ hd
    rcases List.mem_ofFn.1 hd' with ⟨i, rfl⟩; exact hc i
  · rcases eq_or_lt_of_le hlen_le with hlen_eq | hlen_lt
    · exact Or.inr hlen_eq
    · left
      have h0 : 0 ∈ List.ofFn c := by
        rw [heq_pad]; exact List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)
      rcases List.mem_ofFn.1 h0 with ⟨i, hi⟩
      exact hi ▸ hc i

private theorem mem_restrictedDigits_mpr_of_two_le {b : ℕ} (hb : 2 ≤ b) {D : Finset ℕ}
    {k n : ℕ} (hn : n < b ^ k) (hdig : ∀ d ∈ Nat.digits b n, d ∈ D)
    (hzero : 0 ∈ D ∨ (Nat.digits b n).length = k) : n ∈ restrictedDigits b D k := by
  have hlen_le : (Nat.digits b n).length ≤ k := (Nat.digits_length_le_iff hb n).2 hn
  let L : List ℕ := Nat.digits b n ++ List.replicate (k - (Nat.digits b n).length) 0
  have hLlen : L.length = k := by simp [L, hlen_le]
  refine mem_restrictedDigits.2 ⟨fun i ↦ L[i.val]'(by omega), fun i ↦ ?_, ?_⟩
  · have hmemL : L[i.val]'(by omega) ∈ L := List.getElem_mem _
    rcases List.mem_append.1 hmemL with hd | hd
    · exact hdig _ hd
    · rcases hzero with h0D | hlen_eq
      · dsimp only
        rwa [List.eq_of_mem_replicate hd]
      · simp [hlen_eq] at hd
  · rw [sum_mul_pow_eq_ofDigits]
    have hofFn : List.ofFn (fun i : Fin k ↦ L[i.val]'(by omega)) = L :=
      List.ext_getElem (by simp [hLlen]) fun i hi₁ hi₂ ↦ by simp
    rw [hofFn, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

/-- Characterization of `restrictedDigits b D k` in terms of `Nat.digits`: for `n < b ^ k`,
`n ∈ 𝒜_k(b, D)` if and only if every base-`b` digit of `n` lies in `D`, and either `0 ∈ D`
(allowing leading zeros) or `Nat.digits b n` has exact length `k`. -/
theorem mem_restrictedDigits_iff {b : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < b) {k n : ℕ}
    (hn : n < b ^ k) :
    n ∈ restrictedDigits b D k ↔
      (∀ d ∈ Nat.digits b n, d ∈ D) ∧ (0 ∈ D ∨ (Nat.digits b n).length = k) := by
  rcases lt_or_ge b 2 with hb | hb
  · rcases eq_or_ne b 0 with rfl | hb0
    · rcases eq_or_ne k 0 with rfl | hk
      · have hn0 : n = 0 := by simpa using hn
        subst hn0
        simp
      · exfalso
        rw [zero_pow hk] at hn
        exact Nat.not_lt_zero n hn
    · have hb1 : b = 1 := by omega
      subst hb1
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      rcases eq_or_ne D ∅ with rfl | hne
      · rcases eq_or_ne k 0 with rfl | hk
        · simp
        · simp [restrictedDigits_empty 1 hk, hk.symm]
      · have h0D : 0 ∈ D := by
          rcases Finset.ne_empty_iff_nonempty.1 hne with ⟨d, hd⟩
          have := hD d hd
          have : d = 0 := by omega
          exact this ▸ hd
        simp only [Nat.digits_zero, List.not_mem_nil, IsEmpty.forall_iff, implies_true, h0D,
          true_or, and_self, iff_true]
        exact mem_restrictedDigits.2 ⟨fun _ ↦ 0, fun _ ↦ h0D, by simp⟩
  · exact ⟨mem_restrictedDigits_mp_of_two_le hb hD hn,
      fun ⟨hdig, hzero⟩ ↦ mem_restrictedDigits_mpr_of_two_le hb hn hdig hzero⟩

/-! ### Integers missing a digit and asymptotic size bounds -/

/-- When `a₀ ≠ 0`, the integers in `[0, b ^ k)` with no base-`b` digit equal to `a₀` are precisely
`restrictedDigits b (missingDigitSet b a₀) k`. -/
theorem filter_notMem_digits_eq_restrictedDigits {b a₀ : ℕ} (ha₀ : a₀ ≠ 0) (k : ℕ) :
    (range (b ^ k)).filter (fun n ↦ a₀ ∉ Nat.digits b n) =
      restrictedDigits b (missingDigitSet b a₀) k := by
  have hD : ∀ d ∈ missingDigitSet b a₀, d < b := fun _ hd ↦ lt_of_mem_missingDigitSet hd
  ext n
  by_cases hn : n < b ^ k
  · simp only [mem_filter, mem_range, hn, true_and, mem_restrictedDigits_iff hD hn]
    rcases lt_or_ge b 2 with hb | hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · rcases eq_or_ne k 0 with rfl | hk
        · have hn0 : n = 0 := by simpa using hn
          subst hn0
          simp
        · exfalso
          rw [zero_pow hk] at hn
          exact Nat.not_lt_zero n hn
      · have hb1 : b = 1 := by omega
        subst hb1
        have hn0 : n = 0 := by simpa using hn
        subst hn0
        simp [ha₀.symm]
    · have h0 : 0 ∈ missingDigitSet b a₀ := mem_missingDigitSet.2 ⟨ha₀.symm, by omega⟩
      simp only [h0, true_or, and_true]
      constructor
      · intro hna d hd
        exact mem_missingDigitSet.2 ⟨fun hda ↦ hna (hda ▸ hd), Nat.digits_lt_base hb hd⟩
      · intro h ha
        exact (mem_missingDigitSet.1 (h a₀ ha)).1 rfl
  · simp only [mem_filter, mem_range, hn, false_and, false_iff]
    exact fun hmem ↦ hn (lt_pow_of_mem_restrictedDigits hD hmem)

/-- For `b ≠ 0`, the integers in `[0, b ^ k)` with no base-`b` digit equal to `0` decompose as the
union of `restrictedDigits b (missingDigitSet b 0) j` over `j ≤ k`. -/
theorem filter_zero_notMem_digits_eq_biUnion {b : ℕ} (hb : b ≠ 0) (k : ℕ) :
    (range (b ^ k)).filter (fun n ↦ 0 ∉ Nat.digits b n) =
      (range (k + 1)).biUnion (restrictedDigits b (missingDigitSet b 0)) := by
  have hD : ∀ d ∈ missingDigitSet b 0, d < b := fun _ hd ↦ lt_of_mem_missingDigitSet hd
  ext n
  simp only [mem_filter, mem_range, mem_biUnion, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hn, h0⟩
    rcases lt_or_ge b 2 with hb2 | hb2
    · have hb1 : b = 1 := by omega
      subst hb1
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      exact ⟨0, Nat.zero_le k, by simp⟩
    · have hlen_le : (Nat.digits b n).length ≤ k := (Nat.digits_length_le_iff hb2 n).2 hn
      refine ⟨(Nat.digits b n).length, hlen_le, ?_⟩
      rw [mem_restrictedDigits_iff hD (Nat.lt_base_pow_length_digits hb2)]
      refine ⟨fun d hd ↦ mem_missingDigitSet.2 ⟨fun hd0 ↦ h0 (hd0 ▸ hd), Nat.digits_lt_base hb2 hd⟩,
        Or.inr rfl⟩
  · rintro ⟨j, hjk, hmem⟩
    have hnj : n < b ^ j := lt_pow_of_mem_restrictedDigits hD hmem
    have hnk : n < b ^ k := hnj.trans_le (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb) hjk)
    have hdig := (mem_restrictedDigits_iff hD hnj).1 hmem
    exact ⟨hnk, fun h0 ↦ (mem_missingDigitSet.1 (hdig.1 0 h0)).1 rfl⟩

/-- The sets `restrictedDigits b (missingDigitSet b 0) j` are pairwise disjoint across lengths `j`,
since `0 ∉ missingDigitSet b 0` forces every member to have digit length `j`. -/
theorem pairwiseDisjoint_restrictedDigits_missingZero (b : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (restrictedDigits b (missingDigitSet b 0)) := by
  have hD : ∀ d ∈ missingDigitSet b 0, d < b := fun _ hd ↦ lt_of_mem_missingDigitSet hd
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hni hnj
  have hlen_i := ((mem_restrictedDigits_iff hD (lt_pow_of_mem_restrictedDigits hD hni)).1 hni).2
  have hlen_j := ((mem_restrictedDigits_iff hD (lt_pow_of_mem_restrictedDigits hD hnj)).1 hnj).2
  have h0not : 0 ∉ missingDigitSet b 0 := by simp
  simp only [h0not, false_or] at hlen_i hlen_j
  exact hij (hlen_i.symm.trans hlen_j)

/-- Exact count of integers in `[0, b ^ k)` with no base-`b` digit `0`:
`#𝒩(b ^ k) = ∑ j ≤ k, (b - 1) ^ j`. -/
theorem card_filter_zero_notMem_digits {b : ℕ} (hb : b ≠ 0) (k : ℕ) :
    ((range (b ^ k)).filter fun n ↦ 0 ∉ Nat.digits b n).card =
      ∑ j ∈ range (k + 1), (b - 1) ^ j := by
  have hD : ∀ d ∈ missingDigitSet b 0, d < b := fun _ hd ↦ lt_of_mem_missingDigitSet hd
  rw [filter_zero_notMem_digits_eq_biUnion hb k, card_biUnion
    (fun i _ j _ hij ↦ pairwiseDisjoint_restrictedDigits_missingZero b trivial trivial hij)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [card_restrictedDigits hD, card_missingDigitSet (Nat.pos_of_ne_zero hb)]

/-- Closed form for integers below `b ^ k` with no digit `0`:
`#𝒩(b ^ k) * (b - 2) = (b - 1) ^ (k + 1) - 1`. -/
theorem card_filter_zero_notMem_digits_mul (b k : ℕ) :
    ((range (b ^ k)).filter fun n ↦ 0 ∉ Nat.digits b n).card * (b - 2) =
      (b - 1) ^ (k + 1) - 1 := by
  rcases lt_or_ge b 3 with hb | hb
  · have hb2 : b - 2 = 0 := by omega
    have hb1 : (b - 1) ^ (k + 1) ≤ 1 := by
      have : b - 1 ≤ 1 := by omega
      exact (Nat.pow_le_pow_left this _).trans (by simp)
    rw [hb2, mul_zero, Nat.sub_eq_zero_of_le hb1]
  · rw [card_filter_zero_notMem_digits (by omega)]
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ (b - 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (b - 1) ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2, show 2 ≤ b from by omega, show 1 ≤ b from by omega]
      ring

private theorem card_filter_notMem_digits_pow_bounds {b a₀ : ℕ} (hb : 3 ≤ b) (ha : a₀ < b)
    (k : ℕ) :
    ((b : ℝ) - 1) ^ k ≤ (((range (b ^ k)).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) ∧
      (((range (b ^ k)).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) ≤
        ((b : ℝ) - 1) ^ (k + 1) / ((b : ℝ) - 2) := by
  have hb2 : (0 : ℝ) < (b : ℝ) - 2 := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  rcases eq_or_ne a₀ 0 with rfl | ha0
  · have hmul := card_filter_zero_notMem_digits_mul b k
    have hcard_eq : (((range (b ^ k)).filter fun n ↦ 0 ∉ Nat.digits b n).card : ℝ) =
        (((b : ℝ) - 1) ^ (k + 1) - 1) / ((b : ℝ) - 2) := by
      have hcast : (((range (b ^ k)).filter fun n ↦ 0 ∉ Nat.digits b n).card : ℝ) *
          ((b : ℝ) - 2) = ((b : ℝ) - 1) ^ (k + 1) - 1 := by
        have h1 : 1 ≤ (b - 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have h' : ((((range (b ^ k)).filter fun n ↦ 0 ∉ Nat.digits b n).card * (b - 2) : ℕ) : ℝ) =
            ((((b - 1) ^ (k + 1) - 1 : ℕ) : ℝ)) := by exact_mod_cast hmul
        simpa [Nat.cast_sub (show 2 ≤ b by omega), Nat.cast_sub (show 1 ≤ b by omega),
          Nat.cast_sub h1] using h'
      exact eq_div_of_mul_eq hb2.ne' hcast
    constructor
    · rw [card_filter_zero_notMem_digits (by omega)]
      have hge : (b - 1) ^ k ≤ ∑ j ∈ range (k + 1), (b - 1) ^ j :=
        single_le_sum (f := fun j ↦ (b - 1) ^ j) (fun _ _ ↦ Nat.zero_le _)
          (mem_range.2 (Nat.lt_succ_self k))
      have hcast : (((b - 1) ^ k : ℕ) : ℝ) ≤ ((∑ j ∈ range (k + 1), (b - 1) ^ j : ℕ) : ℝ) := by
        exact_mod_cast hge
      simpa [Nat.cast_sub (show 1 ≤ b by omega)] using hcast
    · rw [hcard_eq]
      exact div_le_div_of_nonneg_right (by linarith) hb2.le
  · have hD : ∀ d ∈ missingDigitSet b a₀, d < b := fun _ hd ↦ lt_of_mem_missingDigitSet hd
    have hcard : (((range (b ^ k)).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) =
        ((b : ℝ) - 1) ^ k := by
      rw [filter_notMem_digits_eq_restrictedDigits ha0, card_restrictedDigits hD,
        card_missingDigitSet ha]
      simp [Nat.cast_sub (show 1 ≤ b by omega)]
    rw [hcard]
    refine ⟨le_rfl, (le_div_iff₀ hb2).2 ?_⟩
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) k)

/-- For base `b ≥ 3`, missing digit `a₀ < b`, and `X ≥ 1`, the number of `n < X` with no base-`b`
digit equal to `a₀` is of order `X ^ (log (b - 1) / log b)`:
`X ^ σ / (b - 1) ≤ #𝒩(X) ≤ ((b - 1) ^ 2 / (b - 2)) * X ^ σ`. -/
theorem card_missingDigit_bounds (b a₀ : ℕ) (hb : 3 ≤ b) (ha : a₀ < b) (X : ℝ) (hX : 1 ≤ X) :
    X ^ (Real.log ((b : ℝ) - 1) / Real.log b) / ((b : ℝ) - 1)
        ≤ (((range ⌈X⌉₊).filter fun n : ℕ ↦ a₀ ∉ Nat.digits b n).card : ℝ) ∧
      (((range ⌈X⌉₊).filter fun n : ℕ ↦ a₀ ∉ Nat.digits b n).card : ℝ)
        ≤ ((b : ℝ) - 1) ^ 2 / ((b : ℝ) - 2) * X ^ (Real.log ((b : ℝ) - 1) / Real.log b) := by
  set σ : ℝ := Real.log ((b : ℝ) - 1) / Real.log b
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hσ_nonneg : 0 ≤ σ := div_nonneg (Real.log_nonneg (by linarith)) hlogb.le
  have hb_rpow : ∀ m : ℕ, ((b : ℝ) ^ m) ^ σ = ((b : ℝ) - 1) ^ m := fun m ↦ by
    rw [← Real.rpow_natCast (b : ℝ) m, ← Real.rpow_mul (by linarith), mul_comm (m : ℝ),
      Real.rpow_mul (by linarith), Real.rpow_natCast, Real.rpow_def_of_pos (by linarith),
      mul_div_cancel₀ _ hlogb.ne', Real.exp_log (by linarith)]
  let k : ℕ := Nat.log b ⌊X⌋₊
  have hfloor_pos : 0 < ⌊X⌋₊ := Nat.floor_pos.2 hX
  have hbk_le_X : (b : ℝ) ^ k ≤ X :=
    (by exact_mod_cast Nat.pow_log_le_self b hfloor_pos.ne' : (b : ℝ) ^ k ≤ ⌊X⌋₊).trans
      (Nat.floor_le (by linarith))
  have hX_lt_bk1 : X < (b : ℝ) ^ (k + 1) :=
    (Nat.lt_floor_add_one X).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < b) ⌊X⌋₊)
  have hmono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      (((range m₁).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) ≤
        (((range m₂).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) := fun h ↦ by
    exact_mod_cast card_le_card (filter_subset_filter _ (range_mono h))
  constructor
  · calc
      X ^ σ / ((b : ℝ) - 1) ≤ ((b : ℝ) ^ (k + 1)) ^ σ / ((b : ℝ) - 1) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) hX_lt_bk1.le hσ_nonneg) (by linarith)
      _ = ((b : ℝ) - 1) ^ k := by
        rw [hb_rpow (k + 1), pow_succ, mul_div_cancel_right₀ _ (by linarith)]
      _ ≤ (((range (b ^ k)).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) :=
        (card_filter_notMem_digits_pow_bounds hb ha k).1
      _ ≤ _ := hmono ((Nat.pow_log_le_self b hfloor_pos.ne').trans (Nat.floor_le_ceil X))
  · calc
      (((range ⌈X⌉₊).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ)
        ≤ (((range (b ^ (k + 1))).filter fun n ↦ a₀ ∉ Nat.digits b n).card : ℝ) :=
          hmono (Nat.ceil_le.2 (by simpa using hX_lt_bk1.le))
      _ ≤ ((b : ℝ) - 1) ^ (k + 2) / ((b : ℝ) - 2) :=
          (card_filter_notMem_digits_pow_bounds hb ha (k + 1)).2
      _ = ((b : ℝ) - 1) ^ 2 / ((b : ℝ) - 2) * ((b : ℝ) ^ k) ^ σ := by
          rw [hb_rpow k]; ring
      _ ≤ ((b : ℝ) - 1) ^ 2 / ((b : ℝ) - 2) * X ^ σ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (pow_nonneg (by linarith) k) hbk_le_X hσ_nonneg)
            (div_nonneg (sq_nonneg _) (by linarith))

end TauCeti
