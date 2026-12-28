/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Removal of cross-conditions in bilinear sums and Type II range reflection

In Harman's prime-detecting sieve, repeated applications of Buchstab's identity produce bilinear
sums whose summation variables are coupled by an order condition `f m ≤ g n`. Removing such
cross-conditions reduces these sums to uncoupled Type II sums, and reflecting a Type II range
transfers estimates from `(U, V]` to `[x / V, x / (2 U)]` whenever the weight is supported in
`(x / 2, x]`.

Cross-conditions are removed here by order-compressing `g` on the inner finset `𝓝` into
`{0, …, #𝓝 - 1}` and splitting the upper triangle recursively by the top binary digit: each
off-diagonal rectangle is bounded directly by Type II information `Y`, while the two diagonal
blocks are isolated by averaging with `±1` signs. This yields the factor `Nat.clog 2 #𝓝 + 1`
(equal to `⌈log₂ #𝓝⌉ + 1` for `#𝓝 ≥ 1` and `1` for `#𝓝 = 0`) in any real normed ring `R` and
any linearly ordered codomain `α`, with no support, supremum, or range hypotheses, and
specializes to `3 Y log (2 x)` on `Finset.Icc 1 ⌊x⌋₊` for `1 / 2 ≤ x`.

## Main results

* `TauCeti.PrimeDetectingSieve.typeI_of_typeII`: Type II information `Y` on `𝓜 × 𝓝` implies
  Type I information `Y` on `𝓜`.
* `TauCeti.PrimeDetectingSieve.bilinear_crossCondition_finset`: removal of a cross-condition
  `f m ≤ g n` over arbitrary finsets `𝓜`, `𝓝`, losing at most `Nat.clog 2 #𝓝 + 1` in the Type II
  bound `Y`.
* `TauCeti.PrimeDetectingSieve.bilinear_crossCondition`: removal of a cross-condition `f m ≤ g n`
  over `𝓜 × Finset.Icc 1 ⌊x⌋₊` for `1 / 2 ≤ x`, losing at most `3 log (2 x)` in the Type II
  bound `Y`.
* `TauCeti.PrimeDetectingSieve.typeII_reflection_of_subset` and
  `TauCeti.PrimeDetectingSieve.typeII_reflection`: reflection of Type II information from
  `(U, V]` to `[x / V, x / (2 U)]` for weights supported in `(x / 2, x]`.

## References

* G. Harman, *Prime-Detecting Sieves*, London Mathematical Society Monographs Series 33,
  Princeton University Press (2007), Chapter 3 (Theorem 3.1).
* S. Kwapień and A. Pełczyński, *The main triangle projection in matrix spaces and its
  applications*, Studia Mathematica **34** (1970), 43–68.
-/

public section

open Finset

namespace TauCeti.PrimeDetectingSieve

private theorem norm_ite_le_one {R : Type*} [SeminormedAddCommGroup R]
    {p : ℕ → Prop} [DecidablePred p] {c : ℕ → R} (hc : ∀ k, p k → ‖c k‖ ≤ 1) (k : ℕ) :
    ‖if p k then c k else 0‖ ≤ 1 := by
  by_cases hk : p k
  · simp only [hk, ↓reduceIte]
    exact hc k hk
  · simp only [hk, ↓reduceIte, norm_zero, zero_le_one]

/-! ### Type I from Type II -/

/-- Type II information `Y` on `𝓜 × 𝓝` implies Type I information `Y` on `𝓜` (taking `b = 1`
and zeroing `a` outside `𝓜`). -/
theorem typeI_of_typeII {R : Type*} [SeminormedRing R] [NormOneClass R]
    {Y : ℝ} {w : ℕ → R} {𝓜 𝓝 : Finset ℕ}
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝, a m * b n * w (m * n)‖ ≤ Y)
    {a : ℕ → R} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, a m * ∑ n ∈ 𝓝, w (m * n)‖ ≤ Y := by
  let a' : ℕ → R := fun m ↦ if m ∈ 𝓜 then a m else 0
  have h := hII a' (fun _ ↦ 1) (norm_ite_le_one ha) (fun _ ↦ by simp)
  have heq : ∑ m ∈ 𝓜, a m * ∑ n ∈ 𝓝, w (m * n) = ∑ m ∈ 𝓜, ∑ n ∈ 𝓝, a' m * 1 * w (m * n) :=
    Finset.sum_congr rfl fun m hm ↦ by simp [a', hm, Finset.mul_sum]
  exact heq ▸ h

/-! ### Removal of cross-conditions -/

private theorem ite_le_eq_cross_add_same {R : Type*} [AddCommMonoid R]
    {L u v : ℕ} (hv : v < 2 ^ (L + 1)) (z : R) :
    (if u ≤ v then z else 0) =
      (if u < 2 ^ L ∧ 2 ^ L ≤ v then z else 0) +
      (if u < 2 ^ (L + 1) ∧ (u < 2 ^ L ↔ v < 2 ^ L) ∧ u % 2 ^ L ≤ v % 2 ^ L then z else 0) := by
  have _ : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by
    rw [pow_succ]
    ring
  rcases lt_or_ge u (2 ^ L) with hu | hu <;> rcases lt_or_ge v (2 ^ L) with hv' | hv'
  · have hlt : u < 2 ^ (L + 1) := by omega
    simp [hu, hv', hlt, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv', not_le.2 hv']
  · have hle : u ≤ v := by omega
    simp [hu, hv', hle, not_lt.2 hv']
  · have hnot : ¬ u ≤ v := by omega
    simp [hv', hnot, not_lt.2 hu]
  · rcases lt_or_ge u (2 ^ (L + 1)) with hu' | hu'
    · have hu_mod : u % 2 ^ L = u - 2 ^ L := by
        rw [Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt (by omega)]
      have hv_mod : v % 2 ^ L = v - 2 ^ L := by
        rw [Nat.mod_eq_sub_mod hv', Nat.mod_eq_of_lt (by omega)]
      have hiff : u ≤ v ↔ u % 2 ^ L ≤ v % 2 ^ L := by
        rw [hu_mod, hv_mod]
        omega
      simp [hu', hiff, not_lt.2 hu, not_lt.2 hv']
    · have hnot : ¬ u ≤ v := by omega
      simp [hnot, not_lt.2 hu, not_lt.2 hu']

private theorem bilinear_crossCondition_same_half_le {R : Type*} [SeminormedRing R]
    [NormedSpace ℝ R] {B : ℝ} {w : ℕ → R} {𝓜 𝓝 : Finset ℕ} {L : ℕ} {u v : ℕ → ℕ}
    (ih : ∀ a b : ℕ → R, (∀ m ∈ 𝓜, ‖a m‖ ≤ 1) → (∀ n ∈ 𝓝, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m % 2 ^ L ≤ v n % 2 ^ L then a m * b n * w (m * n) else 0‖ ≤ B)
    {a b : ℕ → R} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ 𝓝, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝,
        if u m < 2 ^ (L + 1) ∧ (u m < 2 ^ L ↔ v n < 2 ^ L) ∧ u m % 2 ^ L ≤ v n % 2 ^ L then
          a m * b n * w (m * n)
        else 0‖ ≤ B := by
  let a' : ℕ → R := fun m ↦ if u m < 2 ^ (L + 1) then a m else 0
  let aₛ : ℕ → R := fun m ↦ if u m < 2 ^ L then a' m else -a' m
  let bₛ : ℕ → R := fun n ↦ if v n < 2 ^ L then b n else -b n
  have ha' : ∀ m ∈ 𝓜, ‖a' m‖ ≤ 1 := fun m hm ↦ by
    by_cases h : u m < 2 ^ (L + 1) <;> simp [a', h, ha m hm]
  have haₛ : ∀ m ∈ 𝓜, ‖aₛ m‖ ≤ 1 := fun m hm ↦ by
    by_cases h : u m < 2 ^ L <;> simp [aₛ, h, ha' m hm]
  have hbₛ : ∀ n ∈ 𝓝, ‖bₛ n‖ ≤ 1 := fun n hn ↦ by
    by_cases h : v n < 2 ^ L <;> simp [bₛ, h, hb n hn]
  set S_same := ∑ m ∈ 𝓜, ∑ n ∈ 𝓝,
    if u m < 2 ^ (L + 1) ∧ (u m < 2 ^ L ↔ v n < 2 ^ L) ∧ u m % 2 ^ L ≤ v n % 2 ^ L then
      a m * b n * w (m * n)
    else 0
  have havg : (2 : ℝ) • S_same =
      (∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m % 2 ^ L ≤ v n % 2 ^ L then a' m * b n * w (m * n) else 0) +
      (∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m % 2 ^ L ≤ v n % 2 ^ L then aₛ m * bₛ n * w (m * n) else 0) := by
    rw [two_smul]
    simp only [S_same, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hle : u m % 2 ^ L ≤ v n % 2 ^ L <;>
      by_cases hu : u m < 2 ^ L <;> by_cases hv' : v n < 2 ^ L <;>
      by_cases hu' : u m < 2 ^ (L + 1) <;>
      simp [a', aₛ, bₛ, hle, hu, hv', hu']
  have h2norm : 2 * ‖S_same‖ ≤ B + B := by
    calc 2 * ‖S_same‖ = ‖(2 : ℝ) • S_same‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ _ := havg ▸ (norm_add_le _ _).trans (add_le_add (ih a' b ha' hb) (ih aₛ bₛ haₛ hbₛ))
  linarith

private theorem bilinear_crossCondition_pow {R : Type*} [SeminormedRing R] [NormedSpace ℝ R]
    {Y : ℝ} {w : ℕ → R} {𝓜 𝓝 : Finset ℕ}
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝, a m * b n * w (m * n)‖ ≤ Y) :
    ∀ (L : ℕ) (u v : ℕ → ℕ), (∀ n ∈ 𝓝, v n < 2 ^ L) →
      ∀ a b : ℕ → R, (∀ m ∈ 𝓜, ‖a m‖ ≤ 1) → (∀ n ∈ 𝓝, ‖b n‖ ≤ 1) →
        ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m ≤ v n then a m * b n * w (m * n) else 0‖ ≤
          ((L + 1 : ℕ) : ℝ) * Y := by
  intro L
  induction L with
  | zero =>
    intro u v hv a b ha hb
    let a' : ℕ → R := fun m ↦ if m ∈ 𝓜 ∧ u m = 0 then a m else 0
    let b' : ℕ → R := fun n ↦ if n ∈ 𝓝 then b n else 0
    have heq :
        (∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m ≤ v n then a m * b n * w (m * n) else 0) =
          ∑ m ∈ 𝓜, ∑ n ∈ 𝓝, a' m * b' n * w (m * n) := by
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
      have hv0 : v n = 0 := Nat.lt_one_iff.1 (hv n hn)
      simp only [a', b', hv0, Nat.le_zero, hm, hn, true_and, ↓reduceIte]
      split_ifs <;> simp
    simpa [heq] using hII a' b' (norm_ite_le_one fun m hm ↦ ha m hm.1) (norm_ite_le_one hb)
  | succ L ih =>
    intro u v hv a b ha hb
    let a₀ : ℕ → R := fun m ↦ if m ∈ 𝓜 ∧ u m < 2 ^ L then a m else 0
    let b₁ : ℕ → R := fun n ↦ if n ∈ 𝓝 ∧ 2 ^ L ≤ v n then b n else 0
    set S_same := ∑ m ∈ 𝓜, ∑ n ∈ 𝓝,
      if u m < 2 ^ (L + 1) ∧ (u m < 2 ^ L ↔ v n < 2 ^ L) ∧ u m % 2 ^ L ≤ v n % 2 ^ L then
        a m * b n * w (m * n)
      else 0
    have hsplit :
        (∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m ≤ v n then a m * b n * w (m * n) else 0) =
          (∑ m ∈ 𝓜, ∑ n ∈ 𝓝, a₀ m * b₁ n * w (m * n)) + S_same := by
      simp only [S_same, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
      rw [ite_le_eq_cross_add_same (hv n hn)]
      congr 1
      simp only [a₀, b₁, hm, hn, true_and]
      by_cases hu : u m < 2 ^ L <;> by_cases hv' : 2 ^ L ≤ v n <;> simp [hu, hv']
    have hsame : ‖S_same‖ ≤ ((L + 1 : ℕ) : ℝ) * Y :=
      bilinear_crossCondition_same_half_le
        (ih (fun m ↦ u m % 2 ^ L) (fun n ↦ v n % 2 ^ L) fun n _ ↦ Nat.mod_lt _ (by positivity))
        ha hb
    have hcross := hII a₀ b₁ (norm_ite_le_one fun m hm ↦ ha m hm.1)
      (norm_ite_le_one fun n hn ↦ hb n hn.1)
    rw [hsplit]
    exact ((norm_add_le _ _).trans (add_le_add hcross hsame)).trans_eq (by
      push_cast
      ring)

/-- **Removal of a cross-condition** (general finite-set form): Type II information `Y` on
`𝓜 × 𝓝` bounds the bilinear sum restricted to `f m ≤ g n` by `(Nat.clog 2 #𝓝 + 1) * Y`, for any
linearly ordered codomain `α` and any real normed ring `R`. -/
theorem bilinear_crossCondition_finset {R α : Type*} [SeminormedRing R] [NormedSpace ℝ R]
    [LinearOrder α] {Y : ℝ} {w : ℕ → R} {𝓜 𝓝 : Finset ℕ} {f g : ℕ → α}
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → R} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ 𝓝, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if f m ≤ g n then a m * b n * w (m * n) else 0‖ ≤
      ((Nat.clog 2 𝓝.card + 1 : ℕ) : ℝ) * Y := by
  let S : Finset α := 𝓝.image g
  let u : ℕ → ℕ := fun m ↦ (S.filter (· < f m)).card
  let v : ℕ → ℕ := fun n ↦ (S.filter (· < g n)).card
  have hv : ∀ n ∈ 𝓝, v n < 2 ^ Nat.clog 2 𝓝.card := fun n hn ↦ by
    have hss : S.filter (· < g n) ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩
      have hmem : g n ∈ S.filter (· < g n) := h.symm ▸ Finset.mem_image_of_mem g hn
      exact lt_irrefl (g n) (Finset.mem_filter.1 hmem).2
    exact (Finset.card_lt_card hss).trans_le
      (Finset.card_image_le.trans (Nat.le_pow_clog one_lt_two 𝓝.card))
  have hiff (m : ℕ) {n : ℕ} (hn : n ∈ 𝓝) : f m ≤ g n ↔ u m ≤ v n := by
    constructor
    · intro hle
      exact Finset.card_le_card fun s hs ↦ Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.trans_le hle⟩
    · intro hle
      by_contra hgt
      push Not at hgt
      have hss : S.filter (· < g n) ⊂ S.filter (· < f m) := by
        refine Finset.ssubset_iff_subset_ne.2
          ⟨fun s hs ↦ Finset.mem_filter.2
            ⟨(Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2.trans hgt⟩, fun h ↦ ?_⟩
        have hmem : g n ∈ S.filter (· < g n) :=
          h.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_image_of_mem g hn, hgt⟩
        exact lt_irrefl (g n) (Finset.mem_filter.1 hmem).2
      exact (Finset.card_lt_card hss).not_ge hle
  have heq :
      (∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if f m ≤ g n then a m * b n * w (m * n) else 0) =
        ∑ m ∈ 𝓜, ∑ n ∈ 𝓝, if u m ≤ v n then a m * b n * w (m * n) else 0 :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n hn ↦ by simp only [hiff m hn]
  rw [heq]
  exact bilinear_crossCondition_pow hII (Nat.clog 2 𝓝.card) u v hv a b ha hb

/-- **Removal of a cross-condition**: Type II information `Y` on `𝓜` gives the bound
`3 Y log (2 x)` for the bilinear sum restricted to `f m ≤ g n`, for every `1 / 2 ≤ x`, every
linearly ordered codomain `α`, and every real normed ring `R`. -/
theorem bilinear_crossCondition {R α : Type*} [SeminormedRing R] [NormedSpace ℝ R]
    [LinearOrder α] {x Y : ℝ} {w : ℕ → R} {𝓜 : Finset ℕ} {f g : ℕ → α}
    (hx : 1 / 2 ≤ x)
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → R} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if f m ≤ g n then a m * b n * w (m * n) else 0‖ ≤
      3 * Y * Real.log (2 * x) := by
  have hY : 0 ≤ Y := by simpa using hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  rcases lt_or_ge x 1 with hx1 | hx1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx1
    have hlognn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    simp only [hfl, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, Finset.sum_const_zero,
      norm_zero]
    positivity
  have hfin := bilinear_crossCondition_finset (f := f) (g := g) hII ha hb
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hfin
  refine hfin.trans ?_
  have hcoeff : ((Nat.clog 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * x) := by
    rcases lt_or_ge x 2 with hx2 | hx2
    · have hfl : ⌊x⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith)).2 ⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩
      have hlog : Real.log 2 ≤ Real.log (2 * x) := Real.log_le_log two_pos (by linarith)
      simp only [hfl, Nat.clog_one_right, zero_add, Nat.cast_one]
      linarith
    · have hfl2 : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).2 hx2
      have hclog1 : 1 ≤ Nat.clog 2 ⌊x⌋₊ := by
        rw [Nat.one_le_iff_ne_zero]
        exact (Nat.clog_pos one_lt_two (by omega)).ne'
      have hpow : (2 : ℝ) ^ (Nat.clog 2 ⌊x⌋₊ - 1) ≤ x := by
        have hlt : 2 ^ (Nat.clog 2 ⌊x⌋₊ - 1) < ⌊x⌋₊ :=
          Nat.pow_pred_clog_lt_self (b := 2) (x := ⌊x⌋₊) (by omega)
        have hltR : (2 : ℝ) ^ (Nat.clog 2 ⌊x⌋₊ - 1) ≤ ⌊x⌋₊ := by exact_mod_cast hlt.le
        exact hltR.trans (Nat.floor_le (by linarith))
      have hlogpow : ((Nat.clog 2 ⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
      rw [Nat.cast_sub hclog1, Nat.cast_one] at hlogpow
      have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
        Real.log_mul two_ne_zero (by linarith)
      have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2
      have hmul : ((Nat.clog 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 ≤
          3 * Real.log (2 * x) * Real.log 2 := by
        push_cast
        nlinarith
      exact le_of_mul_le_mul_right hmul (by linarith)
  calc
    ((Nat.clog 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) * Y ≤ 3 * Real.log (2 * x) * Y :=
      mul_le_mul_of_nonneg_right hcoeff hY
    _ = 3 * Y * Real.log (2 * x) := by ring

/-! ### Reflection of the Type II range -/

private theorem mem_Ioc_of_mem_reflected {x U V : ℝ} {m n : ℕ} (hV : 0 < V)
    (hprod : x / 2 < ((n * m : ℕ) : ℝ) ∧ ((n * m : ℕ) : ℝ) ≤ x)
    (hmb : x / V ≤ (m : ℝ) ∧ (m : ℝ) ≤ x / (2 * U)) :
    n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊ := by
  have hxpos : 0 < x := by linarith [hprod.1, hprod.2]
  have hnm : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by linarith [hprod.1]
    simpa [Nat.cast_mul] using this
  have hmR : (0 : ℝ) < m := pos_of_mul_pos_right hnm (Nat.cast_nonneg n)
  have hUpos : 0 < U := by
    by_contra hUle
    push Not at hUle
    have hdiv_le : x / (2 * U) ≤ 0 := by
      rcases hUle.eq_or_lt with rfl | hUlt
      · simp
      · exact (div_neg_of_pos_of_neg hxpos (by linarith)).le
    linarith [hmb.2]
  have hUn : U < (n : ℝ) := by
    have h1 : 2 * U * (m : ℝ) ≤ x := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * U)).1 hmb.2
      linarith
    have h2 : x / 2 < (n : ℝ) * (m : ℝ) := by exact_mod_cast hprod.1
    nlinarith
  have hnV : (n : ℝ) ≤ V := by
    have h1 : x ≤ (m : ℝ) * V := (div_le_iff₀ hV).1 hmb.1
    have h2 : (n : ℝ) * (m : ℝ) ≤ x := by exact_mod_cast hprod.2
    nlinarith
  refine Finset.mem_Ioc.2 ⟨?_, Nat.le_floor hnV⟩
  have hflU : (⌊U⌋₊ : ℝ) < n := (Nat.floor_le hUpos.le).trans_lt hUn
  exact_mod_cast hflU

private theorem typeII_reflection_inner_eq {R : Type*} [CommSemiring R]
    {x : ℝ} {w a b : ℕ → R} {𝓜 : Finset ℕ}
    (hw : ∀ k, w k ≠ 0 → 1 ≤ k ∧ (k : ℝ) ≤ x) (n : ℕ) :
    ∑ m ∈ 𝓜, a m * b n * w (m * n) =
      ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, b n * (if m ∈ 𝓜 then a m else 0) * w (n * m) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hw0 : w 0 = 0 := by
      by_contra hne
      exact Nat.not_succ_le_zero 0 (hw 0 hne).1
    simp [hw0]
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ ?_
  · intro m _ hnz
    have hprod := hw (m * n) fun h ↦ hnz (by simp [h])
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hprod
      · exact hm
    have hm_le : m ≤ ⌊x⌋₊ :=
      le_trans (Nat.le_mul_of_pos_right m hn) (Nat.le_floor hprod.2)
    exact Finset.mem_Icc.2 ⟨hm1, hm_le⟩
  · intro m _ hnz
    have hm𝓜 : m ∈ 𝓜 := by
      by_contra hnot
      exact hnz (by simp [hnot])
    refine ⟨m, hm𝓜, fun h ↦ hnz ?_, rfl⟩
    simp only [hm𝓜, ↓reduceIte]
    rw [mul_comm (b n) (a m), mul_comm n m]
    exact h
  · intro m hm _
    simp only [hm, ↓reduceIte]
    rw [mul_comm (b n) (a m), mul_comm n m]

/-- **Reflection of the Type II range** (arbitrary subset form): if `w` is supported in
`(x / 2, x]` and Type II information `Y` holds on `(U, V]`, then the same bound `Y` holds on any
finite set `𝓜` contained in `[x / V, x / (2 U)]`. -/
theorem typeII_reflection_of_subset {R : Type*} [SeminormedCommRing R]
    {x U V Y : ℝ} {w : ℕ → R} {𝓜 : Finset ℕ} (hV : 0 < V)
    (hw : ∀ n, w n ≠ 0 → x / 2 < (n : ℝ) ∧ (n : ℝ) ≤ x)
    (h𝓜 : ∀ m ∈ 𝓜, x / V ≤ (m : ℝ) ∧ (m : ℝ) ≤ x / (2 * U))
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → R} (ha : ∀ m ∈ 𝓜, ‖a m‖ ≤ 1) (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y := by
  let a' : ℕ → R := fun m ↦ if m ∈ 𝓜 then a m else 0
  let b' : ℕ → R := fun n ↦ if n ∈ Finset.Icc 1 ⌊x⌋₊ then b n else 0
  have hw' : ∀ k, w k ≠ 0 → 1 ≤ k ∧ (k : ℝ) ≤ x := fun k hk ↦ by
    have h := hw k hk
    have hkpos : (0 : ℝ) < k := by linarith [h.1, h.2]
    exact ⟨Nat.cast_pos.1 hkpos, h.2⟩
  have hsum :
      ∑ m ∈ 𝓜, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n) =
        ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, b' n * a' m * w (n * m) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun n _ ↦ typeII_reflection_inner_eq hw' n]
    refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ ?_
    · intro n _ hnz
      obtain ⟨m, _, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hm𝓜 : m ∈ 𝓜 := by
        by_contra hnot
        exact hm0 (by simp only [hnot, ↓reduceIte, mul_zero, zero_mul])
      exact mem_Ioc_of_mem_reflected hV (hw (n * m) fun h ↦ hm0 (by simp [h])) (h𝓜 m hm𝓜)
    · intro n _ hnz
      obtain ⟨m, _, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      have hnI : n ∈ Finset.Icc 1 ⌊x⌋₊ := by
        by_contra hnot
        exact hm0 (by simp only [b', hnot, ↓reduceIte, zero_mul])
      refine ⟨n, hnI, ?_, rfl⟩
      simpa only [b', a', hnI, ↓reduceIte] using hnz
    · intro n hn _
      simp only [b', a', hn, ↓reduceIte]
  rw [hsum]
  exact hII b' a' (norm_ite_le_one hb) (norm_ite_le_one ha)

/-- **Reflection of the Type II range**: if `w` is supported in `(x / 2, x]` and Type II
information `Y` holds on `Ioc ⌊U⌋₊ ⌊V⌋₊`, then the same bound `Y` holds on
`Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊`. -/
theorem typeII_reflection {R : Type*} [SeminormedCommRing R]
    {x U V Y : ℝ} {w : ℕ → R} (hV : 0 < V)
    (hw : ∀ n, w n ≠ 0 → x / 2 < (n : ℝ) ∧ (n : ℝ) ≤ x)
    (hII : ∀ a b : ℕ → R, (∀ m, ‖a m‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ Finset.Ioc ⌊U⌋₊ ⌊V⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤ Y)
    {a b : ℕ → R} (ha : ∀ m ∈ Finset.Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ Finset.Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊, ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n)‖ ≤
      Y := by
  have hY : 0 ≤ Y := by simpa using hII 0 0 (fun _ ↦ by simp) (fun _ ↦ by simp)
  rcases le_or_gt x 0 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    simpa [hfl] using hY
  rcases le_or_gt U 0 with hU | hU
  · have hfl : ⌊x / (2 * U)⌋₊ = 0 := by
      refine Nat.floor_eq_zero.2 ?_
      rcases hU.eq_or_lt with rfl | hUlt
      · simp
      · exact (div_neg_of_pos_of_neg hx (by linarith)).trans zero_lt_one
    have hzero :
        ∑ m ∈ Finset.Icc ⌈x / V⌉₊ ⌊x / (2 * U)⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a m * b n * w (m * n) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      have hm0 : m = 0 := Nat.le_zero.1 ((Finset.mem_Icc.1 hm).2.trans_eq hfl)
      have hw0 : w 0 = 0 := by
        by_contra hne
        have h0 := (hw 0 hne).1
        simp only [Nat.cast_zero] at h0
        linarith
      simp [hm0, hw0]
    simpa [hzero] using hY
  refine typeII_reflection_of_subset hV hw (fun m hm ↦ ?_) hII ha hb
  have hm' := Finset.mem_Icc.1 hm
  exact ⟨(Nat.le_ceil _).trans (mod_cast hm'.1),
    (Nat.le_floor_iff (by positivity)).1 hm'.2⟩

end TauCeti.PrimeDetectingSieve
