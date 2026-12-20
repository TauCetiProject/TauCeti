/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Reliability.CoherentSystem
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Convex.Function.Basic

/-!
# The power and product inequalities for the reliability function

For a system `W` closed upwards, the reliability function `h = reliability W` satisfies, on
`[0, 1]^ι` and with powers and products of vectors taken coordinatewise,

* the power inequality `h p ^ α ≤ h (p ^ α)` for `0 < α ≤ 1`, and
* the product inequality `h (p * q) ≤ h p * h q`.

These are the two inequalities through which the survival function of a monotone system of
independent components inherits the ageing properties of its components: the power inequality
transfers `S (t) ^ α ≤ S (α t)` (increasing failure rate in average) and the product inequality
transfers `S (s + t) ≤ S s * S t` (new better than used). Neither holds without closure upwards:
for the one-component family `{∅}`, which works exactly when the component fails, both fail at
`p = q = 1 / 2`, `α = 1 / 2`.

## Implementation notes

Both are proved by induction on the set of coordinates of `p` (and `q`) that are not `0` or `1`.
On `{0, 1}^ι` the reliability function is the structure function
(`TauCeti.Reliability.reliability_indicator_one`), and the inequalities reduce to `c ^ α = c` and
`c ≤ c * c'` for values `c, c'` in `{0, 1}`. The induction step is the pivotal decomposition
`h p = p i * h (update p i 1) + (1 - p i) * h (update p i 0)`, with
`h (update p i 0) ≤ h (update p i 1)` by closure upwards, followed by an inequality for two
numbers: for the power inequality,
`(λ A + (1 - λ) B) ^ α ≤ λ ^ α A ^ α + (1 - λ ^ α) B ^ α` for `0 ≤ B ≤ A` and `λ ∈ [0, 1]`, which
is the concavity of `x ↦ x ^ α` comparing the pairs `(λ A, B)` and `(λ B, λ A + B - λ B)`.

## Main statements

* `TauCeti.Reliability.rpow_reliability_le`: for `W` closed upwards, `p ∈ [0, 1]^ι` and
  `0 < α ≤ 1`, `reliability W p ^ α ≤ reliability W fun i ↦ p i ^ α`.
* `TauCeti.Reliability.reliability_mul_le`: for `W` closed upwards and `p, q ∈ [0, 1]^ι`,
  `reliability W (p * q) ≤ reliability W p * reliability W q`.

## References

* J. Enger, *Om IFRA-fördelningar*, course note, Matematisk statistik, KTH (SF2937),
  https://www.math.kth.se/matstat/gru/sf2937/ifra.pdf: Hjälpsats 1 and 2 (the power inequality
  and its two-number inequality `z ^ α + u ^ α - v ^ α ≥ (z + u - v) ^ α`).
-/

public section

open Finset Function

namespace TauCeti.Reliability

variable {ι : Type*}

/-- A vector with values in `{0, 1}` is the indicator vector of a set of coordinates. -/
private theorem exists_eq_indicator_of_eq_zero_or_eq_one [Finite ι] {p : ι → ℝ}
    (hp : ∀ i, p i = 0 ∨ p i = 1) : ∃ s : Finset ι, p = (s : Set ι).indicator 1 :=
  ⟨(Set.toFinite {i | p i = 1}).toFinset,
    funext fun i ↦ by rcases hp i with h | h <;> simp [h]⟩

/-- Setting coordinate `k` to `0` or `1` in a vector of `[0, 1]^ι` whose coordinates outside
`insert k S` are `0` or `1` gives a vector of `[0, 1]^ι` whose coordinates outside `S` are `0` or
`1`. -/
private theorem update_mem_Icc_and_eq_zero_or_eq_one [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc 0 1) {k : ι} {S : Finset ι}
    (hS : ∀ i ∉ insert k S, p i = 0 ∨ p i = 1) {a : ℝ} (ha : a = 0 ∨ a = 1) :
    (∀ i, update p k a i ∈ Set.Icc 0 1) ∧ ∀ i ∉ S, update p k a i = 0 ∨ update p k a i = 1 := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩ <;> rcases eq_or_ne i k with rfl | hik
  · rw [update_self]
    rcases ha with rfl | rfl <;> simp
  · rw [update_of_ne hik]
    exact hp i
  · rwa [update_self]
  · rw [update_of_ne hik]
    exact hS i (by simp [hik, hi])

/-- The step of the power inequality, Enger's two-number inequality in the form used with the
pivotal decomposition: for `0 ≤ b ≤ a`, `l ∈ [0, 1]` and `0 ≤ α ≤ 1`,
`(l a + (1 - l) b) ^ α ≤ l ^ α a ^ α + (1 - l ^ α) b ^ α`. -/
private theorem rpow_mul_add_mul_le {a b l α : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hl : l ∈ Set.Icc 0 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (l * a + (1 - l) * b) ^ α ≤ l ^ α * a ^ α + (1 - l ^ α) * b ^ α := by
  have hv : 0 ≤ l * b := mul_nonneg hl.1 hb
  have hz : l * b ≤ l * a := mul_le_mul_of_nonneg_left hba hl.1
  have hu : l * b ≤ b := mul_le_of_le_one_left hb hl.2
  -- The pair `(l * a, b)` lies between `l * b` and `l * a + b - l * b`, with the same sum.
  have hconv : ConvexOn ℝ (Set.Icc (l * b) (l * a + b - l * b)) (-fun x : ℝ ↦ x ^ α) :=
    ((Real.concaveOn_rpow hα₀ hα₁).subset
      (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hv)) (convex_Icc _ _)).neg
  have h := hconv.map_add_map_add_sub_le (x := l * a) ⟨hz, by linarith⟩
  rw [show l * b + (l * a + b - l * b) - l * a = b by ring] at h
  simp only [Pi.neg_apply, Real.mul_rpow hl.1 (hb.trans hba), Real.mul_rpow hl.1 hb] at h
  rw [show l * a + (1 - l) * b = l * a + b - l * b by ring]
  linarith

/-- The step of the product inequality, in the form used with the pivotal decomposition: for
`0 ≤ b ≤ a`, `0 ≤ b' ≤ a'` and `l, m ∈ [0, 1]`,
`l m a a' + (1 - l m) b b' ≤ (l a + (1 - l) b) (m a' + (1 - m) b')`. -/
private theorem mul_add_mul_le_mul {a b a' b' l m : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hb' : 0 ≤ b')
    (hba' : b' ≤ a') (hl : l ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) :
    l * m * (a * a') + (1 - l * m) * (b * b') ≤
      (l * a + (1 - l) * b) * (m * a' + (1 - m) * b') := by
  -- The difference is `l (1 - m) b' (a - b) + (1 - l) m b (a' - b') ≥ 0`.
  have e : (l * a + (1 - l) * b) * (m * a' + (1 - m) * b') -
      (l * m * (a * a') + (1 - l * m) * (b * b')) =
      l * (1 - m) * b' * (a - b) + (1 - l) * m * b * (a' - b') := by ring
  have h₁ : 0 ≤ l * (1 - m) * b' * (a - b) :=
    mul_nonneg (mul_nonneg (mul_nonneg hl.1 (sub_nonneg.2 hm.2)) hb') (sub_nonneg.2 hba)
  have h₂ : 0 ≤ (1 - l) * m * b * (a' - b') :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hl.2) hm.1) hb) (sub_nonneg.2 hba')
  rw [← sub_nonneg, e]
  exact add_nonneg h₁ h₂

variable [Fintype ι] [DecidableEq ι]

/-- The product inequality on `{0, 1}^ι`: for a system closed upwards, if `s ∩ t` works then so do
`s` and `t`. -/
private theorem reliability_indicator_inter_le {W : Finset (Finset ι)}
    (hW : IsUpperSet (W : Set (Finset ι))) (s t : Finset ι) :
    reliability W (((s ∩ t : Finset ι) : Set ι).indicator 1) ≤
      reliability W ((s : Set ι).indicator 1) * reliability W ((t : Set ι).indicator 1) := by
  simp only [reliability_indicator_one]
  by_cases h : s ∩ t ∈ W
  · have hs : s ∈ W := mem_coe.1 (hW Finset.inter_subset_left (mem_coe.2 h))
    have ht : t ∈ W := mem_coe.1 (hW Finset.inter_subset_right (mem_coe.2 h))
    simp [h, hs, ht]
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

/-- **The power inequality.** For a system closed upwards, `p ∈ [0, 1]^ι` and `0 < α ≤ 1`, the
reliability function satisfies `h p ^ α ≤ h (p ^ α)`, with the power of `p` taken coordinatewise. -/
theorem rpow_reliability_le {W : Finset (Finset ι)} (hW : IsUpperSet (W : Set (Finset ι)))
    {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    reliability W p ^ α ≤ reliability W fun i ↦ p i ^ α := by
  -- Induction on a set `S` outside which the coordinates of `p` are `0` or `1`.
  suffices key : ∀ S : Finset ι, ∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc 0 1) →
      (∀ i ∉ S, p i = 0 ∨ p i = 1) → reliability W p ^ α ≤ reliability W fun i ↦ p i ^ α from
    key univ p hp fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro p _ h01
    obtain ⟨s, rfl⟩ :=
      exists_eq_indicator_of_eq_zero_or_eq_one fun i ↦ h01 i (Finset.notMem_empty i)
    have hpow : (fun i ↦ (s : Set ι).indicator (1 : ι → ℝ) i ^ α) = (s : Set ι).indicator 1 :=
      funext fun i ↦ by
        by_cases hi : i ∈ s
        · rw [Set.indicator_of_mem (mem_coe.2 hi), Pi.one_apply, Real.one_rpow]
        · rw [Set.indicator_of_notMem (by simpa using hi), Real.zero_rpow hα₀.ne']
    rw [hpow, reliability_indicator_one]
    split_ifs <;> simp [Real.zero_rpow hα₀.ne']
  | insert k S _ ih =>
    intro p hp h01
    obtain ⟨hp₁, h₁⟩ := update_mem_Icc_and_eq_zero_or_eq_one hp h01 (Or.inr rfl)
    obtain ⟨hp₀, h₀⟩ := update_mem_Icc_and_eq_zero_or_eq_one hp h01 (Or.inl rfl)
    -- Powers commute with setting a coordinate to `0` or `1`.
    have hupd (a : ℝ) :
        (fun i ↦ update p k a i ^ α) = update (fun i ↦ p i ^ α) k (a ^ α) :=
      funext (apply_update (fun _ x ↦ x ^ α) p k a)
    have hA := ih _ hp₁ h₁
    have hB := ih _ hp₀ h₀
    rw [hupd, Real.one_rpow] at hA
    rw [hupd, Real.zero_rpow hα₀.ne'] at hB
    have hpk : 0 ≤ p k ^ α := Real.rpow_nonneg (hp k).1 α
    have hpk₁ : p k ^ α ≤ 1 := Real.rpow_le_one (hp k).1 (hp k).2 hα₀.le
    rw [reliability_eq_mul_update_one_add_mul_update_zero W p k,
      reliability_eq_mul_update_one_add_mul_update_zero W (fun i ↦ p i ^ α) k]
    calc _ ≤ p k ^ α * reliability W (update p k 1) ^ α +
          (1 - p k ^ α) * reliability W (update p k 0) ^ α :=
          rpow_mul_add_mul_le (reliability_nonneg W hp₀)
            (reliability_update_zero_le_one hW fun j _ ↦ hp j) (hp k) hα₀.le hα₁
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA hpk)
          (mul_le_mul_of_nonneg_left hB (sub_nonneg.2 hpk₁))

/-- **The product inequality.** For a system closed upwards and `p, q ∈ [0, 1]^ι`, the reliability
function satisfies `h (p * q) ≤ h p * h q`, with the product of vectors taken coordinatewise. -/
theorem reliability_mul_le {W : Finset (Finset ι)} (hW : IsUpperSet (W : Set (Finset ι)))
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc 0 1) (hq : ∀ i, q i ∈ Set.Icc 0 1) :
    reliability W (p * q) ≤ reliability W p * reliability W q := by
  -- Induction on a set `S` outside which the coordinates of `p` and `q` are `0` or `1`.
  suffices key : ∀ S : Finset ι, ∀ p q : ι → ℝ, (∀ i, p i ∈ Set.Icc 0 1) →
      (∀ i, q i ∈ Set.Icc 0 1) → (∀ i ∉ S, p i = 0 ∨ p i = 1) → (∀ i ∉ S, q i = 0 ∨ q i = 1) →
      reliability W (p * q) ≤ reliability W p * reliability W q from
    key univ p q hp hq (fun i hi ↦ absurd (Finset.mem_univ i) hi) fun i hi ↦
      absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro p q _ _ hp01 hq01
    obtain ⟨s, rfl⟩ :=
      exists_eq_indicator_of_eq_zero_or_eq_one fun i ↦ hp01 i (Finset.notMem_empty i)
    obtain ⟨t, rfl⟩ :=
      exists_eq_indicator_of_eq_zero_or_eq_one fun i ↦ hq01 i (Finset.notMem_empty i)
    rw [← Set.inter_indicator_one, ← Finset.coe_inter]
    exact reliability_indicator_inter_le hW s t
  | insert k S _ ih =>
    intro p q hp hq hp01 hq01
    obtain ⟨hp₁, hp01₁⟩ := update_mem_Icc_and_eq_zero_or_eq_one hp hp01 (Or.inr rfl)
    obtain ⟨hp₀, hp01₀⟩ := update_mem_Icc_and_eq_zero_or_eq_one hp hp01 (Or.inl rfl)
    obtain ⟨hq₁, hq01₁⟩ := update_mem_Icc_and_eq_zero_or_eq_one hq hq01 (Or.inr rfl)
    obtain ⟨hq₀, hq01₀⟩ := update_mem_Icc_and_eq_zero_or_eq_one hq hq01 (Or.inl rfl)
    have hA := ih _ _ hp₁ hq₁ hp01₁ hq01₁
    have hB := ih _ _ hp₀ hq₀ hp01₀ hq01₀
    rw [← update_mul, one_mul] at hA
    rw [← update_mul, mul_zero] at hB
    rw [reliability_eq_mul_update_one_add_mul_update_zero W (p * q) k,
      reliability_eq_mul_update_one_add_mul_update_zero W p k,
      reliability_eq_mul_update_one_add_mul_update_zero W q k, Pi.mul_apply]
    have hpq : p k * q k ∈ Set.Icc 0 1 :=
      ⟨mul_nonneg (hp k).1 (hq k).1,
        (mul_le_mul (hp k).2 (hq k).2 (hq k).1 zero_le_one).trans_eq (one_mul 1)⟩
    calc _ ≤ p k * q k * (reliability W (update p k 1) * reliability W (update q k 1)) +
          (1 - p k * q k) * (reliability W (update p k 0) * reliability W (update q k 0)) :=
          add_le_add (mul_le_mul_of_nonneg_left hA hpq.1)
            (mul_le_mul_of_nonneg_left hB (sub_nonneg.2 hpq.2))
      _ ≤ _ := mul_add_mul_le_mul (reliability_nonneg W hp₀)
          (reliability_update_zero_le_one hW fun j _ ↦ hp j) (reliability_nonneg W hq₀)
          (reliability_update_zero_le_one hW fun j _ ↦ hq j) (hp k) (hq k)

end TauCeti.Reliability
