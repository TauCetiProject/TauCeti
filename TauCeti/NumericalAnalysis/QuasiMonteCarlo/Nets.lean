/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Order.Floor.Digits

/-!
# Radical inverses, Halton and Hammersley points, nets and the van der Corput sequence

The radical inverse `φ_b(i) = ∑ₖ aₖ b^{-k-1}` of `i = ∑ₖ aₖ b^k` mirrors the base-`b` digits of
`i` at the radix point. It generates the classical low-discrepancy point sets of quasi-Monte Carlo
integration: the van der Corput sequence `φ_b(0), φ_b(1), …`, the Halton sequence, whose
coordinates are radical inverses in the bases of the first `s` primes, and the Hammersley point
set. Their equidistribution is measured by `(t, m, s)`-nets and `(t, s)`-sequences, which put the
expected number of points in every elementary box.

## Main definitions

* `TauCeti.radicalInverse b i`: the radical inverse of `i` in base `b`.
* `TauCeti.halton s i`: the `i`-th point of the `s`-dimensional Halton sequence.
* `TauCeti.hammersley s n`: the `s`-dimensional Hammersley point set with `n` points.
* `TauCeti.elementaryBox b d a`: the elementary box `∏ⱼ [aⱼ b^{-dⱼ}, (aⱼ + 1) b^{-dⱼ})` in base `b`.
* `TauCeti.IsNet b t m s P`: `P` is a `(t, m, s)`-net in base `b`.
* `TauCeti.IsTSSequence b t s x`: `x` is a `(t, s)`-sequence in base `b`.

## Main results

* `TauCeti.radicalInverse_eq_div`: `φ_b(n) = (n % b + φ_b(n / b)) / b`.
* `TauCeti.radicalInverse_mem_Ico`: `φ_b(i) ∈ [0, 1)` for `b ≥ 2`.
* `TauCeti.floor_pow_mul_radicalInverse_lt`: the index `⌊b ^ m φ_b(n)⌋` of the elementary interval
  of length `b^{-m}` containing `φ_b(n)` is less than `b ^ m`.
* `TauCeti.floor_pow_succ_mul_radicalInverse`: the digit recursion in floor form,
  `⌊b ^ (m + 1) φ_b(n)⌋ = ⌊b ^ m φ_b(n / b)⌋ + b ^ m (n % b)`.
* `TauCeti.mod_pow_eq_of_floor_pow_mul_radicalInverse_eq`: the elementary interval of length
  `b^{-m}` containing `φ_b(n)` determines `n` modulo `b ^ m`.
* `TauCeti.exists_modEq_iff_floor_pow_mul_radicalInverse_eq`: each elementary interval
  selects exactly one residue class of radical-inverse indices.
* `TauCeti.card_filter_hammersley_eq`: a closed cut on the first coordinate of Hammersley
  points selects a prefix of the Halton sequence.
* `TauCeti.mem_elementaryBox_iff_floor_eq`: a point lies in an elementary box exactly when its
  coordinates have the prescribed leading base-`b` digits.
* `TauCeti.isNet_self`: any `b ^ m` points of `[0, 1)^s` form an `(m, m, s)`-net.
* `TauCeti.isTSSequence_vanDerCorput`: the van der Corput sequence is a `(0, 1)`-sequence in
  every base `b ≥ 2`.

## References

* J. Dick, F. Y. Kuo, I. H. Sloan, *High-dimensional integration: the quasi-Monte Carlo way*,
  Acta Numerica 22 (2013), 133–288, Definitions 2.2, 2.11, 2.12 and Examples 2.3–2.5.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The radical inverse `φ_b(i) = ∑ₖ aₖ b^{-k-1}` in base `b` of `i = ∑ₖ aₖ b^k`, with the
digits `aₖ` of `Nat.digits`, least significant first. -/
def radicalInverse (b i : ℕ) : ℝ :=
  ∑ k : Fin (b.digits i).length, ((b.digits i).get k : ℝ) * ((b : ℝ)⁻¹) ^ (k.val + 1)

/-- The defining formula of the radical inverse. -/
theorem radicalInverse_def (b i : ℕ) : radicalInverse b i =
    ∑ k : Fin (b.digits i).length, ((b.digits i).get k : ℝ) * ((b : ℝ)⁻¹) ^ (k.val + 1) :=
  (rfl)

/-- The radical inverse is `b⁻¹` times the digits of `i` read in base `b⁻¹`. -/
theorem radicalInverse_eq_ofDigits (b i : ℕ) :
    radicalInverse b i = (b : ℝ)⁻¹ * Nat.ofDigits ((b : ℝ)⁻¹) (b.digits i) := by
  rw [radicalInverse]
  generalize b.digits i = L
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons a L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    rw [Nat.ofDigits, mul_add, mul_left_comm, ← ih, Finset.mul_sum]
    refine congrArg₂ _ (by ring) (Finset.sum_congr rfl fun k _ => by ring)

/-- The radical inverse of `0` is `0` in every base. -/
@[simp]
theorem radicalInverse_zero_right (b : ℕ) : radicalInverse b 0 = 0 := by
  simp [radicalInverse]

/-- The radical inverse peels off the last digit: `φ_b(n) = (n % b + φ_b(n / b)) / b`. -/
theorem radicalInverse_eq_div (b n : ℕ) :
    radicalInverse b n = ((n % b : ℕ) + radicalInverse b (n / b)) / b := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases lt_or_ge b 2 with hb | hb
  · interval_cases b
    · simp [radicalInverse]
    · simp [Nat.mod_one]
  rw [radicalInverse_eq_ofDigits, radicalInverse_eq_ofDigits, Nat.digits_def' hb hn,
    Nat.ofDigits, div_eq_inv_mul]

/-- The radical inverse is nonnegative. -/
theorem radicalInverse_nonneg (b i : ℕ) : 0 ≤ radicalInverse b i :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The radical inverse in a base `b ≥ 2` is less than `1`. -/
theorem radicalInverse_lt_one {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : radicalInverse b i < 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i.eq_zero_or_pos with rfl | hi
    · simp
    have hb' : (0 : ℝ) < b := by positivity
    have hmod : ((i % b : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast Nat.mod_lt i (by omega)
    rw [radicalInverse_eq_div, div_lt_one hb']
    linarith [ih (i / b) (Nat.div_lt_self hi (by omega))]

/-- The radical inverse in a base `b ≥ 2` lies in `[0, 1)`. -/
theorem radicalInverse_mem_Ico {b : ℕ} (hb : 2 ≤ b) (i : ℕ) : radicalInverse b i ∈ Ico 0 1 :=
  ⟨radicalInverse_nonneg b i, radicalInverse_lt_one hb i⟩

/-- The rescaled radical inverse `b ^ m φ_b(n)` is nonnegative. -/
theorem pow_mul_radicalInverse_nonneg (b m n : ℕ) : 0 ≤ (b : ℝ) ^ m * radicalInverse b n :=
  mul_nonneg (by positivity) (radicalInverse_nonneg b n)

/-- In a base `b ≥ 2`, the index `⌊b ^ m φ_b(n)⌋` of the elementary interval of length `b^{-m}`
that contains `φ_b(n)` is less than `b ^ m`. -/
theorem floor_pow_mul_radicalInverse_lt {b : ℕ} (hb : 2 ≤ b) (m n : ℕ) :
    ⌊(b : ℝ) ^ m * radicalInverse b n⌋₊ < b ^ m := by
  rw [Nat.floor_lt (pow_mul_radicalInverse_nonneg b m n)]
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) (radicalInverse_lt_one hb n)

/-- The digit recursion in floor form: in a base `b ≥ 1`, the index of the elementary interval of
length `b^{-(m+1)}` containing `φ_b(n)` is `⌊b ^ m φ_b(n / b)⌋ + b ^ m (n % b)`. -/
theorem floor_pow_succ_mul_radicalInverse {b : ℕ} (hb : 0 < b) (m n : ℕ) :
    ⌊(b : ℝ) ^ (m + 1) * radicalInverse b n⌋₊ =
      ⌊(b : ℝ) ^ m * radicalInverse b (n / b)⌋₊ + b ^ m * (n % b) := by
  have : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Nat.floor_add_natCast (pow_mul_radicalInverse_nonneg b m (n / b))]
  congr 1
  rw [radicalInverse_eq_div b n]
  push_cast
  field_simp
  ring

/-- In a base `b ≥ 1`, the elementary interval `[a b^{-m}, (a + 1) b^{-m})` that contains
`φ_b(n)` determines `n` modulo `b ^ m`. -/
theorem mod_pow_eq_of_floor_pow_mul_radicalInverse_eq {b : ℕ} (hb : 0 < b) {m n n' : ℕ}
    (h : ⌊(b : ℝ) ^ m * radicalInverse b n⌋₊ = ⌊(b : ℝ) ^ m * radicalInverse b n'⌋₊) :
    n % b ^ m = n' % b ^ m := by
  -- In base `1` every number is `0` modulo `1 ^ m = 1`.
  rcases Nat.lt_or_ge b 2 with hb1 | hb
  · obtain rfl : b = 1 := by omega
    simp [Nat.mod_one]
  induction m generalizing n n' with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [floor_pow_succ_mul_radicalInverse (by omega), floor_pow_succ_mul_radicalInverse (by omega)]
      at h
    have hq : n % b = n' % b := by
      have := congrArg (· / b ^ m) h
      simpa [Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < b) m),
        Nat.div_eq_of_lt (floor_pow_mul_radicalInverse_lt hb m _)] using this
    rw [hq, Nat.add_right_cancel_iff] at h
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, hq, ih h]

/-- An elementary interval of depth `d` picks out a single residue class of indices of
the radical inverse modulo `b ^ d`. -/
theorem exists_modEq_iff_floor_pow_mul_radicalInverse_eq {b : ℕ} (hb : 2 ≤ b) {d a : ℕ}
    (ha : a < b ^ d) :
    ∃ r : ℕ, ∀ i : ℕ, i ≡ r [MOD b ^ d] ↔ ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a := by
  let f : ℕ → Fin (b ^ d) := fun i ↦
    ⟨⌊(b : ℝ) ^ d * radicalInverse b i⌋₊, floor_pow_mul_radicalInverse_lt hb d i⟩
  have hmod {i j : ℕ} (h : f i = f j) : i ≡ j [MOD b ^ d] :=
    mod_pow_eq_of_floor_pow_mul_radicalInverse_eq (by omega : 0 < b) (congrArg Fin.val h)
  have hinj : Function.Injective (fun i : Fin (b ^ d) ↦ f i) := by
    intro i j hij
    exact Fin.ext ((hmod hij).eq_of_lt_of_lt i.isLt j.isLt)
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨r, hr⟩ := hsurj ⟨a, ha⟩
  refine ⟨r, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hsurj (f i)
  dsimp only at hr hj
  have hji := hmod hj
  have heq : f i = f r ↔ ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a := by
    rw [hr, Fin.ext_iff]
  rw [← heq]
  refine ⟨fun h ↦ ?_, hmod⟩
  have hjr : j = r := Fin.ext ((hji.trans h).eq_of_lt_of_lt j.isLt r.isLt)
  rw [← hjr, hj]

/-- For coprime `q` and `b`, imposing a depth-`d` digit condition on indices in one
residue class modulo `q` selects one residue class modulo `q * b ^ d`. -/
theorem exists_modEq_iff_modEq_and_floor_pow_mul_radicalInverse_eq {b q d a : ℕ}
    (hb : 2 ≤ b) (hc : q.Coprime b) (ha : a < b ^ d) (r : ℕ) :
    ∃ u : ℕ, ∀ i : ℕ, i ≡ u [MOD q * b ^ d] ↔
      i ≡ r [MOD q] ∧ ⌊(b : ℝ) ^ d * radicalInverse b i⌋₊ = a := by
  obtain ⟨v, hv⟩ := exists_modEq_iff_floor_pow_mul_radicalInverse_eq hb ha
  obtain ⟨u, huq, hub⟩ := Nat.chineseRemainder (hc.pow_right d) r v
  refine ⟨u, fun i ↦ ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right d), ← hv]
  exact and_congr ⟨fun h ↦ h.trans huq, fun h ↦ h.trans huq.symm⟩
    ⟨fun h ↦ h.trans hub, fun h ↦ h.trans hub.symm⟩

/-- The Halton sequence in `s` dimensions: the `j`-th coordinate of its `i`-th point is the
radical inverse of `i` in the base of the `j`-th prime (counted from `0`, so `2, 3, 5, …`). -/
def halton (s i : ℕ) : Fin s → ℝ :=
  fun j ↦ radicalInverse (Nat.nth Nat.Prime j) i

/-- The coordinates of a Halton point. -/
@[simp]
theorem halton_apply (s i : ℕ) (j : Fin s) :
    halton s i j = radicalInverse (Nat.nth Nat.Prime j) i :=
  (rfl)

/-- The points of the Halton sequence lie in `[0, 1)^s`. -/
theorem halton_mem_Ico (s i : ℕ) (j : Fin s) : halton s i j ∈ Ico 0 1 :=
  radicalInverse_mem_Ico (Nat.prime_nth_prime j).two_le i

/-- The Hammersley point set with `n` points in `s` dimensions: the `i`-th point has first
coordinate `i / n` and, in coordinate `j ≥ 1`, the radical inverse of `i` in the base of the
`(j - 1)`-th prime. -/
def hammersley (s n : ℕ) : Fin n → Fin s → ℝ :=
  fun i j ↦ if j.val = 0 then (i : ℝ) / n else radicalInverse (Nat.nth Nat.Prime (j.val - 1)) i

/-- The first coordinate of the `i`-th Hammersley point is `i / n`. -/
@[simp]
theorem hammersley_apply_of_val_eq_zero {s n : ℕ} (i : Fin n) {j : Fin s} (hj : j.val = 0) :
    hammersley s n i j = (i : ℝ) / n := by
  simp [hammersley, hj]

/-- Coordinate `j ≥ 1` of the `i`-th Hammersley point is the radical inverse of `i` in the base
of the `(j - 1)`-th prime. -/
@[simp]
theorem hammersley_apply_of_val_ne_zero {s n : ℕ} (i : Fin n) {j : Fin s} (hj : j.val ≠ 0) :
    hammersley s n i j = radicalInverse (Nat.nth Nat.Prime (j.val - 1)) i := by
  simp [hammersley, hj]

/-- The Hammersley points lie in `[0, 1)^s`. -/
theorem hammersley_mem_Ico (s n : ℕ) (i : Fin n) (j : Fin s) : hammersley s n i j ∈ Ico 0 1 := by
  by_cases hj : j.val = 0
  · rw [hammersley_apply_of_val_eq_zero i hj]
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast i.isLt)⟩
  · rw [hammersley_apply_of_val_ne_zero i hj]
    exact radicalInverse_mem_Ico (Nat.prime_nth_prime _).two_le i

open Classical Finset in
/-- A closed cut on the first Hammersley coordinate selects a prefix of the Halton
sequence. The endpoint `1` selects the whole sample. -/
theorem card_filter_hammersley_eq {s : ℕ} {x : Fin (s + 1) → ℝ}
    (hx : 0 ≤ x 0) (n : ℕ) :
    #{i | hammersley (s + 1) n i ∈ Set.Icc 0 x} =
      #{i ∈ Finset.range (min n (⌊x 0 * n⌋₊ + 1)) | halton s i ∈ Set.Icc 0 (fun j ↦ x j.succ)} := by
  have hiff (i : Fin n) : hammersley (s + 1) n i ∈ Set.Icc 0 x ↔
      (i : ℕ) ∈ Finset.range (min n (⌊x 0 * n⌋₊ + 1)) ∧
        halton s i ∈ Set.Icc 0 (fun j ↦ x j.succ) := by
    have h0 : 0 ≤ hammersley (s + 1) n i := fun j ↦ (hammersley_mem_Ico _ _ i j).1
    have h0' : 0 ≤ halton s i := fun j ↦ (halton_mem_Ico _ _ j).1
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
    have hfirst : (i : ℕ) ∈ Finset.range (min n (⌊x 0 * n⌋₊ + 1)) ↔
        hammersley (s + 1) n i 0 ≤ x 0 := by
      rw [hammersley_apply_of_val_eq_zero i rfl]
      simp [lt_min_iff, i.isLt, Nat.le_floor_iff (mul_nonneg hx hn.le),
        div_le_iff₀ hn]
    simp only [Set.mem_Icc, h0, h0', true_and, hfirst]
    simp [Pi.le_def, Fin.forall_fin_succ]
  refine card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · simpa only [mem_filter, Finset.mem_univ, true_and] using fun i ↦ (hiff i).mp
  · intro i hi
    have hi' := mem_filter.mp hi
    have hin := (lt_min_iff.mp (Finset.mem_range.mp hi'.1)).1
    exact ⟨⟨i, hin⟩, mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr hi'⟩, rfl⟩

/-- The elementary box `∏ⱼ [aⱼ b^{-dⱼ}, (aⱼ + 1) b^{-dⱼ})` in base `b` with depths `d` and
indices `a`. -/
def elementaryBox {s : ℕ} (b : ℕ) (d a : Fin s → ℕ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun j ↦ Ico ((a j : ℝ) / (b : ℝ) ^ d j) (((a j : ℝ) + 1) / (b : ℝ) ^ d j)

/-- The defining product of intervals of an elementary box. -/
theorem elementaryBox_def {s : ℕ} (b : ℕ) (d a : Fin s → ℕ) : elementaryBox b d a =
    Set.pi Set.univ fun j ↦ Ico ((a j : ℝ) / (b : ℝ) ^ d j) (((a j : ℝ) + 1) / (b : ℝ) ^ d j) :=
  (rfl)

/-- A point lies in an elementary box when each coordinate lies in the corresponding interval. -/
@[simp]
theorem mem_elementaryBox {s b : ℕ} {d a : Fin s → ℕ} {y : Fin s → ℝ} :
    y ∈ elementaryBox b d a ↔
      ∀ j, y j ∈ Ico ((a j : ℝ) / (b : ℝ) ^ d j) (((a j : ℝ) + 1) / (b : ℝ) ^ d j) :=
  Set.mem_univ_pi

/-- In a base `b ≥ 1`, a point lies in the elementary box with depths `d` and indices `a` exactly
when each coordinate `yⱼ` is nonnegative and has first `dⱼ` base-`b` digits `⌊b^{dⱼ} yⱼ⌋₊ = aⱼ`. -/
theorem mem_elementaryBox_iff_floor_eq {s b : ℕ} (hb : 0 < b) {d a : Fin s → ℕ}
    {y : Fin s → ℝ} :
    y ∈ elementaryBox b d a ↔ ∀ j, 0 ≤ y j ∧ ⌊(b : ℝ) ^ d j * y j⌋₊ = a j := by
  refine mem_elementaryBox.trans (forall_congr' fun j ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · have hy : 0 ≤ y j := le_trans (by positivity) h.1
    exact ⟨hy, (floor_pow_mul_eq_iff_mem_Ico hy hb.ne' _ _).2 h⟩
  · exact (floor_pow_mul_eq_iff_mem_Ico h.1 hb.ne' _ _).1 h.2

instance {s b : ℕ} (d a : Fin s → ℕ) : DecidablePred (· ∈ elementaryBox b d a) :=
  fun _ ↦ decidable_of_iff _ mem_elementaryBox.symm

/-- A `(t, m, s)`-net in base `b`: `b ^ m` points of `[0, 1)^s` such that every elementary box
`∏ⱼ [aⱼ b^{-dⱼ}, (aⱼ + 1) b^{-dⱼ})` with `∑ⱼ dⱼ = m - t` contains exactly `b ^ t` of them,
counted with multiplicity. -/
def IsNet (b t m s : ℕ) (P : Fin (b ^ m) → Fin s → ℝ) : Prop :=
  t ≤ m ∧ (∀ i j, P i j ∈ Ico (0 : ℝ) 1) ∧
    ∀ d : Fin s → ℕ, ∑ j, d j = m - t → ∀ a : Fin s → ℕ, (∀ j, a j < b ^ d j) →
      (Finset.univ.filter fun i ↦ P i ∈ elementaryBox b d a).card = b ^ t

/-- The defining property of a `(t, m, s)`-net. -/
theorem isNet_iff {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ} :
    IsNet b t m s P ↔ t ≤ m ∧ (∀ i j, P i j ∈ Ico (0 : ℝ) 1) ∧
      ∀ d : Fin s → ℕ, ∑ j, d j = m - t → ∀ a : Fin s → ℕ, (∀ j, a j < b ^ d j) →
        (Finset.univ.filter fun i ↦ P i ∈ elementaryBox b d a).card = b ^ t :=
  (Iff.rfl)

/-- Any `b ^ m` points of `[0, 1)^s` form an `(m, m, s)`-net in base `b`: the only elementary
box of volume `1` is the cube. -/
theorem isNet_self {b m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ} (hP : ∀ i j, P i j ∈ Ico 0 1) :
    IsNet b m m s P := by
  refine isNet_iff.mpr ⟨le_rfl, hP, fun d hd a ha => ?_⟩
  have hd0 (j : Fin s) : d j = 0 := by
    rw [Nat.sub_self, Finset.sum_eq_zero_iff] at hd
    exact hd j (Finset.mem_univ j)
  have ha0 (j : Fin s) : a j = 0 := by simpa [hd0 j] using ha j
  simp [hd0, ha0, hP]

/-- A `(t, m, s)`-net in base `b ≥ 1` is a `(u, m, s)`-net for every `t ≤ u ≤ m`: an elementary
box of volume `b^{u-m}` is the union of `b ^ (u - t)` elementary boxes of volume `b^{t-m}`, each
containing `b ^ t` of the points. -/
theorem IsNet.mono {b t u m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ} (hb : 0 < b)
    (hP : IsNet b t m s P) (htu : t ≤ u) (hum : u ≤ m) : IsNet b u m s P := by
  induction u, htu using Nat.le_induction with
  | base => exact hP
  | succ u _ ih =>
    obtain ⟨-, hP01, hcount⟩ := ih (by omega)
    refine isNet_iff.mpr ⟨hum, hP01, fun d hd a ha => ?_⟩
    have hfl (i : Fin (b ^ m)) (j : Fin s) (e c : ℕ) :
        P i j ∈ Ico ((c : ℝ) / (b : ℝ) ^ e) (((c : ℝ) + 1) / (b : ℝ) ^ e) ↔
          ⌊(b : ℝ) ^ e * P i j⌋₊ = c :=
      (floor_pow_mul_eq_iff_mem_Ico (hP01 i j).1 hb.ne' e c).symm
    simp only [mem_elementaryBox, hfl] at hcount ⊢
    cases s with
    | zero =>
      have hm : m = u + 1 := by simp only [Finset.univ_eq_empty, Finset.sum_empty] at hd; omega
      simp [hm]
    | succ s =>
      -- Split the box along the next base-`b` digit `c` of coordinate `0`: the subbox with depths
      -- `d'` and indices `a' c` has volume `b^{t-m}`.
      set d' : Fin (s + 1) → ℕ := Fin.cons (d 0 + 1) (Fin.tail d)
      set a' : ℕ → Fin (s + 1) → ℕ := fun c ↦ Fin.cons (b * a 0 + c) (Fin.tail a)
      have hd' : ∑ j, d' j = m - u := by
        simp only [d', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail] at hd ⊢
        omega
      have ha' (c : ℕ) (hc : c < b) (j : Fin (s + 1)) : a' c j < b ^ d' j := by
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp only [a', d', Fin.cons_zero, pow_succ']
          calc b * a 0 + c < b * (a 0 + 1) := by rw [mul_add, mul_one]; omega
            _ ≤ b * b ^ d 0 := Nat.mul_le_mul_left b (ha 0)
        · simpa [a', d', Fin.tail] using ha j.succ
      rw [Finset.card_eq_sum_card_fiberwise (f := fun i ↦ ⌊(b : ℝ) ^ (d 0 + 1) * P i 0⌋₊ % b)
        (t := Finset.range b) fun i _ ↦ Finset.mem_range.2 (Nat.mod_lt _ hb)]
      rw [Finset.sum_congr rfl fun c hc ↦ ?_, Finset.sum_const, Finset.card_range, smul_eq_mul,
        pow_succ']
      rw [← hcount d' hd' (a' c) (ha' c (Finset.mem_range.1 hc)), Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun i _ ↦ ?_
      simp only [Fin.forall_fin_succ, d', a', Fin.cons_zero, Fin.cons_succ, Fin.tail,
        floor_pow_mul_eq_floor_pow_succ_mul_div (P i 0) hb.ne' (d 0)]
      rw [and_right_comm, Nat.div_mod_unique hb]
      simp [Finset.mem_range.1 hc, add_comm c, eq_comm]

/-- A `(t, s)`-sequence in base `b`: a sequence in `[0, 1)^s` each of whose blocks
`x (ℓ b ^ m), …, x ((ℓ + 1) b ^ m - 1)` with `m > t` is a `(t, m, s)`-net in base `b`. -/
def IsTSSequence (b t s : ℕ) (x : ℕ → Fin s → ℝ) : Prop :=
  (∀ i j, x i j ∈ Ico (0 : ℝ) 1) ∧
    ∀ m, t < m → ∀ ℓ : ℕ, IsNet b t m s (fun i ↦ x (ℓ * b ^ m + i))

/-- The defining property of a `(t, s)`-sequence. -/
theorem isTSSequence_iff {b t s : ℕ} {x : ℕ → Fin s → ℝ} :
    IsTSSequence b t s x ↔ (∀ i j, x i j ∈ Ico (0 : ℝ) 1) ∧
      ∀ m, t < m → ∀ ℓ : ℕ, IsNet b t m s (fun i ↦ x (ℓ * b ^ m + i)) :=
  (Iff.rfl)

/-- **The van der Corput sequence** `φ_b(0), φ_b(1), …` is a `(0, 1)`-sequence in every base
`b ≥ 2`: each block of `b ^ m` consecutive indices starting at a multiple of `b ^ m` puts exactly
one point in each interval `[a b^{-m}, (a + 1) b^{-m})`. -/
theorem isTSSequence_vanDerCorput {b : ℕ} (hb : 2 ≤ b) :
    IsTSSequence b 0 1 (fun i _ ↦ radicalInverse b i) := by
  refine isTSSequence_iff.mpr ⟨fun i _ => radicalInverse_mem_Ico hb i, fun m _ ℓ =>
    isNet_iff.mpr ⟨Nat.zero_le m, fun i _ => radicalInverse_mem_Ico hb _, fun d hd a ha => ?_⟩⟩
  simp only [Fin.sum_univ_one, Nat.sub_zero] at hd
  simp only [mem_elementaryBox, Fin.forall_fin_one, hd] at ha ⊢
  -- The index of the elementary interval of length `b^{-m}` that contains a point.
  let f : Fin (b ^ m) → Fin (b ^ m) := fun i =>
    ⟨⌊(b : ℝ) ^ m * radicalInverse b (ℓ * b ^ m + i)⌋₊, floor_pow_mul_radicalInverse_lt hb m _⟩
  have f_val (i : Fin (b ^ m)) :
      (f i).val = ⌊(b : ℝ) ^ m * radicalInverse b (ℓ * b ^ m + i)⌋₊ := rfl
  have hf : Function.Injective f := fun i j hij => by
    have := mod_pow_eq_of_floor_pow_mul_radicalInverse_eq (by omega : 0 < b)
      (by simpa only [f_val] using Fin.val_eq_of_eq hij)
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Fin.ext_iff,
      Nat.add_comm] using this
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hmem (i : Fin (b ^ m)) : radicalInverse b (ℓ * b ^ m + i) ∈
      Ico ((a 0 : ℝ) / (b : ℝ) ^ m) (((a 0 : ℝ) + 1) / (b : ℝ) ^ m) ↔ e i = ⟨a 0, ha⟩ := by
    simp only [e, Fin.ext_iff, Equiv.ofBijective_apply, f_val,
      floor_pow_mul_eq_iff_mem_Ico (radicalInverse_nonneg _ _) (by omega : b ≠ 0)]
  simp only [hmem]
  rw [pow_zero, Finset.card_eq_one]
  exact ⟨e.symm ⟨a 0, ha⟩, by ext i; simp [Equiv.eq_symm_apply]⟩

end TauCeti
