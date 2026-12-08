/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Dwork.ExponentDatum
import Mathlib.Tactic.NormNum.Basic
import TauCeti.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Stabilizers of the index sets of the Dwork data

The index set `B ⊆ ℤ/Nℤ` of a Dwork exponent datum records the exponents `b` of the eigenvalues
`ζ^b` of a monodromy operator, for a primitive `N`-th root of unity `ζ`. Arguments identifying
residual monodromy groups compare `B` with its images under `b ↦ αb` (raising the eigenvalues to a
power, as a Frobenius automorphism of the coefficient field does), under `b ↦ b + s` (twisting by
a Kummer character) and under `b ↦ s - b` (passing to the dual). This file shows that the two
index sets used in the switching arguments are as rigid as possible under these operations.

* *Qian's index set* `qianIndexSet N n` of rank `n > 2`, for odd `N > 3n + 30`, is stable under
  multiplication by `α` only for `α = 1`, under translation by `s` only for `s = 0`, and under no
  reflection `b ↦ s - b`. In particular it is not stable under `b ↦ -b`.
* The *self-dual index set* `selfDualIndexSet N n` is an interval of `n` consecutive residues. For
  `2 ≤ n ≤ N - 2` it is stable under multiplication by a unit `α` only for `α = ±1`, and for
  `0 < n < N` under translation by `s` only for `s = 0`. For odd `N` and even `n` it is stable
  under `b ↦ -b`, so the only reflection preserving it is `b ↦ -b`.

The hypotheses are stated as `∀ b ∈ B, f b ∈ B`, which `f(B) = B` implies; for the injective maps
(translations, reflections, multiplication by a unit) the two are equivalent, `B` being finite.

## Main results

* `TauCeti.Dwork.eq_one_of_forall_mul_mem_qianIndexSet`,
  `TauCeti.Dwork.exists_neg_notMem_qianIndexSet`: the multiplicative stabilizer of Qian's index
  set is trivial, so it is not stable under negation.
* `TauCeti.Dwork.eq_zero_of_forall_add_mem_qianIndexSet`,
  `TauCeti.Dwork.exists_sub_notMem_qianIndexSet`: no nonzero translation and no reflection
  preserves Qian's index set.
* `TauCeti.Dwork.eq_one_or_eq_neg_one_of_forall_mul_mem_selfDualIndexSet`: a unit stabilizing
  the self-dual index set is `±1`.
* `TauCeti.Dwork.eq_zero_of_forall_add_mem_selfDualIndexSet`,
  `TauCeti.Dwork.eq_zero_of_forall_sub_mem_selfDualIndexSet`: the only translation preserving the
  self-dual index set is the identity, and the only reflection is `b ↦ -b`.

## Implementation notes

Membership in both index sets is read off the representative `b.val ∈ [0, N)`
(`mem_selfDualIndexSet`, `mem_qianIndexSet`), and the representatives of sums and negatives are
computed with or without a wrap-around by `N` (`ZMod.val_add_cases`, `ZMod.val_neg_of_ne_zero`),
so that each argument ends in linear arithmetic on representatives.

For the self-dual set the argument is that of an interval `I`: there is exactly one `y ∉ I` with
`y + 1 ∈ I`, so if `αI = I` there is exactly one `x ∉ I` with `x + α ∈ I`, namely `α` times the
point just below `I`; likewise there is exactly one `x ∈ I` with `x - α ∉ I`, namely `α` times the
bottom of `I`. When the representative `d` of `α` satisfies `2 ≤ d ≤ n`, the two points just below
`I` violate the first statement; when `n ≤ d ≤ N - 2`, the top two points of `I` violate the
second.

For Qian's set, `1 ∈ B` puts `α` in `B`, and `2 ∈ B` then forces `α` into the middle interval with
`2α ∈ {1, -3}` (for `n` odd) or `2α ∈ {1, 3}` (for `n` even); then `-α ∈ B` and `4 · α(-α) = -(2α)²`
is `-1` or `-9`, which is not four times an element of `B`. Translations and reflections must
permute the isolated points of `B` (those `x ∈ B` with `x ± 1 ∉ B`), and `-3` (resp. `-6`) is the
only one.

## References

* L. Qian, *Potential automorphy for GL_n*, arXiv:2104.09761, Lemma 3.1.
* T. Barnet-Lamb, D. Geraghty, M. Harris and R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. RIMS 47 (2011), proof of Lemma 4.6.
-/

public section

namespace TauCeti.Dwork

variable {N n : ℕ}

/-- The representative of `-x` is `N - x.val` when `x` is nonzero. -/
private theorem val_neg_eq_sub [NeZero N] {x : ZMod N} (hx : x.val ≠ 0) : (-x).val = N - x.val :=
  have : NeZero x := ⟨fun h ↦ hx (by rw [h, ZMod.val_zero])⟩
  ZMod.val_neg_of_ne_zero x

/-- The representative of `-1` is `N - 1`. -/
private theorem val_neg_one_eq [Fact (1 < N)] : (-1 : ZMod N).val = N - 1 := by
  rw [val_neg_eq_sub (by rw [ZMod.val_one]; exact one_ne_zero), ZMod.val_one]

/-- An injective map sending a finite set into itself maps it onto itself. -/
private theorem exists_mem_eq_of_forall_mem {α : Type*} {B : Finset α} {f : α → α}
    (hf : Function.Injective f) (h : ∀ b ∈ B, f b ∈ B) {y : α} (hy : y ∈ B) :
    ∃ b ∈ B, f b = y :=
  ((B.finite_toSet.injOn_iff_bijOn_of_mapsTo h).1 hf.injOn).surjOn hy

/-- If multiplication by a unit `α` preserves a predicate `p`, then the points `x` with `p x` and
`¬ p (x + α * t)` are `α` times the points `y` with `p y` and `¬ p (y + t)`; so if there is at
most one point of the second kind, there is at most one of the first. -/
private theorem eq_of_not_add_mul {p : ZMod N → Prop} {α t : ZMod N} (hα : IsUnit α)
    (hp : ∀ x, p (α * x) ↔ p x)
    (huniq : ∀ y z, p y → ¬ p (y + t) → p z → ¬ p (z + t) → y = z)
    {x₁ x₂ : ZMod N} (h₁ : p x₁) (h₁' : ¬ p (x₁ + α * t)) (h₂ : p x₂)
    (h₂' : ¬ p (x₂ + α * t)) : x₁ = x₂ := by
  obtain ⟨u, rfl⟩ := hα
  have key : ∀ x, p x → ¬ p (x + u * t) → p (↑u⁻¹ * x) ∧ ¬ p (↑u⁻¹ * x + t) := fun x hx hx' ↦
    ⟨(hp _).1 (by rwa [Units.mul_inv_cancel_left]),
      fun h ↦ hx' (by simpa [mul_add] using (hp _).2 h)⟩
  obtain ⟨a₁, b₁⟩ := key x₁ h₁ h₁'
  obtain ⟨a₂, b₂⟩ := key x₂ h₂ h₂'
  simpa using congrArg ((u : ZMod N) * ·) (huniq _ _ a₁ b₁ a₂ b₂)

/-! ### The self-dual index set -/

/-- The first case of `eq_one_or_eq_neg_one_of_forall_mul_mem_selfDualIndexSet`: when the
representative of `α` lies in `[2, n]`, the two points of the complement below the bottom of the
interval both leave the complement on adding `α`, while only the point just below the interval
leaves it on adding `1`. -/
private theorem false_of_mul_mem_selfDualIndexSet_iff_of_val_le (hnN : n + 2 ≤ N) {α : ZMod N}
    (hα : IsUnit α) (hp : ∀ x, α * x ∈ selfDualIndexSet N n ↔ x ∈ selfDualIndexSet N n)
    (hd : 2 ≤ α.val) (hdn : α.val ≤ n) : False := by
  have : Fact (1 < N) := ⟨by omega⟩
  set B := selfDualIndexSet N n
  set lo := (N + 1 - n) / 2
  have hmem : ∀ x : ZMod N, x ∈ B ↔ lo ≤ x.val ∧ x.val < lo + n := fun x ↦ mem_selfDualIndexSet
  have hm1 : (-1 : ZMod N).val = N - 1 := val_neg_one_eq
  have hx₁ : ((lo - 1 : ℕ) : ZMod N).val = lo - 1 := ZMod.val_natCast_of_lt (by omega)
  have huniq : ∀ y z : ZMod N, y ∉ B → ¬ y + 1 ∉ B → z ∉ B → ¬ z + 1 ∉ B → y = z := by
    intro y z hy hy' hz hz'
    rw [not_not, hmem] at hy' hz'
    rw [hmem] at hy hz
    have := ZMod.val_add_cases y 1
    have := ZMod.val_add_cases z 1
    have := y.val_lt
    have := z.val_lt
    rw [ZMod.val_one] at *
    exact ZMod.val_injective N (by omega)
  have := eq_of_not_add_mul (p := (· ∉ B)) hα (fun x ↦ not_congr (hp x)) huniq
    (x₁ := ((lo - 1 : ℕ) : ZMod N)) (x₂ := ((lo - 1 : ℕ) : ZMod N) + -1)
    (by rw [hmem, hx₁]; omega)
    (by
      rw [mul_one, not_not, hmem]
      have := ZMod.val_add_cases ((lo - 1 : ℕ) : ZMod N) α
      omega)
    (by
      rw [hmem]
      have := ZMod.val_add_cases ((lo - 1 : ℕ) : ZMod N) (-1)
      omega)
    (by
      rw [mul_one, not_not, hmem]
      have := ZMod.val_add_cases ((lo - 1 : ℕ) : ZMod N) (-1)
      have := ZMod.val_add_cases (((lo - 1 : ℕ) : ZMod N) + -1) α
      omega)
  have := congrArg ZMod.val this
  have := ZMod.val_add_cases ((lo - 1 : ℕ) : ZMod N) (-1)
  omega

/-- The second case of `eq_one_or_eq_neg_one_of_forall_mul_mem_selfDualIndexSet`: when the
representative of `α` lies in `[n, N - 2]`, the top two points of the interval both leave it on
subtracting `α`, while only its bottom leaves it on subtracting `1`. -/
private theorem false_of_mul_mem_selfDualIndexSet_iff_of_le_val (hn : 2 ≤ n) (hnN : n + 2 ≤ N)
    {α : ZMod N} (hα : IsUnit α)
    (hp : ∀ x, α * x ∈ selfDualIndexSet N n ↔ x ∈ selfDualIndexSet N n)
    (hd : n ≤ α.val) (hdN : α.val ≤ N - 2) : False := by
  have : Fact (1 < N) := ⟨by omega⟩
  set B := selfDualIndexSet N n
  set lo := (N + 1 - n) / 2
  have hmem : ∀ x : ZMod N, x ∈ B ↔ lo ≤ x.val ∧ x.val < lo + n := fun x ↦ mem_selfDualIndexSet
  have hm1 : (-1 : ZMod N).val = N - 1 := val_neg_one_eq
  have hneg := val_neg_eq_sub (x := α) (by rw [Ne, ZMod.val_eq_zero]; exact hα.ne_zero)
  have hx₁ : ((lo + n - 1 : ℕ) : ZMod N).val = lo + n - 1 := ZMod.val_natCast_of_lt (by omega)
  have huniq : ∀ y z : ZMod N, y ∈ B → y + -1 ∉ B → z ∈ B → z + -1 ∉ B → y = z := by
    intro y z hy hy' hz hz'
    rw [hmem] at hy hy' hz hz'
    have := ZMod.val_add_cases y (-1)
    have := ZMod.val_add_cases z (-1)
    have := y.val_lt
    have := z.val_lt
    exact ZMod.val_injective N (by omega)
  have := eq_of_not_add_mul (p := (· ∈ B)) hα hp huniq
    (x₁ := ((lo + n - 1 : ℕ) : ZMod N)) (x₂ := ((lo + n - 1 : ℕ) : ZMod N) + -1)
    (by rw [hmem, hx₁]; omega)
    (by
      rw [mul_neg_one, hmem]
      have := ZMod.val_add_cases ((lo + n - 1 : ℕ) : ZMod N) (-α)
      omega)
    (by
      rw [hmem]
      have := ZMod.val_add_cases ((lo + n - 1 : ℕ) : ZMod N) (-1)
      omega)
    (by
      rw [mul_neg_one, hmem]
      have := ZMod.val_add_cases ((lo + n - 1 : ℕ) : ZMod N) (-1)
      have := ZMod.val_add_cases (((lo + n - 1 : ℕ) : ZMod N) + -1) (-α)
      omega)
  have := congrArg ZMod.val this
  have := ZMod.val_add_cases ((lo + n - 1 : ℕ) : ZMod N) (-1)
  omega

/-- **The multiplicative stabilizer of the self-dual index set.** For `2 ≤ n ≤ N - 2`, a unit `α`
of `ℤ/Nℤ` with `α · selfDualIndexSet N n ⊆ selfDualIndexSet N n` is `1` or `-1`. The bound
`n ≤ N - 2` is needed: for `n = N - 1` the set is the complement of `0`, stable under every unit;
so is `n ≥ 2`: `{4} ⊆ ℤ/8ℤ` (`n = 1`) is stable under multiplication by `3`. -/
theorem eq_one_or_eq_neg_one_of_forall_mul_mem_selfDualIndexSet (hn : 2 ≤ n) (hnN : n + 2 ≤ N)
    {α : ZMod N} (hα : IsUnit α)
    (h : ∀ b ∈ selfDualIndexSet N n, α * b ∈ selfDualIndexSet N n) : α = 1 ∨ α = -1 := by
  have : Fact (1 < N) := ⟨by omega⟩
  -- Multiplication by `α` permutes the index set, hence also its complement.
  have hp : ∀ x, α * x ∈ selfDualIndexSet N n ↔ x ∈ selfDualIndexSet N n := fun x ↦ ⟨fun hx ↦ by
    obtain ⟨b, hb, hbx⟩ := exists_mem_eq_of_forall_mem hα.mul_right_injective h hx
    rwa [← hα.mul_left_cancel hbx], h x⟩
  have hd0 : α.val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact hα.ne_zero
  have hm1 : (-1 : ZMod N).val = N - 1 := val_neg_one_eq
  by_contra hne
  rw [not_or] at hne
  have hd1 : α.val ≠ 1 := fun hd ↦ hne.1 (ZMod.val_injective N (by rw [hd, ZMod.val_one]))
  have hdN : α.val ≠ N - 1 := fun hd ↦ hne.2 (ZMod.val_injective N (by rw [hd, hm1]))
  have := α.val_lt
  rcases le_total α.val n with hd | hd
  · exact false_of_mul_mem_selfDualIndexSet_iff_of_val_le hnN hα hp (by omega) hd
  · exact false_of_mul_mem_selfDualIndexSet_iff_of_le_val hn hnN hα hp hd (by omega)

/-- **Translations of the self-dual index set.** For `0 < n < N`, a translation `b ↦ b + s` of
`ℤ/Nℤ` mapping `selfDualIndexSet N n` into itself is the identity: it must fix the top of the
interval, the only element whose successor lies outside. -/
theorem eq_zero_of_forall_add_mem_selfDualIndexSet (hn : 0 < n) (hnN : n < N) {s : ZMod N}
    (h : ∀ b ∈ selfDualIndexSet N n, b + s ∈ selfDualIndexSet N n) : s = 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  set B := selfDualIndexSet N n
  set lo := (N + 1 - n) / 2
  have hmem : ∀ x : ZMod N, x ∈ B ↔ lo ≤ x.val ∧ x.val < lo + n := fun x ↦ mem_selfDualIndexSet
  have huniq : ∀ y : ZMod N, y ∈ B → y + 1 ∉ B → y.val = lo + n - 1 := by
    intro y hy hy'
    rw [hmem] at hy hy'
    have := ZMod.val_add_cases y 1
    rw [ZMod.val_one] at this
    omega
  set t : ZMod N := ((lo + n - 1 : ℕ) : ZMod N)
  have ht : t.val = lo + n - 1 := ZMod.val_natCast_of_lt (by omega)
  have htB : t ∈ B := by rw [hmem, ht]; omega
  have ht1 : t + 1 ∉ B := by
    rw [hmem]
    have := ZMod.val_add_cases t 1
    rw [ZMod.val_one] at this
    omega
  -- `t + s` is in `B` and its successor is not, since translation by `s` maps `B` onto itself.
  have hts : t + s + 1 ∉ B := fun hts ↦ by
    obtain ⟨b, hb, hbt⟩ := exists_mem_eq_of_forall_mem (add_left_injective s) h hts
    rw [add_right_comm, add_left_inj] at hbt
    exact ht1 (hbt ▸ hb)
  have := huniq _ (h t htB) hts
  rw [← ht] at this
  simpa using ZMod.val_injective N this

/-- **Reflections of the self-dual index set.** For odd `N` and even `n` with `0 < n < N`, a
reflection `b ↦ s - b` mapping `selfDualIndexSet N n` into itself is `b ↦ -b`. Both parity
conditions are needed: `{2, 3, 4} ⊆ ℤ/7ℤ` (`n = 3`) is preserved by `b ↦ 6 - b`, and
`{3, 4} ⊆ ℤ/8ℤ` (`N = 8`) by `b ↦ 7 - b`. -/
theorem eq_zero_of_forall_sub_mem_selfDualIndexSet (hN : Odd N) (hn : Even n) (hn0 : 0 < n)
    (hnN : n < N) {s : ZMod N} (h : ∀ b ∈ selfDualIndexSet N n, s - b ∈ selfDualIndexSet N n) :
    s = 0 :=
  eq_zero_of_forall_add_mem_selfDualIndexSet hn0 hnN fun b hb ↦ by
    simpa [add_comm] using h (-b) (neg_mem_selfDualIndexSet hN hn hb)

/-! ### Qian's index set -/

/-- Membership in Qian's index set, uniformly in the parity of `n`: `-k` is the isolated element
(`k = 3` for `n` odd, `k = 6` for `n` even, when `3` is also an element) and `m` is the length of
the middle interval. -/
private theorem exists_mem_qianIndexSet_iff (hn : 2 < n) (hNn : n + 7 < N) :
    ∃ k m, ((n % 2 = 1 ∧ k = 3 ∧ m = n - 3) ∨ (n % 2 = 0 ∧ k = 6 ∧ m = n - 4)) ∧
      ∀ x : ZMod N, x ∈ qianIndexSet N n ↔ x.val = 1 ∨ x.val = 2 ∨ (k = 6 ∧ x.val = 3) ∨
        x.val = N - k ∨ ((N + 1 - m) / 2 ≤ x.val ∧ x.val < (N + 1 - m) / 2 + m) := by
  rcases Nat.mod_two_eq_zero_or_one n with hp | hp
  · refine ⟨6, n - 4, .inr ⟨hp, rfl, rfl⟩, fun x ↦ ?_⟩
    rw [mem_qianIndexSet hn hNn]
    simp [hp]
  · refine ⟨3, n - 3, .inl ⟨hp, rfl, rfl⟩, fun x ↦ ?_⟩
    rw [mem_qianIndexSet hn hNn]
    simp [hp]

section Qian

variable (hN : Odd N) (hn : 2 < n) (hNn : 3 * n + 30 < N)
include hN hn hNn

/-- The isolated point of Qian's index set: `-3` for `n` odd and `-6` for `n` even is the only
element `x` with `x + 1` and `x - 1` outside. Its double minus one, `-7` or `-13`, is also outside
the set. -/
private theorem exists_isolated_qianIndexSet :
    ∃ x₀ ∈ qianIndexSet N n, x₀ + 1 ∉ qianIndexSet N n ∧ x₀ - 1 ∉ qianIndexSet N n ∧
      x₀ + x₀ - 1 ∉ qianIndexSet N n ∧
      ∀ x ∈ qianIndexSet N n, x + 1 ∉ qianIndexSet N n → x - 1 ∉ qianIndexSet N n → x = x₀ := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hN2 := Nat.odd_iff.1 hN
  have hm1 : (-1 : ZMod N).val = N - 1 := val_neg_one_eq
  have h1 := ZMod.val_one N
  obtain ⟨k, m, hkm, hmem⟩ := exists_mem_qianIndexSet_iff (N := N) hn (by omega)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ZMod N, x₀.val = N - k :=
    ⟨_, ZMod.val_natCast_of_lt (n := N) (a := N - k) (by omega)⟩
  simp only [sub_eq_add_neg]
  refine ⟨x₀, ?_, ?_, ?_, ?_, fun x hx hx₁ hx₂ ↦ ZMod.val_injective N ?_⟩
  · rw [hmem, hx₀]
    omega
  · rw [hmem]
    have := ZMod.val_add_cases x₀ 1
    omega
  · rw [hmem]
    have := ZMod.val_add_cases x₀ (-1)
    omega
  · rw [hmem]
    have := ZMod.val_add_cases x₀ x₀
    have := ZMod.val_add_cases (x₀ + x₀) (-1)
    omega
  · -- An element of `B` other than `x₀` has a neighbour in `B`: `1`, `2` (and `3`) form a run, and
    -- the middle interval has even length.
    have e₁ := ZMod.val_add_cases x 1
    have e₂ := ZMod.val_add_cases x (-1)
    have := x.val_lt
    rw [h1] at e₁
    rw [hm1] at e₂
    rw [hx₀]
    rw [hmem] at hx₁ hx₂ hx
    generalize (x + 1).val = a at *
    generalize (x + -1).val = b at *
    -- In each case `omega` picks the disjunct of `hx₁` or `hx₂` naming the neighbour in `B`.
    rcases hx with hx | hx | hx | hx | hx
    · exact (hx₁ (by clear hx₁ hx₂; omega)).elim
    · exact (hx₂ (by clear hx₁ hx₂; omega)).elim
    · exact (hx₂ (by clear hx₁ hx₂; omega)).elim
    · exact hx
    · by_cases hv : x.val + 1 < (N + 1 - m) / 2 + m
      · exact (hx₁ (by clear hx₁ hx₂; omega)).elim
      · exact (hx₂ (by clear hx₁ hx₂; omega)).elim

/-- Four times an element of Qian's index set is neither `-1` nor `-9`. -/
private theorem four_mul_ne_of_mem_qianIndexSet {β : ZMod N} (hβ : β ∈ qianIndexSet N n) :
    β + β + (β + β) ≠ -1 ∧ β + β + (β + β) ≠ -9 := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hN2 := Nat.odd_iff.1 hN
  obtain ⟨k, m, hkm, hmem⟩ := exists_mem_qianIndexSet_iff (N := N) hn (by omega)
  have h9 : (9 : ZMod N).val = 9 := ZMod.val_ofNat_of_lt (show 9 < N by omega)
  have hm1 : (-1 : ZMod N).val = N - 1 := val_neg_one_eq
  have hm9 : (-9 : ZMod N).val = N - 9 := by rw [val_neg_eq_sub (by omega), h9]
  rw [hmem] at hβ
  have e₁ := ZMod.val_add_cases β β
  have e₂ := ZMod.val_add_cases (β + β) (β + β)
  constructor <;> intro h <;> have hv := congrArg ZMod.val h
  · rw [hm1] at hv
    omega
  · rw [hm9] at hv
    omega

/-- **The multiplicative stabilizer of Qian's index set is trivial.** For odd `N > 3n + 30` and
`n > 2`, if multiplication by `α ∈ ℤ/Nℤ` maps `qianIndexSet N n` into itself, then `α = 1`. In
particular, for a power `l^j` of a prime `l ∤ N`, `l^j · B = B` forces `l^j ≡ 1 (mod N)`. -/
theorem eq_one_of_forall_mul_mem_qianIndexSet {α : ZMod N}
    (h : ∀ b ∈ qianIndexSet N n, α * b ∈ qianIndexSet N n) : α = 1 := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hN2 := Nat.odd_iff.1 hN
  have hone := ZMod.val_one N
  have htwo : (2 : ZMod N).val = 2 := ZMod.val_ofNat_of_lt (show 2 < N by omega)
  have hthree : (3 : ZMod N).val = 3 := ZMod.val_ofNat_of_lt (show 3 < N by omega)
  obtain ⟨k, m, hkm, hmem⟩ := exists_mem_qianIndexSet_iff (N := N) hn (by omega)
  -- `α = α * 1` and `α + α = α * 2` lie in `B`.
  have hα := h 1 (by rw [hmem, hone]; omega)
  have hα2 := h 2 (by rw [hmem, htwo]; omega)
  rw [mul_one, hmem] at hα
  rw [mul_two, hmem] at hα2
  have hαα := ZMod.val_add_cases α α
  by_contra hα1
  have hα1' : α.val ≠ 1 := fun h ↦ hα1 (ZMod.val_injective N (by rw [h, hone]))
  -- Hence `α` is in the middle interval and `2α` is `1`, `-3` or `3`.
  have hγv : (α + α).val = 1 ∨ (α + α).val = N - 3 ∨ (α + α).val = 3 := by omega
  have hγ : (α + α) * (α + α) = 1 ∨ (α + α) * (α + α) = 9 := by
    rcases hγv with h' | h' | h'
    · rw [ZMod.val_injective N (show (α + α).val = (1 : ZMod N).val by rw [h', hone]), mul_one]
      exact .inl rfl
    · rw [ZMod.val_injective N (show (α + α).val = (-3 : ZMod N).val by
        rw [h', val_neg_eq_sub (by omega), hthree])]
      exact .inr (by norm_num)
    · rw [ZMod.val_injective N (show (α + α).val = (3 : ZMod N).val by rw [h', hthree])]
      exact .inr (by norm_num)
  have hα0 : α.val ≠ 0 := by omega
  -- The middle interval is stable under negation, so `α * -α` lies in `B`.
  have hβ := h (-α) (by
    rw [hmem, val_neg_eq_sub hα0]
    omega)
  -- But `4 · α(-α) = -(2α)²` is `-1` or `-9`, which is not four times an element of `B`.
  have key : (α * -α + α * -α) + (α * -α + α * -α) = -((α + α) * (α + α)) := by ring
  have h4 := four_mul_ne_of_mem_qianIndexSet hN hn hNn hβ
  rcases hγ with h' | h' <;> rw [h'] at key
  · exact h4.1 key
  · exact h4.2 key

/-- Qian's index set is not stable under `b ↦ -b`: for odd `N > 3n + 30` and `n > 2` some
element of `qianIndexSet N n` has its negative outside it. -/
theorem exists_neg_notMem_qianIndexSet : ∃ b ∈ qianIndexSet N n, -b ∉ qianIndexSet N n := by
  have : Fact (1 < N) := ⟨by omega⟩
  by_contra! h
  have h1 := congrArg ZMod.val
    (eq_one_of_forall_mul_mem_qianIndexSet hN hn hNn (α := -1) fun b hb ↦ by simpa using h b hb)
  rw [val_neg_one_eq, ZMod.val_one] at h1
  omega

/-- **Translations of Qian's index set.** For odd `N > 3n + 30` and `n > 2`, a translation
`b ↦ b + s` mapping `qianIndexSet N n` into itself is the identity: it must fix the only isolated
point of the set. -/
theorem eq_zero_of_forall_add_mem_qianIndexSet {s : ZMod N}
    (h : ∀ b ∈ qianIndexSet N n, b + s ∈ qianIndexSet N n) : s = 0 := by
  obtain ⟨x₀, hx₀, hx₁, hx₂, -, huniq⟩ := exists_isolated_qianIndexSet hN hn hNn
  -- Translation by `s` maps `B` onto itself, so it sends the isolated point to an isolated point.
  have hsurj : ∀ y ∈ qianIndexSet N n, y - s ∈ qianIndexSet N n := fun y hy ↦ by
    obtain ⟨b, hb, rfl⟩ := exists_mem_eq_of_forall_mem (add_left_injective s) h hy
    simpa using hb
  have := huniq (x₀ + s) (h x₀ hx₀)
    (fun h' ↦ hx₁ (by simpa [add_sub_right_comm] using hsurj _ h'))
    (fun h' ↦ hx₂ (by simpa [sub_right_comm] using hsurj _ h'))
  simpa using this

/-- **Reflections of Qian's index set.** For odd `N > 3n + 30` and `n > 2`, no reflection
`b ↦ s - b` maps `qianIndexSet N n` into itself. -/
theorem exists_sub_notMem_qianIndexSet (s : ZMod N) :
    ∃ b ∈ qianIndexSet N n, s - b ∉ qianIndexSet N n := by
  obtain ⟨x₀, hx₀, hx₁, hx₂, hx₃, huniq⟩ := exists_isolated_qianIndexSet hN hn hNn
  by_contra! h
  -- The reflection is an involution of `B`, so it sends the isolated point to itself.
  have hs : s - x₀ = x₀ := huniq _ (h x₀ hx₀)
    (fun h' ↦ hx₂ (by have := h _ h'; rwa [sub_add, sub_sub_cancel] at this))
    (fun h' ↦ hx₁ (by have := h _ h'; rwa [sub_sub, sub_sub_cancel] at this))
  -- Then `s - 1 = 2x₀ - 1` would lie in `B`.
  have : Fact (1 < N) := ⟨by omega⟩
  refine hx₃ ?_
  obtain ⟨k, m, -, hmem⟩ := exists_mem_qianIndexSet_iff (N := N) hn (by omega)
  have h1 := h 1 (by
    rw [hmem, ZMod.val_one]
    omega)
  rwa [sub_eq_iff_eq_add.1 hs] at h1

end Qian

end TauCeti.Dwork
