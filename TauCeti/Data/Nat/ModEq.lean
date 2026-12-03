/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Natural-number congruences

Two distinct residues `a, b < p` never differ by a multiple of `p`: if `b ≤ p * m + a`, so that
the natural subtraction does not truncate, the difference `p * m + a - b` is not divisible by `p`.
This is the arithmetic behind the uniqueness of the decomposition of an exponent as `p • μ + ν`
with `ν i < p`. Likewise, since `(p - 1) a ≡ -a` modulo `p`, two residues `a, b < p` with
`p ∣ (p - 1) a + b` are equal.

A finite set `H` of natural numbers misses some residue class modulo `p > 0` exactly when the set
of its residues `h % p` has fewer than `p` elements.

## Main results

* `Nat.not_dvd_mul_add_sub`: for distinct `a, b < p` with `b ≤ p * m + a`, `p` does not divide
  `p * m + a - b`.
* `Nat.eq_and_eq_of_mul_add_eq`, `Nat.mul_add_le_mul_add_iff_of_lt`: uniqueness and
  lexicographic order for `n * q + r` with `r < n`.
* `Nat.eq_of_dvd_sub_one_mul_add`: for residues `a, b < p`, `p ∣ (p - 1) * a + b` forces `b = a`.
* `Nat.modEq_div_two_sub_one_iff`: for even `q ≠ 0`, `d ≡ q / 2 - 1 (mod q)` if and only if
  `q ∣ 2 (d + 1)` and `q ∤ d + 1`.
* `Nat.coprime_div_two_sub_one_iff`, `Nat.coprime_div_two_sub_one_of_four_dvd`: for a positive
  even `q`, the class `q / 2 - 1` is reduced exactly when `4 ∣ q`.
* `Nat.div_two_sub_one_modEq_of_mul_dvd`: reduce that class modulo a divisor of `q / 2`.
* `Nat.modEq_sub_one_iff_dvd_add_one`: for `M > 0`, `n ≡ M - 1 (mod M)` if and only if
  `M ∣ n + 1`.
* `Nat.exists_forall_not_modEq_iff_card_image_mod_lt`: for `p > 0`, a finite set of natural
  numbers misses a residue class modulo `p` exactly when its residues modulo `p` number fewer
  than `p`.
* `TauCeti.sq_sub_one_eq_four_mul_of_mod_four_eq_three`: for `q ≡ 3 (mod 4)`, factor `q² - 1`
  with the factor `4` made explicit.
-/

public section

namespace Nat

/-- Uniqueness of quotient and remainder in `n * q + r` when `r < n`. -/
theorem eq_and_eq_of_mul_add_eq {n q₁ r₁ q₂ r₂ : ℕ}
    (hr₁ : r₁ < n) (hr₂ : r₂ < n) (heq : n * q₁ + r₁ = n * q₂ + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hn : 0 < n := (Nat.zero_le r₁).trans_lt hr₁
  have h1 := (Nat.div_mod_unique (a := n * q₂ + r₂) hn).mpr ⟨by rw [add_comm, heq], hr₁⟩
  have h2 := (Nat.div_mod_unique (a := n * q₂ + r₂) hn).mpr ⟨by rw [add_comm], hr₂⟩
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- A quotient-remainder expression `n * q₁ + r₁` (`r₁, r₂ < n`) is at most `n * q₂ + r₂` if
and only if `(q₁, r₁) ≤ (q₂, r₂)` lexicographically. -/
theorem mul_add_le_mul_add_iff_of_lt {n q₁ r₁ q₂ r₂ : ℕ}
    (hr₁ : r₁ < n) (hr₂ : r₂ < n) :
    n * q₁ + r₁ ≤ n * q₂ + r₂ ↔ q₁ < q₂ ∨ (q₁ = q₂ ∧ r₁ ≤ r₂) := by
  constructor
  · intro h
    have hq : q₁ ≤ q₂ := by
      by_contra! hlt
      have := Nat.mul_le_mul_left n (by omega : q₂ + 1 ≤ q₁)
      rw [Nat.mul_add_one] at this
      omega
    rcases hq.lt_or_eq with hlt | rfl
    · exact .inl hlt
    · exact .inr ⟨rfl, by omega⟩
  · rintro (hlt | ⟨rfl, hle⟩)
    · have := Nat.mul_le_mul_left n (by omega : q₁ + 1 ≤ q₂)
      rw [Nat.mul_add_one] at this
      omega
    · omega

/-- Two distinct residues modulo `p` do not differ by a multiple of `p`. -/
theorem not_dvd_mul_add_sub {p m a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b)
    (hle : b ≤ p * m + a) : ¬ p ∣ p * m + a - b := by
  intro h
  have h' : b ≡ p * m + a [MOD p] := (modEq_iff_dvd' hle).mpr h
  have h'' : b ≡ a [MOD p] := h'.trans (by simp [ModEq])
  exact hab (ModEq.eq_of_lt_of_lt h''.symm ha hb)

/-- Two residues `a, b < p` with `p ∣ (p - 1) * a + b` are equal, since `(p - 1) * a ≡ -a`
modulo `p`. -/
theorem eq_of_dvd_sub_one_mul_add {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : p ∣ (p - 1) * a + b) : b = a := by
  obtain ⟨q, hq⟩ := h
  have hab : p * a + b = p * q + a := by
    rw [← hq, add_right_comm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
  have := congrArg (· % p) hab
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- For an even `q ≠ 0`, `d ≡ q / 2 - 1 (mod q)` holds exactly when `q` divides `2 (d + 1)` but
not `d + 1`. -/
theorem modEq_div_two_sub_one_iff {q d : ℕ} (hq : Even q) (hq₀ : q ≠ 0) :
    d ≡ q / 2 - 1 [MOD q] ↔ q ∣ 2 * (d + 1) ∧ ¬ q ∣ d + 1 := by
  obtain ⟨m, rfl⟩ := hq
  have hm : (m + m) / 2 - 1 + 1 = m := by omega
  have hr : (d + 1) % (m + m) < m + m := Nat.mod_lt _ (by omega)
  have hn : d + 1 = (d + 1) % (m + m) + (m + m) * ((d + 1) / (m + m)) :=
    (Nat.mod_add_div _ _).symm
  generalize (d + 1) % (m + m) = r at hr hn
  generalize (d + 1) / (m + m) = k at hn
  have h₁ : m + m ∣ d + 1 ↔ r = 0 := by
    rw [hn, Nat.dvd_add_left (dvd_mul_right _ _)]
    exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h hr, fun h ↦ h ▸ dvd_zero _⟩
  have h₂ : m + m ∣ 2 * (d + 1) ↔ r = 0 ∨ r = m := by
    -- split off the multiple `(m + m) * (2 * k)` of the modulus, so that only `2 * r` is left
    rw [hn, show 2 * (r + (m + m) * k) = 2 * r + (m + m) * (2 * k) by ring,
      Nat.dvd_add_left (dvd_mul_right _ _)]
    constructor
    · rintro ⟨j, hj⟩
      have hj₂ : j < 2 := Nat.lt_of_mul_lt_mul_left (a := m + m) (by omega)
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega
    · rintro (rfl | rfl)
      exacts [dvd_zero _, ⟨1, by ring⟩]
  have h₃ : d ≡ (m + m) / 2 - 1 [MOD m + m] ↔ d + 1 ≡ m [MOD m + m] := by
    constructor
    · intro h
      simpa only [hm] using h.add_right 1
    · intro h
      exact Nat.ModEq.add_right_cancel' 1 (by rwa [hm])
  rw [h₃, h₁, h₂, Nat.ModEq, Nat.mod_eq_of_lt (by omega : m < m + m), hn,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  omega

/-- For a positive even modulus `q`, the residue `q / 2 - 1` is prime to `q` exactly when
`q` is divisible by four. -/
theorem coprime_div_two_sub_one_iff {q : ℕ} (hq : Even q) (hq₀ : q ≠ 0) :
    (q / 2 - 1).Coprime q ↔ 4 ∣ q := by
  obtain ⟨m, rfl⟩ := hq
  have hdiv : (m + m) / 2 = m := by omega
  have hpos : 1 ≤ m := by omega
  have hc : (m - 1).Coprime m := (coprime_self_sub_left hpos).2 (by simp)
  rw [hdiv, ← two_mul, coprime_mul_iff_right, and_iff_left hc, coprime_two_right, odd_iff]
  omega

/-- For a positive multiple `q` of `4`, the residue `q / 2 - 1` is prime to `q`. -/
theorem coprime_div_two_sub_one_of_four_dvd {q : ℕ} (hq₀ : q ≠ 0) (hq : 4 ∣ q) :
    (q / 2 - 1).Coprime q :=
  (coprime_div_two_sub_one_iff (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hq)) hq₀).mpr hq

/-- If `2m` divides the positive modulus `q`, its residue `q / 2 - 1` reduces to `m - 1`
modulo `m`. -/
theorem div_two_sub_one_modEq_of_mul_dvd {q m : ℕ} (hq : q ≠ 0) (hm : 2 * m ∣ q) :
    q / 2 - 1 ≡ m - 1 [MOD m] := by
  obtain ⟨k, hk⟩ := hm
  have hpos : 0 < m ∧ 0 < k := by
    simpa [hk, mul_ne_zero_iff, Nat.pos_iff_ne_zero] using hq
  have hdiv : q / 2 = m * k := by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.2.ne'
  rw [hdiv, Nat.mul_succ, Nat.add_sub_assoc hpos.1]
  simp [Nat.ModEq]

/-- Modulo `M > 0`, the residue class of `M - 1` consists of the `n` with `M ∣ n + 1`. -/
theorem modEq_sub_one_iff_dvd_add_one {n M : ℕ} (hM : 0 < M) :
    n ≡ M - 1 [MOD M] ↔ M ∣ n + 1 := by
  have hpred : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hz : M ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    have h1 := h.add_right 1
    rw [hpred] at h1
    exact h1.trans hz
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rw [hpred]
    exact h.trans hz.symm

/-- For `p > 0`, a finite set `H` misses a residue class modulo `p` exactly when its residues
modulo `p` number fewer than `p`. -/
theorem exists_forall_not_modEq_iff_card_image_mod_lt {p : ℕ} (hp : 0 < p) (H : Finset ℕ) :
    (∃ a : ℕ, ∀ h ∈ H, ¬h ≡ a [MOD p]) ↔ (H.image (· % p)).card < p := by
  have hsub : H.image (· % p) ⊆ Finset.range p := fun r hr ↦ by
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (mod_lt h hp)
  constructor
  · rintro ⟨a, ha⟩
    have hne : H.image (· % p) ≠ Finset.range p := fun heq ↦ by
      have hmem : a % p ∈ H.image (· % p) := by
        rw [heq]
        exact Finset.mem_range.2 (mod_lt a hp)
      obtain ⟨h, hh, hmod⟩ := Finset.mem_image.1 hmem
      exact ha h hh hmod
    simpa using Finset.card_lt_card (hsub.ssubset_of_ne hne)
  · intro hlt
    obtain ⟨a, ha, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa using hlt : (H.image (· % p)).card < (Finset.range p).card)
    refine ⟨a, fun h hh hmod ↦ hnot (Finset.mem_image.2 ⟨h, hh, ?_⟩)⟩
    rw [← mod_eq_of_lt (Finset.mem_range.1 ha)]
    exact hmod

end Nat

namespace TauCeti

/-- For `q ≡ 3 (mod 4)`, factor `q² - 1` with the factor `4` made explicit. -/
theorem sq_sub_one_eq_four_mul_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3) :
    q ^ 2 - 1 = (4 * (q - 1)) * ((q + 1) / 4) := by
  rw [← Nat.one_pow 2, Nat.sq_sub_sq, Nat.one_pow]
  have h4 : 4 ∣ q + 1 := by omega
  calc
    (q + 1) * (q - 1) = (4 * ((q + 1) / 4)) * (q - 1) := by
      rw [Nat.mul_div_cancel' h4]
    _ = (4 * (q - 1)) * ((q + 1) / 4) := by ring

end TauCeti
