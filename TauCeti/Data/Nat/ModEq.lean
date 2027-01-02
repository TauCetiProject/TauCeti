/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Ring

/-!
# Natural-number congruences

Two residues `a, b < p` differ by a multiple of `p` only if they are equal: if `b ≤ p * m + a`,
so that the natural subtraction does not truncate, `p` divides `p * m + a - b` exactly when
`a = b`. This is the arithmetic behind the uniqueness of the decomposition of an exponent as
`p • μ + ν` with `ν i < p`. Likewise, since `(p - 1) a ≡ -a` modulo `p`, two residues `a, b < p`
satisfy `p ∣ (p - 1) a + b` exactly when they are equal.

A finite set `H` of natural numbers misses some residue class modulo `p > 0` exactly when the set
of its residues `h % p` has fewer than `p` elements.

## Main results

* `Nat.dvd_mul_add_sub_iff_eq`: for `a, b < p` with `b ≤ p * m + a`, `p` divides
  `p * m + a - b` if and only if `a = b`.
* `Nat.mul_add_eq_mul_add_iff_of_lt`, `Nat.mul_add_le_mul_add_iff_of_lt`: uniqueness and
  lexicographic order for `n * q + r` with `r < n`.
* `Nat.mul_add_mul_eq_mul_add_mul_iff_of_coprime`: for `d` prime to `n` and `k, l < n`,
  `n * a + k * d = n * b + l * d` if and only if `a = b` and `k = l`.
* `Nat.dvd_sub_one_mul_add_iff_eq`: for residues `a, b < p`, `p ∣ (p - 1) * a + b` if and only if
  `b = a`.
* `Nat.modEq_div_two_sub_one_iff`: for even `q ≠ 0`, `d ≡ q / 2 - 1 (mod q)` if and only if
  `q ∣ 2 (d + 1)` and `q ∤ d + 1`.
* `Nat.coprime_div_two_sub_one_iff`, `Nat.coprime_div_two_sub_one_of_four_dvd`: for a positive
  even `q`, the class `q / 2 - 1` is reduced exactly when `4 ∣ q`.
* `Nat.modEq_sub_one_iff_dvd_add_one`: for `M > 0`, `n ≡ M - 1 (mod M)` if and only if
  `M ∣ n + 1`.
* `Nat.eq_and_eq_of_modEq_of_add_modEq`: for `j < gcd(r, r')` and `k < lcm(r, r')`, the residue
  pairs `(k mod r, (k + j) mod r')` are pairwise distinct.
* `Nat.bijective_mul_add_mod`: for `0 < l`, `(i, j) ↦ (m * j + i) % l` is a bijection from
  `Fin (gcd m l) × Fin (l / gcd m l)` to `Fin l`: two such values agree modulo `gcd (m, l)` only
  if the `i` agree, and then `m * j ≡ m * j' [MOD l]` forces `j = j'`.
* `Nat.not_dvd_sub_one_of_dvd_add_one`: a number `t > 2` dividing `q + 1` does not divide
  `q - 1`.
* `Nat.not_dvd_of_modEq_one`: if `q ≠ 1` and `q ≡ 1 (mod n)`, then `q` does not divide `n`.
* `Nat.sub_one_modEq_sub_one_iff_dvd`: for positive `n` and `m`, `n - 1 ≡ m - 1 (mod m)` if and
  only if `m ∣ n`; this reduces the class `q / 2 - 1` modulo a divisor of `q / 2`.
* `Nat.exists_forall_not_modEq_iff_card_image_mod_lt`: for `p > 0`, a finite set of natural
  numbers misses a residue class modulo `p` exactly when its residues modulo `p` number fewer
  than `p`.
* `Set.Finite.encard_biUnion_natModEq_le`: if a union of residue classes is a finite set, it has
  at most as many elements as representative-modulus pairs indexing it.
* `Nat.existsUnique_lt_add_modEq`: for `d ≠ 0`, each `j` has exactly one shift `s < d` with
  `j + s ≡ m (mod d)`; so every block of `d` consecutive numbers meets each residue class once.
* `Nat.pow_mod_four_eq_one_iff_even`: for `p ≡ 3 (mod 4)`, `p ^ f ≡ 1 (mod 4)` if and only if `f`
  is even.
* `TauCeti.sq_sub_one_eq_four_mul_of_mod_four_eq_three`: for `q ≡ 3 (mod 4)`, factor `q² - 1`
  with the factor `4` made explicit.
-/

public section

namespace Nat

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

/-- Uniqueness of quotient and remainder: `n * q₁ + r₁ = n * q₂ + r₂` with `r₁, r₂ < n` holds
exactly when `q₁ = q₂` and `r₁ = r₂`. -/
theorem mul_add_eq_mul_add_iff_of_lt {n q₁ r₁ q₂ r₂ : ℕ}
    (hr₁ : r₁ < n) (hr₂ : r₂ < n) :
    n * q₁ + r₁ = n * q₂ + r₂ ↔ q₁ = q₂ ∧ r₁ = r₂ := by
  rw [le_antisymm_iff, mul_add_le_mul_add_iff_of_lt hr₁ hr₂, mul_add_le_mul_add_iff_of_lt hr₂ hr₁]
  omega

/-- Weighted sums `n * a + k * d` with `d` prime to `n` and `k < n` are pairwise distinct:
`n * a + k * d = n * b + l * d` with `k, l < n` holds exactly when `a = b` and `k = l`. -/
theorem mul_add_mul_eq_mul_add_mul_iff_of_coprime {n d a b k l : ℕ} (hcop : n.Coprime d)
    (hk : k < n) (hl : l < n) : n * a + k * d = n * b + l * d ↔ a = b ∧ k = l := by
  refine ⟨fun h ↦ ?_, fun ⟨hab, hkl⟩ ↦ hab ▸ hkl ▸ rfl⟩
  -- modulo `n` the multiples of `n` vanish, and `d` is invertible
  have hmod : k * d ≡ l * d [MOD n] := by
    simpa [Nat.ModEq, Nat.mul_add_mod] using congrArg (· % n) h
  obtain rfl := (hmod.cancel_right_of_coprime hcop).eq_of_lt_of_lt hk hl
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h), rfl⟩

/-- Two residues `a, b < p` differ by a multiple of `p` only if they are equal: when
`b ≤ p * m + a`, `p` divides `p * m + a - b` if and only if `a = b`. -/
theorem dvd_mul_add_sub_iff_eq {p m a b : ℕ} (ha : a < p) (hb : b < p)
    (hle : b ≤ p * m + a) : p ∣ p * m + a - b ↔ a = b := by
  rw [← modEq_iff_dvd' hle, ModEq, mul_add_mod_self_left, mod_eq_of_lt ha, mod_eq_of_lt hb,
    eq_comm]

/-- Two residues `a, b < p` satisfy `p ∣ (p - 1) * a + b` if and only if they are equal, since
`(p - 1) * a ≡ -a` modulo `p`. -/
theorem dvd_sub_one_mul_add_iff_eq {p a b : ℕ} (ha : a < p) (hb : b < p) :
    p ∣ (p - 1) * a + b ↔ b = a := by
  have hle : a ≤ p * a := Nat.le_mul_of_pos_left a (by omega)
  rw [Nat.sub_one_mul, show p * a - a + b = p * a + b - a by omega,
    dvd_mul_add_sub_iff_eq hb ha (by omega)]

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

/-- A number `t > 2` dividing `q + 1` does not divide `q - 1`: it would divide their
difference, which is `2` (or `1` when `q = 0`). -/
theorem not_dvd_sub_one_of_dvd_add_one {t q : ℕ} (ht : 2 < t) (htq : t ∣ q + 1) :
    ¬ t ∣ q - 1 := fun h ↦ by
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub htq h)
  omega

/-- If `q ≠ 1` and `q ≡ 1 (mod n)`, then `q` does not divide the modulus `n`. -/
theorem not_dvd_of_modEq_one {q n : ℕ} (hq : q ≠ 1) (h : q ≡ 1 [MOD n]) : ¬ q ∣ n :=
  fun hdvd ↦ hq (Coprime.eq_one_of_dvd (h.gcd_eq.trans (gcd_one_left n)) hdvd)

/-- For positive `n` and `m`, `n - 1 ≡ m - 1 (mod m)` holds exactly when `m ∣ n`. -/
theorem sub_one_modEq_sub_one_iff_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    n - 1 ≡ m - 1 [MOD m] ↔ m ∣ n := by
  rw [modEq_sub_one_iff_dvd_add_one (pos_of_ne_zero hm),
    Nat.sub_add_cancel (one_le_iff_ne_zero.2 hn)]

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

/-- Let `g = gcd(r, r')` and `m = lcm(r, r')`. For `j, j' < g` and `k, k' < m`, if
`k ≡ k' (mod r)` and `k + j ≡ k' + j' (mod r')` then `j = j'` and `k = k'`. So the `g * m = r * r'`
pairs `(k mod r, (k + j) mod r')` are pairwise distinct, and hence exhaust all pairs of residues. -/
theorem eq_and_eq_of_modEq_of_add_modEq {r r' j j' k k' : ℕ} (hj : j < r.gcd r')
    (hj' : j' < r.gcd r') (hk : k < r.lcm r') (hk' : k' < r.lcm r') (h : k ≡ k' [MOD r])
    (h' : k + j ≡ k' + j' [MOD r']) : j = j' ∧ k = k' := by
  have hjj' : j = j' := ((h.of_dvd (gcd_dvd_left r r')).add_left_cancel
    (h'.of_dvd (gcd_dvd_right r r'))).eq_of_lt_of_lt hj hj'
  subst hjj'
  exact ⟨rfl, (modEq_and_modEq_iff_modEq_lcm.1 ⟨h, h'.add_right_cancel' j⟩).eq_of_lt_of_lt hk hk'⟩

/-- For `0 < l`, the pairs `(i, j)` with `i < gcd(m, l)` and `j < l / gcd(m, l)` are in bijection
with the residues modulo `l` through `(i, j) ↦ (m * j + i) mod l`. -/
theorem bijective_mul_add_mod {m l : ℕ} (hl : 0 < l) :
    Function.Bijective fun p : Fin (m.gcd l) × Fin (l / m.gcd l) ↦
      (⟨(m * p.2.val + p.1.val) % l, Nat.mod_lt _ hl⟩ : Fin l) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h : m * j + i ≡ m * j' + i' [MOD l] := congrArg Fin.val h
    have hd : m * j + i ≡ m * j' + i' [MOD m.gcd l] := h.of_dvd (Nat.gcd_dvd_right m l)
    have hm (n : ℕ) : m * n ≡ 0 [MOD m.gcd l] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left m l) n)
    have hi : (i : ℕ) = i' :=
      Nat.ModEq.eq_of_lt_of_lt (((hm j).trans (hm j').symm).add_left_cancel hd) i.isLt i'.isLt
    rw [hi] at h
    have hj := (Nat.ModEq.add_right_cancel' _ h).cancel_left_div_gcd hl
    rw [Nat.gcd_comm] at hj
    exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.ModEq.eq_of_lt_of_lt hj j.isLt j'.isLt))
  · simp [Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)]

/-- For `d ≠ 0`, each `j` has exactly one shift `s < d` with `j + s ≡ m [MOD d]`: the block
`j, j + 1, …, j + d - 1` meets the residue class of `m` exactly once. -/
theorem existsUnique_lt_add_modEq {d : ℕ} (hd : d ≠ 0) (j m : ℕ) :
    ∃! s, s < d ∧ j + s ≡ m [MOD d] := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hsum : j + (m + d - j % d) = d * (j / d) + (m + d) := by
    have := Nat.div_add_mod j d
    have := Nat.mod_lt j hdpos
    omega
  have hmod : j + (m + d - j % d) % d ≡ m [MOD d] :=
    calc j + (m + d - j % d) % d ≡ j + (m + d - j % d) [MOD d] :=
          (Nat.mod_modEq _ d).add_left j
      _ = d * (j / d) + (m + d) := hsum
      _ ≡ m [MOD d] := by simp [Nat.ModEq, Nat.add_mod_right]
  exact ⟨_, ⟨Nat.mod_lt _ hdpos, hmod⟩, fun s' ⟨hs', h'⟩ ↦ Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.add_left_cancel' j (h'.trans hmod.symm)) hs' (Nat.mod_lt _ hdpos)⟩

/-- For `p ≡ 3 (mod 4)`, `p ^ f ≡ 1 (mod 4)` holds exactly when `f` is even. -/
theorem pow_mod_four_eq_one_iff_even {p f : ℕ} (hp : p % 4 = 3) : p ^ f % 4 = 1 ↔ Even f := by
  rw [Nat.pow_mod, hp]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' f <;>
    simp [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]

end Nat

namespace Set

/-- If a union of natural-number residue classes is a finite set, it has at most as many elements
as representative-modulus pairs indexing it. -/
theorem Finite.encard_biUnion_natModEq_le {s : Set (ℕ × ℕ)}
    (hfin : (⋃ p ∈ s, {n : ℕ | n ≡ p.1 [MOD p.2]}).Finite) :
    (⋃ p ∈ s, {n : ℕ | n ≡ p.1 [MOD p.2]}).encard ≤ s.encard := by
  have hzero (p : ℕ × ℕ) (hp : p ∈ s) : p.2 = 0 := by
    by_contra hmod
    exact Nat.frequently_atTop_iff_infinite.mp (Nat.frequently_modEq hmod p.1)
      (hfin.subset fun _ hn ↦ mem_biUnion hp hn)
  have hsub : (⋃ p ∈ s, {n : ℕ | n ≡ p.1 [MOD p.2]}) ⊆ Prod.fst '' s :=
    iUnion₂_subset fun p hp n hn ↦ ⟨p, hp, (Nat.modEq_zero_iff.mp ((hzero p hp) ▸ hn)).symm⟩
  exact (encard_le_encard hsub).trans (encard_image_le _ _)

end Set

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
