/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Primorial
public import TauCeti.NumberTheory.Admissible.Tuples
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.IntervalCases
import TauCeti.NumberTheory.Primorial

/-!
# The W-trick

For a real number `D₀`, let `W` be the product of the primes `p ≤ D₀`. If `H` is an admissible set
then there is a residue `v₀` modulo `W` such that `v₀ + h` is coprime to `W` for every `h ∈ H`:
for each prime `p ≤ D₀` choose a class `a_p` missed by `H`, and solve `v₀ ≡ -a_p` modulo `p` for
all these primes at once by the Chinese remainder theorem. The same argument gives such a residue
modulo every nonzero `m`. Restricting a sieve to the integers
`n ≡ v₀` modulo `W` removes the small primes from all the numbers `n + h` simultaneously; this is
the *W-trick* of the Goldston–Pintz–Yıldırım and Maynard sieves.

The modulus depends only on `⌊D₀⌋₊`, is at most `4 ^ D₀` for `D₀ ≥ 0`, and for
`D₀ = log log log N` is at most `(log log N) ^ 2` as soon as `N ≥ exp (exp 1)`.

## Main definitions

* `TauCeti.SieveMaynard.wModulus D₀`: the product `W` of the primes `p ≤ D₀`, the primorial of
  `⌊D₀⌋₊`.
* `TauCeti.SieveMaynard.wResidue H D₀`: the least `v < W` with `v + h` coprime to `W` for every
  `h ∈ H`, and `0` if there is none.

## Main results

* `TauCeti.SieveMaynard.coprime_wModulus_iff`: `n` is coprime to `W` exactly when no prime
  `p ≤ D₀` divides `n`.
* `TauCeti.SieveMaynard.IsAdmissible.exists_lt_forall_coprime`: for an admissible `H` and any
  modulus `m ≠ 0` there is `v < m` with `v + h` coprime to `m` for every `h ∈ H`;
  `TauCeti.SieveMaynard.IsAdmissible.exists_lt_wModulus_forall_coprime` is the case `m = W`.
* `TauCeti.SieveMaynard.IsAdmissible.coprime_wResidue_add`: for an admissible `H`,
  `wResidue H D₀ + h` is coprime to `W` for every `h ∈ H`.
* `TauCeti.SieveMaynard.wResidue_lt_wModulus`, `TauCeti.SieveMaynard.wResidue_le`: the residue is
  less than `W`, and it is at most every natural number with the coprimality property (the least
  such number when one exists).
* `TauCeti.SieveMaynard.wModulus_le_four_rpow`: `W ≤ 4 ^ D₀` for `D₀ ≥ 0`.
* `TauCeti.SieveMaynard.wModulus_log_log_log_le`: `wModulus (log (log (log N))) ≤ (log (log N)) ^ 2`
  for `N ≥ exp (exp 1)`; `TauCeti.SieveMaynard.eventually_wModulus_log_log_log_le` is the form for
  all large `N`.

## References

* J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), §4, (4.1) and the sentence
  after it, pp. 388–389.
-/

public section

open Finset

namespace TauCeti.SieveMaynard

variable {H : Finset ℕ} {D₀ : ℝ} {n v : ℕ}

/-! ### Shifts of an admissible set coprime to a modulus -/

/-- For a set `H` and a modulus `m`, whether `v + h` is coprime to `m` for every `h ∈ H` depends
only on `v` modulo `m`. -/
theorem forall_coprime_mod_add_iff (H : Finset ℕ) (v m : ℕ) :
    (∀ h ∈ H, (v % m + h).Coprime m) ↔ ∀ h ∈ H, (v + h).Coprime m := by
  refine forall₂_congr fun h _ ↦ ?_
  rw [Nat.Coprime, Nat.Coprime, ((Nat.mod_modEq v m).add_right h).gcd_eq]

/-- **An admissible set has a shift coprime to any nonzero modulus.** For an admissible set `H`
and `m ≠ 0` there is a natural number `v < m` such that `v + h` is coprime to `m` for every
`h ∈ H`. -/
theorem IsAdmissible.exists_lt_forall_coprime (hH : IsAdmissible H) {m : ℕ} (hm : m ≠ 0) :
    ∃ v, v < m ∧ ∀ h ∈ H, (v + h).Coprime m := by
  -- For each prime `p` choose a class `a p` missed by `H`, and solve `k ≡ p - a p % p` modulo
  -- every prime factor `p` of `m`, so that `k + a p ≡ 0`.
  choose! a ha using (isAdmissible_def H).1 hH
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p ↦ p - a p % p) id m.primeFactors
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq ↦ (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_coe.1 hp))
      (Nat.prime_of_mem_primeFactors (mem_coe.1 hq))).2 hpq)
  refine ⟨k % m, Nat.mod_lt k (Nat.pos_of_ne_zero hm),
    (forall_coprime_mod_add_iff H k m).2 fun h hh ↦ ?_⟩
  by_contra hnc
  obtain ⟨p, hp, hdvd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
  have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩
  have hsum : p - a p % p + a p % p = p := Nat.sub_add_cancel (Nat.mod_lt (a p) hp.pos).le
  have h1 : k + a p ≡ 0 [MOD p] :=
    calc k + a p ≡ p - a p % p + a p % p [MOD p] :=
          (hk p hmem).add (Nat.mod_modEq (a p) p).symm
      _ ≡ 0 [MOD p] := by
          rw [hsum]
          exact Nat.modEq_zero_iff_dvd.2 dvd_rfl
  have h2 : k + h ≡ k + a p [MOD p] := (Nat.modEq_zero_iff_dvd.2 hdvd).trans h1.symm
  exact ha p hp h hh (Nat.ModEq.add_left_cancel' k h2)

/-! ### The modulus -/

/-- The modulus of the W-trick: the product of the primes `p ≤ D₀`, that is, the primorial of
`⌊D₀⌋₊`. -/
noncomputable def wModulus (D₀ : ℝ) : ℕ :=
  primorial ⌊D₀⌋₊

/-- The modulus of the W-trick is the primorial of `⌊D₀⌋₊`. -/
theorem wModulus_def (D₀ : ℝ) : wModulus D₀ = primorial ⌊D₀⌋₊ :=
  (rfl)

/-- The modulus at a natural number `n` is the primorial of `n`. -/
@[simp]
theorem wModulus_natCast (n : ℕ) : wModulus n = primorial n := by
  rw [wModulus_def, Nat.floor_natCast]

/-- The modulus at a numeral `n ≥ 2` is the primorial of `n`. -/
@[simp]
theorem wModulus_ofNat (n : ℕ) [n.AtLeastTwo] :
    wModulus (OfNat.ofNat n) = primorial (OfNat.ofNat n) := by
  rw [wModulus_def, Nat.floor_ofNat]

/-- Only `⌊D₀⌋₊` matters for the modulus. -/
theorem wModulus_natFloor (D₀ : ℝ) : wModulus (⌊D₀⌋₊ : ℝ) = wModulus D₀ := by
  rw [wModulus_natCast, wModulus_def]

/-- The modulus is positive. -/
theorem wModulus_pos (D₀ : ℝ) : 0 < wModulus D₀ :=
  primorial_pos _

/-- The modulus is nonzero. -/
theorem wModulus_ne_zero (D₀ : ℝ) : wModulus D₀ ≠ 0 :=
  (wModulus_pos D₀).ne'

/-- The modulus is monotone in `D₀`: `W(a) ≤ W(b)` for `a ≤ b`. -/
theorem wModulus_mono {a b : ℝ} (h : a ≤ b) : wModulus a ≤ wModulus b := by
  rw [wModulus_def, wModulus_def]
  exact primorial_mono (Nat.floor_le_floor h)

/-- The modulus is a monotone function of `D₀`. -/
theorem wModulus_monotone : Monotone wModulus := fun _ _ h ↦ wModulus_mono h

/-- The modulus is squarefree. -/
theorem squarefree_wModulus (D₀ : ℝ) : Squarefree (wModulus D₀) :=
  squarefree_primorial _

/-- For `D₀ < 2` there are no primes `p ≤ D₀`, and the modulus is `1`. -/
theorem wModulus_of_lt_two (h : D₀ < 2) : wModulus D₀ = 1 := by
  have hfl : ⌊D₀⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).2 (by exact_mod_cast h)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hfl) with h0 | h1
  · rw [wModulus_def, h0, primorial_zero]
  · rw [wModulus_def, h1, primorial_one]

/-- At `D₀ = 0` the modulus is `1`. -/
@[simp]
theorem wModulus_zero : wModulus 0 = 1 :=
  wModulus_of_lt_two zero_lt_two

/-- At `D₀ = 1` the modulus is `1`. -/
@[simp]
theorem wModulus_one : wModulus 1 = 1 :=
  wModulus_of_lt_two one_lt_two

/-- A prime divides the modulus exactly when it is at most `D₀`. -/
theorem _root_.Nat.Prime.dvd_wModulus_iff {p : ℕ} (hp : p.Prime) :
    p ∣ wModulus D₀ ↔ (p : ℝ) ≤ D₀ := by
  rw [wModulus_def, hp.dvd_primorial_iff, Nat.le_floor_iff' hp.ne_zero]

/-- A natural number is coprime to the modulus exactly when no prime `p ≤ D₀` divides it. -/
theorem coprime_wModulus_iff :
    n.Coprime (wModulus D₀) ↔ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ D₀ → ¬p ∣ n := by
  rw [wModulus_def, Nat.coprime_primorial_iff]
  exact forall₂_congr fun p hp ↦ by rw [Nat.le_floor_iff' hp.ne_zero]

/-- **The modulus of the W-trick is at most `4 ^ D₀`**, for `D₀ ≥ 0`. -/
theorem wModulus_le_four_rpow (hD : 0 ≤ D₀) : (wModulus D₀ : ℝ) ≤ 4 ^ D₀ :=
  calc (wModulus D₀ : ℝ) ≤ (4 : ℝ) ^ ⌊D₀⌋₊ := by
        exact_mod_cast primorial_le_four_pow ⌊D₀⌋₊
    _ = (4 : ℝ) ^ (⌊D₀⌋₊ : ℝ) := (Real.rpow_natCast 4 ⌊D₀⌋₊).symm
    _ ≤ 4 ^ D₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hD)

/-- **Maynard's choice of the modulus.** For `N ≥ exp (exp 1)` and `D₀ = log log log N`, the
modulus of the W-trick is at most `(log log N) ^ 2`. -/
theorem wModulus_log_log_log_le {N : ℝ} (hN : Real.exp (Real.exp 1) ≤ N) :
    (wModulus (Real.log (Real.log (Real.log N))) : ℝ) ≤ Real.log (Real.log N) ^ 2 := by
  have h1 : Real.exp 1 ≤ Real.log N := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) hN
  have h2 : 1 ≤ Real.log (Real.log N) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hL : 0 < Real.log (Real.log N) := one_pos.trans_le h2
  have hlog4 : Real.log 4 ≤ 2 := by
    have h42 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h42, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  -- `4 ^ log L = L ^ log 4 ≤ L ^ 2` for `L = log log N ≥ 1`.
  calc (wModulus (Real.log (Real.log (Real.log N))) : ℝ)
      ≤ 4 ^ Real.log (Real.log (Real.log N)) := wModulus_le_four_rpow (Real.log_nonneg h2)
    _ = Real.log (Real.log N) ^ Real.log 4 := by
        rw [Real.rpow_def_of_pos four_pos, Real.rpow_def_of_pos hL, mul_comm]
    _ ≤ Real.log (Real.log N) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 hlog4
    _ = Real.log (Real.log N) ^ 2 := Real.rpow_two _

/-- For `D₀ = log log log N`, the modulus of the W-trick is at most `(log log N) ^ 2` for all
large `N`. -/
theorem eventually_wModulus_log_log_log_le :
    ∀ᶠ N : ℝ in Filter.atTop,
      (wModulus (Real.log (Real.log (Real.log N))) : ℝ) ≤ Real.log (Real.log N) ^ 2 :=
  (Filter.eventually_ge_atTop _).mono fun _ ↦ wModulus_log_log_log_le

/-! ### The residue -/

/-- The residue of the W-trick: the least `v < W` such that `v + h` is coprime to
`W = wModulus D₀` for every `h ∈ H`, and `0` if there is no such `v`. For an admissible `H` such a
`v` exists (`IsAdmissible.exists_lt_wModulus_forall_coprime`). -/
noncomputable def wResidue (H : Finset ℕ) (D₀ : ℝ) : ℕ :=
  if h : ∃ v, v < wModulus D₀ ∧ ∀ h ∈ H, (v + h).Coprime (wModulus D₀) then Nat.find h else 0


/-- Only `⌊D₀⌋₊` matters for the residue. -/
@[simp]
theorem wResidue_natFloor (H : Finset ℕ) (D₀ : ℝ) : wResidue H (⌊D₀⌋₊ : ℝ) = wResidue H D₀ := by
  simp only [wResidue, wModulus_natFloor]

/-- The residue of the W-trick is less than the modulus. -/
theorem wResidue_lt_wModulus (H : Finset ℕ) (D₀ : ℝ) : wResidue H D₀ < wModulus D₀ := by
  rw [wResidue]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact wModulus_pos D₀

/-- The residue of the W-trick has the coprimality property exactly when some natural number
has it. -/
theorem forall_coprime_wResidue_add_iff :
    (∀ h ∈ H, (wResidue H D₀ + h).Coprime (wModulus D₀)) ↔
      ∃ v, ∀ h ∈ H, (v + h).Coprime (wModulus D₀) := by
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have hex : ∃ v, v < wModulus D₀ ∧ ∀ h ∈ H, (v + h).Coprime (wModulus D₀) :=
    ⟨v % wModulus D₀, Nat.mod_lt v (wModulus_pos D₀), (forall_coprime_mod_add_iff H v _).2 hv⟩
  rw [wResidue, dite_eq_left hex]
  exact (Nat.find_spec hex).2

/-- **Minimality of the residue.** The residue of the W-trick is at most every natural number `v`
such that `v + h` is coprime to the modulus for every `h ∈ H`. -/
theorem wResidue_le (hv : ∀ h ∈ H, (v + h).Coprime (wModulus D₀)) : wResidue H D₀ ≤ v := by
  have hex : ∃ v, v < wModulus D₀ ∧ ∀ h ∈ H, (v + h).Coprime (wModulus D₀) :=
    ⟨v % wModulus D₀, Nat.mod_lt v (wModulus_pos D₀), (forall_coprime_mod_add_iff H v _).2 hv⟩
  rw [wResidue, dite_eq_left hex]
  exact (Nat.find_min' hex ⟨Nat.mod_lt v (wModulus_pos D₀),
    (forall_coprime_mod_add_iff H v _).2 hv⟩).trans (Nat.mod_le v _)

/-- The residue is `v` if `v` has the coprimality property and no smaller natural number has
it. -/
theorem wResidue_eq_of_forall_lt (hv : ∀ h ∈ H, (v + h).Coprime (wModulus D₀))
    (hmin : ∀ u < v, ¬∀ h ∈ H, (u + h).Coprime (wModulus D₀)) : wResidue H D₀ = v :=
  (wResidue_le hv).antisymm <| not_lt.1 fun hlt ↦
    hmin _ hlt (forall_coprime_wResidue_add_iff.2 ⟨v, hv⟩)

/-- If no natural number has the coprimality property, the residue is `0`. -/
theorem wResidue_of_not_exists (h : ¬∃ v, ∀ h ∈ H, (v + h).Coprime (wModulus D₀)) :
    wResidue H D₀ = 0 := by
  rw [wResidue, dite_eq_right fun ⟨v, _, hv⟩ ↦ h ⟨v, hv⟩]

/-- The residue of the empty set is `0`. -/
@[simp]
theorem wResidue_empty (D₀ : ℝ) : wResidue ∅ D₀ = 0 :=
  Nat.le_zero.1 (wResidue_le fun _ h ↦ absurd h (notMem_empty _))

/-- For `D₀ < 2` the modulus is `1` and the residue is `0`. -/
theorem wResidue_of_lt_two (H : Finset ℕ) (h : D₀ < 2) : wResidue H D₀ = 0 := by
  have hlt := wResidue_lt_wModulus H D₀
  rw [wModulus_of_lt_two h] at hlt
  exact Nat.lt_one_iff.1 hlt

/-- **The W-trick.** For an admissible set `H` there is a natural number `v` below the modulus
`W = wModulus D₀` such that `v + h` is coprime to `W` for every `h ∈ H`. -/
theorem IsAdmissible.exists_lt_wModulus_forall_coprime (hH : IsAdmissible H) (D₀ : ℝ) :
    ∃ v, v < wModulus D₀ ∧ ∀ h ∈ H, (v + h).Coprime (wModulus D₀) :=
  hH.exists_lt_forall_coprime (wModulus_ne_zero D₀)

/-- **The residue of the W-trick avoids the small primes.** For an admissible set `H`,
`wResidue H D₀ + h` is coprime to the modulus `wModulus D₀` for every `h ∈ H`. -/
theorem IsAdmissible.coprime_wResidue_add (hH : IsAdmissible H) (D₀ : ℝ) {h : ℕ} (hh : h ∈ H) :
    (wResidue H D₀ + h).Coprime (wModulus D₀) :=
  forall_coprime_wResidue_add_iff.2
    ((hH.exists_lt_wModulus_forall_coprime D₀).imp fun _ hv ↦ hv.2) h hh

/-! ### Examples -/

/-- At `D₀ = 3` the modulus is `2 * 3 = 6`. -/
example : wModulus 3 = 6 := by
  rw [wModulus_ofNat]
  decide

/-- For `H = {0, 2}` and `D₀ = 3` the residue is `5`: both `5` and `7` are coprime to `6`, and
no smaller shift works. -/
example : wResidue {0, 2} 3 = 5 := by
  refine wResidue_eq_of_forall_lt ?_ fun u hu ↦ ?_
  · rw [wModulus_ofNat]
    decide
  · rw [wModulus_ofNat]
    interval_cases u <;> decide

/-- At `D₀ = 1` there are no primes `p ≤ D₀`: the modulus is `1` and every residue is `0`. For the
empty set the residue is `0` at every `D₀`, for instance at `D₀ = 3`. -/
example (H : Finset ℕ) : wModulus 1 = 1 ∧ wResidue H 1 = 0 ∧ wResidue ∅ 3 = 0 :=
  ⟨wModulus_one, wResidue_of_lt_two H one_lt_two, wResidue_empty 3⟩

/-- For `H = {0, 1}`, which is not admissible, and `D₀ = 2`, no shift works (one of `v`, `v + 1`
is even) and the residue is the default value `0`, for which `0 + 0` is not coprime to `2`. -/
example : wResidue {0, 1} 2 = 0 ∧ ¬(wResidue {0, 1} 2 + 0).Coprime (wModulus 2) := by
  have hnone : ¬∃ v, ∀ h ∈ ({0, 1} : Finset ℕ), (v + h).Coprime (wModulus 2) := by
    rintro ⟨v, hv⟩
    have h0 := hv 0 (by simp)
    have h1 := hv 1 (by simp)
    rw [wModulus_ofNat, primorial_two, Nat.coprime_two_right, Nat.odd_iff] at h0 h1
    omega
  have h0 := wResidue_of_not_exists hnone
  refine ⟨h0, ?_⟩
  rw [h0, wModulus_ofNat]
  decide

end TauCeti.SieveMaynard
