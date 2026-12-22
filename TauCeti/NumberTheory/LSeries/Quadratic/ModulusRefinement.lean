/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.Data.Nat.GCD
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Nat.Prime.Finset
import TauCeti.Data.ZMod.ReductionFiber

/-!
# Refining the modulus in prime twist selection

Passing from `m` to `lcm m 8` fixes the residue modulo eight on each lifted class, as needed by
quadratic reciprocity. Only the prime two can be introduced into the modulus. Nonemptiness descends
from one unit lift to the original progression, and a relative exceptional-set bound descends from
all unit lifts without a factor for the number of lifts, provided the sampled integers in the
original class are odd (`ZMod.card_filter_le_of_forall_unitsMap_eq`). In the prime window
`(√U, U]` this oddness follows from nonemptiness in the refined class of one, which forces
`U ≥ 4` and so excludes the prime two. The size estimates allow the descent with uniform lower
thresholds.

The use of progressions modulo eight in quadratic twist selection follows Levent Alpöge's
Dirichlet GRH formalization (https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Filter Finset Real
open scoped Topology

namespace TauCeti

/-- For all sufficiently large `Y`, the growth and short-prime constraints for `m` at
constant `2 * max C 0` and exponent `a` imply those for `lcm m 8` at `C` and any larger
nonnegative exponent. The threshold does not depend on the modulus, the size `U` or the prime
cutoff `t`. -/
private theorem eventually_mul_log_mul_log_lcm_eight_le_and_card_filter_primeFactors_le
    {a a' : ℝ} (haa' : a < a') (ha' : 0 ≤ a') :
    ∀ᶠ Y : ℝ in atTop, ∀ {m : ℕ} {C U t : ℝ},
      2 * max C 0 * log Y * (log m + log Y) ≤ log U →
      (#(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a →
      C * log Y * (log (m.lcm 8 : ℕ) + log Y) ≤ log U ∧
        (#((m.lcm 8).primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a' := by
  filter_upwards [eventually_ge_atTop (8 : ℝ), eventually_const_mul_rpow_le_rpow haa' 2]
    with Y hY hpow m C U t hsize hshort
  have hlog : log (m.lcm 8 : ℕ) ≤ log m + log 8 := by
    simpa using log_natCast_lcm_le m 8
  have hlogY := log_le_log (by norm_num : (0 : ℝ) < 8) hY
  have hlogY0 : 0 ≤ log Y := log_nonneg (by linarith)
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ max C 0 * log Y * (log (m.lcm 8 : ℕ) + log Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogY0)
          (add_nonneg (log_natCast_nonneg _) hlogY0)
      _ ≤ (max C 0 * log Y) * (2 * (log m + log Y)) :=
        mul_le_mul_of_nonneg_left (by linarith [log_natCast_nonneg m]) (by positivity)
      _ = 2 * max C 0 * log Y * (log m + log Y) := by ring
      _ ≤ log U := hsize
  · -- Refining by eight adds at most the prime two.
    have h8 : (8 : ℕ).primeFactors = {2} := by
      simpa only [Nat.reducePow] using
        Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two
    have hcard : #((m.lcm 8).primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) ≤
        #(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) + 1 :=
      (Nat.card_filter_primeFactors_lcm_le m 8 _).trans
        (Nat.add_le_add_left ((card_filter_le _ _).trans (by simp [h8])) _)
    have hone : (1 : ℝ) ≤ Y ^ a' := one_le_rpow (by linarith) ha'
    -- An empty coarse count costs `1 ≤ Y ^ a'`; otherwise `c + 1 ≤ 2 c ≤ 2 Y ^ a ≤ Y ^ a'`.
    rcases Nat.eq_zero_or_pos #(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) with h0 | hpos
    · rw [h0] at hcard
      exact (Nat.cast_le.mpr hcard).trans (by simpa using hone)
    · have hc : (1 : ℝ) ≤ #(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) := by
        exact_mod_cast hpos
      calc
        _ ≤ (#(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) + 1 := by exact_mod_cast hcard
        _ ≤ 2 * Y ^ a := by linarith
        _ ≤ Y ^ a' := hpow

/-- To prove nonemptiness and a relative bound for bad primes in a square-root window in a
reduced class `r` modulo `m`, it is sufficient to prove them at the refined modulus `lcm m 8`:
the bound for every unit lift of `r`, nonemptiness for these lifts, and nonemptiness in the class
of one. For all sufficiently large `Y`, the original class uses the growth constant
`2 * max C 0` and the prime-count exponent `a`, while the refined estimates may assume the
constant `C` and any larger nonnegative exponent `a' > a`. Both use the same `bad` predicate and
proportion `η`. The reduction is uniform in the modulus and in the cutoff for its small prime
factors. -/
theorem eventually_prime_window_nonempty_and_card_filter_le_of_lcm_eight
    {a a' : ℝ} (haa' : a < a') (ha' : 0 ≤ a') :
    ∀ᶠ Y : ℝ in atTop, ∀ {m : ℕ} [NeZero m] (r : (ZMod m)ˣ) {C U t η : ℝ},
      2 * max C 0 * log Y * (log m + log Y) ≤ log U →
      (#(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a →
      ∀ (bad : ℕ → Prop) [DecidablePred bad],
      let S := Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊
      (C * log Y * (log (m.lcm 8 : ℕ) + log Y) ≤ log U →
        (#((m.lcm 8).primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a' →
        (S.filter fun p : ℕ ↦ (p : ZMod (m.lcm 8)) = 1).Nonempty ∧
        ∀ b : (ZMod (m.lcm 8))ˣ, ZMod.unitsMap (Nat.dvd_lcm_left m 8) b = r →
          let P := S.filter (fun p : ℕ ↦ (p : ZMod (m.lcm 8)) = b)
          P.Nonempty ∧ ((P.filter bad).card : ℝ) ≤ η * P.card) →
      let P := S.filter (fun p : ℕ ↦ (p : ZMod m) = r)
      P.Nonempty ∧ ((P.filter bad).card : ℝ) ≤ η * P.card := by
  filter_upwards [eventually_mul_log_mul_log_lcm_eight_le_and_card_filter_primeFactors_le haa' ha']
    with Y hY
  intro m hm r C U t η hsize hshort bad _
  dsimp only
  intro h8
  obtain ⟨hsize', hshort'⟩ := hY hsize hshort
  obtain ⟨hone, hfine⟩ := h8 hsize' hshort'
  have d : m ∣ m.lcm 8 := Nat.dvd_lcm_left m 8
  -- Nonemptiness in the refined class of one excludes windows small enough to contain two.
  have hU : 4 ≤ U := by
    by_contra! h
    obtain ⟨p, hp⟩ := hone
    obtain ⟨hpmem, hp1⟩ := mem_filter.mp hp
    obtain ⟨hple, hpprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpmem).1
    have hM : 8 ≤ m.lcm 8 := Nat.le_of_dvd (NeZero.pos _) (Nat.dvd_lcm_right m 8)
    have hmod : p ≡ 1 [MOD m.lcm 8] :=
      (ZMod.natCast_eq_natCast_iff p 1 _).mp (by simpa using hp1)
    have hple4 : p ≤ 4 := hple.trans (by simpa using Nat.floor_mono h.le)
    exact hpprime.ne_one (hmod.eq_of_lt_of_lt (by omega) (by omega))
  have htwo : 2 ≤ √U := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  -- The window primes are odd, so those in the class of `r` are units modulo `lcm m 8`.
  have hunit : ∀ p ∈ Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊,
      (p : ZMod m) = r → IsUnit (p : ZMod (m.lcm 8)) := by
    intro p hp he
    rw [Finset.mem_sdiff] at hp
    have hodd : Odd p := by
      apply (Nat.prime_of_mem_primesLE hp.1).odd_of_ne_two
      rintro rfl
      exact hp.2 (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr htwo,
        Nat.prime_two⟩)
    have hpm := (ZMod.isUnit_iff_coprime p m).mp (he ▸ r.isUnit)
    have hp8 : p.Coprime 8 := hodd.coprime_two_right.pow_right 3
    exact (ZMod.isUnit_iff_coprime p _).mpr
      ((hpm.mul_right hp8).of_dvd_right (Nat.lcm_dvd_mul m 8))
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective d r
  exact ⟨ZMod.filter_natCast_eq_nonempty_of_unitsMap_eq d hb (hfine b hb).1,
    ZMod.card_filter_le_of_forall_unitsMap_eq d hunit bad fun b hb ↦ (hfine b hb).2⟩

end TauCeti
