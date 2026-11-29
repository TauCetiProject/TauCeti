/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Data.Nat.Prime.Finset

/-!
# Refining the modulus in prime twist selection

Passing from `m` to `lcm m 8` fixes the residue modulo eight on each lifted class, as needed by
quadratic reciprocity. Only the prime two can be introduced into the modulus. Nonemptiness and
relative exceptional-set bounds descend to the original progression, without a factor for the
number of lifted classes. The size estimates allow the descent with uniform lower thresholds.

The use of progressions modulo eight in quadratic twist selection follows Levent Alpöge's
Dirichlet GRH formalization (https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Filter Finset Real
open scoped Topology

namespace TauCeti

/-- Nonemptiness and an upper bound for the exceptional proportion at all reduced lifts
modulo `lcm m 8` imply the same conclusions in the original class when the sampled integers
in that class are odd. -/
theorem residue_class_nonempty_and_card_filter_le_of_lcm_eight {m : ℕ} [NeZero m]
    {a : (ZMod m)ˣ} {S : Finset ℕ} (hS : ∀ p ∈ S, (p : ZMod m) = a → Odd p)
    (bad : ℕ → Prop) [DecidablePred bad] {η : ℝ}
    (h : ∀ b : (ZMod (m.lcm 8))ˣ, ZMod.unitsMap (Nat.dvd_lcm_left m 8) b = a →
      let P := S.filter (fun p : ℕ ↦ (p : ZMod (m.lcm 8)) = b)
      P.Nonempty ∧ ((P.filter bad).card : ℝ) ≤ η * P.card) :
    let P := S.filter (fun p : ℕ ↦ (p : ZMod m) = a)
    P.Nonempty ∧ ((P.filter bad).card : ℝ) ≤ η * P.card := by
  classical
  let M := m.lcm 8
  let : NeZero M := ⟨Nat.lcm_ne_zero (NeZero.ne m) (by decide)⟩
  let d : m ∣ M := Nat.dvd_lcm_left m 8
  let f : ZMod M →+* ZMod m := ZMod.castHom d _
  let F := univ.filter fun b : ZMod M ↦ IsUnit b ∧ f b = a
  have hpartition (T : Finset ℕ) (hT : T ⊆ S) :
      ∑ b ∈ F, ((T.filter fun p : ℕ ↦ (p : ZMod M) = b).card : ℝ) =
        ((T.filter fun p : ℕ ↦ (p : ZMod m) = a).card : ℝ) := by
    rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ))
    apply filter_congr
    intro p hp
    simp only [F, mem_filter, mem_univ, true_and, map_natCast]
    refine and_iff_right_of_imp fun he ↦ ?_
    have hpm := (ZMod.isUnit_iff_coprime p m).mp (he ▸ a.isUnit)
    have hp8 : p.Coprime 8 := (hS p (hT hp) he).coprime_two_right.pow_right 3
    exact (ZMod.isUnit_iff_coprime p M).mpr ((hpm.mul_right hp8).of_dvd_right (Nat.lcm_dvd_mul m 8))
  obtain ⟨b, hb⟩ := ZMod.unitsMap_surjective d a
  have hreduce (b : (ZMod M)ˣ) : (ZMod.unitsMap d b = a) ↔ f (b : ZMod M) = a :=
    Units.ext_iff
  obtain ⟨p, hp⟩ := (h b hb).1
  obtain ⟨hpS, hpb⟩ := mem_filter.mp hp
  refine ⟨⟨p, mem_filter.mpr ⟨hpS, ?_⟩⟩, ?_⟩
  · simpa only [← hpb, map_natCast] using (hreduce b).mp hb
  · rw [filter_comm _ bad, ← hpartition (S.filter bad) (filter_subset _ _),
      ← hpartition S Subset.rfl, mul_sum]
    apply sum_le_sum
    intro c hc
    obtain ⟨hcunit, hca⟩ := (mem_filter.mp hc).2
    have hlift := (hreduce hcunit.unit).mpr (by simpa only [IsUnit.unit_spec] using hca)
    rw [filter_comm bad _ S, ← hcunit.unit_spec]
    exact (h hcunit.unit hlift).2

/-- Refinement by eight increases the number of prime divisors below any cutoff by at most one. -/
theorem _root_.Nat.card_primeFactors_filter_lcm_eight_le (m : ℕ) (t : ℝ) :
    (#((m.lcm 8).primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤
      (#(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h8 : (8 : ℕ).primeFactors = {2} := by
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using
      Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two
  rw [Nat.primeFactors_lcm hm (by decide), h8]
  have hsub : (m.primeFactors ∪ {2}).filter (fun p : ℕ ↦ (p : ℝ) ≤ t) ⊆
      insert 2 (m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) := by
    intro p hp
    simp only [mem_filter, mem_union, mem_singleton, mem_insert] at hp ⊢
    grind
  exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)

/-- For all sufficiently large `Y`, the growth and short-prime constraints for `m` at
constant `2 * max C 0` and exponent `a` imply those for `lcm m 8` at `C` and any larger
positive exponent.
The threshold does not depend on the modulus, the size `U` or the prime cutoff `t`. -/
theorem eventually_log_and_small_primeFactors_lcm_eight {a a' : ℝ}
    (haa' : a < a') (ha' : 0 < a') :
    ∀ᶠ Y : ℝ in atTop, ∀ {m : ℕ} {C U t : ℝ},
      2 * max C 0 * log Y * (log m + log Y) ≤ log U →
      (#(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a →
      C * log Y * (log (m.lcm 8 : ℕ) + log Y) ≤ log U ∧
        (#((m.lcm 8).primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a' := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr haa')).eventually_ge_atTop 2,
    (tendsto_rpow_atTop ha').eventually_ge_atTop 2] with Y hY hYa hYa' m C U t hsize hshort
  have hY0 : 0 < Y := by linarith
  have hlog : log (m.lcm 8 : ℕ) ≤ log m + log 8 := by
    rcases eq_or_ne m 0 with rfl | hm
    · simpa using (log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
    have hm0 := Nat.pos_of_ne_zero hm
    have hle : m.lcm 8 ≤ m * 8 :=
      Nat.le_of_dvd (Nat.mul_pos hm0 (by decide)) (Nat.lcm_dvd_mul m 8)
    rw [← log_mul (Nat.cast_pos.mpr hm0).ne' (by norm_num)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm (by decide))))
        (Nat.cast_le.mpr hle)
  have hlogY := log_le_log (by norm_num : (0 : ℝ) < 8) hY
  have hlogY0 : 0 ≤ log Y := log_nonneg (by linarith)
  refine ⟨?_, (m.card_primeFactors_filter_lcm_eight_le t).trans ?_⟩
  · calc
      _ ≤ max C 0 * log Y * (log (m.lcm 8 : ℕ) + log Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogY0)
          (add_nonneg (log_natCast_nonneg _) hlogY0)
      _ ≤ (max C 0 * log Y) * (2 * (log m + log Y)) :=
        mul_le_mul_of_nonneg_left (by linarith [log_natCast_nonneg m]) (by positivity)
      _ = 2 * max C 0 * log Y * (log m + log Y) := by ring
      _ ≤ log U := hsize
  · have hpow : 2 * Y ^ a ≤ Y ^ a' := by
      calc
        _ ≤ Y ^ a * Y ^ (a' - a) := by
          rw [mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left hYa (by positivity)
        _ = Y ^ a' := by rw [← rpow_add hY0]; congr 1; ring
    linarith

/-- To prove nonemptiness and a relative bound for bad primes in a square-root window, it is
sufficient to prove them for moduli divisible by eight. The reduction is uniform in the modulus
and in the cutoff for its small prime factors. Other parameters of the bad-prime test can be
held fixed as they do not involve the chosen progression. -/
theorem eventually_prime_window_nonempty_and_card_filter_le_of_eight_dvd
    {a a' : ℝ} (haa' : a < a') (ha' : 0 < a') :
    ∀ᶠ Y : ℝ in atTop, ∀ {m : ℕ} [NeZero m] (r : (ZMod m)ˣ) {C U t η : ℝ},
      2 * max C 0 * log Y * (log m + log Y) ≤ log U →
      (#(m.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a →
      ∀ (bad : ℕ → Prop) [DecidablePred bad],
      let S := Nat.primesLE ⌊U⌋₊ \ Nat.primesLE ⌊√U⌋₊
      (∀ (M : ℕ) [NeZero M] (b : (ZMod M)ˣ), 8 ∣ M →
        C * log Y * (log M + log Y) ≤ log U →
        (#(M.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ t) : ℝ) ≤ Y ^ a' →
        let P := S.filter (fun p : ℕ ↦ (p : ZMod M) = b)
        P.Nonempty ∧ ((P.filter bad).card : ℝ) ≤ η * P.card) →
      let P := S.filter (fun p : ℕ ↦ (p : ZMod m) = r)
      P.Nonempty ∧ ((P.filter bad).card : ℝ) ≤ η * P.card := by
  filter_upwards [eventually_log_and_small_primeFactors_lcm_eight haa' ha'] with Y hY
  intro m hm r C U t η hsize hshort bad _
  dsimp only
  intro h8
  obtain ⟨hsize', hshort'⟩ := hY hsize hshort
  let : NeZero (m.lcm 8) := ⟨Nat.lcm_ne_zero hm.ne (by decide)⟩
  have hfine (b : (ZMod (m.lcm 8))ˣ) := h8 _ b (Nat.dvd_lcm_right m 8) hsize' hshort'
  -- Nonemptiness in the refined class of one excludes windows small enough to contain two.
  have hU : 4 ≤ U := by
    by_contra! h
    obtain ⟨p, hp⟩ := (hfine 1).1
    obtain ⟨hpmem, hp1⟩ := mem_filter.mp hp
    obtain ⟨hple, hpprime⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hpmem).1
    have hM : 8 ≤ m.lcm 8 := Nat.le_of_dvd (NeZero.pos _) (Nat.dvd_lcm_right m 8)
    have hmod : p ≡ 1 [MOD m.lcm 8] :=
      (ZMod.natCast_eq_natCast_iff p 1 _).mp (by simpa using hp1)
    have hple4 : p ≤ 4 := hple.trans (by simpa using Nat.floor_mono h.le)
    exact hpprime.ne_one (hmod.eq_of_lt_of_lt (by omega) (by omega))
  have htwo : 2 ≤ √U := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  refine residue_class_nonempty_and_card_filter_le_of_lcm_eight (a := r) ?_ bad fun b _ ↦ hfine b
  intro p hp _
  rw [Finset.mem_sdiff] at hp
  apply (Nat.prime_of_mem_primesLE hp.1).odd_of_ne_two
  rintro rfl
  exact hp.2 (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr htwo, Nat.prime_two⟩)

end TauCeti
