/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConductorBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ConstantBound
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RankBounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RootDiscriminant
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr

/-!
# The class-count budget at the principal theta-lift level

In the class-count estimate, shrinking the level multiplies the standard genus bound by
at most the level-ideal norm to the power `n²`. At the selected principal level the two
factors together fit the `exp(x^30)` budget for the finite class sums of the lift kernels.

The genus factor and the principal-level budget are from `New.Data.card_stdClasses_le_exp`
in `New/UpperBound/Size/Estimates.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open NumberField NumberField.IsCMField Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "f" => Fintype.card (InfinitePlace E)
local notation "m" => (2 ^ D.e : ℕ)
local notation "r" => (3 ^ D.e' : ℕ)
local notation "L" => log (D.b : ℝ)
local notation "Q" => P.q₁ (22 * D.e)
-- The datum stores the conjugate of the auxiliary generator used in the level.
local notation "πaux" => ringOfIntegersComplexConj P.baseField D.πM
local notation "J" => Ideal.span {algebraMap (𝓞 P.baseField) (𝓞 E) πaux * D.πN}

private theorem log_b_le_cutoff : L ≤ x :=
  (le_self_pow₀ (by linarith [D.sixty_four_le_log_b]) (by decide : 100 ≠ 0)).trans D.log_b_pow_le

include D in
private theorem large_cutoff : (64 : ℝ) ^ (100 : ℕ) ≤ x :=
  (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) D.sixty_four_le_log_b 100).trans D.log_b_pow_le

private theorem conductor_le : (P.d : ℝ) * Q ≤ (x : ℝ) ^ 12 := by
  apply P.d_mul_q₁_le_pow_twelve
  · have hC := P.max_le_constantBound vacuumBound
    have hbig := D.constant_le.trans (log_le_self ((by norm_num : 0 ≤ (64 : ℝ)).trans
      D.sixty_four_le_log_b))
    have hmax : max (10 ^ 12 : ℝ) (max (P.q₀ : ℝ) P.d) ≤ L := by
      have h64 : (64 : ℝ) ≤ P.constantBound vacuumBound := (le_max_left _ _).trans hC
      have hparams : max (P.q₀ : ℝ) P.d ≤ P.constantBound vacuumBound :=
        by simpa only [max_comm (P.q₀ : ℝ)] using (le_max_right (64 : ℝ) _).trans hC
      exact max_le (by linarith) (hparams.trans (by linarith))
    exact (pow_le_pow_left₀ (by positivity) hmax 4).trans
      ((pow_le_pow_right₀ (by linarith [D.sixty_four_le_log_b]) (by decide)).trans D.log_b_pow_le)
  · have hm : (m : ℝ) ^ 2 ≤ 4 * x := by
      have hm' : (m : ℝ) ≤ 2 * √(x : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
      have h := pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 2
      have htwo : (2 : ℝ) ^ 2 = 4 := by norm_num
      simpa only [mul_pow, sq_sqrt (Nat.cast_nonneg x), htwo] using h
    calc
      (2 : ℝ) ^ (22 * D.e) = ((m : ℝ) ^ 2) ^ 11 := by
        simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
        congr 1
        omega
      _ ≤ (4 * (x : ℝ)) ^ 11 := by gcongr
      _ = 2 ^ 22 * (x : ℝ) ^ 11 := by ring

private theorem place_count_le : (f : ℝ) ≤ (x : ℝ) ^ 12 := by
  rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e)), ZMod.card_units_eq_totient]
  exact (Nat.cast_le.mpr (Nat.totient_le _)).trans
    ((le_mul_of_one_le_left (Nat.cast_nonneg Q) (Nat.one_le_cast.mpr P.prime_d.one_le)).trans
      D.conductor_le)

private theorem log_levelPrime_le : log (D.N : ℝ) ≤ 25 * (x : ℝ) ^ 2 := by
  have hx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hxb : (x : ℝ) ^ 12 ≤ D.b := by
    exact_mod_cast (Nat.pow_le_pow_right D.x_pos (by decide : 12 ≤ 10 ^ 6)).trans
      (D.pow_x_le_x₁.trans ((Nat.le_self_pow (by decide) D.x₁).trans D.pow_x₁_le_b))
  have hbπ : 2 * π ≤ (D.b : ℝ) := (by linarith [pi_lt_four] : 2 * π ≤ (64 : ℝ)).trans
    (D.sixty_four_le_log_b.trans (log_le_self (Nat.cast_nonneg _)))
  have hrd : rootDiscr E ∈ Set.Icc 1 (D.b : ℝ) :=
    ⟨TauCeti.NumberField.one_le_rootDiscr E,
      (P.rootDiscr_mem_Icc (22 * D.e) E P.discr_baseField).2.trans
        ((by simpa only [mul_comm] using D.conductor_le :
          (Q : ℝ) * P.d ≤ (x : ℝ) ^ 12).trans hxb)⟩
  have hm₂ : 2 ≤ m := le_self_pow₀ (by decide) D.e_pos.ne'
  have hcast {p : ℕ} (hp : p ∈ Set.Icc (D.b ^ 10) (D.b ^ 11)) :
      (p : ℝ) ∈ Set.Icc ((D.b : ℝ) ^ 10) ((D.b : ℝ) ^ 11) :=
    ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hmin := (logLevelMin_twoCutoff_weights_mem_Icc Finset.univ D.bPlaces hm₂ hx₁ hbπ hrd
    (hcast D.p₀_mem) (hcast D.p₁_mem)).2
  have hsqrt : √L ≤ L := sqrt_le_self_iff.mpr (.inr (by linarith [D.sixty_four_le_log_b]))
  have hx : (4 : ℝ) ≤ x := (by norm_num : (4 : ℝ) ≤ 64 ^ (100 : ℕ)).trans D.large_cutoff
  have hlen : (m : ℝ) ≤ 2 * √(x : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
  have hm' : (m : ℝ) ≤ x := hlen.trans (by
    nlinarith only [sq_sqrt (Nat.cast_nonneg x), sqrt_nonneg (x : ℝ), hx,
      mul_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg (α := ℝ) x)])
  calc
    log (D.N : ℝ) ≤ 24 * (m : ℝ) * L + L := D.log_N_mem.2.trans (add_le_add hmin hsqrt)
    _ ≤ 25 * (x : ℝ) ^ 2 := by
      have h₁ := mul_le_mul hm' D.log_b_le_cutoff (log_natCast_nonneg D.b) (Nat.cast_nonneg x)
      have h₂ := le_self_pow₀ (by linarith : (1 : ℝ) ≤ x) (by decide : 2 ≠ 0)
      nlinarith only [h₁, h₂, D.log_b_le_cutoff]

private theorem absNorm_principalLevel_le :
    Ideal.absNorm J ≤ (D.p₀ * D.p₁ * D.N) ^ (2 * f) := by
  let φ := algebraMap (𝓞 P.baseField) (𝓞 E)
  have haux : πaux * D.πM = (D.p₀ : 𝓞 P.baseField) * D.p₁ :=
    (mul_comm _ _).trans D.πM_mul_conj
  -- The two stored conjugate-product identities give a rational multiple of the generator.
  have hmem : ((D.p₀ * D.p₁ * D.N : ℕ) : 𝓞 E) ∈ J := by
    refine Ideal.mem_span_singleton.mpr ⟨φ D.πM * ringOfIntegersComplexConj E D.πN, ?_⟩
    push_cast
    rw [mul_mul_mul_comm, ← map_mul, haux, D.πN_mul_conj, map_mul, map_natCast, map_natCast]
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, IsTotallyComplex.finrank] at hdiv
  simpa only [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero, zero_add] using
    Nat.le_of_dvd (by positivity [D.prime_p₀.pos, D.prime_p₁.pos, D.prime_N.pos]) hdiv

private theorem log_prime_product_le : log ((D.p₀ : ℝ) * D.p₁ * D.N) ≤ 26 * (x : ℝ) ^ 2 := by
  have hlog {p : ℕ} (hp : p.Prime) (hp' : p ≤ D.b ^ 11) : log (p : ℝ) ≤ 11 * L := by
    simpa only [log_pow, Nat.cast_ofNat] using
      (log_le_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hp' : (p : ℝ) ≤ (D.b : ℝ) ^ 11))
  rw [log_mul (by positivity [D.prime_p₀.pos, D.prime_p₁.pos])
    (by exact_mod_cast D.prime_N.ne_zero), log_mul (by exact_mod_cast D.prime_p₀.ne_zero)
    (by exact_mod_cast D.prime_p₁.ne_zero)]
  have hx : (22 : ℝ) ≤ x := (by norm_num : (22 : ℝ) ≤ 64 ^ (100 : ℕ)).trans D.large_cutoff
  nlinarith only [D.log_levelPrime_le, hlog D.prime_p₀ D.p₀_mem.2,
    hlog D.prime_p₁ D.p₁_mem.2, D.log_b_le_cutoff,
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) x)]

private theorem rank_le {n : ℕ} (hn : n ≤ r + 1 - m + m * (5 * r + 1)) :
    (n : ℝ) ≤ (x : ℝ) ^ 6 := by
  have hlo : √(x : ℝ) ≤ (m : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.1
  have hhi : (m : ℝ) ≤ 2 * √(x : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using D.length_mem.2
  have h := (lastRank_mem_Icc D.x_pos hlo hhi D.rank_mem.1 D.rank_mem.2).2
  have he : exp 12 ≤ √(x : ℝ) := by
    rw [le_sqrt (by positivity) (Nat.cast_nonneg x), sq, ← exp_add]
    have h₃ : exp (1 : ℝ) ^ 24 ≤ (3 : ℝ) ^ 24 := by gcongr; exact exp_one_lt_three.le
    rw [← exp_natCast_mul, mul_one] at h₃
    have h24 : (12 : ℝ) + 12 = ((24 : ℕ) : ℝ) := by norm_num
    rw [h24]
    exact h₃.trans ((by norm_num : (3 : ℝ) ^ 24 ≤ 64 ^ (100 : ℕ)).trans D.large_cutoff)
  calc
    (n : ℝ) ≤ exp 12 * (x : ℝ) ^ (11 / 2 : ℝ) := (Nat.cast_le.mpr hn).trans h
    _ ≤ √(x : ℝ) * (x : ℝ) ^ (11 / 2 : ℝ) := by gcongr
    _ = (x : ℝ) ^ 6 := by
      rw [sqrt_eq_rpow, ← rpow_add (Nat.cast_pos.mpr D.x_pos)]
      norm_num

-- Both the genus count and the congruence index have a logarithmic cost of order `f * n²`.
private theorem place_count_mul_rank_sq_le {n : ℕ} (hn : n ≤ r + 1 - m + m * (5 * r + 1)) :
    (f : ℝ) * (n : ℝ) ^ 2 ≤ (x : ℝ) ^ 24 := calc
  _ ≤ (x : ℝ) ^ 12 * ((x : ℝ) ^ 6) ^ 2 := by
    gcongr <;> first | exact D.place_count_le | exact D.rank_le hn
  _ = _ := by ring

private theorem genus_factor_le {n : ℕ} (hn : n ≤ r + 1 - m + m * (5 * r + 1)) :
    let c : ℝ := 6 * (P.d * Q : ℕ) * ((f : ℝ) * n) ^ 2
    (1 + 2 * c ^ 3) ^ (4 * f * n ^ 2) ≤ exp ((x : ℝ) ^ 26) := by
  intro c
  have hn' := D.rank_le hn
  have hlarge : (1024 : ℝ) ≤ x := (by norm_num : (1024 : ℝ) ≤ 64 ^ (100 : ℕ)).trans D.large_cutoff
  have hx₁ : (1 : ℝ) ≤ x := by linarith
  have hc : c ≤ (x : ℝ) ^ 49 := calc
    c ≤ 6 * (x : ℝ) ^ 12 * ((x : ℝ) ^ 12 * (x : ℝ) ^ 6) ^ 2 := by
      dsimp only [c]; push_cast; gcongr <;> first | exact D.conductor_le | exact D.place_count_le
    _ = 6 * (x : ℝ) ^ 48 := by ring
    _ ≤ (x : ℝ) ^ 49 := by
      rw [pow_succ' (x : ℝ) 48]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hb : 1 + 2 * c ^ 3 ≤ (x : ℝ) ^ 148 := calc
    _ ≤ 3 * (x : ℝ) ^ 147 := by
      have h₁ := one_le_pow₀ hx₁ (n := 147)
      have h₃ := pow_le_pow_left₀ (by dsimp [c]; positivity) hc 3
      simp only [← pow_mul, Nat.reduceMul] at h₃
      linarith
    _ ≤ (x : ℝ) ^ 148 := by
      rw [pow_succ' (x : ℝ) 147]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlogx : log (x : ℝ) ≤ x := log_le_self (Nat.cast_nonneg x)
  refine (pow_le_pow_left₀ (by dsimp [c]; positivity) hb _).trans ?_
  rw [← exp_log (pow_pos (Nat.cast_pos.mpr D.x_pos) 148), ← exp_natCast_mul, log_pow, exp_le_exp]
  push_cast
  calc
    _ ≤ 592 * ((x : ℝ) ^ 24 * x) := by
      have h := mul_le_mul (D.place_count_mul_rank_sq_le hn) hlogx
        (log_nonneg hx₁) (by positivity)
      convert mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 592) using 1
      ring
    _ ≤ (x : ℝ) ^ 26 := by rw [← pow_succ, pow_succ' (x : ℝ) 25]; gcongr; linarith

private theorem level_factor_le {n : ℕ} (hn : n ≤ r + 1 - m + m * (5 * r + 1)) :
    (Ideal.absNorm J : ℝ) ^ (n ^ 2) ≤ exp ((x : ℝ) ^ 27) := by
  have hlarge : (52 : ℝ) ≤ x := (by norm_num : (52 : ℝ) ≤ 64 ^ (100 : ℕ)).trans D.large_cutoff
  have hP₁ : 1 ≤ (D.p₀ : ℝ) * D.p₁ * D.N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.mul_ne_zero D.prime_p₀.ne_zero D.prime_p₁.ne_zero) D.prime_N.ne_zero)
  have hnorm : (Ideal.absNorm J : ℝ) ≤ ((D.p₀ : ℝ) * D.p₁ * D.N) ^ (2 * f) := by
    exact_mod_cast D.absNorm_principalLevel_le
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hnorm _).trans ?_
  rw [← pow_mul, ← exp_log (zero_lt_one.trans_le hP₁), ← exp_natCast_mul, exp_le_exp]
  push_cast
  calc
    _ ≤ 2 * ((x : ℝ) ^ 24 * (26 * (x : ℝ) ^ 2)) := by
      convert mul_le_mul_of_nonneg_left
        (mul_le_mul (D.place_count_mul_rank_sq_le hn) D.log_prime_product_le
          (log_nonneg hP₁) (by positivity))
        (by norm_num : (0 : ℝ) ≤ 2) using 1
      ring
    _ = 52 * (x : ℝ) ^ 26 := by ring
    _ ≤ (x : ℝ) ^ 27 := by
      rw [pow_succ' (x : ℝ) 26]
      exact mul_le_mul_of_nonneg_right hlarge (by positivity)

/-- At rank `n` at most the final rank of the chain, the standard genus bound times the
principal congruence index bound at `πM * πN` is at most `exp (x ^ 30)`. -/
theorem genusBound_mul_principalLevelNorm_pow_le {n : ℕ}
    (hn : n ≤ r + 1 - m + m * (5 * r + 1)) :
    let c : ℝ := 6 * (P.d * Q : ℕ) * ((f : ℝ) * n) ^ 2
    (1 + 2 * c ^ 3) ^ (4 * f * n ^ 2) * (Ideal.absNorm J : ℝ) ^ (n ^ 2) ≤ exp ((x : ℝ) ^ 30) := by
  intro _
  have hlarge : (2 : ℝ) ≤ x := (by norm_num : (2 : ℝ) ≤ 64 ^ (100 : ℕ)).trans D.large_cutoff
  have hx₁ : (1 : ℝ) ≤ x := by linarith
  calc
    _ ≤ exp ((x : ℝ) ^ 26) * exp ((x : ℝ) ^ 27) :=
      mul_le_mul (D.genus_factor_le hn) (D.level_factor_le hn) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      calc
        _ ≤ 2 * (x : ℝ) ^ 27 := by
          linarith only [pow_le_pow_right₀ hx₁ (by decide : 26 ≤ 27)]
        _ ≤ (x : ℝ) ^ 28 := by
          rw [pow_succ' (x : ℝ) 27]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (x : ℝ) ^ 30 := pow_le_pow_right₀ hx₁ (by decide)

end TauCeti.OneSidedBound.AdmissibleData
