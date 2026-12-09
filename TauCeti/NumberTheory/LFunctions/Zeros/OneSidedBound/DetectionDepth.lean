/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GenusBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# Depth for detecting forms by restriction periods

The deep level comes from the `b`-th power of the conjugate of the auxiliary norm witness.
Its absolute value at every complex embedding is large enough for the height threshold
used to split the period argument into a short-vector region and its complement.
The decay exponent can be chosen above both the integrability threshold and the exponent
lost in the local pairing, while still fitting in the gap of the base rows.

The depth and decay conditions come from `New.Data.exists_eq_zero_of_orthogonal_gridLevelForms`
in [lsernau/grh-lean, `New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean`][short-proof].
The local pairing requirement is from
`New.DiscreteSeries.IsSteep.exists_volume_le_mul_norm_integral_dsCoeff` in
`New/Appendix/DiscreteSeries/PositionGroup.lean` of the same source.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
-/

public noncomputable section

open NumberField Real
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- The auxiliary norm witness has the same squared absolute value at every complex embedding. -/
theorem norm_piM_sq (D : AdmissibleData P vacuumBound x)
    (σ : P.baseField →+* ℂ) : ‖σ (D.πM : P.baseField)‖ ^ 2 = (D.p₀ : ℝ) * D.p₁ := by
  have h := congrArg (fun z ↦ ‖(σ.comp (algebraMap (𝓞 P.baseField) P.baseField)) z‖)
    D.πM_mul_conj
  simpa only [map_mul, map_natCast, RingHom.comp_apply,
    IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexEmbedding_complexConj,
    Complex.norm_conj, norm_mul, Complex.norm_natCast, pow_two] using h

/-- The deep level element is the `b`-th power of the auxiliary level factor in the host. -/
def deepLevelGenerator (D : AdmissibleData P vacuumBound x) : 𝓞 (P.hostField (22 * D.e)) :=
  D.auxiliaryLevelFactor ^ D.b

/-- The deep level generator is the `b`-th power of the auxiliary level factor. -/
theorem deepLevelGenerator_def (D : AdmissibleData P vacuumBound x) :
    D.deepLevelGenerator = D.auxiliaryLevelFactor ^ D.b := (rfl)

/-- The deep level generator has absolute value at least `b^(10b)` at every complex embedding. -/
theorem pow_le_norm_deepLevelGenerator (D : AdmissibleData P vacuumBound x)
    (σ : P.hostField (22 * D.e) →+* ℂ) :
    (D.b : ℝ) ^ (10 * D.b) ≤ ‖σ (D.deepLevelGenerator : P.hostField (22 * D.e))‖ := by
  let E := P.hostField (22 * D.e)
  let τ := σ.comp (algebraMap P.baseField E)
  have h₀ : (D.b : ℝ) ^ 10 ≤ D.p₀ := by exact_mod_cast D.p₀_mem.1
  have h₁ : (D.b : ℝ) ^ 10 ≤ D.p₁ := by exact_mod_cast D.p₁_mem.1
  have h : (D.b : ℝ) ^ 10 ≤ ‖τ (D.πM : P.baseField)‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    rw [D.norm_piM_sq τ, pow_two]
    exact mul_le_mul h₀ h₁ (by positivity) (by positivity)
  have hτ : σ (algebraMap P.baseField E
      (IsCMField.complexConj P.baseField (D.πM : P.baseField))) =
      star (τ (D.πM : P.baseField)) := by
    simpa only [τ, RingHom.comp_apply, starRingEnd_apply] using
      IsCMField.complexEmbedding_complexConj P.baseField τ (D.πM : P.baseField)
  have hcoe : (D.auxiliaryLevelFactor : E) = algebraMap P.baseField E
      (IsCMField.complexConj P.baseField (D.πM : P.baseField)) := by
    rw [D.auxiliaryLevelFactor_def, RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply (𝓞 P.baseField) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 P.baseField) P.baseField E,
      ← RingOfIntegers.coe_eq_algebraMap, IsCMField.coe_ringOfIntegersComplexConj]
  rw [D.deepLevelGenerator_def, RingOfIntegers.coe_eq_algebraMap, map_pow,
    ← RingOfIntegers.coe_eq_algebraMap, hcoe]
  simp only [map_pow, norm_pow, pow_mul, hτ, norm_star]
  gcongr

-- A common lower bound for absorbing the fixed numerical constants below.
private theorem cutoff_ge_4096 (D : AdmissibleData P vacuumBound x) : (4096 : ℝ) ≤ x :=
  (by norm_num : (4096 : ℝ) ≤ (10 ^ 12) ^ 4).trans D.ten_pow_twelve_pow_four_le_cutoff

-- Use one spare power of `x` to absorb the leading coefficient in the rank bound.
private theorem targetRank_add_one_le (D : AdmissibleData P vacuumBound x) :
    ((3 : ℝ) ^ D.e' + 1) ≤ (x : ℝ) ^ 6 := by
  have hr : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hx₅ : (1 : ℝ) ≤ (x : ℝ) ^ 5 := one_le_pow₀ hx
  calc
    _ ≤ 4 * (x : ℝ) ^ 5 := by linarith
    _ ≤ x * (x : ℝ) ^ 5 := mul_le_mul_of_nonneg_right
      ((by norm_num : (4 : ℝ) ≤ 4096).trans D.cutoff_ge_4096) (by positivity)
    _ = _ := (pow_succ' _ 5).symm

/-- At the target rank `n` and host place count `f`, the exponent `A = x^20` is larger
than both the decay threshold `8(n+1)^2` and the real pairing loss `20(2n+1)^2`, and meets
`2f(n+1)+2 ≤ A`. The half-gap `n^8` can pay the larger of the two gap requirements in the
restriction criterion, namely `500(n+1)^3 + 4A`. -/
theorem detection_decay_exponent_bounds (D : AdmissibleData P vacuumBound x) :
    let n := (3 : ℝ) ^ D.e'
    let f := (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ)
    let A := (x : ℝ) ^ 20
    8 * (n + 1) ^ 2 < A ∧ 20 * (2 * n + 1) ^ 2 < A ∧ 2 * f * (n + 1) + 2 ≤ A ∧
      500 * (n + 1) ^ 3 + 4 * A ≤ n ^ 8 := by
  intro n f A
  have hx := D.cutoff_ge_4096
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hx₁₈ : (1 : ℝ) ≤ (x : ℝ) ^ 18 := one_le_pow₀ hx₁
  have hr : n + 1 ≤ (x : ℝ) ^ 6 := D.targetRank_add_one_le
  have hg : (x : ℝ) ^ 5 ≤ (3 : ℝ) ^ D.e' := by exact_mod_cast D.rank_mem.1
  have hsq : 20 * (2 * n + 1) ^ 2 < A := calc
    _ ≤ 80 * (x : ℝ) ^ 12 := by
      have heq : 80 * (x : ℝ) ^ 12 = 20 * (2 * (x : ℝ) ^ 6) ^ 2 := by ring
      rw [heq]
      gcongr
      linarith
    _ < (x : ℝ) * (x : ℝ) ^ 12 := by gcongr; linarith
    _ = (x : ℝ) ^ 13 := (pow_succ' _ 12).symm
    _ ≤ A := pow_le_pow_right₀ hx₁ (by decide)
  refine ⟨lt_of_le_of_lt ?_ hsq, hsq, ?_, ?_⟩
  · have hn : 0 ≤ n := by positivity
    nlinarith only [hn, sq_nonneg n]
  · calc
      _ ≤ 2 * (x : ℝ) ^ 12 * (x : ℝ) ^ 6 + 2 := by gcongr; exact D.host_place_count_le
      _ ≤ 4 * (x : ℝ) ^ 18 := by
        rw [mul_assoc, ← pow_add]
        norm_num only [Nat.reduceAdd]
        linarith
      _ ≤ (x : ℝ) * (x : ℝ) ^ 18 := by gcongr; linarith
      _ = (x : ℝ) ^ 19 := (pow_succ' _ 18).symm
      _ ≤ A := pow_le_pow_right₀ hx₁ (by decide)
  · calc
      _ ≤ 504 * A := by
        have hs : (n + 1) ^ 3 ≤ A := calc
          _ ≤ ((x : ℝ) ^ 6) ^ 3 := by gcongr
          _ = (x : ℝ) ^ 18 := by rw [← pow_mul]
          _ ≤ A := pow_le_pow_right₀ hx₁ (by decide)
        linarith
      _ ≤ (x : ℝ) * A := by gcongr; linarith
      _ = (x : ℝ) ^ 21 := (pow_succ' _ 20).symm
      _ ≤ (x : ℝ) ^ 40 := pow_le_pow_right₀ hx₁ (by decide)
      _ = ((x : ℝ) ^ 5) ^ 8 := by rw [← pow_mul]
      _ ≤ _ := by gcongr

/-- With `A = x^20` and a local size bound `β ≤ b^x`, choose `ρ = β^(20A(f+1))`.
Then `ρ^(3n+2)` is at most the absolute value of the deep level
generator at every complex embedding of the host. Here `n` is the target rank and `f`
the number of infinite places. -/
theorem detection_threshold_pow_le_norm_deepLevelGenerator (D : AdmissibleData P vacuumBound x)
    {β : ℝ≥0} (hβ : (β : ℝ) ≤ (D.b : ℝ) ^ x) (σ : P.hostField (22 * D.e) →+* ℂ) :
    let E := P.hostField (22 * D.e)
    let n := (3 : ℝ) ^ D.e'
    let f := (Fintype.card (InfinitePlace E) : ℝ)
    (((β : ℝ) ^ (20 * (x : ℝ) ^ 20 * (f + 1))) ^ (3 * n + 2)) ≤
      ‖σ (D.deepLevelGenerator : E)‖ := by
  intro E n f
  have hx := D.cutoff_ge_4096
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hf : f + 1 ≤ 2 * (x : ℝ) ^ 12 := by
    linarith [D.host_place_count_le, (one_le_pow₀ hx₁ : 1 ≤ (x : ℝ) ^ 12)]
  have hn : 3 * n + 2 ≤ 3 * (x : ℝ) ^ 6 := by linarith [D.targetRank_add_one_le]
  have hxb : (x : ℝ) ^ 40 ≤ D.b := by
    exact_mod_cast D.pow_x_le_b (by decide : 40 ≤ 10 ^ 6)
  have hexp : (x : ℝ) * (20 * (x : ℝ) ^ 20 * (f + 1)) * (3 * n + 2) ≤ 10 * D.b := calc
    _ ≤ x * (20 * (x : ℝ) ^ 20 * (2 * (x : ℝ) ^ 12)) * (3 * (x : ℝ) ^ 6) := by gcongr
    _ = 120 * (x : ℝ) ^ 39 := by ring
    _ ≤ 10 * (x : ℝ) ^ 40 := by
      rw [pow_succ' (x : ℝ) 39, ← mul_assoc]
      gcongr
      linarith
    _ ≤ _ := by gcongr
  calc
    _ ≤ (((D.b : ℝ) ^ x) ^ (20 * (x : ℝ) ^ 20 * (f + 1))) ^ (3 * n + 2) := by gcongr
    _ ≤ (D.b : ℝ) ^ (10 * D.b) := by
      rw [← rpow_natCast (D.b : ℝ) x, ← rpow_mul (by positivity), ← rpow_mul (by positivity),
        ← rpow_natCast (D.b : ℝ) (10 * D.b), Nat.cast_mul, Nat.cast_ofNat]
      have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
      exact rpow_le_rpow_of_exponent_le hb (by simpa only [mul_assoc] using hexp)
    _ ≤ _ := D.pow_le_norm_deepLevelGenerator σ

/-- Even at size cutoff `β = b^x`, the half-gap `n^8` pays the local pairing requirement
`10^30 ((2n+1)^2 log β)^3` after reserving `500(n+1)^3` for the separated parameters. -/
theorem detection_pairing_gap_le (D : AdmissibleData P vacuumBound x) :
    let n := (3 : ℝ) ^ D.e'
    500 * (n + 1) ^ 3 + 10 ^ 30 * ((2 * n + 1) ^ 2 * log ((D.b : ℝ) ^ x)) ^ 3 ≤ n ^ 8 := by
  intro n
  have hx := D.cutoff_ge_4096
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hx₅ : (1 : ℝ) ≤ (x : ℝ) ^ 5 := one_le_pow₀ hx₁
  have hg : (x : ℝ) ^ 5 ≤ (3 : ℝ) ^ D.e' := by exact_mod_cast D.rank_mem.1
  have hr : (3 : ℝ) ^ D.e' ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have hlog := D.log_b_le_cutoff
  have hsize : (2 * n + 1) ^ 2 * log ((D.b : ℝ) ^ x) ≤ 49 * (x : ℝ) ^ 12 := calc
    _ ≤ (7 * (x : ℝ) ^ 5) ^ 2 * ((x : ℝ) * x) := by
      rw [log_pow]
      gcongr
      linarith
    _ = _ := by ring
  have hlog₀ : 0 ≤ log ((D.b : ℝ) ^ x) := by
    rw [log_pow]
    exact mul_nonneg (Nat.cast_nonneg x) (log_natCast_nonneg D.b)
  have hpair : 10 ^ 30 * ((2 * n + 1) ^ 2 * log ((D.b : ℝ) ^ x)) ^ 3 ≤ (x : ℝ) ^ 37 := calc
    _ ≤ 10 ^ 30 * (49 * (x : ℝ) ^ 12) ^ 3 := by gcongr
    _ = (10 ^ 30 * 49 ^ 3) * (x : ℝ) ^ 36 := by ring
    _ ≤ (x : ℝ) * (x : ℝ) ^ 36 := by
      gcongr
      exact (by norm_num : (10 ^ 30 * 49 ^ 3 : ℝ) ≤ (10 ^ 12) ^ 4).trans
        D.ten_pow_twelve_pow_four_le_cutoff
    _ = _ := (pow_succ' _ 36).symm
  have hsep : 500 * (n + 1) ^ 3 ≤ (x : ℝ) ^ 37 := calc
    _ ≤ 500 * ((x : ℝ) ^ 6) ^ 3 := by gcongr; exact D.targetRank_add_one_le
    _ ≤ (x : ℝ) * ((x : ℝ) ^ 6) ^ 3 := by gcongr; linarith
    _ = (x : ℝ) ^ 19 := by ring
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)
  calc
    _ ≤ (x : ℝ) ^ 37 + (x : ℝ) ^ 37 := add_le_add hsep hpair
    _ ≤ (x : ℝ) ^ 38 := by
      rw [← two_mul, pow_succ' (x : ℝ) 37]
      gcongr
      linarith
    _ ≤ (x : ℝ) ^ 40 := pow_le_pow_right₀ hx₁ (by decide)
    _ = ((x : ℝ) ^ 5) ^ 8 := by rw [← pow_mul]
    _ ≤ _ := by gcongr

end TauCeti.OneSidedBound.AdmissibleData
