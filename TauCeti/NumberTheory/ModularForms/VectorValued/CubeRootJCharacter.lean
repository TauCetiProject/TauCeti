/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.LaurentSeries.Ramified
import Mathlib.Combinatorics.Enumerative.Composition

/-!
# The cubic character attached to `E₄ / η⁸`

This file defines the analytic cube root `E₄ / η⁸` of the normalized modular invariant and its
order-three eta-multiplier character.  The character is proved trivial on the principal
congruence subgroup of level three; no equality with its kernel is asserted.

The file also constructs its integral `q₃`-Laurent expansion, proves positivity and support in
degrees `-1 + 3n` with initial coefficients `1, 248, 4124, 34752`, establishes meromorphy at every
modular cusp, and characterizes the function by holomorphy, character equivariance, and its
normalized principal part at infinity in `eq_cubeRootJ_of_character_and_principalPart`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, equation (1.0.3) and the following discussion, pp. 628–629.
-/

public noncomputable section

open Complex UpperHalfPlane MatrixGroups ModularGroup Matrix.SpecialLinearGroup _root_.ModularForm
open Finset PowerSeries
open scoped Manifold MatrixGroups ModularForm
open scoped ArithmeticFunction.sigma
open scoped LaurentSeries

namespace TauCeti.ModularForm

/-- The analytic cube root `E₄ / η⁸` of the normalized modular invariant. -/
def cubeRootJ (τ : ℍ) : ℂ := E₄ τ / η τ ^ 8

/-- The cubic character, the inverse fourth power of the character `ε²`. -/
def cubeRootJCharacter : SL(2, ℤ) →* ℂˣ where
  toFun γ := (etaMultiplierSqHom γ)⁻¹ ^ 4
  map_one' := by simp
  map_mul' γ δ := by simp [mul_pow, mul_comm]

/-- The natural-coefficient Eisenstein factor `1 + 240 ∑ σ₃(n) Xⁿ`. -/
def cubeRootJEisensteinSeries : ℕ⟦X⟧ :=
  1 + 240 * TauCeti.divisorSumSeries 3

/-- The integral power series in the identity
`E₄ / η⁸ = q⁻¹/³ * cubeRootJIntegralSeries(q)`. -/
def cubeRootJIntegralSeries : ℕ⟦X⟧ :=
  cubeRootJEisensteinSeries * (Nat.Partition.partCountGenFun 1) ^ 8

/-- The `n`-th natural coefficient of the analytic cube root of `j`. -/
def cubeRootJCoeff (n : ℕ) : ℕ :=
  coeff n cubeRootJIntegralSeries

/-- The formal `q₃`-Laurent series of `E₄ / η⁸`: its exponents are exactly `-1 + 3n`.
The analytic germ below proves that these are the coefficients of the actual function. -/
noncomputable def cubeRootJQ3Series : LaurentSeries ℕ :=
  HahnSeries.single (-1) 1 *
    LaurentSeries.expand ℕ 3 (cubeRootJIntegralSeries : LaurentSeries ℕ)

/-- The coefficient in degree `-1 + 3n` is the natural coefficient `cubeRootJCoeff n`. -/
theorem cubeRootJQ3Series_coeff (n : ℕ) :
    cubeRootJQ3Series.coeff (-1 + 3 * (n : ℤ)) = cubeRootJCoeff n := by
  rw [cubeRootJQ3Series, HahnSeries.coeff_single_mul, one_mul]
  convert LaurentSeries.coeff_expand_mul 3
    (cubeRootJIntegralSeries : LaurentSeries ℕ) (n : ℤ) using 1 <;>
    simp [cubeRootJCoeff]

/-- All degrees outside the congruence class `-1 mod 3` have zero coefficient. -/
theorem cubeRootJQ3Series_coeff_eq_zero_of_not_dvd {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k + 1) :
    cubeRootJQ3Series.coeff k = 0 := by
  rw [cubeRootJQ3Series, HahnSeries.coeff_single_mul, one_mul]
  apply LaurentSeries.coeff_expand_of_not_dvd
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hk

/-- The `q₃`-Laurent series has no terms below its leading degree `-1`. -/
theorem cubeRootJQ3Series_coeff_eq_zero_of_lt {k : ℤ} (hk : k < -1) :
    cubeRootJQ3Series.coeff k = 0 := by
  rw [cubeRootJQ3Series, HahnSeries.coeff_single_mul, one_mul]
  by_cases hd : (3 : ℤ) ∣ k - -1
  · obtain ⟨j, hj⟩ := hd
    rw [hj]
    calc
      _ = (cubeRootJIntegralSeries : LaurentSeries ℕ).coeff j := by
        simpa using LaurentSeries.coeff_expand_mul (R := ℕ) (3 : ℕ+)
          (cubeRootJIntegralSeries : LaurentSeries ℕ) j
      _ = 0 := by rw [PowerSeries.coeff_coe]; simp [show j < 0 by omega]
  · exact LaurentSeries.coeff_expand_of_not_dvd 3 _ hd

private theorem partCountGenFun_one_coeff_pos (n : ℕ) :
    0 < coeff n (Nat.Partition.partCountGenFun (1 : ℕ)) := by
  rw [Nat.Partition.coeff_partCountGenFun]
  simp only [one_pow, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fintype.card_pos_iff]
  exact ⟨Nat.Partition.ofSums n {n} (by simp)⟩

private theorem coeff_pow_pos (f : ℕ⟦X⟧) (hf : ∀ n, 0 < coeff n f)
    (k : ℕ) (hk : 0 < k) (n : ℕ) : 0 < coeff n (f ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        simpa using hf n
      · rw [pow_succ, coeff_mul]
        have hterm : 0 < coeff n (f ^ k) * coeff 0 f :=
          Nat.mul_pos (ih (Nat.pos_of_ne_zero hk0)) (hf 0)
        refine hterm.trans_le ?_
        exact Finset.single_le_sum
          (f := fun p : ℕ × ℕ ↦ coeff p.1 (f ^ k) * coeff p.2 f)
          (s := (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ))) (a := (n, 0))
          (fun p _hp ↦ Nat.zero_le _)
          (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero n))

private theorem coeff_mul_pos (f g : ℕ⟦X⟧) (hf : ∀ n, 0 < coeff n f)
    (hg0 : 0 < coeff 0 g) (n : ℕ) : 0 < coeff n (f * g) := by
  rw [coeff_mul]
  have hterm : 0 < coeff n f * coeff 0 g := Nat.mul_pos (hf n) hg0
  refine hterm.trans_le ?_
  exact Finset.single_le_sum
    (f := fun p : ℕ × ℕ ↦ coeff p.1 f * coeff p.2 g)
    (s := (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ))) (a := (n, 0))
    (fun p _hp ↦ Nat.zero_le _)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero n))

private theorem cubeRootJEisensteinSeries_coeff_pos (n : ℕ) :
    0 < coeff n cubeRootJEisensteinSeries := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cubeRootJEisensteinSeries, coeff_zero_eq_constantCoeff,
      TauCeti.constantCoeff_divisorSumSeries]
  · simp only [cubeRootJEisensteinSeries, map_add, coeff_one, hn, ite_false,
      coeff_ofNat_mul, TauCeti.coeff_divisorSumSeries, zero_add]
    exact Nat.mul_pos (by norm_num) (ArithmeticFunction.sigma_pos 3 n hn)

/-- Every coefficient of the integral series for `E₄ / η⁸` is a positive natural number. -/
theorem cubeRootJCoeff_pos (n : ℕ) : 0 < cubeRootJCoeff n := by
  exact coeff_mul_pos cubeRootJEisensteinSeries ((Nat.Partition.partCountGenFun 1) ^ 8)
    cubeRootJEisensteinSeries_coeff_pos
    (coeff_pow_pos _ partCountGenFun_one_coeff_pos 8 (by norm_num) 0) n

/-- After casting to `ℂ`, the natural Eisenstein factor is the native `q`-expansion of `E₄`. -/
theorem cubeRootJEisensteinSeries_map :
    cubeRootJEisensteinSeries.map (Nat.castRingHom ℂ) = qExpansion 1 E₄ := by
  rw [qExpansion_E₄_eq]
  ext n
  simp only [cubeRootJEisensteinSeries, map_add, map_mul, map_one, map_ofNat,
    PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
    TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- The complex cast of the integral series is the native `E₄` expansion times the eighth
power of the unrestricted partition series. -/
theorem cubeRootJIntegralSeries_map :
    cubeRootJIntegralSeries.map (Nat.castRingHom ℂ) =
      qExpansion 1 E₄ *
        (Nat.Partition.partCountGenFun (1 : ℕ)).map (Nat.castRingHom ℂ) ^ 8 := by
  rw [cubeRootJIntegralSeries, map_mul, map_pow, cubeRootJEisensteinSeries_map]

private theorem partition_card_le_two_pow (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  calc
    Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
      Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)

/-- The unrestricted partition series converges absolutely whenever `‖q‖ < 1/2`.  This
smaller disc suffices for the analytic germ at the cusp. -/
theorem summable_norm_partCountGenFun_map {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    Summable fun n : ℕ ↦
      ‖coeff n ((Nat.Partition.partCountGenFun (1 : ℕ)).map (Nat.castRingHom ℂ)) • q ^ n‖ := by
  have hgeom : Summable fun n : ℕ ↦ (2 * ‖q‖) ^ n :=
    summable_geometric_of_lt_one (mul_nonneg (by norm_num) (norm_nonneg q)) (by linarith)
  refine hgeom.of_nonneg_of_le (fun n ↦ norm_nonneg _) fun n ↦ ?_
  have hcoeff :
      coeff n ((Nat.Partition.partCountGenFun (1 : ℕ)).map (Nat.castRingHom ℂ)) =
        (Fintype.card (Nat.Partition n) : ℂ) := by
    simp [Nat.Partition.coeff_partCountGenFun]
  rw [hcoeff, smul_eq_mul, norm_mul, Complex.norm_natCast, norm_pow, mul_pow]
  gcongr
  exact_mod_cast partition_card_le_two_pow n

/-- The analytic partition generating function near the cusp. -/
noncomputable def partitionSeriesAt (q : ℂ) : ℂ :=
  ((Nat.Partition.partCountGenFun (1 : ℕ)).map (Nat.castRingHom ℂ)).evalAt q

/-- On the cusp disc, the actual partition-number series sums to `partitionSeriesAt`. -/
theorem hasSum_partitionSeriesAt {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℂ) * q ^ n) (partitionSeriesAt q) := by
  have h := PowerSeries.hasSum_evalAt_of_summable_norm (summable_norm_partCountGenFun_map hq)
  simpa [partitionSeriesAt, Nat.Partition.coeff_partCountGenFun] using h

/-- The complex Eisenstein factor of the cube-root series converges absolutely on the open
unit disc. -/
theorem summable_norm_cubeRootJEisensteinSeries_map {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖coeff n (cubeRootJEisensteinSeries.map (Nat.castRingHom ℂ)) • q ^ n‖ := by
  rw [← summable_nat_add_iff 1]
  have h := (TauCeti.summable_divisorSumSeries (K := ℂ) 3 hq).norm
  have hs := (h.mul_left ‖(240 : ℂ)‖).comp_injective Nat.succ_injective
  refine hs.congr fun n ↦ ?_
  rw [PowerSeries.coeff_map]
  simp [cubeRootJEisensteinSeries, TauCeti.coeff_divisorSumSeries,
    smul_eq_mul, Nat.succ_eq_add_one]
  ring

private theorem summable_norm_coeff_pow_smul_pow {f : ℂ⟦X⟧} {q : ℂ}
    (hf : Summable fun n ↦ ‖coeff n f • q ^ n‖) :
    ∀ k : ℕ, Summable fun n ↦ ‖coeff n (f ^ k) • q ^ n‖
  | 0 => by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [hn]
  | k + 1 => by
      simpa [pow_succ] using PowerSeries.summable_norm_coeff_mul_smul_pow
        (summable_norm_coeff_pow_smul_pow hf k) hf

private theorem evalAt_pow_of_summable_norm {f : ℂ⟦X⟧} {q : ℂ}
    (hf : Summable fun n ↦ ‖coeff n f • q ^ n‖) :
    ∀ k : ℕ, (f ^ k).evalAt q = (f.evalAt q) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, PowerSeries.evalAt_mul_of_summable_norm
        (summable_norm_coeff_pow_smul_pow hf k) hf,
        evalAt_pow_of_summable_norm hf k, pow_succ]

/-- The analytic value of the complex cast of the integral cube-root series. -/
noncomputable def cubeRootJSeriesAt (q : ℂ) : ℂ :=
  (cubeRootJIntegralSeries.map (Nat.castRingHom ℂ)).evalAt q

/-- The mapped integral series actually sums to `cubeRootJSeriesAt` on the cusp disc. -/
theorem hasSum_cubeRootJSeriesAt {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦
      coeff n (cubeRootJIntegralSeries.map (Nat.castRingHom ℂ)) • q ^ n)
      (cubeRootJSeriesAt q) := by
  have he := summable_norm_cubeRootJEisensteinSeries_map (hq.trans (by norm_num))
  have hb := summable_norm_partCountGenFun_map hq
  unfold cubeRootJSeriesAt
  apply PowerSeries.hasSum_evalAt_of_summable_norm
  rw [cubeRootJIntegralSeries_map, ← cubeRootJEisensteinSeries_map]
  exact PowerSeries.summable_norm_coeff_mul_smul_pow he
    (summable_norm_coeff_pow_smul_pow hb 8)

/-- Evaluating the integral series is the product of the analytic Eisenstein and partition
factors on the cusp disc. -/
theorem cubeRootJSeriesAt_eq {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    cubeRootJSeriesAt q =
      (cubeRootJEisensteinSeries.map (Nat.castRingHom ℂ)).evalAt q *
        partitionSeriesAt q ^ 8 := by
  have he := summable_norm_cubeRootJEisensteinSeries_map (hq.trans (by norm_num))
  have hb := summable_norm_partCountGenFun_map hq
  rw [cubeRootJSeriesAt, cubeRootJIntegralSeries_map, ← cubeRootJEisensteinSeries_map,
    PowerSeries.evalAt_mul_of_summable_norm he
      (summable_norm_coeff_pow_smul_pow hb 8),
    evalAt_pow_of_summable_norm hb 8]
  rfl

private theorem cubeRootJIntegralSeries_map_term (n : ℕ) (q : ℂ) :
    coeff n (cubeRootJIntegralSeries.map (Nat.castRingHom ℂ)) • q ^ n =
      (cubeRootJCoeff n : ℂ) * q ^ n := by
  simp [cubeRootJCoeff, PowerSeries.coeff_map, smul_eq_mul]

private theorem formalEuler_coeff_norm_le (n : ℕ) :
    ‖coeff n (TauCeti.formalQPochhammerTail (1 : ℂ))‖ ≤
      Fintype.card (Nat.Partition n) := by
  have hseries : TauCeti.formalQPochhammerTail (1 : ℂ) =
      Nat.Partition.distinctPartGenFun (-1 : ℂ) := by
    simpa using (Nat.Partition.distinctPartGenFun_eq_formalQPochhammerTail (-1 : ℂ)).symm
  rw [hseries, Nat.Partition.coeff_distinctPartGenFun]
  calc
    ‖∑ p ∈ Nat.Partition.distincts n, (-1 : ℂ) ^ p.parts.card‖ ≤
        ∑ p ∈ Nat.Partition.distincts n, ‖(-1 : ℂ) ^ p.parts.card‖ := norm_sum_le _ _
    _ = (Nat.Partition.distincts n).card := by simp
    _ ≤ Fintype.card (Nat.Partition n) := by
      exact_mod_cast card_le_univ (Nat.Partition.distincts n)

/-- The formal Euler factor converges absolutely whenever `‖q‖ < 1/2`. -/
theorem summable_norm_formalEuler {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    Summable fun n : ℕ ↦ ‖coeff n (TauCeti.formalQPochhammerTail (1 : ℂ)) • q ^ n‖ := by
  have hgeom : Summable fun n : ℕ ↦ (2 * ‖q‖) ^ n :=
    summable_geometric_of_lt_one (mul_nonneg (by norm_num) (norm_nonneg q)) (by linarith)
  refine hgeom.of_nonneg_of_le (fun n ↦ norm_nonneg _) fun n ↦ ?_
  rw [smul_eq_mul, norm_mul, norm_pow, mul_pow]
  gcongr
  exact (formalEuler_coeff_norm_le n).trans (by exact_mod_cast partition_card_le_two_pow n)

/-- Evaluating the formal Euler factor on the open unit disc gives Euler's infinite product. -/
theorem evalAt_formalEuler_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    (TauCeti.formalQPochhammerTail (1 : ℂ)).evalAt q =
      ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  rw [TauCeti.formalQPochhammerTail_one, PowerSeries.evalAt_def]
  change (∑' n, coeff n (pentagonalSeries ℂ) * q ^ n) = _
  rw [← eulerFunction_def, eulerFunction_eq_tprod hq]

/-- On the cusp disc, the analytic partition series is inverse to the evaluated formal
Euler factor. -/
theorem partitionSeriesAt_mul_formalEuler {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    partitionSeriesAt q *
      (TauCeti.formalQPochhammerTail (1 : ℂ)).evalAt q = 1 := by
  have hp := summable_norm_partCountGenFun_map hq
  have he := summable_norm_formalEuler hq
  have hmap :
      (Nat.Partition.partCountGenFun (1 : ℕ)).map (Nat.castRingHom ℂ) =
        Nat.Partition.partCountGenFun (1 : ℂ) := by
    ext n
    simp [Nat.Partition.coeff_partCountGenFun]
  have hmul := PowerSeries.evalAt_mul_of_summable_norm hp he
  rw [hmap, Nat.Partition.partCountGenFun_mul_formalQPochhammerTail] at hmul
  simpa [partitionSeriesAt, hmap] using hmul.symm

/-- On the cusp disc, the analytic partition-number series is inverse to Euler's actual
infinite product. -/
theorem partitionSeriesAt_mul_eulerProduct {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    partitionSeriesAt q * (∏' n : ℕ, (1 - q ^ (n + 1))) = 1 := by
  rw [← evalAt_formalEuler_eq_tprod (hq.trans (by norm_num))]
  exact partitionSeriesAt_mul_formalEuler hq

/-- At the actual cusp parameter, the analytic value of the integral series is the native
`E₄` value times the eighth power of the partition series. -/
theorem cubeRootJSeriesAt_qParam (τ : ℍ)
    (hq : ‖cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))‖ < 1 / 2) :
    cubeRootJSeriesAt (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))) =
      E₄ τ * partitionSeriesAt (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))) ^ 8 := by
  rw [cubeRootJSeriesAt_eq hq]
  congr 1
  rw [cubeRootJEisensteinSeries_map]
  have hformal := PowerSeries.hasSum_evalAt_of_summable_norm
    (summable_norm_cubeRootJEisensteinSeries_map (hq.trans (by norm_num)))
  rw [cubeRootJEisensteinSeries_map] at hformal
  have hnative := _root_.ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ
  exact hformal.unique (by
    simpa only [Function.Periodic.qParam, ofReal_one, div_one, smul_eq_mul] using hnative)

/-- The natural coefficients of the integral series sum to the actual analytic `E₄` and
partition factors at the cusp parameter. -/
theorem hasSum_cubeRootJCoeff_qParam (τ : ℍ)
    (hq : ‖cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))‖ < 1 / 2) :
    HasSum
      (fun n : ℕ ↦ (cubeRootJCoeff n : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ)) ^ n)
      (E₄ τ * partitionSeriesAt (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))) ^ 8) := by
  have h := hasSum_cubeRootJSeriesAt hq
  rw [cubeRootJSeriesAt_qParam τ hq] at h
  exact HasSum.congr_fun h fun n ↦ cubeRootJIntegralSeries_map_term n _

/-- The actual cusp germ of `E₄ / η⁸`: on the smaller cusp disc it is the branch
`exp (-2πiτ/3)` times `E₄(τ)` and the eighth power of the analytic partition series. -/
theorem cubeRootJ_eq_exp_mul_partitionSeriesAt (τ : ℍ)
    (hq : ‖cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))‖ < 1 / 2) :
    cubeRootJ τ = cexp (-(2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3)) *
      (E₄ τ * partitionSeriesAt (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))) ^ 8) := by
  let q := cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))
  let P := ∏' n : ℕ, (1 - q ^ (n + 1))
  have hBP : partitionSeriesAt q * P = 1 := partitionSeriesAt_mul_eulerProduct hq
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero] at hBP
    exact zero_ne_one hBP
  have hPinv : P⁻¹ = partitionSeriesAt q := by
    apply (mul_left_cancel₀ hP)
    rw [mul_inv_cancel₀ hP, mul_comm, hBP]
  have hexp : cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 24) ^ 8 =
      cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have heta : _root_.ModularForm.eta (τ : ℂ) ^ 8 =
      cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3) * P ^ 8 := by
    rw [eta_eq_exp_mul_tprod, mul_pow, hexp]
  have hexpInv : (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3))⁻¹ =
      cexp (-(2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3)) := by
    rw [Complex.exp_neg]
  rw [cubeRootJ, heta, div_eq_mul_inv, mul_inv_rev, ← inv_pow, hPinv, hexpInv]
  ring

/-- The actual function `E₄ / η⁸` is the leading cubic branch times the series of its natural
coefficients. -/
theorem cubeRootJ_eq_exp_mul_tsum (τ : ℍ)
    (hq : ‖cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))‖ < 1 / 2) :
    cubeRootJ τ = cexp (-(2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3)) *
      ∑' n : ℕ, (cubeRootJCoeff n : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ)) ^ n := by
  rw [cubeRootJ_eq_exp_mul_partitionSeriesAt τ hq,
    (hasSum_cubeRootJCoeff_qParam τ hq).tsum_eq]

/-- In the cubic local parameter, the actual function is the series with
degrees `-1 + 3n`; `cubeRootJQ3Series_coeff` identifies its formal coefficients. -/
theorem cubeRootJ_eq_tsum_qParam_three (τ : ℍ)
    (hq : ‖cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))‖ < 1 / 2) :
    cubeRootJ τ = ∑' n : ℕ,
      cexp (-(2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3)) *
        (cubeRootJCoeff n : ℂ) *
          cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3) ^ (3 * n) := by
  rw [cubeRootJ_eq_exp_mul_tsum τ hq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hexp : cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ)) =
      cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3) ^ 3 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [hexp, ← pow_mul]
  ring

/-- Multiplication by the inverse cubic pole gives the integral power-series branch. -/
theorem cubeRootJ_normalized_eq_seriesAt (τ : ℍ)
    (hq : ‖cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))‖ < 1 / 2) :
    cubeRootJ τ * cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3) =
      cubeRootJSeriesAt (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))) := by
  rw [cubeRootJ_eq_exp_mul_partitionSeriesAt τ hq, ← cubeRootJSeriesAt_qParam τ hq,
    mul_assoc]
  calc
    _ = (cexp (-(2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3)) *
          cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ) / 3)) *
        cubeRootJSeriesAt (cexp (2 * (Real.pi : ℂ) * I * (τ : ℂ))) := by ring
    _ = _ := by rw [← Complex.exp_add]; ring_nf; simp

private theorem partition_sort_parts_two (μ : Nat.Partition 2) :
    μ.parts.sort (· ≥ ·) = [2] ∨ μ.parts.sort (· ≥ ·) = [1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx => μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 2 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem partition_sort_parts_three (μ : Nat.Partition 3) :
    μ.parts.sort (· ≥ ·) = [3] ∨ μ.parts.sort (· ≥ ·) = [2, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx => μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 3 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private theorem partition_eq_of_sort_parts_eq_list {n : ℕ} {μ ν : Nat.Partition n} {l : List ℕ}
    (h : μ.parts.sort (· ≥ ·) = l) (hν : ν.parts = (l : Multiset ℕ)) : μ = ν := by
  apply Nat.Partition.ext
  calc
    μ.parts = (μ.parts.sort (· ≥ ·) : Multiset ℕ) := (Multiset.sort_eq _ _).symm
    _ = (l : Multiset ℕ) := congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    _ = ν.parts := hν.symm

private theorem partition_card_two : Fintype.card (Nat.Partition 2) = 2 := by
  let p₂ : Nat.Partition 2 := ⟨{2}, by simp, by simp⟩
  let p₁₁ : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩
  have hu : (Finset.univ : Finset (Nat.Partition 2)) = {p₂, p₁₁} := by
    ext μ
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases partition_sort_parts_two μ with h | h
    · exact Or.inl (partition_eq_of_sort_parts_eq_list h (by rfl))
    · exact Or.inr (partition_eq_of_sort_parts_eq_list h (by rfl))
  rw [Fintype.card, hu]
  have hne : p₂ ≠ p₁₁ := by
    intro h
    have hp := congrArg Nat.Partition.parts h
    simp [p₂, p₁₁] at hp
  simp [hne]

private theorem partition_card_three : Fintype.card (Nat.Partition 3) = 3 := by
  let p₃ : Nat.Partition 3 := ⟨{3}, by simp, by simp⟩
  let p₂₁ : Nat.Partition 3 := ⟨{2, 1}, by simp, by simp⟩
  let p₁₁₁ : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩
  have hu : (Finset.univ : Finset (Nat.Partition 3)) = {p₃, p₂₁, p₁₁₁} := by
    ext μ
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases partition_sort_parts_three μ with h | h | h
    · exact Or.inl (partition_eq_of_sort_parts_eq_list h (by rfl))
    · exact Or.inr (Or.inl (partition_eq_of_sort_parts_eq_list h (by rfl)))
    · exact Or.inr (Or.inr (partition_eq_of_sort_parts_eq_list h (by rfl)))
  rw [Fintype.card, hu]
  have h₃₂ : p₃ ≠ p₂₁ := by
    intro h
    have hp := congrArg Nat.Partition.parts h
    simp [p₃, p₂₁] at hp
  have h₃₁ : p₃ ≠ p₁₁₁ := by
    intro h
    have hp := congrArg Nat.Partition.parts h
    simp [p₃, p₁₁₁] at hp
  have h₂₁ : p₂₁ ≠ p₁₁₁ := by
    intro h
    have hp := congrArg Nat.Partition.parts h
    have hc := congrArg (Multiset.count 2) hp
    norm_num [p₂₁, p₁₁₁] at hc
  simp [h₃₂, h₃₁, h₂₁]

@[simp] theorem cubeRootJCoeff_zero : cubeRootJCoeff 0 = 1 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique]

/-- The normalized analytic branch has leading coefficient one. -/
@[simp] theorem cubeRootJSeriesAt_zero : cubeRootJSeriesAt 0 = 1 := by
  rw [cubeRootJSeriesAt, PowerSeries.evalAt_at_zero, PowerSeries.constantCoeff_map]
  change ((constantCoeff cubeRootJIntegralSeries : ℕ) : ℂ) = 1
  exact_mod_cast (show constantCoeff cubeRootJIntegralSeries = 1 by
    simpa [cubeRootJCoeff, coeff_zero_eq_constantCoeff] using cubeRootJCoeff_zero)

@[simp] theorem cubeRootJCoeff_one : cubeRootJCoeff 1 = 248 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique]

@[simp] theorem cubeRootJCoeff_two : cubeRootJCoeff 2 = 4124 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique, partition_card_two,
    ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]

@[simp] theorem cubeRootJCoeff_three : cubeRootJCoeff 3 = 34752 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique, partition_card_two,
    partition_card_three, ArithmeticFunction.sigma_apply, Nat.prime_two.divisors,
    Nat.prime_three.divisors]

/-- The leading coefficient in the cubic local parameter is one. -/
@[simp] theorem cubeRootJQ3Series_coeff_neg_one : cubeRootJQ3Series.coeff (-1) = 1 := by
  simpa using cubeRootJQ3Series_coeff 0

/-- The coefficient in cubic degree two is 248. -/
@[simp] theorem cubeRootJQ3Series_coeff_two : cubeRootJQ3Series.coeff 2 = 248 := by
  simpa using cubeRootJQ3Series_coeff 1

/-- The coefficient in cubic degree five is 4124. -/
@[simp] theorem cubeRootJQ3Series_coeff_five : cubeRootJQ3Series.coeff 5 = 4124 := by
  simpa using cubeRootJQ3Series_coeff 2

/-- The coefficient in cubic degree eight is 34752. -/
@[simp] theorem cubeRootJQ3Series_coeff_eight : cubeRootJQ3Series.coeff 8 = 34752 := by
  simpa using cubeRootJQ3Series_coeff 3

/-- The cubic character is the inverse eighth power of the eta multiplier. -/
@[simp]
theorem coe_cubeRootJCharacter (γ : SL(2, ℤ)) :
    (cubeRootJCharacter γ : ℂ) = (etaMultiplier γ ^ 8)⁻¹ := by
  simp [cubeRootJCharacter, ← pow_mul]

/-- `E₄ / η⁸` is holomorphic on the upper half-plane. -/
theorem cubeRootJ_mdifferentiable : MDiff cubeRootJ := by
  exact (ModularForm.holo' E₄).div (mdifferentiable_eta_zpow 8)
    (fun τ ↦ pow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos))

/-- At infinity, `cubeRootJ` grows no faster than `exp ((2 π / 3) Im τ)`. -/
theorem cubeRootJ_isBigO_exp_atImInfty :
    cubeRootJ =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp ((2 * Real.pi / 3) * τ.im) := by
  have hE : (fun τ : ℍ ↦ E₄ τ) =O[UpperHalfPlane.atImInfty] fun _ ↦ (1 : ℝ) :=
    ModularFormClass.bdd_at_infty E₄
  have hη := isBigO_eta_zpow_atImInfty (-8)
  convert hE.mul hη using 1
  · funext τ
    simp [cubeRootJ, div_eq_mul_inv, zpow_neg]
  · funext τ
    simp only [one_mul]
    congr 1
    ring

/-- The cube of `E₄ / η⁸` is the canonical normalized modular invariant. -/
theorem cubeRootJ_cube (τ : ℍ) : cubeRootJ τ ^ 3 = j τ := by
  rw [cubeRootJ, j_apply, div_pow]
  congr 1
  simp only [_root_.ModularForm.discriminant]
  ring

/-- The actual transformation law of `E₄ / η⁸`. -/
theorem cubeRootJ_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    cubeRootJ (γ • τ) = (cubeRootJCharacter γ : ℂ) * cubeRootJ τ := by
  have hγ : mapGL ℝ γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨γ, rfl⟩
  have hE : (⇑E₄ ∣[(4 : ℤ)] (mapGL ℝ γ)) = ⇑E₄ :=
    SlashInvariantForm.slash_action_eqn E₄ _ hγ
  change E₄ (γ • τ) / η (γ • τ : ℍ) ^ (2 * 4) =
    (cubeRootJCharacter γ : ℂ) * (E₄ τ / η τ ^ (2 * 4))
  calc
    _ = (etaMultiplier γ ^ (2 * 4))⁻¹ *
        (((⇑E₄ ∣[(4 : ℤ)] γ) τ) / η τ ^ (2 * 4)) :=
      div_eta_smul_zpow_two_mul (⇑E₄) γ τ 4
    _ = _ := by
      change (etaMultiplier γ ^ (2 * 4))⁻¹ *
        (((⇑E₄ ∣[(4 : ℤ)] (mapGL ℝ γ)) τ) / η τ ^ (2 * 4)) = _
      rw [hE, coe_cubeRootJCharacter]
      norm_num

/-- The actual transformation law expressed as a weight-zero slash identity. -/
theorem cubeRootJ_slash_zero (γ : SL(2, ℤ)) :
    cubeRootJ ∣[(0 : ℤ)] γ = (cubeRootJCharacter γ : ℂ) • cubeRootJ := by
  funext τ
  rw [_root_.ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, cubeRootJ_smul]
  rfl

/-- Every weight-zero translate of `cubeRootJ` has one common exponential growth rate at
infinity. -/
theorem cubeRootJ_slash_zero_isBigO_exp_atImInfty (γ : SL(2, ℤ)) :
    (cubeRootJ ∣[(0 : ℤ)] γ) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp ((2 * Real.pi / 3) * τ.im) := by
  rw [cubeRootJ_slash_zero]
  exact cubeRootJ_isBigO_exp_atImInfty.const_smul_left (cubeRootJCharacter γ : ℂ)

/-- The every-cusp exponential-growth field required by the weak-form structure. -/
theorem cubeRootJ_exists_isBigO_exp (γ : SL(2, ℤ)) :
    ∃ C : ℝ, (cubeRootJ ∣[(0 : ℤ)] γ) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (C * τ.im) :=
  ⟨2 * Real.pi / 3, cubeRootJ_slash_zero_isBigO_exp_atImInfty γ⟩

/-- The cubic character is trivial on the principal congruence subgroup of level three. -/
theorem cubeRootJCharacter_eq_one_of_mem_Gamma_three {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 3) : cubeRootJCharacter γ = 1 := by
  apply Units.ext
  rw [coe_cubeRootJCharacter]
  have hε := etaMultiplier_zpow_eq_one_of_mem_Gamma (r := 8) (by decide) (by norm_num) hγ
  rw [show etaMultiplier γ ^ 8 = 1 by simpa using hε]
  norm_num

/-- On the principal congruence subgroup of level three, `cubeRootJ` is invariant under the
weight-zero slash action. -/
theorem cubeRootJ_slash_zero_eq_of_mem_Gamma_three {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 3) : cubeRootJ ∣[(0 : ℤ)] γ = cubeRootJ := by
  funext τ
  rw [_root_.ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
  rw [cubeRootJ_smul, cubeRootJCharacter_eq_one_of_mem_Gamma_three hγ]
  simp

/-- Every value of the character has cube one. -/
theorem cubeRootJCharacter_cube (γ : SL(2, ℤ)) : cubeRootJCharacter γ ^ 3 = 1 := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, coe_cubeRootJCharacter, inv_pow]
  rw [← pow_mul, show 8 * 3 = 24 by norm_num, etaMultiplier_pow_twentyFour]
  simp

/-- The character is trivial on `S`. -/
@[simp]
theorem cubeRootJCharacter_S : cubeRootJCharacter S = 1 := by
  apply Units.ext
  rw [coe_cubeRootJCharacter]
  have hε : etaMultiplier S ^ 8 = 1 := by
    calc
      etaMultiplier S ^ 8 = (etaMultiplier S ^ 2) ^ 4 := by ring
      _ = (-I) ^ 4 := by rw [etaMultiplier_S_sq]
      _ = 1 := by norm_num
  rw [hε]
  norm_num

/-- The actual function `cubeRootJ` is invariant under inversion. -/
@[simp]
theorem cubeRootJ_S_smul (τ : ℍ) :
    cubeRootJ ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) S • τ) = cubeRootJ τ := by
  change cubeRootJ (S • τ) = cubeRootJ τ
  rw [cubeRootJ_smul, cubeRootJCharacter_S]
  simp

/-- The character is trivial on the central element `-I`. -/
@[simp]
theorem cubeRootJCharacter_neg_one : cubeRootJCharacter (-1) = 1 := by
  apply Units.ext
  rw [coe_cubeRootJCharacter, etaMultiplier_neg_one]
  norm_num

/-- The value at `T` is `exp (-2 π i / 3)`. -/
theorem coe_cubeRootJCharacter_T :
    (cubeRootJCharacter T : ℂ) = cexp (-(2 * (Real.pi : ℂ) * I / 3)) := by
  rw [coe_cubeRootJCharacter, etaMultiplier_T]
  rw [← Complex.exp_natCast_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Translation by one multiplies the actual function `cubeRootJ` by the primitive cubic
factor `exp (-2 π i / 3)`. -/
theorem cubeRootJ_T_smul (τ : ℍ) :
    cubeRootJ (T • τ) = cexp (-(2 * (Real.pi : ℂ) * I / 3)) * cubeRootJ τ := by
  rw [cubeRootJ_smul, coe_cubeRootJCharacter_T]

/-- The value of the cubic character at `T` is nontrivial. -/
theorem cubeRootJCharacter_T_ne_one : cubeRootJCharacter T ≠ 1 := by
  intro h
  have hv := congrArg Units.val h
  rw [coe_cubeRootJCharacter_T] at hv
  have he : cexp (-2 * (Real.pi : ℂ) * I * (1 / 3)) = 1 := by
    rw [show -2 * (Real.pi : ℂ) * I * (1 / 3) = -(2 * (Real.pi : ℂ) * I / 3) by ring]
    exact hv
  obtain ⟨m, hm⟩ := Complex.exp_neg_two_pi_mul_I_mul_eq_one_iff.mp he
  have hmre := congrArg Complex.re hm
  norm_num at hmre
  have hmreal : (3 : ℝ) * (m : ℝ) = 1 := by nlinarith [hmre]
  have hm' : (3 : ℤ) * m = 1 := by exact_mod_cast hmreal
  omega

/-- The cubic character has exact order three. -/
theorem cubeRootJCharacter_order : orderOf cubeRootJCharacter = 3 := by
  apply orderOf_eq_prime
  · apply DFunLike.ext _ _
    intro γ
    exact cubeRootJCharacter_cube γ
  · intro h
    exact cubeRootJCharacter_T_ne_one (by simpa using DFunLike.congr_fun h T)

/-- In its natural cubic cusp coordinate, `cubeRootJ` has period three. -/
theorem periodic_cubeRootJ_comp_ofComplex :
    Function.Periodic (cubeRootJ ∘ UpperHalfPlane.ofComplex) 3 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    have hact : (T ^ (3 : ℤ)) • τ = (3 : ℝ) +ᵥ τ := by
      apply UpperHalfPlane.coe_injective
      rw [coe_T_zpow_smul_eq, UpperHalfPlane.coe_vadd]
      norm_num [add_comm]
    have h := cubeRootJ_smul (T ^ (3 : ℤ)) τ
    rw [hact] at h
    simpa [map_zpow, cubeRootJCharacter_cube] using h

/-- The cubic cusp germ of `cubeRootJ` has only a finite principal part. -/
theorem meromorphicAt_cuspFunction_cubeRootJ :
    MeromorphicAt (UpperHalfPlane.cuspFunction 3 cubeRootJ) 0 :=
  UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp (by norm_num)
    periodic_cubeRootJ_comp_ofComplex
    (Filter.Eventually.of_forall cubeRootJ_mdifferentiable)
    cubeRootJ_isBigO_exp_atImInfty

/-- At every modular cusp, the cubic cusp germ of `cubeRootJ` has only a finite principal part. -/
theorem meromorphicAt_cuspFunction_cubeRootJ_slash (γ : SL(2, ℤ)) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 3 (cubeRootJ ∣[(0 : ℤ)] γ)) 0 := by
  apply UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp (by norm_num)
  · rw [cubeRootJ_slash_zero]
    intro z
    simp only [Function.comp_apply, Pi.smul_apply]
    convert congrArg (fun w : ℂ ↦ (cubeRootJCharacter γ : ℂ) • w)
      (periodic_cubeRootJ_comp_ofComplex z) using 1 <;> norm_num [Function.comp_apply]
  · rw [cubeRootJ_slash_zero]
    exact Filter.Eventually.of_forall (cubeRootJ_mdifferentiable.const_smul _)
  · exact cubeRootJ_slash_zero_isBigO_exp_atImInfty γ

/-- The actual principal-part condition at infinity for a competing cubic-character function.
For a function with the same `T`-character as `cubeRootJ`, boundedness of the difference says
exactly that its exponents are at least `-1/3` and that its coefficient there is one. -/
def HasCubeRootJPrincipalPartAtInfty (G : ℍ → ℂ) : Prop :=
  IsBoundedAtImInfty (G - cubeRootJ)

private theorem sub_cubeRootJ_smul (G : ℍ → ℂ)
    (hGsmul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      G (γ • τ) = (cubeRootJCharacter γ : ℂ) * G τ)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    (G - cubeRootJ) (γ • τ) =
      (cubeRootJCharacter γ : ℂ) * (G - cubeRootJ) τ := by
  simp only [Pi.sub_apply, hGsmul, cubeRootJ_smul]
  ring

private def cubeRootJDifferenceModularForm (G : ℍ → ℂ)
    (hGhol : MDiff G)
    (hGsmul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      G (γ • τ) = (cubeRootJCharacter γ : ℂ) * G τ)
    (hGprincipal : HasCubeRootJPrincipalPartAtInfty G) :
    _root_.ModularForm ((CongruenceSubgroup.Gamma 3).map (mapGL ℝ)) 0 := by
  let d : ℍ → ℂ := G - cubeRootJ
  have hdsmul (γ : SL(2, ℤ)) (τ : ℍ) :
      d (γ • τ) = (cubeRootJCharacter γ : ℂ) * d τ := by
    simpa [d] using sub_cubeRootJ_smul G hGsmul γ τ
  have hdslash (γ : SL(2, ℤ)) :
      d ∣[(0 : ℤ)] γ = (cubeRootJCharacter γ : ℂ) • d := by
    funext τ
    rw [_root_.ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, hdsmul]
    rfl
  exact
    { toFun := d
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        funext τ
        simpa [_root_.ModularForm.slash_apply,
          UpperHalfPlane.σ, Matrix.SpecialLinearGroup.mapGL,
          Matrix.SpecialLinearGroup.det_mapGL,
          cubeRootJCharacter_eq_one_of_mem_Gamma_three hγ] using hdsmul γ τ
      holo' := hGhol.sub cubeRootJ_mdifferentiable
      bdd_at_cusps' := by
        intro c hc
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
        rw [OnePoint.isBoundedAt_iff_exists_SL2Z hcSL]
        obtain ⟨γ, hγ⟩ := isCusp_SL2Z_iff'.mp hcSL
        refine ⟨γ, hγ.symm, ?_⟩
        rw [hdslash]
        simpa only [IsBoundedAtImInfty, Filter.BoundedAtFilter, Pi.smul_apply] using
          hGprincipal.const_smul_left (cubeRootJCharacter γ : ℂ) }

/-- A holomorphic function with the same `SL(2, ℤ)` character as `cubeRootJ` and whose difference
from `cubeRootJ` is bounded at `i∞` is equal to `cubeRootJ`. -/
theorem eq_cubeRootJ_of_character_and_principalPart (G : ℍ → ℂ)
    (hGhol : MDiff G)
    (hGsmul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      G (γ • τ) = (cubeRootJCharacter γ : ℂ) * G τ)
    (hGprincipal : HasCubeRootJPrincipalPartAtInfty G) :
    G = cubeRootJ := by
  let d : ℍ → ℂ := G - cubeRootJ
  have hdsmul (γ : SL(2, ℤ)) (τ : ℍ) :
      d (γ • τ) = (cubeRootJCharacter γ : ℂ) * d τ := by
    simpa [d] using sub_cubeRootJ_smul G hGsmul γ τ
  let D := cubeRootJDifferenceModularForm G hGhol hGsmul hGprincipal
  obtain ⟨c, hc⟩ := D.eq_const_of_weight_zero
  have hdconst (τ : ℍ) : d τ = c := congrFun hc τ
  have hcT : c = (cubeRootJCharacter T : ℂ) * c := by
    calc
      c = d (T • UpperHalfPlane.I) := (hdconst _).symm
      _ = (cubeRootJCharacter T : ℂ) * d UpperHalfPlane.I := hdsmul _ _
      _ = (cubeRootJCharacter T : ℂ) * c := by rw [hdconst]
  have hc0 : c = 0 := by
    have hχ : (cubeRootJCharacter T : ℂ) ≠ 1 := by
      intro h
      apply cubeRootJCharacter_T_ne_one
      apply Units.ext
      simpa using h
    have hmul : ((cubeRootJCharacter T : ℂ) - 1) * c = 0 := by
      linear_combination -hcT
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hχ)
  funext τ
  have := hdconst τ
  exact sub_eq_zero.mp (by simpa [d, hc0] using this)

end TauCeti.ModularForm
