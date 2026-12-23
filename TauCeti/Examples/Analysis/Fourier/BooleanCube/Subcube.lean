/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.EdgeIsoperimetric
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
import TauCeti.Data.Fintype.BigOperators
import TauCeti.Data.ZMod.Two

/-!
# Subcubes of the Boolean cube

For a finite set `T` of coordinates, the points `x` of the cube `ι → ZMod 2` with `x i = 1` for
every `i ∈ T` form a subcube of codimension `k = #T`, a fraction `α = 2⁻ᵏ` of the cube. This file
computes the Fourier-analytic quantities of its indicator and of its sign function, the function
equal to `-1` on the subcube and `1` elsewhere. Subcubes are the extremal examples for two
inequalities of the theory.

* *Edge isoperimetry.* The sign function of a subcube of codimension `k` has influence
  `2 * 2⁻ᵏ` at each of the `k` coordinates of `T` and `0` elsewhere, so its total influence
  `k * 2 * 2⁻ᵏ` equals `2 α log₂ α⁻¹`: subcubes attain the edge-isoperimetric inequality
  `TauCeti.two_mul_dens_mul_logb_inv_le_totalInfluence`
  (`two_mul_dens_mul_logb_inv_eq_totalInfluence_subcubeSign`).
* *Small sets.* The indicator has Walsh coefficient `2⁻ᵏ * (-1) ^ #S` at each `S ⊆ T` and `0`
  elsewhere, and noise stability `α * ((1 + ρ) / 2) ^ k` (`noiseStability_subcubeIndicator`).
  This is `α²` at `ρ = 0` and `α` at `ρ = 1`, the values of the bound `α ^ (2 / (1 + ρ))` of
  `TauCeti.noiseStability_le_rpow` there.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386): Theorem 2.39 for the edge-isoperimetric inequality, and Section 9.5 for the
  noise stability of small sets.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti.Examples.BooleanCube

variable {ι : Type*}

/-! ### The indicator and the sign function of a subcube -/

/-- The indicator of the subcube of the points `x` with `x i = 1` for every `i ∈ T`. -/
noncomputable def subcubeIndicator (T : Finset ι) (x : ι → ZMod 2) : ℝ :=
  if ∀ i ∈ T, x i = 1 then 1 else 0

lemma subcubeIndicator_def (T : Finset ι) (x : ι → ZMod 2) :
    subcubeIndicator T x = if ∀ i ∈ T, x i = 1 then 1 else 0 := (rfl)

/-- The sign function of the subcube of the points `x` with `x i = 1` for every `i ∈ T`: it is
`-1` on the subcube and `1` elsewhere. -/
noncomputable def subcubeSign (T : Finset ι) (x : ι → ZMod 2) : ℝ :=
  if ∀ i ∈ T, x i = 1 then -1 else 1

lemma subcubeSign_def (T : Finset ι) (x : ι → ZMod 2) :
    subcubeSign T x = if ∀ i ∈ T, x i = 1 then -1 else 1 := (rfl)

lemma subcubeSign_eq_one_or_eq_neg_one (T : Finset ι) (x : ι → ZMod 2) :
    subcubeSign T x = 1 ∨ subcubeSign T x = -1 := by
  unfold subcubeSign
  split_ifs <;> simp

lemma subcubeSign_eq_neg_one_iff {T : Finset ι} {x : ι → ZMod 2} :
    subcubeSign T x = -1 ↔ ∀ i ∈ T, x i = 1 := by
  unfold subcubeSign
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

/-- Two points have the same sign exactly when both or neither lie in the subcube. -/
lemma subcubeSign_eq_subcubeSign_iff {T : Finset ι} {x y : ι → ZMod 2} :
    subcubeSign T x = subcubeSign T y ↔ ((∀ i ∈ T, x i = 1) ↔ ∀ i ∈ T, y i = 1) := by
  rw [← subcubeSign_eq_neg_one_iff, ← subcubeSign_eq_neg_one_iff]
  rcases subcubeSign_eq_one_or_eq_neg_one T x with hx | hx <;>
    rcases subcubeSign_eq_one_or_eq_neg_one T y with hy | hy <;> norm_num [hx, hy]

/-- The sign function of a subcube is `1 - 2 • subcubeIndicator T`. -/
theorem subcubeSign_eq_one_sub (T : Finset ι) :
    subcubeSign T = (fun _ ↦ 1) - (2 : ℝ) • subcubeIndicator T := by
  ext x
  simp only [subcubeSign, subcubeIndicator, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- The Walsh expansion of the indicator of a subcube: it is the product over `i ∈ T` of
`(1 - walsh {i} x) / 2`. -/
theorem subcubeIndicator_eq_sum_walsh_smul (T : Finset ι) (x : ι → ZMod 2) :
    subcubeIndicator T x = ∑ S ∈ T.powerset, walsh S x • ((2 ^ #T)⁻¹ * (-1) ^ #S) := by
  have hfac (i : ι) : (if x i = 1 then 1 else 0 : ℝ) = (2 : ℝ)⁻¹ * (1 + -walsh {i} x) := by
    rw [walsh_singleton]
    rcases ZMod.eq_zero_or_eq_one (x i) with h | h <;>
      norm_num [h, show (1 : ZMod 2).val = 1 from rfl]
  have hprod : subcubeIndicator T x = ∏ i ∈ T, if x i = 1 then 1 else 0 := by
    rw [prod_boole, subcubeIndicator]
  rw [hprod, prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, prod_const, inv_pow, prod_one_add,
    mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have hw : ∏ i ∈ S, walsh {i} x = walsh S x := by
    simp_rw [walsh_singleton, walsh_def]
  rw [prod_neg, hw, smul_eq_mul]
  ring

/-! ### Walsh coefficients and noise stability of the indicator -/

variable [Fintype ι] [DecidableEq ι]

/-- The Walsh coefficient of the indicator of a subcube of codimension `k = #T` at `S` is
`2⁻ᵏ * (-1) ^ #S` if `S ⊆ T`, and `0` otherwise. -/
theorem walshCoeff_subcubeIndicator (T S : Finset ι) :
    walshCoeff (subcubeIndicator T) S = if S ⊆ T then (2 ^ #T)⁻¹ * (-1) ^ #S else 0 := by
  rw [funext (subcubeIndicator_eq_sum_walsh_smul T), walshCoeff_sum_walsh_smul_finset, sum_ite_eq]
  simp

/-- A subcube of codimension `k = #T` is a fraction `2⁻ᵏ` of the cube. -/
theorem expect_subcubeIndicator (T : Finset ι) : 𝔼 x, subcubeIndicator T x = (2 ^ #T)⁻¹ := by
  rw [← walshCoeff_empty, walshCoeff_subcubeIndicator]
  simp

/-- The noise stability of the indicator of a subcube of codimension `k = #T` is
`2⁻ᵏ * ((1 + ρ) / 2) ^ k`. -/
theorem noiseStability_subcubeIndicator (ρ : ℝ) (T : Finset ι) :
    noiseStability ρ (subcubeIndicator T) = (2 ^ #T)⁻¹ * ((1 + ρ) / 2) ^ #T := by
  rw [noiseStability_eq_sum]
  simp_rw [walshCoeff_subcubeIndicator, ite_pow, mul_ite, zero_pow two_ne_zero, mul_zero]
  rw [← sum_filter, filter_subset_univ]
  have hsq (S : Finset ι) : ((2 ^ #T)⁻¹ * (-1) ^ #S : ℝ) ^ 2 = ((2 ^ #T)⁻¹) ^ 2 := by
    rw [mul_pow, ← pow_mul, (even_two.mul_left #S).neg_one_pow, mul_one]
  have hbin := sum_pow_mul_eq_add_pow ρ 1 T
  simp only [one_pow, mul_one] at hbin
  simp_rw [hsq]
  rw [← sum_mul, hbin, add_comm ρ, div_pow]
  field_simp

/-! ### Walsh coefficients, influences and noise stability of the sign function -/

/-- The Walsh coefficients of the sign function of a subcube. -/
theorem walshCoeff_subcubeSign (T S : Finset ι) :
    walshCoeff (subcubeSign T) S =
      (if S = ∅ then 1 else 0) - 2 * if S ⊆ T then (2 ^ #T)⁻¹ * (-1) ^ #S else 0 := by
  rw [subcubeSign_eq_one_sub, walshCoeff_sub, walshCoeff_const, walshCoeff_smul,
    walshCoeff_subcubeIndicator, smul_eq_mul]

/-- The sign function of a subcube of codimension `k = #T` is `-1` on a fraction `2⁻ᵏ` of the
cube. -/
theorem dens_subcubeSign_eq_neg_one (T : Finset ι) :
    (({x | subcubeSign T x = -1} : Finset (ι → ZMod 2)).dens : ℝ) = (2 ^ #T)⁻¹ := by
  have hcard := T.card_filter_forall_mem_eq_pow (1 : ι → ZMod 2)
  simp only [Pi.one_apply, ZMod.card] at hcard
  simp_rw [subcubeSign_eq_neg_one_iff]
  rw [nnratCast_dens, hcard, Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Nat.sub_add_cancel (card_le_univ T), pow_add, Nat.sub_add_cancel (card_le_univ T)]
  field_simp

/-- The variance of the sign function of a subcube of codimension `k = #T` is
`4 * 2⁻ᵏ * (1 - 2⁻ᵏ)`. -/
theorem variance_subcubeSign (T : Finset ι) :
    variance (subcubeSign T) = 4 * (2 ^ #T)⁻¹ * (1 - (2 ^ #T)⁻¹) := by
  rw [variance_eq_four_mul_dens_mul_one_sub (subcubeSign_eq_one_or_eq_neg_one T),
    dens_subcubeSign_eq_neg_one]

/-- The sign function of a subcube of codimension `k = #T` has influence `2 * 2⁻ᵏ` at each
coordinate of `T` and `0` at every other coordinate. -/
theorem influence_subcubeSign (T : Finset ι) (i : ι) :
    influence i (subcubeSign T) = if i ∈ T then 2 * (2 ^ #T)⁻¹ else 0 := by
  rw [influence_eq_dens_ne i (subcubeSign_eq_one_or_eq_neg_one T)]
  have hflip (x : ι → ZMod 2) {j : ι} (hj : j ≠ i) : (x + Pi.single i 1 : ι → ZMod 2) j = x j := by
    rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
  split_ifs with hi
  · -- Flipping coordinate `i` changes the value exactly when the other coordinates of `T` are
    -- all `1`, that is, on the subcube of `T.erase i`.
    have hset : ({x | subcubeSign T x ≠ subcubeSign T (x + Pi.single i 1)} :
        Finset (ι → ZMod 2)) =
        ({x | subcubeSign (T.erase i) x = -1} : Finset (ι → ZMod 2)) := by
      have hsplit (y : ι → ZMod 2) :
          (∀ j ∈ T, y j = 1) ↔ y i = 1 ∧ ∀ j ∈ T.erase i, y j = 1 := by
        conv_lhs => rw [← insert_erase hi]
        exact forall_mem_insert _ _ _
      ext x
      have hrest : (∀ j ∈ T.erase i, (x + Pi.single i 1 : ι → ZMod 2) j = 1) ↔
          ∀ j ∈ T.erase i, x j = 1 :=
        forall₂_congr fun j hj ↦ by rw [hflip x (ne_of_mem_erase hj)]
      have hxi : (x + Pi.single i 1 : ι → ZMod 2) i = x i + 1 := by simp
      simp only [mem_filter, mem_univ, true_and, ne_eq, subcubeSign_eq_subcubeSign_iff,
        subcubeSign_eq_neg_one_iff, hsplit]
      rw [hrest, hxi]
      rcases ZMod.eq_zero_or_eq_one (x i) with h | h <;>
        simp [h, show (1 : ZMod 2) + 1 = 0 by decide]
    rw [hset, dens_subcubeSign_eq_neg_one, card_erase_of_mem hi,
      ← pow_sub_one_mul (card_ne_zero.2 ⟨i, hi⟩) (2 : ℝ)]
    field_simp
  · -- A coordinate outside `T` does not affect the value.
    have hinv (x : ι → ZMod 2) : subcubeSign T (x + Pi.single i 1) = subcubeSign T x := by
      have h : (∀ j ∈ T, (x + Pi.single i 1 : ι → ZMod 2) j = 1) ↔ ∀ j ∈ T, x j = 1 :=
        forall₂_congr fun j hj ↦ by rw [hflip x (by rintro rfl; exact hi hj)]
      exact subcubeSign_eq_subcubeSign_iff.2 h
    simp [hinv]

/-- The total influence of the sign function of a subcube of codimension `k = #T` is
`k * 2 * 2⁻ᵏ`. -/
theorem totalInfluence_subcubeSign (T : Finset ι) :
    totalInfluence (subcubeSign T) = #T * (2 * (2 ^ #T)⁻¹) := by
  simp_rw [totalInfluence_def, influence_subcubeSign, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul]

/-- **Subcubes attain the edge-isoperimetric inequality.** For the sign function of a subcube,
with `α` the fraction of the cube where it is `-1`, the total influence equals
`2 * α * logb 2 α⁻¹`. -/
theorem two_mul_dens_mul_logb_inv_eq_totalInfluence_subcubeSign (T : Finset ι) :
    2 * (({x | subcubeSign T x = -1} : Finset (ι → ZMod 2)).dens : ℝ) *
        logb 2 (({x | subcubeSign T x = -1} : Finset (ι → ZMod 2)).dens : ℝ)⁻¹ =
      totalInfluence (subcubeSign T) := by
  rw [dens_subcubeSign_eq_neg_one, inv_inv, logb_pow, logb_self_eq_one one_lt_two,
    totalInfluence_subcubeSign]
  ring

/-- The noise stability of the sign function of a subcube of codimension `k = #T` is
`1 - 4 * 2⁻ᵏ + 4 * 2⁻ᵏ * ((1 + ρ) / 2) ^ k`. -/
theorem noiseStability_subcubeSign (ρ : ℝ) (T : Finset ι) :
    noiseStability ρ (subcubeSign T) =
      1 - 4 * (2 ^ #T)⁻¹ + 4 * ((2 ^ #T)⁻¹ * ((1 + ρ) / 2) ^ #T) := by
  rw [← noiseStability_subcubeIndicator, noiseStability_eq_sum, noiseStability_eq_sum, mul_sum]
  -- Only the empty set sees the constant term of `1 - 2 • subcubeIndicator T`.
  have hS (S : Finset ι) : ρ ^ #S * walshCoeff (subcubeSign T) S ^ 2 =
      (if S = ∅ then 1 - 4 * (2 ^ #T)⁻¹ else 0) +
        4 * (ρ ^ #S * walshCoeff (subcubeIndicator T) S ^ 2) := by
    rw [subcubeSign_eq_one_sub, walshCoeff_sub, walshCoeff_const, walshCoeff_smul, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [walshCoeff_subcubeIndicator]
      simp
      ring
    · ring
  simp_rw [hS, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

end TauCeti.Examples.BooleanCube
