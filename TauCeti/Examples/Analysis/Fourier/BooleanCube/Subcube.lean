/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import TauCeti.Analysis.Fourier.BooleanCube.EdgeIsoperimetric
public import TauCeti.Analysis.Fourier.BooleanCube.Noise.Stability
import TauCeti.Algebra.BigOperators.Finset.Powerset
import TauCeti.Data.Nat.Choose.Ratio
import TauCeti.Data.ZMod.Two

/-!
# Subcubes of the Boolean cube

For a finite set `T` of coordinates and a point `u` of the cube `ι → ZMod 2`, the points `x` with
`x i = u i` for every `i ∈ T` form a subcube of codimension `k = #T`, a fraction `α = 2⁻ᵏ` of the
cube. This file computes the Fourier-analytic quantities of its indicator and of its sign
function, the function equal to `-1` on the subcube and `1` elsewhere. For `T` the set of all
coordinates the subcube is a single point. Subcubes attain the edge-isoperimetric inequality,
they illustrate the small-set bound on noise stability, with equality at the endpoints `ρ = 0`
and `ρ = 1`, and they show that the hypercontractive bounds for functions of bounded degree and
the level-`k` inequality have the right exponential dependence on the degree.

* *Edge isoperimetry.* The sign function of a subcube of codimension `k` has influence
  `2 * 2⁻ᵏ` at each of the `k` coordinates of `T` and `0` elsewhere, so its total influence
  `k * 2 * 2⁻ᵏ` equals `2 α log₂ α⁻¹`: subcubes attain the edge-isoperimetric inequality
  `TauCeti.two_mul_dens_mul_logb_inv_le_totalInfluence`
  (`two_mul_dens_mul_logb_inv_eq_totalInfluence_subcubeSign`).
* *Small sets.* The indicator has Walsh coefficient `2⁻ᵏ * walsh S u` at each `S ⊆ T` and `0`
  elsewhere, and noise stability `α * ((1 + ρ) / 2) ^ k` (`noiseStability_subcubeIndicator`).
  This is `α²` at `ρ = 0` and `α` at `ρ = 1`, the values of the bound `α ^ (2 / (1 + ρ))` of
  `TauCeti.noiseStability_le_rpow` there.
* *Bounded degree.* The indicator has degree at most `k`
  (`walshCoeff_subcubeIndicator_eq_zero_of_card_lt`) and `cubeNorm p` equal to `2 ^ (-(k / p))`
  (`cubeNorm_subcubeIndicator`). So any constant `C` with `cubeNorm q f ≤ C * cubeNorm p f` for
  all functions of degree at most `k` is at least `2 ^ ((p⁻¹ - q⁻¹) * k)`
  (`two_rpow_le_of_forall_cubeNorm_le_mul_cubeNorm`): the constants of
  `TauCeti.cubeNorm_le_of_degree_le` (for `q > 2`) and `TauCeti.cubeNorm_two_le_of_degree_le`
  (for `p < 2`) must be exponential in `k`. For a point of the cube of dimension `n`,
  `cubeNorm 2 f` is `2 ^ (n / 2) * cubeNorm 1 f`.
* *Level weights.* The weight of the indicator on the sets of at most `l` coordinates is
  `α² ∑ j ≤ l, C(k, j)` (`sum_filter_card_le_sq_walshCoeff_subcubeIndicator`), which is at least
  `(k / l) ^ l * α²` for every `l`
  (`div_pow_mul_sq_le_sum_filter_card_le_sq_walshCoeff_subcubeIndicator`). The level-`l`
  inequality `TauCeti.sum_filter_card_le_sq_walshCoeff_le` applies for `l ≤ 2 * log 2 * k`, and
  there it bounds this weight by `(2 * exp 1 * log 2) ^ l` times that lower bound.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  (arXiv:2105.10386): Theorem 2.39 for the edge-isoperimetric inequality, Theorems 9.21 and 9.22
  for the moments of functions of bounded degree, and Section 9.5 for the noise stability of
  small sets and the level-`k` inequalities.
-/

public section

open Finset Real
open scoped BigOperators
open SymbolicDynamics.FullShift (cylinder mem_cylinder)

namespace TauCeti.Examples.BooleanCube

variable {ι : Type*}

/-! ### The indicator and the sign function of a subcube -/

/-- The indicator of the subcube of the points `x` with `x i = u i` for every `i ∈ T`, which is
the cylinder of `u` over `T`. -/
noncomputable def subcubeIndicator (T : Finset ι) (u : ι → ZMod 2) : (ι → ZMod 2) → ℝ :=
  (cylinder T u).indicator 1

lemma subcubeIndicator_def (T : Finset ι) (u : ι → ZMod 2) :
    subcubeIndicator T u = (cylinder T u).indicator 1 := (rfl)

lemma subcubeIndicator_apply (T : Finset ι) (u x : ι → ZMod 2) :
    subcubeIndicator T u x = if ∀ i ∈ T, x i = u i then 1 else 0 := by
  classical
  simp only [subcubeIndicator_def, Set.indicator_apply, mem_cylinder, Pi.one_apply]

@[simp] lemma subcubeIndicator_eq_one_iff {T : Finset ι} {u x : ι → ZMod 2} :
    subcubeIndicator T u x = 1 ↔ ∀ i ∈ T, x i = u i := by
  rw [subcubeIndicator_apply]
  exact one_ne_zero.ite_eq_left_iff

@[simp] lemma subcubeIndicator_eq_zero_iff {T : Finset ι} {u x : ι → ZMod 2} :
    subcubeIndicator T u x = 0 ↔ ¬∀ i ∈ T, x i = u i := by
  rw [subcubeIndicator_apply]
  exact one_ne_zero.ite_eq_right_iff

lemma subcubeIndicator_eq_zero_or_eq_one (T : Finset ι) (u x : ι → ZMod 2) :
    subcubeIndicator T u x = 0 ∨ subcubeIndicator T u x = 1 :=
  Set.indicator_eq_zero_or_self (cylinder T u) 1 x

lemma subcubeIndicator_nonneg (T : Finset ι) (u x : ι → ZMod 2) : 0 ≤ subcubeIndicator T u x := by
  rcases subcubeIndicator_eq_zero_or_eq_one T u x with h | h <;> simp [h]

@[simp] lemma abs_subcubeIndicator (T : Finset ι) (u x : ι → ZMod 2) :
    |subcubeIndicator T u x| = subcubeIndicator T u x :=
  abs_of_nonneg (subcubeIndicator_nonneg T u x)

/-- The indicator of a subcube satisfies the hypothesis `|f x| ≤ 1` of the small-set bound
`TauCeti.noiseStability_le_rpow`. -/
lemma abs_subcubeIndicator_le_one (T : Finset ι) (u x : ι → ZMod 2) :
    |subcubeIndicator T u x| ≤ 1 := by
  rcases subcubeIndicator_eq_zero_or_eq_one T u x with h | h <;> simp [h]

/-- The sign function of the subcube of the points `x` with `x i = u i` for every `i ∈ T`: it is
`-1` on the subcube and `1` elsewhere, that is, the multiplicative indicator of the subcube with
value `-1`. -/
noncomputable def subcubeSign (T : Finset ι) (u : ι → ZMod 2) : (ι → ZMod 2) → ℝ :=
  (cylinder T u).mulIndicator fun _ ↦ -1

lemma subcubeSign_def (T : Finset ι) (u : ι → ZMod 2) :
    subcubeSign T u = (cylinder T u).mulIndicator fun _ ↦ -1 := (rfl)

lemma subcubeSign_apply (T : Finset ι) (u x : ι → ZMod 2) :
    subcubeSign T u x = if ∀ i ∈ T, x i = u i then -1 else 1 := by
  classical
  simp only [subcubeSign_def, Set.mulIndicator_apply, mem_cylinder]

lemma subcubeSign_eq_one_or_eq_neg_one (T : Finset ι) (u x : ι → ZMod 2) :
    subcubeSign T u x = 1 ∨ subcubeSign T u x = -1 :=
  Set.mulIndicator_eq_one_or_self (cylinder T u) (fun _ ↦ -1) x

@[simp] lemma subcubeSign_eq_neg_one_iff {T : Finset ι} {u x : ι → ZMod 2} :
    subcubeSign T u x = -1 ↔ ∀ i ∈ T, x i = u i := by
  rw [subcubeSign_apply]
  exact (by norm_num : (-1 : ℝ) ≠ 1).ite_eq_left_iff

@[simp] lemma subcubeSign_eq_one_iff {T : Finset ι} {u x : ι → ZMod 2} :
    subcubeSign T u x = 1 ↔ ¬∀ i ∈ T, x i = u i := by
  rw [subcubeSign_apply]
  exact (by norm_num : (-1 : ℝ) ≠ 1).ite_eq_right_iff

/-- Two points have the same sign exactly when both or neither lie in the subcube. -/
@[simp] lemma subcubeSign_eq_subcubeSign_iff {T : Finset ι} {u x y : ι → ZMod 2} :
    subcubeSign T u x = subcubeSign T u y ↔ ((∀ i ∈ T, x i = u i) ↔ ∀ i ∈ T, y i = u i) := by
  rw [← subcubeSign_eq_neg_one_iff, ← subcubeSign_eq_neg_one_iff]
  rcases subcubeSign_eq_one_or_eq_neg_one T u x with hx | hx <;>
    rcases subcubeSign_eq_one_or_eq_neg_one T u y with hy | hy <;> norm_num [hx, hy]

/-- The sign function of a subcube is `1 - 2 • subcubeIndicator T u`. -/
theorem subcubeSign_eq_one_sub (T : Finset ι) (u : ι → ZMod 2) :
    subcubeSign T u = (fun _ ↦ 1) - (2 : ℝ) • subcubeIndicator T u := by
  ext x
  simp only [subcubeSign_apply, subcubeIndicator_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- The Walsh expansion of the indicator of a subcube of codimension `k = #T`: it is
`∑ S ⊆ T, 2⁻ᵏ walsh S u • walsh S x`, so its coefficients are `2⁻ᵏ walsh S u` on the subsets
of `T`. It comes from expanding the product over `i ∈ T` of
`(1 + walsh {i} u * walsh {i} x) / 2`. -/
theorem subcubeIndicator_eq_sum_walsh_smul (T : Finset ι) (u x : ι → ZMod 2) :
    subcubeIndicator T u x = ∑ S ∈ T.powerset, walsh S x • ((2 ^ #T)⁻¹ * walsh S u) := by
  have hfac (i : ι) : (if x i = u i then 1 else 0 : ℝ) =
      (2 : ℝ)⁻¹ * (1 + walsh {i} u * walsh {i} x) := by
    rw [walsh_singleton, walsh_singleton]
    rcases ZMod.eq_zero_or_eq_one (x i) with h | h <;>
      rcases ZMod.eq_zero_or_eq_one (u i) with hu | hu <;>
      norm_num [h, hu, ZMod.val_one]
  have hprod : subcubeIndicator T u x = ∏ i ∈ T, if x i = u i then 1 else 0 := by
    rw [prod_boole, subcubeIndicator_apply]
  rw [hprod, prod_congr rfl fun i _ ↦ hfac i, prod_mul_distrib, prod_const, inv_pow, prod_one_add,
    mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  have hw (y : ι → ZMod 2) : ∏ i ∈ S, walsh {i} y = walsh S y := by
    simp_rw [walsh_singleton, walsh_def]
  rw [prod_mul_distrib, hw, hw, smul_eq_mul]
  ring

/-! ### Walsh coefficients and noise stability of the indicator -/

variable [Fintype ι] [DecidableEq ι]

/-- The Walsh coefficient of the indicator of a subcube of codimension `k = #T` at `S` is
`2⁻ᵏ * walsh S u` if `S ⊆ T`, and `0` otherwise. -/
@[simp] theorem walshCoeff_subcubeIndicator (T S : Finset ι) (u : ι → ZMod 2) :
    walshCoeff (subcubeIndicator T u) S = if S ⊆ T then (2 ^ #T)⁻¹ * walsh S u else 0 := by
  rw [funext (subcubeIndicator_eq_sum_walsh_smul T u), walshCoeff_sum_walsh_smul_finset,
    sum_ite_eq]
  simp

/-- A subcube of codimension `k = #T` is a fraction `2⁻ᵏ` of the cube. -/
@[simp] theorem expect_subcubeIndicator (T : Finset ι) (u : ι → ZMod 2) :
    𝔼 x, subcubeIndicator T u x = (2 ^ #T)⁻¹ := by
  rw [← walshCoeff_empty, walshCoeff_subcubeIndicator]
  simp

/-- The noise stability of the indicator of a subcube of codimension `k = #T` is
`2⁻ᵏ * ((1 + ρ) / 2) ^ k`. -/
@[simp] theorem noiseStability_subcubeIndicator (ρ : ℝ) (T : Finset ι) (u : ι → ZMod 2) :
    noiseStability ρ (subcubeIndicator T u) = (2 ^ #T)⁻¹ * ((1 + ρ) / 2) ^ #T := by
  rw [noiseStability_eq_sum]
  simp_rw [walshCoeff_subcubeIndicator, ite_pow, mul_ite, zero_pow two_ne_zero, mul_zero]
  rw [← sum_filter, filter_subset_univ]
  have hsq (S : Finset ι) : ((2 ^ #T)⁻¹ * walsh S u : ℝ) ^ 2 = ((2 ^ #T)⁻¹) ^ 2 := by
    rw [mul_pow, walsh_sq, mul_one]
  have hbin := sum_pow_mul_eq_add_pow ρ 1 T
  simp only [one_pow, mul_one] at hbin
  simp_rw [hsq]
  rw [← sum_mul, hbin, add_comm ρ, div_pow]
  field_simp

/-- The indicator of a subcube of codimension `k = #T` has degree at most `k`: its Walsh
coefficient vanishes at every set of more than `k` coordinates. -/
theorem walshCoeff_subcubeIndicator_eq_zero_of_card_lt {T S : Finset ι} (h : #T < #S)
    (u : ι → ZMod 2) : walshCoeff (subcubeIndicator T u) S = 0 := by
  rw [walshCoeff_subcubeIndicator, ite_eq_right_iff]
  exact fun hS ↦ absurd (card_le_card hS) h.not_ge

/-- The norm `cubeNorm p` of the indicator of a subcube of codimension `k = #T` is
`2 ^ (-(k / p))`, for every real `p`. -/
@[simp] theorem cubeNorm_subcubeIndicator (p : ℝ) (T : Finset ι) (u : ι → ZMod 2) :
    cubeNorm p (subcubeIndicator T u) = 2 ^ (-(#T / p)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [cubeNorm_def]
  have h (x : ι → ZMod 2) : |subcubeIndicator T u x| ^ p = subcubeIndicator T u x := by
    rcases subcubeIndicator_eq_zero_or_eq_one T u x with h | h <;> simp [h, zero_rpow hp]
  rw [cubeNorm_def, expect_congr rfl fun x _ ↦ h x, expect_subcubeIndicator, ← rpow_natCast,
    ← rpow_neg zero_le_two, ← rpow_mul zero_le_two]
  congr 1
  ring

/-- **The moment bounds for functions of bounded degree grow exponentially in the degree.**
Let `k` be at most the dimension of the cube. If `cubeNorm q f ≤ C * cubeNorm p f` for every `f`
whose Walsh coefficients vanish at the sets of more than `k` coordinates, then
`2 ^ ((p⁻¹ - q⁻¹) * k) ≤ C`: the indicator of a subcube of codimension `k` has degree at most `k`
and attains this ratio of norms.

For `p = 2 ≤ q` the constant `(q - 1) ^ (k / 2)` of `TauCeti.cubeNorm_le_of_degree_le` is such a
`C`, and for `0 < p ≤ q = 2` so is the constant `exp ((2 / p - 1) * k)` of
`TauCeti.cubeNorm_two_le_of_degree_le`. Both must therefore grow exponentially in `k` for
`q > 2`, resp. `p < 2` (at `p = q = 2` the lower bound and both constants are `1`); for
`p = 1` and `q = 2`, on a cube of dimension at least `k`, the best constant lies between
`2 ^ (k / 2)` and `exp k`. -/
theorem two_rpow_le_of_forall_cubeNorm_le_mul_cubeNorm {p q C : ℝ} {k : ℕ}
    (hk : k ≤ Fintype.card ι)
    (hC : ∀ f : (ι → ZMod 2) → ℝ, (∀ S : Finset ι, k < #S → walshCoeff f S = 0) →
      cubeNorm q f ≤ C * cubeNorm p f) :
    (2 : ℝ) ^ ((p⁻¹ - q⁻¹) * k) ≤ C := by
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (n := k) (s := (univ : Finset ι)) (by rwa [card_univ])
  have h := hC (subcubeIndicator T 0) fun S hS ↦
    walshCoeff_subcubeIndicator_eq_zero_of_card_lt (hT ▸ hS) 0
  have hsplit : (2 : ℝ) ^ (-(k / q)) = 2 ^ ((p⁻¹ - q⁻¹) * k) * 2 ^ (-(k / p)) := by
    rw [← rpow_add two_pos]
    congr 1
    ring
  rw [cubeNorm_subcubeIndicator, cubeNorm_subcubeIndicator, hT, hsplit] at h
  exact le_of_mul_le_mul_right h (by positivity)

/-- The Walsh weight of the indicator of a subcube of codimension `m = #T` on the sets of at most
`k` coordinates is `(2⁻ᵐ) ^ 2 * ∑ j ≤ k, C(m, j)`. -/
theorem sum_filter_card_le_sq_walshCoeff_subcubeIndicator (k : ℕ) (T : Finset ι)
    (u : ι → ZMod 2) :
    ∑ S with #S ≤ k, walshCoeff (subcubeIndicator T u) S ^ 2 =
      ((2 ^ #T)⁻¹) ^ 2 * ∑ j ∈ range (k + 1), ((#T).choose j : ℝ) := by
  -- The subsets of `T` with at most `k` elements, sorted by their number of elements.
  have hcard : #({S : Finset ι | #S ≤ k ∧ S ⊆ T} : Finset (Finset ι)) =
      ∑ j ∈ range (k + 1), (#T).choose j := by
    have hfilter : ({S : Finset ι | #S ≤ k ∧ S ⊆ T} : Finset (Finset ι)) =
        {S ∈ T.powerset | #S ≤ k} := by
      ext S
      simp [and_comm]
    rw [hfilter, card_eq_sum_ones, sum_powerset_filter_card T (· ≤ k) fun _ ↦ 1]
    simp_rw [smul_eq_mul, mul_one]
    -- Both sides sum `C(#T, j)` over `j ≤ min k #T`, since `C(#T, j) = 0` for `j > #T`.
    rw [← sum_filter_of_ne (s := range (k + 1)) fun j _ h ↦
      not_lt.1 fun hj ↦ h (Nat.choose_eq_zero_of_lt hj)]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  simp_rw [walshCoeff_subcubeIndicator, ite_pow, mul_pow, walsh_sq, mul_one,
    zero_pow two_ne_zero]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm, filter_filter, hcard,
    Nat.cast_sum]

/-- **The level-`k` inequality is sharp up to a factor exponential in `k`.** For `m = #T`, the
Walsh weight of the indicator of a subcube of codimension `m` on the sets of at most `k`
coordinates is at least `(m / k) ^ k * (2⁻ᵐ) ^ 2`.

The indicator has mean `α = 2⁻ᵐ`, so this lower bound is `(logb 2 α⁻¹ / k) ^ k * α ^ 2`. For
`k ≤ 2 * log 2 * m`, the range `k ≤ 2 * log α⁻¹` where the level-`k` inequality
`TauCeti.sum_filter_card_le_sq_walshCoeff_le` applies, it bounds the same weight by
`(2 * exp 1 / k * log α⁻¹) ^ k * α ^ 2`, which is `(2 * exp 1 * log 2) ^ k` times the lower
bound. So in that range, on subcube indicators that inequality is off by at most a factor
depending on `k` alone, not on `α`. -/
theorem div_pow_mul_sq_le_sum_filter_card_le_sq_walshCoeff_subcubeIndicator (k : ℕ)
    (T : Finset ι) (u : ι → ZMod 2) :
    ((#T : ℝ) / k) ^ k * ((2 ^ #T)⁻¹) ^ 2 ≤
      ∑ S with #S ≤ k, walshCoeff (subcubeIndicator T u) S ^ 2 := by
  rw [sum_filter_card_le_sq_walshCoeff_subcubeIndicator, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum (j : ℕ) (hj : j ≤ k) : ((#T).choose j : ℝ) ≤ ∑ j ∈ range (k + 1), ((#T).choose j : ℝ) :=
    single_le_sum (f := fun j ↦ ((#T).choose j : ℝ)) (fun j _ ↦ by positivity)
      (mem_range.2 (Nat.lt_succ_of_le hj))
  rcases k.eq_zero_or_pos with rfl | hk0
  · simp
  rcases le_or_gt k #T with hk | hk
  · -- `(m / k) ^ k ≤ C(m, k)` for `k ≤ m`.
    refine le_trans ?_ (hsum k le_rfl)
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h := Nat.choose_mul_pow_le_choose_mul_pow hk k
    rw [Nat.choose_self, one_mul] at h
    exact_mod_cast h
  · -- For `m < k`, `(m / k) ^ k ≤ 1 = C(m, 0)`.
    refine le_trans ?_ (hsum 0 k.zero_le)
    rw [Nat.choose_zero_right, Nat.cast_one]
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast hk.le))

/-! ### Walsh coefficients, influences and noise stability of the sign function -/

/-- The Walsh coefficients of the sign function of a subcube. -/
@[simp] theorem walshCoeff_subcubeSign (T S : Finset ι) (u : ι → ZMod 2) :
    walshCoeff (subcubeSign T u) S =
      (if S = ∅ then 1 else 0) - 2 * if S ⊆ T then (2 ^ #T)⁻¹ * walsh S u else 0 := by
  rw [subcubeSign_eq_one_sub, walshCoeff_sub, walshCoeff_const, walshCoeff_smul,
    walshCoeff_subcubeIndicator, smul_eq_mul]

/-- The mean of the sign function of a subcube of codimension `k = #T` is `1 - 2 * 2⁻ᵏ`: it is
`-1` on a fraction `2⁻ᵏ` of the cube and `1` elsewhere. -/
@[simp] theorem expect_subcubeSign (T : Finset ι) (u : ι → ZMod 2) :
    𝔼 x, subcubeSign T u x = 1 - 2 * (2 ^ #T)⁻¹ := by
  rw [← walshCoeff_empty, walshCoeff_subcubeSign]
  simp

/-- The sign function of a subcube of codimension `k = #T` is `-1` on a fraction `2⁻ᵏ` of the
cube. -/
theorem dens_subcubeSign_eq_neg_one (T : Finset ι) (u : ι → ZMod 2) :
    (({x | subcubeSign T u x = -1} : Finset (ι → ZMod 2)).dens : ℝ) = (2 ^ #T)⁻¹ := by
  rw [← expect_indicator_one, ← expect_subcubeIndicator T u]
  refine expect_congr rfl fun x _ ↦ ?_
  by_cases hx : ∀ i ∈ T, x i = u i
  · rw [subcubeIndicator_eq_one_iff.2 hx, Set.indicator_of_mem (by simpa using hx), Pi.one_apply]
  · rw [subcubeIndicator_eq_zero_iff.2 hx, Set.indicator_of_notMem (by simpa using hx)]

/-- The variance of the sign function of a subcube of codimension `k = #T` is
`4 * 2⁻ᵏ * (1 - 2⁻ᵏ)`. -/
@[simp] theorem variance_subcubeSign (T : Finset ι) (u : ι → ZMod 2) :
    variance (subcubeSign T u) = 4 * (2 ^ #T)⁻¹ * (1 - (2 ^ #T)⁻¹) := by
  rw [variance_eq_four_mul_dens_mul_one_sub (subcubeSign_eq_one_or_eq_neg_one T u),
    dens_subcubeSign_eq_neg_one]

/-- The sign function of a subcube of codimension `k = #T` has influence `2 * 2⁻ᵏ` at each
coordinate of `T` and `0` at every other coordinate. -/
@[simp] theorem influence_subcubeSign (T : Finset ι) (u : ι → ZMod 2) (i : ι) :
    influence i (subcubeSign T u) = if i ∈ T then 2 * (2 ^ #T)⁻¹ else 0 := by
  rw [influence_eq_dens_ne i (subcubeSign_eq_one_or_eq_neg_one T u)]
  have hflip (x : ι → ZMod 2) {j : ι} (hj : j ≠ i) : (x + Pi.single i 1 : ι → ZMod 2) j = x j := by
    rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
  split_ifs with hi
  · -- Flipping coordinate `i` changes the value exactly when the other coordinates of `T` agree
    -- with `u`, that is, on the subcube of `T.erase i`.
    have hset : ({x | subcubeSign T u x ≠ subcubeSign T u (x + Pi.single i 1)} :
        Finset (ι → ZMod 2)) =
        ({x | subcubeSign (T.erase i) u x = -1} : Finset (ι → ZMod 2)) := by
      have hsplit (y : ι → ZMod 2) :
          (∀ j ∈ T, y j = u j) ↔ y i = u i ∧ ∀ j ∈ T.erase i, y j = u j := by
        conv_lhs => rw [← insert_erase hi]
        exact forall_mem_insert _ _ _
      ext x
      have hrest : (∀ j ∈ T.erase i, (x + Pi.single i 1 : ι → ZMod 2) j = u j) ↔
          ∀ j ∈ T.erase i, x j = u j :=
        forall₂_congr fun j hj ↦ by rw [hflip x (ne_of_mem_erase hj)]
      have hxi : (x + Pi.single i 1 : ι → ZMod 2) i = x i + 1 := by simp
      simp only [mem_filter, mem_univ, true_and, ne_eq, subcubeSign_eq_subcubeSign_iff,
        subcubeSign_eq_neg_one_iff, hsplit]
      rw [hrest, hxi, ZMod.add_one_eq_iff_ne]
      tauto
    rw [hset, dens_subcubeSign_eq_neg_one, card_erase_of_mem hi,
      ← pow_sub_one_mul (card_ne_zero.2 ⟨i, hi⟩) (2 : ℝ)]
    field_simp
  · -- A coordinate outside `T` does not affect the value.
    have hinv (x : ι → ZMod 2) : subcubeSign T u (x + Pi.single i 1) = subcubeSign T u x := by
      have h : (∀ j ∈ T, (x + Pi.single i 1 : ι → ZMod 2) j = u j) ↔ ∀ j ∈ T, x j = u j :=
        forall₂_congr fun j hj ↦ by rw [hflip x (by rintro rfl; exact hi hj)]
      exact subcubeSign_eq_subcubeSign_iff.2 h
    simp [hinv]

/-- The total influence of the sign function of a subcube of codimension `k = #T` is
`k * 2 * 2⁻ᵏ`. -/
@[simp] theorem totalInfluence_subcubeSign (T : Finset ι) (u : ι → ZMod 2) :
    totalInfluence (subcubeSign T u) = #T * (2 * (2 ^ #T)⁻¹) := by
  simp_rw [totalInfluence_def, influence_subcubeSign, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul]

/-- **Subcubes attain the edge-isoperimetric inequality.** For the sign function of a subcube,
with `α` the fraction of the cube where it is `-1`, the total influence equals
`2 * α * logb 2 α⁻¹`. -/
theorem two_mul_dens_mul_logb_inv_eq_totalInfluence_subcubeSign (T : Finset ι)
    (u : ι → ZMod 2) :
    2 * (({x | subcubeSign T u x = -1} : Finset (ι → ZMod 2)).dens : ℝ) *
        logb 2 (({x | subcubeSign T u x = -1} : Finset (ι → ZMod 2)).dens : ℝ)⁻¹ =
      totalInfluence (subcubeSign T u) := by
  rw [dens_subcubeSign_eq_neg_one, inv_inv, logb_pow, logb_self_eq_one one_lt_two,
    totalInfluence_subcubeSign]
  ring

/-- The noise stability of the sign function of a subcube of codimension `k = #T` is
`1 - 4 * 2⁻ᵏ + 4 * 2⁻ᵏ * ((1 + ρ) / 2) ^ k`. -/
@[simp] theorem noiseStability_subcubeSign (ρ : ℝ) (T : Finset ι) (u : ι → ZMod 2) :
    noiseStability ρ (subcubeSign T u) =
      1 - 4 * (2 ^ #T)⁻¹ + 4 * ((2 ^ #T)⁻¹ * ((1 + ρ) / 2) ^ #T) := by
  rw [← noiseStability_subcubeIndicator ρ T u, noiseStability_eq_sum, noiseStability_eq_sum,
    mul_sum]
  -- Only the empty set sees the constant term of `1 - 2 • subcubeIndicator T u`.
  have hS (S : Finset ι) : ρ ^ #S * walshCoeff (subcubeSign T u) S ^ 2 =
      (if S = ∅ then 1 - 4 * (2 ^ #T)⁻¹ else 0) +
        4 * (ρ ^ #S * walshCoeff (subcubeIndicator T u) S ^ 2) := by
    rw [walshCoeff_subcubeSign, walshCoeff_subcubeIndicator]
    split_ifs with h hT
    · rw [h, walsh_empty, Pi.one_apply, card_empty, pow_zero]
      ring
    · exact absurd (h ▸ empty_subset T) hT
    all_goals ring
  simp_rw [hS, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

end TauCeti.Examples.BooleanCube
