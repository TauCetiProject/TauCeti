/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.LaxEquivalence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Semigroups.BoundedGenerator.ExplicitEuler
import TauCeti.Analysis.Semigroups.SchemeBounds

/-!
# The hypotheses of the Lax–Richtmyer theorems are needed

The Lax–Richtmyer theory of `TauCeti.Analysis.Semigroups.LaxEquivalence.Basic` and
`TauCeti.Analysis.Semigroups.SchemeBounds` has three quantitative inputs besides completeness:
consistency in the Lax equivalence theorem, the power bound in the global error bound, and the size
`O(τ)` of a perturbation that preserves stability. This file shows by examples that none of them
can be dropped or weakened. (Completeness is treated in
`TauCeti.Analysis.Semigroups.LaxEquivalence.Incomplete`.)

* **Consistency.** On a nonzero space, the constant scheme `C τ = 1` is stable, but it does not
  converge to the scalar semigroup `S t = e^(-λ t)` for `λ ≠ 0`: a stable scheme need not
  converge. It is not consistent either, since its one-step error `|1 - e^(-λ τ)| ‖x‖` at `x ≠ 0`
  is of exact order `τ`.
* **The power bound.** On `ℝ × ℝ` with the identity semigroup, the scheme
  `doublingScheme τ (a, b) = (a, τ² a + 2 b)` has the one-step error `τ²` at `(1, 0)`, of order
  `p = 1` in the global error bound `TauCeti.Semigroups.norm_pow_apply_sub_le`. Its iterates
  double the second coordinate, and the error after `n` steps is `τ² (2ⁿ - 1)`, which is not
  `O(τ)` on any range `n τ ≤ T` with `T > 0`. So the global error bound fails without the power
  bound, and the scheme is not stable.
* **The size of the perturbation.** The perturbation `B τ = τ ^ p • 1` of the identity scheme
  preserves stability at a positive horizon exactly when `p ≥ 1`: for `p ≥ 1` it is `O(τ)` and
  `TauCeti.IsStableScheme.add_of_isBigO` applies, while for `p < 1` the powers
  `(1 + τ ^ p) ^ ⌊T / τ⌋` are unbounded as `τ → 0`.

## Main results

* `TauCeti.not_isConvergentScheme_expShift_id_one`,
  `TauCeti.not_isConsistentScheme_expShift_id_one`: the stable constant scheme `1` neither
  converges to nor is consistent with the semigroup `e^(-λ t)` for `λ ≠ 0`.
* `TauCeti.not_exists_forall_norm_doublingScheme_pow_apply_sub_le`: the global error of
  `doublingScheme` is not `O(τ)`, although its one-step error is `τ²`
  (`TauCeti.norm_doublingScheme_apply_sub`).
* `TauCeti.not_isStableScheme_doublingScheme`: `doublingScheme` is not stable at any positive
  horizon.
* `TauCeti.isStableScheme_one_add_rpow_smul_one_iff`: the scheme `1 + τ ^ p • 1` is stable at a
  positive horizon if and only if `1 ≤ p`.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, unpublished text, 1996, §4.2, Theorems 4.1–4.3, pp. 157–158, whose hypotheses the
  examples test.
* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference equations*,
  Comm. Pure Appl. Math. 9 (1956), 267–293.
-/

public section

noncomputable section

open Filter Topology NNReal Asymptotics

namespace TauCeti

open Semigroups

/-! ### Consistency in the Lax equivalence theorem -/

section Consistency

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- On a nonzero space, the constant scheme `C τ = 1` does not converge to the scalar semigroup
`S t = e^(-λ t)` with `λ ≠ 0` at any positive horizon, although it is stable (its powers are all
`1`). So stability alone does not give convergence. -/
theorem not_isConvergentScheme_expShift_id_one {lambda : ℝ} (hlambda : lambda ≠ 0) {T : ℝ≥0}
    (hT : 0 < T) :
    ¬ IsConvergentScheme ((StronglyContinuousSemigroup.id X).expShift lambda) (fun _ ↦ 1) T := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  -- `j + 1` steps of size `T / (j + 1)` reach the time `T` exactly.
  have hstep (j : ℕ) : ((j + 1 : ℕ) : ℝ≥0) * (T / (j + 1 : ℕ)) = T :=
    mul_div_cancel₀ T (Nat.cast_ne_zero.mpr j.succ_ne_zero)
  have hτ0 : Tendsto (fun j : ℕ ↦ T / ((j + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
  have hlim := isConvergentScheme_iff.mp h x (fun j ↦ T / (j + 1 : ℕ)) (fun j ↦ j + 1)
    (fun j ↦ div_pos hT (Nat.cast_pos.mpr j.succ_pos)) hτ0 (fun j ↦ (hstep j).le)
    (by simpa only [hstep] using tendsto_const_nhds)
  simp only [one_pow, one_apply_eq_self] at hlim
  have hfix := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.id_apply_apply] at hfix
  have hzero : (Real.exp (-(lambda * T)) - 1) • x = 0 := by
    rw [sub_smul, one_smul, ← hfix, sub_self]
  rcases smul_eq_zero.mp hzero with h1 | h1
  · rw [sub_eq_zero, Real.exp_eq_one_iff, neg_eq_zero] at h1
    exact (mul_ne_zero hlambda (NNReal.coe_ne_zero.mpr hT.ne')) h1
  · exact hx h1

/-- The lower bound `|y| e^(-|y|) ≤ |1 - e^(-y)|`, from `1 + z ≤ e^z` at `z = ±y`. -/
private theorem abs_mul_exp_neg_abs_le_abs_one_sub_exp_neg (y : ℝ) :
    |y| * Real.exp (-|y|) ≤ |1 - Real.exp (-y)| := by
  have hinv : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rcases le_total 0 y with hy | hy
  · have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.mpr h1)]
    nlinarith [Real.add_one_le_exp y, Real.exp_pos (-y)]
  · have h1 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    rw [abs_of_nonpos hy, neg_neg, abs_of_nonpos (sub_nonpos.mpr h1)]
    nlinarith [Real.add_one_le_exp (-y), Real.exp_le_one_iff.mpr hy]

/-- **Consistency is needed in the Lax equivalence theorem.** On a nonzero space, the stable
constant scheme `C τ = 1` is not consistent with the scalar semigroup `S t = e^(-λ t)` for
`λ ≠ 0`, at any horizon: at every `x ≠ 0` its one-step error `|1 - e^(-λ τ)| ‖x‖` is of exact
order `τ`. By `TauCeti.not_isConvergentScheme_expShift_id_one` the scheme does not converge either,
so the consistency hypothesis of `TauCeti.IsStableScheme.isConvergentScheme` cannot be dropped. -/
theorem not_isConsistentScheme_expShift_id_one {lambda : ℝ} (hlambda : lambda ≠ 0) (T : ℝ≥0) :
    ¬ IsConsistentScheme ((StronglyContinuousSemigroup.id X).expShift lambda) (fun _ ↦ 1) T := by
  intro hc
  obtain ⟨D, hD, hDc⟩ := isConsistentScheme_iff.mp hc
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  obtain ⟨x, hxD, hx⟩ := hD.exists_mem_open isOpen_ne ⟨y, hy⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℝ := |lambda| * Real.exp (-|lambda|) * ‖x‖ with hc_def
  have hc0 : 0 < c := by have := abs_pos.mpr hlambda; positivity
  obtain ⟨δ, hδ, hδc⟩ := hDc x hxD (c / 2) (half_pos hc0)
  -- Test at the step `τ = min (δ / 2) 1` and the time `t = 0`.
  set τ : ℝ≥0 := min (δ / 2) 1
  have hτ0 : 0 < τ := lt_min (half_pos hδ) one_pos
  have hτ' : (0 : ℝ) < τ := hτ0
  have hτ1 : (τ : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
  have h := hδc τ hτ0 ((min_le_left _ _).trans_lt (half_lt_self hδ)) 0 bot_le
  rw [StronglyContinuousSemigroup.map_zero_apply, one_apply_eq_self,
    StronglyContinuousSemigroup.expShift_apply_apply, StronglyContinuousSemigroup.id_apply_apply]
    at h
  have hsub (e : ℝ) : x - e • x = (1 - e) • x := by rw [sub_smul, one_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs] at h
  have hle : |lambda * τ| ≤ |lambda| := by
    rw [abs_mul, abs_of_pos hτ']
    exact mul_le_of_le_one_right (abs_nonneg _) hτ1
  have hlow : c * τ ≤ |1 - Real.exp (-(lambda * τ))| * ‖x‖ := by
    calc c * τ = |lambda * τ| * Real.exp (-|lambda|) * ‖x‖ := by
          rw [hc_def, abs_mul, abs_of_pos hτ']; ring
      _ ≤ |lambda * τ| * Real.exp (-|lambda * τ|) * ‖x‖ := by gcongr
      _ ≤ _ := by gcongr; exact abs_mul_exp_neg_abs_le_abs_one_sub_exp_neg _
  nlinarith

end Consistency

/-! ### The power bound in the global error bound -/

/-- The scheme `(a, b) ↦ (a, τ² a + 2 b)` on `ℝ × ℝ`. Its one-step error at `(1, 0)` for the
identity semigroup is `τ²`, but its powers double the second coordinate, so it is not stable and
its global error is not `O(τ)`. -/
def doublingScheme (τ : ℝ≥0) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((τ : ℝ) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem doublingScheme_apply (τ : ℝ≥0) (x : ℝ × ℝ) :
    doublingScheme τ x = (x.1, (τ : ℝ) ^ 2 * x.1 + 2 * x.2) := by
  simp [doublingScheme]

/-- The `n`-th iterate of `doublingScheme τ` from `(1, 0)` is `(1, τ² (2ⁿ - 1))`. -/
theorem doublingScheme_pow_apply (τ : ℝ≥0) (n : ℕ) :
    (doublingScheme τ ^ n) (1, 0) = (1, (τ : ℝ) ^ 2 * (2 ^ n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, doublingScheme_apply]
    congr 1
    ring

/-- The one-step error of `doublingScheme τ` at `(1, 0)` for the identity semigroup is `τ²`. -/
theorem norm_doublingScheme_apply_sub (τ : ℝ≥0) :
    ‖doublingScheme τ (1, 0) - (1, 0)‖ = (τ : ℝ) ^ 2 := by
  simp [Prod.norm_def]

/-- The error of `doublingScheme` after `n` steps of size `τ` from `(1, 0)` for the identity
semigroup is `τ² (2ⁿ - 1)`. -/
theorem norm_doublingScheme_pow_apply_sub (τ : ℝ≥0) (n : ℕ) :
    ‖(doublingScheme τ ^ n) (1, 0) - (1, 0)‖ = (τ : ℝ) ^ 2 * (2 ^ n - 1) := by
  have h : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  rw [doublingScheme_pow_apply, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero,
    Real.norm_of_nonneg (by have := sub_nonneg.mpr h; positivity)]
  exact max_eq_right (by have := sub_nonneg.mpr h; positivity)

/-- **The power bound is needed in the global error bound.** The one-step error of
`doublingScheme` at `(1, 0)` for the identity semigroup is `τ²`
(`TauCeti.norm_doublingScheme_apply_sub`), which is the hypothesis of the global error bound
`TauCeti.Semigroups.norm_pow_apply_sub_le` with `p = 1` and `c = 1`. Its conclusion, a global
error `O(τ)` on the range `0 < τ ≤ τ₀`, `n τ ≤ T`, fails for every constant when `T > 0`: the
error after `n` steps is `τ² (2ⁿ - 1)`, and at `τ = T / n` this is not `O(1 / n)`. -/
theorem not_exists_forall_norm_doublingScheme_pow_apply_sub_le {T τ₀ : ℝ≥0} (hT : 0 < T)
    (hτ₀ : 0 < τ₀) :
    ¬ ∃ K : ℝ, ∀ τ : ℝ≥0, 0 < τ → τ ≤ τ₀ → ∀ n : ℕ, (n : ℝ≥0) * τ ≤ T →
      ‖(doublingScheme τ ^ n) (1, 0) -
        StronglyContinuousSemigroup.id (ℝ × ℝ) ((n : ℝ≥0) * τ) (1, 0)‖ ≤ K * τ := by
  rintro ⟨K, hK⟩
  have hT' : (0 : ℝ) < T := hT
  set a : ℝ := |K| / T + 2 with ha
  have ha0 : 0 < a := by positivity
  -- Choose `n ≥ 1` with `T / n ≤ τ₀` and `a n < 2ⁿ`.
  have hsmall : ∀ᶠ n : ℕ in atTop, T / (n : ℝ≥0) < τ₀ :=
    (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat T)).2 τ₀ hτ₀
  have hpow : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 1 / 2 ^ n < a⁻¹ :=
    (tendsto_order.mp (tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two)).2 _
      (inv_pos.mpr ha0)
  obtain ⟨n, hn1, hnτ, hn2⟩ := ((eventually_ge_atTop 1).and (hsmall.and hpow)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h2n : a * n < 2 ^ n := by
    rw [pow_one, div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ ha0] at hn2
    linarith
  have hτ : (0 : ℝ≥0) < T / n := div_pos hT (by exact_mod_cast hn1)
  have hnT : (n : ℝ≥0) * (T / n) = T := mul_div_cancel₀ T (by positivity)
  have hbound := hK (T / n) hτ hnτ.le n hnT.le
  rw [StronglyContinuousSemigroup.id_apply_apply, norm_doublingScheme_pow_apply_sub,
    NNReal.coe_div, NNReal.coe_natCast] at hbound
  -- `hbound` reads `(T / n)² (2ⁿ - 1) ≤ K T / n`, that is `T (2ⁿ - 1) ≤ K n`.
  have hK' : T * (2 ^ n - 1) ≤ |K| * n := by
    have hb : (T / n) * (T * (2 ^ n - 1)) ≤ (T / n) * (|K| * n) := by
      calc (T / n) * (T * (2 ^ n - 1)) = ((T : ℝ) / n) ^ 2 * (2 ^ n - 1) * n := by
            field_simp
        _ ≤ K * (T / n) * n := by gcongr
        _ ≤ (T / n) * (|K| * n) := by
            rw [mul_comm K, mul_assoc]
            gcongr
            exact le_abs_self K
    exact le_of_mul_le_mul_left hb (by positivity)
  have hTa : (T : ℝ) * (a * n) = (|K| + 2 * T) * n := by rw [ha]; field_simp
  have hTn : (T : ℝ) ≤ T * n := le_mul_of_one_le_right hT'.le (by exact_mod_cast hn1)
  nlinarith [mul_lt_mul_of_pos_left h2n hT']

/-- **A scheme whose one-step error at a vector is of order two need not be stable.** The scheme
`doublingScheme` is not stable at any positive horizon, although its one-step error at `(1, 0)`
is `τ²`: otherwise the global error bound `TauCeti.Semigroups.norm_pow_apply_sub_le` would make
its global error `O(τ)`, contradicting
`TauCeti.not_exists_forall_norm_doublingScheme_pow_apply_sub_le`. -/
theorem not_isStableScheme_doublingScheme {T : ℝ≥0} (hT : 0 < T) :
    ¬ IsStableScheme doublingScheme T := by
  intro hs
  obtain ⟨τ₀, hτ₀, K, hK⟩ := isStableScheme_iff.mp hs
  refine not_exists_forall_norm_doublingScheme_pow_apply_sub_le hT hτ₀
    ⟨K * 1 * T, fun τ hτ hle n hn ↦ ?_⟩
  have h := Semigroups.norm_pow_apply_sub_le (StronglyContinuousSemigroup.id (ℝ × ℝ))
    doublingScheme (x := (1, 0)) (c := 1) (p := 1) hK (fun σ _ _ t _ ↦ by
      rw [StronglyContinuousSemigroup.id_apply_apply, StronglyContinuousSemigroup.id_apply_apply,
        norm_doublingScheme_apply_sub, one_add_one_eq_two, Real.rpow_two, one_mul]) hτ hle hn
  rwa [Real.rpow_one] at h

/-! ### The size of a perturbation that preserves stability -/

section Perturbation

variable {X : Type*}

/-- For `p ≥ 1`, the perturbation `τ ^ p • 1` of the identity scheme has size `O(τ)`, so the
scheme `1 + τ ^ p • 1` is stable at every horizon (`TauCeti.IsStableScheme.add_of_isBigO`). -/
theorem isStableScheme_one_add_rpow_smul_one [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) :
    IsStableScheme (fun τ : ℝ≥0 ↦ 1 + ((τ : ℝ) ^ p) • (1 : X →L[ℝ] X)) T := by
  have h1 : IsStableScheme (fun _ : ℝ≥0 ↦ (1 : X →L[ℝ] X)) T := by
    simpa using ContinuousLinearMap.isStableScheme_one_add_smul (0 : X →L[ℝ] X) T
  refine h1.add_of_isBigO (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ≥0)] with τ ⟨hτ, hτ1⟩
  have hτ' : (0 : ℝ) < τ := hτ
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_mul, Real.norm_of_nonneg τ.coe_nonneg]
  calc (τ : ℝ) ^ p * ‖(1 : X →L[ℝ] X)‖ ≤ (τ : ℝ) ^ p * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_id_le
    _ ≤ (τ : ℝ) ^ (1 : ℝ) := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_exponent_ge hτ' (by exact_mod_cast hτ1) hp
    _ = τ := Real.rpow_one _

/-- **A perturbation of size `τ ^ p` with `p < 1` can destroy stability.** On a nonzero space the
scheme `1 + τ ^ p • 1` is not stable at any positive horizon when `p < 1`: its powers
`(1 + τ ^ p) ^ ⌊T / τ⌋` are unbounded as `τ → 0`. -/
theorem not_isStableScheme_one_add_rpow_smul_one [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {p : ℝ} (hp : p < 1) {T : ℝ≥0} (hT : 0 < T) :
    ¬ IsStableScheme (fun τ : ℝ≥0 ↦ 1 + ((τ : ℝ) ^ p) • (1 : X →L[ℝ] X)) T := by
  intro hs
  obtain ⟨τ₀, hτ₀, K, hK⟩ := isStableScheme_iff.mp hs
  -- A step `σ < min τ₀ (T / 2)` with `K < T / 2 * σ ^ (p - 1)`, as `σ ^ (p - 1) → ∞`.
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ∈ Set.Ioo 0 (min (τ₀ : ℝ) (T / 2)) ∧
      K < T / 2 * σ ^ (p - 1) :=
    (show ∀ᶠ σ : ℝ in 𝓝[>] 0, σ ∈ Set.Ioo 0 (min (τ₀ : ℝ) (T / 2)) from
      Ioo_mem_nhdsGT (by positivity)).and
      (((tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop
        (by positivity : (0 : ℝ) < T / 2)).eventually_gt_atTop K)
  obtain ⟨σ, ⟨hσ0, hσlt⟩, hσK⟩ := hev.exists
  have hστ₀ : σ ≤ τ₀ := (hσlt.trans_le (min_le_left _ _)).le
  have hσT : σ ≤ T / 2 := (hσlt.trans_le (min_le_right _ _)).le
  set n := ⌊(T : ℝ) / σ⌋₊ with hn
  have hnT : (n : ℝ) * σ ≤ T := (le_div_iff₀ hσ0).mp (Nat.floor_le (by positivity))
  -- `n > T / σ - 1 ≥ T / (2 σ)`, since `T / σ ≥ 2`.
  have hn2 : (T : ℝ) / 2 * σ⁻¹ ≤ n := by
    have h1 := Nat.lt_floor_add_one ((T : ℝ) / σ)
    have h2 : 2 ≤ (T : ℝ) / σ := by rw [le_div_iff₀ hσ0]; linarith
    rw [← hn] at h1
    have : (T : ℝ) / 2 * σ⁻¹ = (T / σ) / 2 := by field_simp
    linarith
  have hbound := hK σ.toNNReal (Real.toNNReal_pos.mpr hσ0) (Real.toNNReal_le_iff_le_coe.mpr hστ₀)
    n (by rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hσ0.le]; exact_mod_cast hnT)
  have hσp : 0 < σ ^ p := Real.rpow_pos_of_pos hσ0 p
  have hnorm : ‖(1 + (σ ^ p) • (1 : X →L[ℝ] X)) ^ n‖ = (1 + σ ^ p) ^ n := by
    have h : 1 + (σ ^ p) • (1 : X →L[ℝ] X) = algebraMap ℝ (X →L[ℝ] X) (1 + σ ^ p) := by
      rw [Algebra.algebraMap_eq_smul_one, add_smul, one_smul]
    rw [h, ← map_pow, norm_algebraMap', Real.norm_of_nonneg (by positivity)]
  rw [Real.coe_toNNReal _ hσ0.le, hnorm] at hbound
  have hbern := one_add_mul_le_pow (a := σ ^ p) (by linarith) n
  have hrpow : σ ^ (p - 1) = σ ^ p * σ⁻¹ := by
    rw [Real.rpow_sub_one hσ0.ne', div_eq_mul_inv]
  have : (T : ℝ) / 2 * σ ^ (p - 1) ≤ n * σ ^ p := by
    calc (T : ℝ) / 2 * σ ^ (p - 1) = T / 2 * σ⁻¹ * σ ^ p := by rw [hrpow]; ring
      _ ≤ n * σ ^ p := by gcongr
  linarith

/-- **Stability of `1 + τ ^ p • 1`.** On a nonzero space, the scheme `1 + τ ^ p • 1` is stable at
a positive horizon if and only if `1 ≤ p`. So perturbations of size `O(τ)` in
`TauCeti.IsStableScheme.add_of_isBigO` cannot be replaced by perturbations of size `O(τ ^ p)` for
any `p < 1`. -/
theorem isStableScheme_one_add_rpow_smul_one_iff [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {p : ℝ} {T : ℝ≥0} (hT : 0 < T) :
    IsStableScheme (fun τ : ℝ≥0 ↦ 1 + ((τ : ℝ) ^ p) • (1 : X →L[ℝ] X)) T ↔ 1 ≤ p :=
  ⟨fun h ↦ not_lt.mp fun hp ↦ not_isStableScheme_one_add_rpow_smul_one hp hT h,
    fun hp ↦ isStableScheme_one_add_rpow_smul_one hp T⟩

end Perturbation

end TauCeti
