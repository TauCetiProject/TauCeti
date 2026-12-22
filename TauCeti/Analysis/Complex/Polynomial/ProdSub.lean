/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Multiset.Fintype
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.Normed.Ring.Multiset

/-!
# The product of the linear factors over a multiset of points

For a multiset `s` of points of a normed field, the function `w ↦ ∏_{a ∈ s} (w - a)` is the
monic polynomial with root multiset `s`. This file records elementary estimates for it:

* `TauCeti.differentiable_prod_sub`: it is differentiable;
* `TauCeti.one_le_norm_prod_sub`: `1 ≤ |∏ (w - a)|` when every factor has norm at least one;
* `TauCeti.norm_prod_sub_le_norm_sub_mul_pow`: `|∏ (w - a)| ≤ |w - a₀| B ^ (card s - 1)` for
  `a₀ ∈ s` when every factor has norm at most `B`;
* `TauCeti.sq_norm_prod_sub_le_pow_mul_prod`: `|∏_{a ∈ N} (w - a)|²` is at most
  `(M + C) ^ card (N + F) ∏_{a ∈ N + F} |w - a|² / (|w - a|² + C)` when the points of `N` are at
  distance at most `√M` from `w` and those of `F` at distance at least one;
* `TauCeti.prod_sub_ne_zero_of_mem_ball`: it does not vanish on a ball avoiding `s`;
* `TauCeti.exp_add_log_norm_prod_sub_mul`, `TauCeti.exp_two_mul_add_log_norm_prod_sub_mul_sq`:
  absorbing the nonvanishing factor over `F` of `∏_{a ∈ N + F} (w - a)` into an exponential
  `exp (u + log |∏_{a ∈ F} (w - a)|)`;
* `TauCeti.norm_deriv_prod_sub_le`: **Cauchy's estimate**, for complex points within `R` of `z₀`,
  bounds its derivative at `z₀` by `(2 R) ^ card s / R`;
* `TauCeti.contDiffAt_log_norm_prod_sub`, `TauCeti.harmonicAt_log_norm_prod_sub`: over `ℂ`, off
  the points of `s`, `log |∏ (w - a)|` is smooth and harmonic;
* `TauCeti.exists_norm_iteratedFDeriv_prod_map_comp_mul_sub_le`: over `ℂ`, for a smooth `G`, the
  derivatives of order at most `n` of `∏_{a ∈ s} G (c a (w - a))`, with scales `|c a| ≤ 1`, at a
  point `w` with every `|c a (w - a)| ≤ r` are at most `Q ^ card s`, for a constant `Q` depending
  only on `G`, `n` and `r`;
* `TauCeti.exists_norm_iteratedFDeriv_sq_norm_prod_mul_sub_le`,
  `TauCeti.exists_norm_iteratedFDeriv_sq_norm_prod_sub_le`: the same for `|∏ c a (w - a)|²`, and
  for `|∏ (w - a)|²` at a point `w` within `r` of every point of `s`.
-/

public section

noncomputable section

namespace TauCeti

open Metric
open scoped ContDiff InnerProductSpace Laplacian

section NormedField

variable {𝕜 : Type*}

/-- The polynomial `w ↦ ∏_{a ∈ s} (w - a)` is differentiable. -/
theorem differentiable_prod_sub [NontriviallyNormedField 𝕜] (s : Multiset 𝕜) :
    Differentiable 𝕜 fun w ↦ (s.map fun a ↦ w - a).prod :=
  funext (Polynomial.eval_multiset_prod_X_sub_C s) ▸ Polynomial.differentiable _

variable [NormedField 𝕜] {s : Multiset 𝕜} {z₀ w : 𝕜}

/-- `1 ≤ ‖∏_{a ∈ s} (w - a)‖` when every factor has norm at least one. -/
theorem one_le_norm_prod_sub (h : ∀ a ∈ s, 1 ≤ ‖w - a‖) : 1 ≤ ‖(s.map fun a ↦ w - a).prod‖ := by
  rw [Multiset.norm_prod, Multiset.map_map]
  exact Multiset.one_le_prod_map fun a ha ↦ h a ha

/-- For `a₀ ∈ s`, one factor of `∏_{a ∈ s} (w - a)` is `w - a₀`; if every factor has norm at most
`B`, then `‖∏_{a ∈ s} (w - a)‖ ≤ ‖w - a₀‖ B ^ (card s - 1)`. -/
theorem norm_prod_sub_le_norm_sub_mul_pow {a₀ : 𝕜} (ha₀ : a₀ ∈ s) {B : ℝ}
    (h : ∀ a ∈ s, ‖w - a‖ ≤ B) :
    ‖(s.map fun a ↦ w - a).prod‖ ≤ ‖w - a₀‖ * B ^ (Multiset.card s - 1) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha₀
  rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left
    (t.norm_prod_map_le_pow_card _ fun a ha ↦ h a (Multiset.mem_cons_of_mem ha)) (norm_nonneg _)

/-- Let `C > 0` and `M ≥ 1`. If the points of `N` are at distance at most `√M` from `w` and those of
`F` at distance at least one, then
`|∏_{a ∈ N} (w - a)|² ≤ (M + C) ^ card (N + F) ∏_{a ∈ N + F} |w - a|² / (|w - a|² + C)`. -/
theorem sq_norm_prod_sub_le_pow_mul_prod {N F : Multiset 𝕜} {C M : ℝ}
    (hC : 0 < C) (hM : 1 ≤ M) (hN : ∀ a ∈ N, ‖w - a‖ ^ 2 ≤ M) (hF : ∀ a ∈ F, 1 ≤ ‖w - a‖) :
    ‖(N.map fun a ↦ w - a).prod‖ ^ 2 ≤ (M + C) ^ Multiset.card (N + F) *
      ((N + F).map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod := by
  have hpos (a : 𝕜) : 0 < ‖w - a‖ ^ 2 + C := by positivity
  -- Near factors: `|w - a|² ≤ (M + C) |w - a|² / (|w - a|² + C)`.
  have hNle := Multiset.prod_map_le_pow_mul_prod_map (s := N) (g := fun a ↦ ‖w - a‖ ^ 2)
    (c := M + C) (q := fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)) (fun _ _ ↦ by positivity)
    fun a ha ↦ by
      rw [mul_div_assoc', le_div_iff₀ (hpos a)]
      nlinarith [hN a ha, sq_nonneg ‖w - a‖]
  -- Far factors: `1 ≤ (M + C) |w - a|² / (|w - a|² + C)`.
  have hFle := Multiset.prod_map_le_pow_mul_prod_map (s := F) (g := fun _ ↦ (1 : ℝ))
    (c := M + C) (q := fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)) (fun _ _ ↦ zero_le_one)
    fun a ha ↦ by
      rw [mul_div_assoc', le_div_iff₀ (hpos a), one_mul]
      have h1 : 1 ≤ ‖w - a‖ ^ 2 := one_le_pow₀ (hF a ha)
      nlinarith
  rw [Multiset.map_const', Multiset.prod_replicate, one_pow] at hFle
  rw [Multiset.norm_prod, Multiset.map_map, ← Multiset.prod_map_pow]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.card_add, pow_add]
  have hq : 0 ≤ (N.map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod :=
    Multiset.prod_map_nonneg fun a _ ↦ by positivity
  calc _ = (N.map fun a ↦ ‖w - a‖ ^ 2).prod := by simp
    _ ≤ (M + C) ^ Multiset.card N * (N.map fun a ↦ ‖w - a‖ ^ 2 / (‖w - a‖ ^ 2 + C)).prod * 1 := by
        rw [mul_one]; exact hNle
    _ ≤ _ := by
        rw [mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left hFle (mul_nonneg (by positivity) hq)

/-- `∏_{a ∈ s} (w - a)` does not vanish at distance less than `ρ` from `z₀` when the points of `s`
are at distance at least `ρ` from `z₀`. -/
theorem prod_sub_ne_zero_of_mem_ball {ρ : ℝ} (hs : ∀ a ∈ s, ρ ≤ ‖z₀ - a‖) (hw : w ∈ ball z₀ ρ) :
    (s.map fun a ↦ w - a).prod ≠ 0 := by
  rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  rintro ⟨a, ha, hwa⟩
  rw [sub_eq_zero] at hwa
  rw [mem_ball_iff_norm', hwa] at hw
  linarith [hs a ha]

/-- Absorbing the factor over `F` into an exponential:
`exp (u + log |∏_{a ∈ F} (w - a)|) |∏_{a ∈ N} (w - a)| = exp u |∏_{a ∈ N + F} (w - a)|` where
`∏_{a ∈ F} (w - a) ≠ 0`. -/
theorem exp_add_log_norm_prod_sub_mul {N F : Multiset 𝕜} {u : ℝ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    Real.exp (u + Real.log ‖(F.map fun a ↦ w - a).prod‖) * ‖(N.map fun a ↦ w - a).prod‖ =
      Real.exp u * ‖((N + F).map fun a ↦ w - a).prod‖ := by
  rw [Real.exp_add, Real.exp_log (norm_pos_iff.2 hw), Multiset.map_add, Multiset.prod_add,
    norm_mul]
  ring

/-- The squared form of `exp_add_log_norm_prod_sub_mul`:
`exp (2 (u + log |∏_{a ∈ F} (w - a)|)) |∏_{a ∈ N} (w - a)|² = exp (2 u) |∏_{a ∈ N + F} (w - a)|²`
where `∏_{a ∈ F} (w - a) ≠ 0`. -/
theorem exp_two_mul_add_log_norm_prod_sub_mul_sq {N F : Multiset 𝕜} {u : ℝ}
    (hw : (F.map fun a ↦ w - a).prod ≠ 0) :
    Real.exp (2 * (u + Real.log ‖(F.map fun a ↦ w - a).prod‖)) *
        ‖(N.map fun a ↦ w - a).prod‖ ^ 2 =
      Real.exp (2 * u) * ‖((N + F).map fun a ↦ w - a).prod‖ ^ 2 := by
  have hsq (v : ℝ) : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [sq, ← Real.exp_add, two_mul]
  rw [hsq, hsq, ← mul_pow, ← mul_pow, exp_add_log_norm_prod_sub_mul hw]

end NormedField

section Complex

variable {s : Multiset ℂ} {w : ℂ}

/-- **Cauchy's estimate for `∏ (w - a)`.** If every point of `s` is within `R` of `z₀`, the
derivative of `w ↦ ∏_{a ∈ s} (w - a)` at `z₀` is at most `(2 R) ^ card s / R`. -/
theorem norm_deriv_prod_sub_le {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (hs : ∀ a ∈ s, ‖z₀ - a‖ ≤ R) :
    ‖deriv (fun w ↦ (s.map fun a ↦ w - a).prod) z₀‖ ≤ (2 * R) ^ Multiset.card s / R :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (differentiable_prod_sub s).diffContOnCl
    fun w hw ↦ s.norm_prod_map_le_pow_card (fun a ↦ w - a) fun a ha ↦ by
      have := norm_sub_le_norm_sub_add_norm_sub w z₀ a
      rw [mem_sphere_iff_norm.1 hw] at this
      linarith [hs a ha]

/-- Off the points of `s`, `log |∏_{a ∈ s} (w - a)|` is smooth. -/
theorem contDiffAt_log_norm_prod_sub (hw : (s.map fun a ↦ w - a).prod ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ ↦ Real.log ‖(s.map fun a ↦ w - a).prod‖) w :=
  ((((differentiable_prod_sub s).contDiff (n := ∞)).restrict_scalars ℝ).contDiffAt.norm ℝ hw).log
    (norm_ne_zero_iff.2 hw)

/-- Off the points of `s`, `log |∏_{a ∈ s} (w - a)|` is harmonic. -/
theorem harmonicAt_log_norm_prod_sub (hw : (s.map fun a ↦ w - a).prod ≠ 0) :
    InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖(s.map fun a ↦ w - a).prod‖) w :=
  ((differentiable_prod_sub s).analyticAt w).harmonicAt_log_norm hw

/-- **Uniform bounds on the derivatives of a product over rescaled linear factors.** For a smooth
`G : ℂ → A`, an order `n` and a radius `r` there is `Q ≥ 1` with the following property. Let `s` be
a multiset of points and `c a` a scale of norm at most one for each `a ∈ s`. At a point `w` with
`|c a (w - a)| ≤ r` for every `a ∈ s`, the derivatives of order at most `n` of
`w ↦ ∏_{a ∈ s} G (c a (w - a))` are at most `Q ^ card s`. -/
theorem exists_norm_iteratedFDeriv_prod_map_comp_mul_sub_le {A : Type*} [NormedCommRing A]
    [NormedAlgebra ℝ A] [NormOneClass A] {n : ℕ} {G : ℂ → A} (hG : ContDiff ℝ n G) (r : ℝ) :
    ∃ Q, 1 ≤ Q ∧ ∀ (s : Multiset ℂ) (c : ℂ → ℂ) (w : ℂ), (∀ a ∈ s, ‖c a‖ ≤ 1) →
      (∀ a ∈ s, ‖c a * (w - a)‖ ≤ r) → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun w ↦ (s.map fun a ↦ G (c a * (w - a))).prod) w‖ ≤
          Q ^ Multiset.card s := by
  have hGs : ContDiffOn ℝ n G Set.univ := hG.contDiffOn
  obtain ⟨Q₁, -, hQ₁⟩ := hGs.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ
    (isCompact_closedBall (0 : ℂ) r) (Set.subset_univ _)
  refine ⟨2 ^ n * max 1 Q₁, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (le_max_left _ _), fun s c w hc hs i hi ↦ ?_⟩
  -- Each factor is `G` composed with the affine map `w ↦ c a * (w - a)`, of slope at most one.
  have hfac (a : ℂ) (ha1 : ‖c a‖ ≤ 1) (har : ‖c a * (w - a)‖ ≤ r) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun w ↦ G (c a * (w - a))) w‖ ≤ max 1 Q₁ := by
    set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (c a)
    have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ (c a)).trans ha1
    rw [show (fun w ↦ G (c a * (w - a))) = fun w ↦ (G ∘ L) (w - a) by funext w; simp [L],
      iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hG _ (by exact_mod_cast hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    calc _ ≤ ‖iteratedFDeriv ℝ j G (L (w - a))‖ * 1 := by
          gcongr
          exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hL
      _ ≤ max 1 Q₁ := by
          rw [mul_one]
          refine (hQ₁ j hj _ (mem_closedBall_zero_iff.2 ?_)).trans (le_max_right _ _)
          simpa [L] using har
  have h := norm_iteratedFDeriv_prod_le_of_forall_le s.toEnumFinset (y := w)
    (f := fun p w ↦ G (c p.1 * (w - p.1))) (N := n) (k := n) (C := fun _ ↦ max 1 Q₁)
    (fun p _ ↦ hG.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))) le_rfl
    (fun p hp j hj ↦ hfac p.1 (hc p.1 (Multiset.mem_of_mem_toEnumFinset hp))
      (hs p.1 (Multiset.mem_of_mem_toEnumFinset hp)) j hj) i hi
  rwa [Finset.prod_const, Multiset.card_toEnumFinset, pow_mul, ← mul_pow,
    ← funext fun w ↦ Multiset.prod_map_eq_prod_toEnumFinset s fun a ↦ G (c a * (w - a))] at h

/-- **Uniform bounds on the derivatives of `|∏ c a (w - a)|²`.** For an order `n` and a radius `r`
there is `Q ≥ 1` such that, for every multiset `s` of points and scales `c a` of norm at most one,
the derivatives of order at most `n` of `w ↦ |∏_{a ∈ s} c a (w - a)|²` at a point `w` with
`|c a (w - a)| ≤ r` for every `a ∈ s` are at most `Q ^ card s`. -/
theorem exists_norm_iteratedFDeriv_sq_norm_prod_mul_sub_le (n : ℕ) (r : ℝ) :
    ∃ Q, 1 ≤ Q ∧ ∀ (s : Multiset ℂ) (c : ℂ → ℂ) (w : ℂ), (∀ a ∈ s, ‖c a‖ ≤ 1) →
      (∀ a ∈ s, ‖c a * (w - a)‖ ≤ r) → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun w ↦ ‖(s.map fun a ↦ c a * (w - a)).prod‖ ^ 2) w‖ ≤
          Q ^ Multiset.card s := by
  obtain ⟨Q, hQ, h⟩ :=
    exists_norm_iteratedFDeriv_prod_map_comp_mul_sub_le (contDiff_norm_sq ℝ (n := n)) r
  refine ⟨Q, hQ, fun s c w hc hs i hi ↦ ?_⟩
  -- `|∏_{a ∈ s} c a (w - a)|² = ∏_{a ∈ s} ‖c a (w - a)‖ ^ 2`.
  have heq : (fun w ↦ ‖(s.map fun a ↦ c a * (w - a)).prod‖ ^ 2) =
      fun w ↦ (s.map fun a ↦ ‖c a * (w - a)‖ ^ 2).prod := by
    funext w
    rw [Multiset.norm_prod_map, Multiset.prod_map_pow]
  rw [heq]
  exact h s c w hc hs i hi

/-- **Uniform bounds on the derivatives of `|∏ (w - a)|²`.** For an order `n` and a radius `r`
there is `Q ≥ 1` such that, for every multiset `s` of points within `r` of `w`, the derivatives of
order at most `n` of `w ↦ |∏_{a ∈ s} (w - a)|²` at `w` are at most `Q ^ card s`. -/
theorem exists_norm_iteratedFDeriv_sq_norm_prod_sub_le (n : ℕ) (r : ℝ) :
    ∃ Q, 1 ≤ Q ∧ ∀ (s : Multiset ℂ) (w : ℂ), (∀ a ∈ s, ‖w - a‖ ≤ r) → ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (fun w ↦ ‖(s.map fun a ↦ w - a).prod‖ ^ 2) w‖ ≤
        Q ^ Multiset.card s := by
  obtain ⟨Q, hQ, h⟩ := exists_norm_iteratedFDeriv_sq_norm_prod_mul_sub_le n r
  exact ⟨Q, hQ, fun s w hs ↦ by
    simpa using h s (fun _ ↦ 1) w (fun _ _ ↦ by simp) (by simpa using hs)⟩

end Complex

end TauCeti
