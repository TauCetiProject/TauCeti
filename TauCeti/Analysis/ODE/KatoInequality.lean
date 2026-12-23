/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.Growth
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Kato's ordinary differential inequality

If `F' = P`, `P' = Q` and `F(t) ≥ δ (R + t)` with `δ > 0` on `[a, ∞)`, then the differential
inequality `Q(t) ≥ C (R + t)^(-k) F(t)^q` cannot hold on all of `[a, ∞)` when `C > 0`, `q > 1`
and `k ≤ q + 1`. The critical endpoint `k = q + 1` is Kato's Lemma 2.

## Main statements

* `TauCeti.not_forall_mul_rpow_le_of_linear_growth`: Kato's ordinary differential inequality for
  `k ≤ q + 1`, without assuming `P ≥ 0`, `k ≥ 0` or `R + a > 0`.

## The argument

For `R + t ≥ 1` the weight `(R + t)^(-k)` is at least `(R + t)^(-(q + 1))`, so it is enough to treat
the endpoint `k = q + 1`. There the linear growth of `F` gives `P' ≥ C δ^q / (R + t)`, so `P` grows
at least logarithmically and tends to `∞`. Multiplying `P' ≥ C (R + T)^(-k) F^q` by `P = F' ≥ 0` and
integrating bounds `P(T)^2` below by a multiple of `(R + T)^(-k) F(T)^(q + 1)` for large `T`. With
`k = q + 1` and `e = (q - 1) / 2` this reads `F' ≥ c (R + t)^(-1-e) F^(1+e)`, and integrating
`F^(-1-e) F'` from `T` to `∞` gives `F(T) ≤ K (R + T)` for large `T`. This contradicts
`F' = P → ∞`.

## Provenance

Adapted from `not_weighted_second_order_on_Ici`, `energy_lower_bound`,
`energy_lower_bound_of_double`, `velocity_lower_bound`, `weighted_power_velocity_lower_bound`
and `not_power_velocity_lower_bound` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Hyperbolic/NonlinearWave/SmallData/` (`Kato.lean`, `KatoEnergy.lean`,
`KatoVelocity.lean`, `KatoPower.lean`), Apache-2.0. The divergence of `P` and the resulting
argument at the endpoint `k = q + 1` are not taken from there, and the ordinary differential
inequality no longer assumes `P ≥ 0`, `k ≥ 0` or `R + a > 0`.

## References

* T. Kato, *Blow-up of solutions of some nonlinear hyperbolic equations*, Comm. Pure Appl. Math.
  33 (1980), 501–505, Lemma 2, pp. 504–505.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §12.5.2, Theorem 2 and its proof.
-/

public section

noncomputable section

namespace TauCeti

open Asymptotics Filter Set
open scoped Topology

/-- Multiplying `Q ≥ C (R + s)^(-k) F^q` by `P = F' ≥ 0` and integrating over `[a, t]`, with the
weight frozen at `t`. -/
private theorem sq_add_mul_le_sq {F P Q : ℝ → ℝ} {C R a k q t : ℝ} (hC : 0 ≤ C) (hq : 1 < q)
    (hk : 0 ≤ k) (hRa : 0 < R + a) (hat : a ≤ t) (hF : ∀ s ∈ Icc a t, HasDerivAt F (P s) s)
    (hP : ∀ s ∈ Icc a t, HasDerivAt P (Q s) s) (hpos : ∀ s ∈ Icc a t, 0 < F s)
    (hP₀ : ∀ s ∈ Icc a t, 0 ≤ P s)
    (hineq : ∀ s ∈ Icc a t, C * (R + s) ^ (-k) * F s ^ q ≤ Q s) :
    P a ^ 2 + 2 * C / (q + 1) * (R + t) ^ (-k) * (F t ^ (q + 1) - F a ^ (q + 1)) ≤ P t ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * C / (q + 1) * (R + t) ^ (-k) := ⟨_, rfl⟩
  rw [← hA]
  have hq1 : q + 1 ≠ 0 := by linarith
  have hE (s : ℝ) (hs : s ∈ Icc a t) : HasDerivAt (fun s ↦ P s ^ 2 - A * F s ^ (q + 1))
      (2 * P s * (Q s - C * (R + t) ^ (-k) * F s ^ q)) s := by
    have hd := ((hP s hs).pow 2).sub
      (((hF s hs).rpow_const (p := q + 1) (Or.inl (hpos s hs).ne')).const_mul A)
    convert hd using 1
    rw [add_sub_cancel_right, hA]
    field_simp
    ring
  have hmono : MonotoneOn (fun s ↦ P s ^ 2 - A * F s ^ (q + 1)) (Icc a t) := by
    refine monotoneOn_of_hasDerivAt_nonneg (convex_Icc a t) hE fun s hs ↦ ?_
    have hs' := interior_subset hs
    rw [interior_Icc] at hs
    have hw : (R + t) ^ (-k) ≤ (R + s) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hs.1]) (by linarith [hs.2]) (neg_nonpos.2 hk)
    have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC)
      (Real.rpow_nonneg (hpos s hs').le q)).trans (hineq s hs')
    exact mul_nonneg (mul_nonneg zero_le_two (hP₀ s hs')) (sub_nonneg.2 h)
  have h := hmono (left_mem_Icc.2 hat) (right_mem_Icc.2 hat) hat
  simp only at h
  linarith

/-- If `F' = P ≥ c (R + t)^(-1-e) F^(1+e)` for large `t`, with `c, e > 0`, then `F` grows at most
linearly. Once `F` is positive it stays positive, and `F^(-e) - c (R + t)^(-e)` is then
nonincreasing with nonnegative limit inferior. -/
private theorem eventually_le_rpow_mul {F P : ℝ → ℝ} {R c e : ℝ} (hc : 0 < c) (he : 0 < e)
    (hF : ∀ᶠ t in atTop, HasDerivAt F (P t) t)
    (h : ∀ᶠ t in atTop, c * (R + t) ^ (-1 - e) * F t ^ (1 + e) ≤ P t) :
    ∀ᶠ t in atTop, F t ≤ c ^ (-e⁻¹) * (R + t) := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hF.and (h.and (eventually_gt_atTop (-R))))
  refine (eventually_ge_atTop b).mono fun t hbt ↦ ?_
  have hR (s : ℝ) (hs : t ≤ s) : 0 < R + s := by linarith [(hb s (hbt.trans hs)).2.2]
  have hRt := hR t le_rfl
  rcases le_or_gt (F t) 0 with hFt | hFt
  · exact hFt.trans (by positivity)
  have hF' (s : ℝ) (hs : t ≤ s) : HasDerivAt F (P s) s := (hb s (hbt.trans hs)).1
  have hP (s : ℝ) (hs : t ≤ s) := (hb s (hbt.trans hs)).2.1
  have hpos (s : ℝ) (hs : t ≤ s) : 0 < F s := by
    refine hFt.trans_le (neg_le_neg_iff.1 (image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun x ↦ -F x) (f' := fun x ↦ -P x) (B := fun _ ↦ -F t) (B' := fun _ ↦ 0)
      (fun x hx ↦ (hF' x hx.1).neg.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hF' x hx.1).neg.hasDerivWithinAt) le_rfl continuousOn_const
      (fun x _ ↦ hasDerivWithinAt_const x _ _) (fun x hx hFx ↦ ?_) (right_mem_Icc.2 hs)))
    have h0 := hR x hx.1
    have h1 : 0 < F x := by linarith
    exact neg_neg_of_pos (lt_of_lt_of_le (by positivity) (hP x hx.1))
  have hanti : AntitoneOn (fun s ↦ F s ^ (-e) - c * (R + s) ^ (-e)) (Ici t) := by
    refine antitoneOn_of_hasDerivAt_nonpos (convex_Ici t)
      (f' := fun s ↦ P s * -e * F s ^ (-e - 1) - c * (1 * -e * (R + s) ^ (-e - 1)))
      (fun s hs ↦ ((hF' s hs).rpow_const (Or.inl (hpos s hs).ne')).sub
        ((((hasDerivAt_id' s).const_add R).rpow_const (Or.inl (hR s hs).ne')).const_mul c))
      fun s hs ↦ ?_
    have hs' := interior_subset hs
    have hle := mul_le_mul_of_nonneg_right (hP s hs') (Real.rpow_nonneg (hpos s hs').le (-e - 1))
    rw [mul_assoc, ← Real.rpow_add (hpos s hs'), show 1 + e + (-e - 1) = 0 by ring,
      Real.rpow_zero, mul_one, show -1 - e = -e - 1 by ring] at hle
    nlinarith
  have hlim : Tendsto (fun s : ℝ ↦ -(c * (R + s) ^ (-e))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop he).comp
      (tendsto_atTop_add_const_left atTop R tendsto_id)).const_mul c).neg
  have h0 : 0 ≤ F t ^ (-e) - c * (R + t) ^ (-e) := by
    refine le_of_tendsto hlim ((eventually_ge_atTop t).mono fun s hs ↦ ?_)
    have hle := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simp only at hle
    linarith [Real.rpow_nonneg (hpos s hs).le (-e)]
  rw [← Real.rpow_le_rpow_iff_of_neg (by positivity) hFt (neg_lt_zero.2 he),
    Real.mul_rpow (by positivity) hRt.le, ← Real.rpow_mul hc.le, neg_mul_neg,
    inv_mul_cancel₀ he.ne', Real.rpow_one]
  linarith

/-- Where `F` grows at least linearly, `P' = Q ≥ C (R + t)^(-(q+1)) F^q` is at least a multiple of
`1 / (R + t)`, so `P` grows at least logarithmically. -/
private theorem tendsto_atTop_of_mul_rpow_le {F P Q : ℝ → ℝ} {C R q δ : ℝ} (hC : 0 < C)
    (hq : 0 ≤ q) (hδ : 0 < δ) (hP : ∀ᶠ t in atTop, HasDerivAt P (Q t) t)
    (hlin : ∀ᶠ t in atTop, δ * (R + t) ≤ F t)
    (hineq : ∀ᶠ t in atTop, C * (R + t) ^ (-(q + 1)) * F t ^ q ≤ Q t) :
    Tendsto P atTop atTop := by
  refine tendsto_atTop_atTop_of_hasDerivAt_le (g := fun t ↦ C * δ ^ q * Real.log (R + t))
    (g' := fun t ↦ C * δ ^ q * (1 / (R + t))) hP ?_ ?_ ((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ R tendsto_id)).const_mul_atTop (by positivity))
  · filter_upwards [eventually_gt_atTop (-R)] with t ht
    exact (((hasDerivAt_id' t).const_add R).log (by linarith)).const_mul _
  filter_upwards [hlin, hineq, eventually_gt_atTop (-R)] with t hlint hineqt ht
  have hRt : 0 < R + t := by linarith
  calc C * δ ^ q * (1 / (R + t)) = C * (R + t) ^ (-(q + 1)) * (δ * (R + t)) ^ q := by
        rw [Real.mul_rpow hδ.le hRt.le, one_div, ← Real.rpow_neg_one,
          show (-1 : ℝ) = -(q + 1) + q by ring, Real.rpow_add hRt]
        ring
    _ ≤ C * (R + t) ^ (-(q + 1)) * F t ^ q := by gcongr
    _ ≤ Q t := hineqt

/-- The endpoint `k = q + 1` of Kato's ordinary differential inequality. -/
private theorem not_eventually_mul_rpow_le {F P Q : ℝ → ℝ} {C R q δ : ℝ} (hC : 0 < C)
    (hq : 1 < q) (hδ : 0 < δ) (hF : ∀ᶠ t in atTop, HasDerivAt F (P t) t)
    (hP : ∀ᶠ t in atTop, HasDerivAt P (Q t) t) (hlin : ∀ᶠ t in atTop, δ * (R + t) ≤ F t) :
    ¬ ∀ᶠ t in atTop, C * (R + t) ^ (-(q + 1)) * F t ^ q ≤ Q t := by
  intro hineq
  have hR : Tendsto (fun t ↦ R + t) atTop atTop := tendsto_atTop_add_const_left _ R tendsto_id
  have hFtop : Tendsto F atTop atTop := tendsto_atTop_mono' atTop hlin (hR.const_mul_atTop hδ)
  have hPtop := tendsto_atTop_of_mul_rpow_le hC (by linarith) hδ hP hlin hineq
  -- The energy bound gives `P ≥ c (R + t)^(-1-e) F^(1+e)` for large `t`, with `e = (q - 1) / 2`.
  have hv : ∀ᶠ t in atTop,
      √(C / (q + 1)) * (R + t) ^ (-1 - (q - 1) / 2) * F t ^ (1 + (q - 1) / 2) ≤ P t := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hF.and (hP.and (hineq.and ((eventually_gt_atTop (-R)).and
      ((hFtop.eventually_gt_atTop 0).and (hPtop.eventually_ge_atTop 0))))))
    filter_upwards [eventually_ge_atTop a, ((tendsto_rpow_atTop (by linarith : 0 < q + 1)).comp
      hFtop).eventually_ge_atTop (2 * F a ^ (q + 1))] with t hat h2
    obtain ⟨-, -, -, hRt, hFt, hPt⟩ := ha t hat
    have hA : 0 < C / (q + 1) := by positivity
    have hE := sq_add_mul_le_sq hC.le hq (by linarith) (by linarith [(ha a le_rfl).2.2.2.1]) hat
      (fun s hs ↦ (ha s hs.1).1) (fun s hs ↦ (ha s hs.1).2.1)
      (fun s hs ↦ (ha s hs.1).2.2.2.2.1) (fun s hs ↦ (ha s hs.1).2.2.2.2.2)
      (fun s hs ↦ (ha s hs.1).2.2.1)
    refine le_of_sq_le_sq ?_ hPt
    rw [show -1 - (q - 1) / 2 = -(q + 1) / 2 by ring, show 1 + (q - 1) / 2 = (q + 1) / 2 by ring,
      mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.rpow_div_two_sq (by linarith),
      Real.rpow_div_two_sq hFt.le]
    have hw : 0 ≤ C / (q + 1) * (R + t) ^ (-(q + 1)) :=
      mul_nonneg hA.le (Real.rpow_nonneg (by linarith) _)
    simp only [Function.comp_apply] at h2
    rw [mul_div_assoc] at hE
    nlinarith [mul_nonneg hw (sub_nonneg.2 h2), sq_nonneg (P a)]
  -- So `F` grows at most linearly, whereas `t = o(F)` because `P` tends to `∞`.
  have ho : F =o[atTop] F := by
    refine IsBigO.trans_isLittleO (g := fun t ↦ R + t) ?_
      ((isLittleO_const_left.2 (.inr (tendsto_abs_atTop_atTop.comp hFtop))).add
        (isLittleO_id_of_tendsto_deriv_atTop hF hPtop))
    refine .of_bound (√(C / (q + 1)) ^ (-((q - 1) / 2)⁻¹)) ?_
    filter_upwards [eventually_le_rpow_mul (by positivity) (by linarith) hF hv,
      hFtop.eventually_ge_atTop 0, hR.eventually_ge_atTop 0] with t h hFt hRt
    rwa [Real.norm_of_nonneg hFt, Real.norm_of_nonneg hRt]
  exact isLittleO_irrefl (hFtop.eventually_ne_atTop 0).frequently ho

/-- **Kato's ordinary differential inequality.** Let `F' = P` and `P' = Q` on `[a, ∞)`, and let `F`
grow at least linearly, `F(t) ≥ δ (R + t)` with `δ > 0`. Then `Q(t) ≥ C (R + t)^(-k) F(t)^q` cannot
hold on all of `[a, ∞)` when `C > 0`, `q > 1` and `k ≤ q + 1`. The case `k = q + 1` is Kato's
Lemma 2. -/
theorem not_forall_mul_rpow_le_of_linear_growth {F P Q : ℝ → ℝ} {C R a k q δ : ℝ} (hC : 0 < C)
    (hq : 1 < q) (hkq : k ≤ q + 1) (hδ : 0 < δ) (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t)
    (hP : ∀ t, a ≤ t → HasDerivAt P (Q t) t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ¬ ∀ t, a ≤ t → C * (R + t) ^ (-k) * F t ^ q ≤ Q t := by
  intro hineq
  refine not_eventually_mul_rpow_le (F := F) (R := R) hC hq hδ ((eventually_ge_atTop a).mono hF)
    ((eventually_ge_atTop a).mono hP) ((eventually_ge_atTop a).mono hlin) ?_
  -- Where `R + t ≥ 1`, the weight `(R + t)^(-k)` is at least `(R + t)^(-(q + 1))`.
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (1 - R)] with t ht hRt
  have h1 : 1 ≤ R + t := by linarith
  have hFt : 0 ≤ F t := (mul_nonneg hδ.le (by linarith)).trans (hlin t ht)
  refine le_trans ?_ (hineq t ht)
  gcongr

end TauCeti
