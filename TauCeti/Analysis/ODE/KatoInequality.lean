/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Kato's ordinary differential inequality (non-endpoint case)

If `F' = P`, `P' = Q` and `F(t) ≥ δ (R + t)` with `δ > 0` on `[a, ∞)`, then the differential
inequality `Q(t) ≥ C (R + t)^(-k) F(t)^q` cannot hold on all of `[a, ∞)` when `C > 0`, `q > 1`
and `k < q + 1`. The critical endpoint `k = q + 1` of Kato's Lemma 2 is not covered here.

## Main statements

* `TauCeti.not_forall_mul_rpow_le_of_linear_growth`: the strict (non-endpoint) range `k < q + 1`
  of Kato's ordinary differential inequality, without assuming `P ≥ 0`, `k ≥ 0` or `R + a > 0`.
* `TauCeti.add_mul_sub_le_of_hasDerivAt_nonneg`: if `F' = P` and `P' = Q ≥ 0` on `(a, t)` with
  `F`, `P` continuous on `[a, t]` and `a ≤ t`, then `F(a) + P(a) (t - a) ≤ F(t)`.

## The argument

Multiplying `P' ≥ C (R + T)^(-k) F^q` by `P = F'` on `[a, T]` and integrating bounds `P(T)^2`
below by a multiple of `(R + T)^(-k) F(T)^(q + 1)` once `F(T)^(q + 1) ≥ 2 F(a)^(q + 1)`. With the
linear growth of `F` this gives `P F^(-1-e) ≥ c (R + t)^(j - 1)` with `e, j > 0`, so
`F^(-e) + (e c / j) (R + t)^j` is nonincreasing, which contradicts its growth to `∞`.

## Provenance

Adapted from `not_weighted_second_order_on_Ici`, `energy_lower_bound`,
`energy_lower_bound_of_double`, `velocity_lower_bound`, `weighted_power_velocity_lower_bound`
and `not_power_velocity_lower_bound` of PDEAtlas (https://github.com/lean-dojo/PDEAtlas), commit
`3109340`, `PDE/Hyperbolic/NonlinearWave/SmallData/` (`Kato.lean`, `KatoEnergy.lean`,
`KatoVelocity.lean`, `KatoPower.lean`), Apache-2.0. Here the ordinary differential inequality no
longer assumes `P ≥ 0`, `k ≥ 0` or `R + a > 0`.

## References

* T. Kato, *Blow-up of solutions of some nonlinear hyperbolic equations*, Comm. Pure Appl. Math.
  33 (1980), 501–505, the non-endpoint case (`k < q + 1`) of Lemma 2, pp. 504–505; the critical
  endpoint `k = q + 1` is not covered here.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, §12.5.2, Theorem 2 and its proof.
-/

public section

noncomputable section

namespace TauCeti

open Set Filter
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
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t)
      (fun s hs ↦ (hE s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hE s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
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

/-- A lower bound `P F^(-1-e) ≥ c (R + t)^(j - 1)` with `e, j > 0` on a half-line is impossible:
`F^(-e) + (e c / j) (R + t)^j` would be nonincreasing and tend to `∞`. -/
private theorem not_forall_mul_rpow_le_mul_rpow {F P : ℝ → ℝ} {R a c e j : ℝ} (hc : 0 < c)
    (he : 0 < e) (hj : 0 < j) (hRa : 0 < R + a) (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t)
    (hpos : ∀ t, a ≤ t → 0 < F t) :
    ¬ ∀ t, a ≤ t → c * (R + t) ^ (j - 1) ≤ P t * F t ^ (-1 - e) := by
  intro hlower
  have hG (t : ℝ) (ht : a ≤ t) : HasDerivAt (fun s ↦ F s ^ (-e) + e * c / j * (R + s) ^ j)
      (e * (c * (R + t) ^ (j - 1) - P t * F t ^ (-1 - e))) t := by
    have hRt : 0 < R + t := by linarith
    have htime : HasDerivAt (fun s : ℝ ↦ (R + s) ^ j) (1 * j * (R + t) ^ (j - 1)) t :=
      ((hasDerivAt_id' t).const_add R).rpow_const (Or.inl hRt.ne')
    have h := ((hF t ht).rpow_const (p := -e) (Or.inl (hpos t ht).ne')).add
      (htime.const_mul (e * c / j))
    convert h using 1
    rw [show -e - 1 = -1 - e by ring]
    field_simp
    ring
  have hanti : AntitoneOn (fun s ↦ F s ^ (-e) + e * c / j * (R + s) ^ j) (Ici a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.2 (hlower t (interior_subset ht)))
  have htend : Tendsto (fun t : ℝ ↦ e * c / j * (R + t) ^ j) atTop atTop :=
    ((tendsto_rpow_atTop hj).comp (tendsto_atTop_add_const_left atTop R tendsto_id)).const_mul_atTop
      (by positivity)
  obtain ⟨t, hta, htG⟩ := ((eventually_ge_atTop a).and
    (htend.eventually (eventually_gt_atTop (F a ^ (-e) + e * c / j * (R + a) ^ j)))).exists
  have hbound := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hta) hta
  have hnonneg := Real.rpow_nonneg (hpos t hta).le (-e)
  simp only at hbound htG
  linarith

/-- Kato's ordinary differential inequality (non-endpoint case `k < q + 1`), with `P ≥ 0`, `k ≥ 0`
and `R + a > 0`. -/
private theorem not_forall_mul_rpow_le_of_nonneg {F P Q : ℝ → ℝ} {C R a k q δ : ℝ} (hC : 0 < C)
    (hq : 1 < q) (hk : 0 ≤ k) (hkq : k < q + 1) (hδ : 0 < δ) (hRa : 0 < R + a)
    (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t) (hP : ∀ t, a ≤ t → HasDerivAt P (Q t) t)
    (hP₀ : ∀ t, a ≤ t → 0 ≤ P t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ¬ ∀ t, a ≤ t → C * (R + t) ^ (-k) * F t ^ q ≤ Q t := by
  intro hineq
  have hpos (t : ℝ) (ht : a ≤ t) : 0 < F t := (mul_pos hδ (by linarith)).trans_le (hlin t ht)
  have hFtop : Tendsto F atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop a).mono hlin)
      ((tendsto_atTop_add_const_left atTop R tendsto_id).const_mul_atTop hδ)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (by linarith : 0 < q + 1)).comp
    hFtop).eventually (eventually_ge_atTop (2 * F a ^ (q + 1))))
  obtain ⟨e, he, he'⟩ := exists_between
    (lt_min (by linarith : 0 < (q - 1) / 2) (by linarith : 0 < (q + 1 - k) / 2))
  have heq : e ≤ (q - 1) / 2 := he'.le.trans (min_le_left _ _)
  have hek : e < (q + 1 - k) / 2 := he'.trans_le (min_le_right _ _)
  have hA : 0 < C / (q + 1) := div_pos hC (by linarith)
  refine not_forall_mul_rpow_le_mul_rpow (F := F) (P := P) (R := R) (a := max a b)
    (c := √(C / (q + 1)) * δ ^ ((q - 1) / 2 - e)) (j := (q + 1 - k) / 2 - e) (by positivity) he
    (by linarith) (by linarith [le_max_left a b]) (fun t ht ↦ hF t ((le_max_left a b).trans ht))
    (fun t ht ↦ hpos t ((le_max_left a b).trans ht)) fun t ht ↦ ?_
  have hat : a ≤ t := (le_max_left a b).trans ht
  have hRt : 0 < R + t := by linarith
  have hFt := hpos t hat
  have hE := sq_add_mul_le_sq hC.le hq hk hRa hat (fun s hs ↦ hF s hs.1) (fun s hs ↦ hP s hs.1)
    (fun s hs ↦ hpos s hs.1) (fun s hs ↦ hP₀ s hs.1) (fun s hs ↦ hineq s hs.1)
  -- Once `F(t)^(q + 1) ≥ 2 F(a)^(q + 1)`, the energy bound controls all of `F(t)^(q + 1)`.
  have hsq : (√(C / (q + 1)) * (R + t) ^ (-k / 2) * F t ^ ((q + 1) / 2)) ^ 2 ≤ P t ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.rpow_div_two_sq hRt.le,
      Real.rpow_div_two_sq hFt.le]
    have h2 : 2 * F a ^ (q + 1) ≤ F t ^ (q + 1) := hb t ((le_max_right a b).trans ht)
    have hw : 0 ≤ C / (q + 1) * (R + t) ^ (-k) := by positivity
    have h2C : 2 * C / (q + 1) = 2 * (C / (q + 1)) := by ring
    rw [h2C] at hE
    nlinarith [mul_nonneg hw (sub_nonneg.2 h2), sq_nonneg (P a)]
  have hv := (sq_le_sq₀ (by positivity) (hP₀ t hat)).1 hsq
  -- The linear growth of `F` converts part of the power of `F` into a power of `R + t`.
  have hz : 0 ≤ (q - 1) / 2 - e := sub_nonneg.2 heq
  have hpow : (δ * (R + t)) ^ ((q - 1) / 2 - e) ≤ F t ^ ((q - 1) / 2 - e) :=
    Real.rpow_le_rpow (by positivity) (hlin t hat) hz
  calc √(C / (q + 1)) * δ ^ ((q - 1) / 2 - e) * (R + t) ^ ((q + 1 - k) / 2 - e - 1)
      = √(C / (q + 1)) * (R + t) ^ (-k / 2) * (δ * (R + t)) ^ ((q - 1) / 2 - e) := by
        rw [Real.mul_rpow hδ.le hRt.le,
          show (q + 1 - k) / 2 - e - 1 = -k / 2 + ((q - 1) / 2 - e) by ring, Real.rpow_add hRt]
        ring
    _ ≤ √(C / (q + 1)) * (R + t) ^ (-k / 2) * F t ^ ((q - 1) / 2 - e) := by gcongr
    _ = √(C / (q + 1)) * (R + t) ^ (-k / 2) * F t ^ ((q + 1) / 2) * F t ^ (-1 - e) := by
        rw [mul_assoc (√(C / (q + 1)) * (R + t) ^ (-k / 2)), ← Real.rpow_add hFt]
        congr 2
        ring
    _ ≤ P t * F t ^ (-1 - e) := mul_le_mul_of_nonneg_right hv (Real.rpow_nonneg hFt.le _)

/-- If `F' = P` on `[a, ∞)` and `F` grows at least linearly, then `P` is somewhere nonnegative on
`[a, ∞)`: otherwise `F` would be nonincreasing. -/
private theorem exists_le_and_nonneg {F P : ℝ → ℝ} {R a δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ∃ b, a ≤ b ∧ 0 ≤ P b := by
  by_contra! hneg
  have hanti : AntitoneOn F (Ici a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hF t (interior_subset ht)).hasDerivWithinAt)
      fun t ht ↦ (hneg t (interior_subset ht)).le
  obtain ⟨t, ht⟩ : ∃ t, t = max a (F a / δ - R + 1) := ⟨_, rfl⟩
  have hat : a ≤ t := ht ▸ le_max_left _ _
  have h₁ : F a / δ - R + 1 ≤ t := ht ▸ le_max_right _ _
  have h₂ : δ * (F a / δ) = F a := by field_simp
  nlinarith [hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hat) hat, hlin t hat,
    mul_le_mul_of_nonneg_left h₁ hδ.le]

/-- **Kato's ordinary differential inequality (strict range `k < q + 1`).** Let `F' = P` and
`P' = Q` on `[a, ∞)`, and let `F` grow at least linearly, `F(t) ≥ δ (R + t)` with `δ > 0`. Then
`Q(t) ≥ C (R + t)^(-k) F(t)^q` cannot hold on all of `[a, ∞)` when `C > 0`, `q > 1` and
`k < q + 1`. The critical endpoint `k = q + 1` in Kato's Lemma 2 is not covered here. -/
theorem not_forall_mul_rpow_le_of_linear_growth {F P Q : ℝ → ℝ} {C R a k q δ : ℝ} (hC : 0 < C)
    (hq : 1 < q) (hkq : k < q + 1) (hδ : 0 < δ) (hF : ∀ t, a ≤ t → HasDerivAt F (P t) t)
    (hP : ∀ t, a ≤ t → HasDerivAt P (Q t) t) (hlin : ∀ t, a ≤ t → δ * (R + t) ≤ F t) :
    ¬ ∀ t, a ≤ t → C * (R + t) ^ (-k) * F t ^ q ≤ Q t := by
  intro hineq
  -- Move `a` to the right so that `R + a ≥ 1`.
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = max a (1 - R) := ⟨_, rfl⟩
  have ha : a ≤ a₁ := ha₁ ▸ le_max_left _ _
  have hRa : 1 ≤ R + a₁ := by linarith [ha₁ ▸ le_max_right a (1 - R)]
  have hpos (t : ℝ) (ht : a₁ ≤ t) : 0 < F t :=
    (mul_pos hδ (by linarith)).trans_le (hlin t (ha.trans ht))
  have hQ (t : ℝ) (ht : a₁ ≤ t) : 0 ≤ Q t := (mul_nonneg (mul_nonneg hC.le
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (hpos t ht).le _)).trans
      (hineq t (ha.trans ht))
  have hPmono : MonotoneOn P (Ici a₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a₁)
      (fun t ht ↦ (hP t (ha.trans ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hP t (ha.trans (interior_subset ht))).hasDerivWithinAt)
      fun t ht ↦ hQ t (interior_subset ht)
  obtain ⟨b, hb, hPb⟩ := exists_le_and_nonneg hδ (fun t ht ↦ hF t (ha.trans ht))
    fun t ht ↦ hlin t (ha.trans ht)
  have hP₀ (t : ℝ) (ht : b ≤ t) : 0 ≤ P t := hPb.trans (hPmono (mem_Ici.2 hb)
    (mem_Ici.2 (hb.trans ht)) ht)
  have hF' (t : ℝ) (ht : b ≤ t) := hF t (ha.trans (hb.trans ht))
  have hP' (t : ℝ) (ht : b ≤ t) := hP t (ha.trans (hb.trans ht))
  have hlin' (t : ℝ) (ht : b ≤ t) := hlin t (ha.trans (hb.trans ht))
  rcases le_or_gt 0 k with hk | hk
  · exact not_forall_mul_rpow_le_of_nonneg hC hq hk hkq hδ (by linarith) hF' hP' hP₀ hlin'
      fun t ht ↦ hineq t (ha.trans (hb.trans ht))
  -- For `k < 0` the weight is bounded below by its value at `b`.
  refine not_forall_mul_rpow_le_of_nonneg (k := 0) (C := C * (R + b) ^ (-k))
    (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)) hq le_rfl (by linarith) hδ (by linarith)
    hF' hP' hP₀ hlin' fun t ht ↦ ?_
  rw [neg_zero, Real.rpow_zero, mul_one]
  refine le_trans ?_ (hineq t (ha.trans (hb.trans ht)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) hC.le)
    (Real.rpow_nonneg (hpos t (hb.trans ht)).le _)

/-- If `F' = P` and `P' = Q ≥ 0` on `(a, t)`, and `F`, `P` are continuous on `[a, t]` with
`a ≤ t`, then `F(a) + P(a) (t - a) ≤ F(t)`. -/
theorem add_mul_sub_le_of_hasDerivAt_nonneg {F P Q : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hFc : ContinuousOn F (Icc a t)) (hPc : ContinuousOn P (Icc a t))
    (hF : ∀ s ∈ Ioo a t, HasDerivAt F (P s) s) (hP : ∀ s ∈ Ioo a t, HasDerivAt P (Q s) s)
    (hQ : ∀ s ∈ Ioo a t, 0 ≤ Q s) :
    F a + P a * (t - a) ≤ F t := by
  have hPmono : MonotoneOn P (Icc a t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hPc
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hP s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact hQ s hs)
  have h := (convex_Icc a t).mul_sub_le_image_sub_of_le_deriv hFc
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hF s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hF s hs).deriv]
      exact hPmono (left_mem_Icc.2 hat) (Ioo_subset_Icc_self hs) hs.1.le)
    a (left_mem_Icc.2 hat) t (right_mem_Icc.2 hat) hat
  linarith

end TauCeti
