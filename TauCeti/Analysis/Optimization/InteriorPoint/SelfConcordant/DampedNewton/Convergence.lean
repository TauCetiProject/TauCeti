/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DampedNewton
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Bounds
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.DikinEllipsoid
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.HessianComparison
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Suboptimality
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Convergence of damped Newton iteration

`TauCeti.dampedNewtonMap_spec` gives feasibility, decrease and the quadratic decrement
estimate. A singular Hessian makes the step and decrement zero, so these bounds still hold.
For `TauCeti.dampedNewtonSeq_two_phase`, positive definiteness at the initial point propagates
along the sequence and allows the decrement to certify suboptimality.

## References

* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, 1996,
  §2.2, items V, IX and X, pp. 25, 28–30.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, 2004, §9.6.4, p. 504.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

private theorem damped_radius_lt_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E → ℝ) (x : E) :
    localNorm f x (dampedNewtonMap f x - x) < 1 := by
  have := newtonDecrement_nonneg f x
  rw [localNorm_dampedNewtonMap_sub, div_lt_one (by positivity)]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} {x : E}

/-- A damped step stays in the domain by the Dikin ellipsoid inclusion. -/
theorem dampedNewtonMap_mem (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U) :
    dampedNewtonMap f x ∈ U := by
  simpa only [add_sub_cancel] using
    hf.add_mem_of_localNorm_lt_one hbar hx (damped_radius_lt_one f x)

/-- Objective decrease for a feasible damped step (Nemirovski, §2.2, (2.13)). -/
theorem apply_dampedNewtonMap_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hy : dampedNewtonMap f x ∈ U) :
    f (dampedNewtonMap f x) ≤
      f x - (newtonDecrement f x - Real.log (1 + newtonDecrement f x)) := by
  have h := (hf.bounds hx (h := dampedNewtonMap f x - x) (by simpa using hy)).2
    (damped_radius_lt_one f x)
  rw [add_sub_cancel, localNorm_dampedNewtonMap_sub, dampedNewtonMap_def, add_sub_cancel_left,
    map_smul, smul_eq_mul, fderiv_apply_newtonMap_fderiv_sub_of_nonneg
      (hf.fderiv_fderiv_self_nonneg hx _)] at h
  rw [dampedNewtonMap_def]
  refine h.trans (le_of_eq ?_)
  have := newtonDecrement_nonneg f x
  rw [one_sub_div (by positivity), add_sub_cancel_right, one_div, Real.log_inv]
  field_simp
  ring

-- The comparison function for the directional derivative along the Newton ray.
private theorem reciprocal_derivs (a b : ℝ) {s : ℝ} (hs : 1 - s * a ≠ 0) :
    HasDerivAt (fun s ↦ b / (1 - s * a)) (b * a / (1 - s * a) ^ 2) s ∧
    HasDerivAt (fun s ↦ b * a / (1 - s * a) ^ 2) (2 * a ^ 2 * b / (1 - s * a) ^ 3) s := by
  have hd := (hasDerivAt_mul_const a (x := s)).const_sub 1
  constructor
  · exact ((hasDerivAt_const s b).fun_div hd hs).congr_deriv (by ring)
  · refine ((hasDerivAt_const s (b * a)).fun_div (hd.fun_pow 2) (pow_ne_zero _ hs)).congr_deriv ?_
    field_simp
    ring

private theorem third_along_newton_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    {s : ℝ} (hs : 0 ≤ s) (hr : s * newtonDecrement f x < 1)
    (hu : x + s • (newtonMap (fderiv ℝ f) x - x) ∈ U) (v : E) :
    let e := newtonMap (fderiv ℝ f) x - x
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (x + s • e) e e v ≤
      2 * newtonDecrement f x ^ 2 * localNorm f x v / (1 - s * newtonDecrement f x) ^ 3 := by
  intro e
  have he : localNorm f x e = newtonDecrement f x := localNorm_newtonMap_fderiv_sub f x
  have hr' : s * localNorm f x e < 1 := he.symm ▸ hr
  have hp := sub_pos.2 hr
  have hv : localNorm f (x + s • e) v ≤ localNorm f x v / (1 - s * newtonDecrement f x) := by
    have h := (hf.hessian_comparison hx hu (by rwa [localNorm_smul, abs_of_nonneg hs]) v).2
    rw [← hf.sq_localNorm hu, ← hf.sq_localNorm hx, localNorm_smul, abs_of_nonneg hs,
      localNorm_newtonMap_fderiv_sub, ← div_pow] at h
    exact le_of_sq_le_sq h (div_nonneg (localNorm_nonneg _ _ _) hp.le)
  have hd := hf.localNorm_add_smul_le hx hs hu hr'
  rw [he] at hd
  refine (le_abs_self _).trans ((hf.abs_third_le_localNorm hu e e v).trans ?_)
  have := localNorm_nonneg f (x + s • e) e
  have := localNorm_nonneg f (x + s • e) v
  calc
    _ ≤ 2 * (newtonDecrement f x / (1 - s * newtonDecrement f x)) *
        (newtonDecrement f x / (1 - s * newtonDecrement f x)) *
        (localNorm f x v / (1 - s * newtonDecrement f x)) := by
      have := newtonDecrement_nonneg f x
      gcongr
    _ = _ := by field_simp

-- Compare Df(x + s e)[v] with |v|ₓ / (1 - s λ) up to s = 1 / (1 + λ).
private theorem damped_gradient_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hy : dampedNewtonMap f x ∈ U) (hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible) (v : E) :
    fderiv ℝ f (dampedNewtonMap f x) v ≤
      2 * newtonDecrement f x ^ 2 * (localNorm f x v / (1 + newtonDecrement f x)) := by
  rw [dampedNewtonMap_def] at hy ⊢
  let e := newtonMap (fderiv ℝ f) x - x
  set a := newtonDecrement f x
  have ha : 0 ≤ a := newtonDecrement_nonneg f x
  let t := (1 + a)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have hu {s : ℝ} (hs : s ∈ Icc 0 t) : x + s • e ∈ U :=
    (hf.convex.starConvex hx).add_smul_mem_of_le (show x + t • e ∈ U from hy) hs.1 hs.2
  have hr {s : ℝ} (hs : s ∈ Icc 0 t) : s * a < 1 := by
    refine (mul_le_mul_of_nonneg_right hs.2 ha).trans_lt ?_
    unfold t
    rw [← div_eq_inv_mul, div_lt_one (by positivity)]
    linarith
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) := hasDerivAt_fderiv_apply_line
    ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds (hu hs))).hasFDerivAt_fderiv
      (by norm_num)).differentiableAt v
  have hd' (s : ℝ) (hs : s ∈ Icc 0 t) :=
    (hf.differentiableAt_fderiv_fderiv (hu hs)).hasDerivAt_fderiv_fderiv_apply_line e v
  have hm (s : ℝ) (hs : s ∈ Icc 0 t) :=
    reciprocal_derivs a (localNorm f x v) (sub_pos.2 (hr hs)).ne'
  have key := sub_add_sub_mul_sub_le_sub_of_hasDerivAt_of_hasDerivAt_le ht
    (HasDerivAt.continuousOn hd) (HasDerivAt.continuousOn hd')
    (HasDerivAt.continuousOn fun s hs ↦ (hm s hs).1)
    (HasDerivAt.continuousOn fun s hs ↦ (hm s hs).2)
    (fun s hs ↦ hd s (Ioo_subset_Icc_self hs)) (fun s hs ↦ hd' s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ (hm s (Ioo_subset_Icc_self hs)).1) (fun s hs ↦ (hm s (Ioo_subset_Icc_self hs)).2)
    fun s hs ↦ third_along_newton_le hf hx hs.1.le (hr (Ioo_subset_Icc_self hs))
      (hu (Ioo_subset_Icc_self hs)) v
  have he : fderiv ℝ (fderiv ℝ f) x e = -fderiv ℝ f x := by
    unfold e
    rw [← sub_newtonDir, sub_sub_cancel_left, map_neg, fderiv_apply_newtonDir hH]
  simp only [zero_smul, add_zero, he, show (-fderiv ℝ f x) v = -fderiv ℝ f x v from rfl,
    zero_mul, sub_zero,
    one_pow, div_one, show 1 - t * a = t by unfold t; field_simp; ring] at key
  have hv := (le_abs_self _).trans (abs_fderiv_apply_le_newtonDecrement_mul_localNorm hH
    (hf.fderiv_fderiv_self_nonneg hx) v)
  change fderiv ℝ f (x + t • e) v ≤ _
  unfold t at key ⊢
  field_simp at key ⊢
  nlinarith only [key, hv, ha]

private theorem damped_localNorm_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hy : dampedNewtonMap f x ∈ U) (v : E) :
    localNorm f x v / (1 + newtonDecrement f x) ≤ localNorm f (dampedNewtonMap f x) v := by
  have h := (hf.hessian_comparison hx (by simpa using hy : x + (dampedNewtonMap f x - x) ∈ U)
    (damped_radius_lt_one f x) v).1
  have := newtonDecrement_nonneg f x
  rw [add_sub_cancel, ← hf.sq_localNorm hx, ← hf.sq_localNorm hy, localNorm_dampedNewtonMap_sub,
    one_sub_div (by positivity), add_sub_cancel_right, one_div, ← mul_pow, ← div_eq_inv_mul] at h
  exact le_of_sq_le_sq h (localNorm_nonneg _ _ _)

/-- The decrement after a feasible damped step is at most twice the square of the
old decrement (Nemirovski, §2.2, (2.19)). -/
theorem newtonDecrement_dampedNewtonMap_le (hf : SelfConcordantOn f U) (hx : x ∈ U)
    (hy : dampedNewtonMap f x ∈ U) :
    newtonDecrement f (dampedNewtonMap f x) ≤ 2 * newtonDecrement f x ^ 2 := by
  by_cases hH : (fderiv ℝ (fderiv ℝ f) x).IsInvertible
  · rw [← fderiv_apply_newtonDir_div_localNorm]
    exact div_le_of_le_mul₀ (localNorm_nonneg _ _ _) (by positivity)
      ((damped_gradient_le hf hx hy hH _).trans
        (mul_le_mul_of_nonneg_left (damped_localNorm_le hf hx hy _) (by positivity)))
  · simp [dampedNewtonMap_eq_self_of_not_isInvertible hH,
      newtonDecrement_eq_zero_of_not_isInvertible hH]

/-- One damped Newton step preserves feasibility, decreases the objective and
satisfies the quadratic decrement estimate. -/
theorem dampedNewtonMap_spec (hf : SelfConcordantOn f U)
    (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop) (hx : x ∈ U) :
    dampedNewtonMap f x ∈ U ∧
      f (dampedNewtonMap f x) ≤
        f x - (newtonDecrement f x - Real.log (1 + newtonDecrement f x)) ∧
      newtonDecrement f (dampedNewtonMap f x) ≤ 2 * newtonDecrement f x ^ 2 := by
  have hy := dampedNewtonMap_mem hf hbar hx
  exact ⟨hy, apply_dampedNewtonMap_le hf hx hy, newtonDecrement_dampedNewtonMap_le hf hx hy⟩

-- Before the first small decrement each step spends at least γ of the available gap.
private theorem exists_small_decrement {F d : ℕ → ℝ} {p : ℝ}
    (hp : ∀ k, p ≤ F k) (h : ∀ k, F (k + 1) ≤ F k - (d k - Real.log (1 + d k))) :
    ∃ k : ℕ, (k : ℝ) ≤ (F 0 - p) / (1 / 4 - Real.log (5 / 4)) ∧ d k ≤ 1 / 4 := by
  set γ : ℝ := 1 / 4 - Real.log (5 / 4)
  have hγ : 0 < γ := by
    unfold γ
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)]
  by_contra! hn
  have bound (k : ℕ) : F k ≤ F 0 - k * γ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hn k ((le_div_iff₀ hγ).2 (by linarith [hp k]))
      have ha : 0 < 1 + d k := by linarith
      have hl := Real.log_le_sub_one_of_pos (div_pos ha (by norm_num : (0 : ℝ) < 5 / 4))
      rw [Real.log_div ha.ne' (by norm_num)] at hl
      rw [Nat.cast_succ]
      unfold γ at *
      linarith [h k]
  obtain ⟨k, hk⟩ := exists_nat_gt ((F 0 - p) / γ)
  linarith [(div_lt_iff₀ hγ).1 hk, bound k, hp k]

private theorem quadratic_decay {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k)
    (h : ∀ k, d (k + 1) ≤ 2 * d k ^ 2) {k : ℕ} (hk : d k ≤ 1 / 4) (j : ℕ) :
    2 * d (k + j) ≤ (1 / 2) ^ (2 ^ j) := by
  induction j with
  | zero => norm_num; linarith
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ 2 j, pow_mul]
    have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num) (hd (k + j))) ih 2
    linarith [h (k + j)]

private theorem decay_index {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {k l : ℕ}
    (hl : (k : ℝ) + Real.logb 2 (Real.logb 2 (1 / ε)) ≤ l) :
    ∃ j : ℕ, l = k + j ∧ (1 / 2 : ℝ) ^ (2 ^ j) ≤ ε := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have h1 : 1 ≤ Real.logb 2 (1 / ε) := by
    rw [Real.le_logb_iff_rpow_le hb (by positivity), Real.rpow_one, le_div_iff₀ hε]
    linarith
  have hkl : k ≤ l := by exact_mod_cast (show (k : ℝ) ≤ l by linarith [Real.logb_nonneg hb h1])
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [Nat.cast_add, add_le_add_iff_left, Real.logb_le_iff_le_rpow hb (by linarith),
    Real.rpow_natCast] at hl
  refine ⟨j, rfl, ?_⟩
  have h2 : Real.logb 2 (1 / ε) ≤ ((2 ^ j : ℕ) : ℝ) := by simpa using hl
  rw [Real.logb_le_iff_le_rpow hb (by positivity), Real.rpow_natCast, div_le_iff₀ hε] at h2
  rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm]
  exact h2

/-- **Two phases of damped Newton iteration** (Nemirovski, §2.2, item X).
After at most the initial objective gap divided by `1/4 - log (5/4)` steps,
twice the decrement decays doubly exponentially. The second bound gives the
total iteration count for a prescribed objective accuracy. -/
theorem dampedNewtonSeq_two_phase [FiniteDimensional ℝ E] {f : E → ℝ} {U : Set E}
    (hf : SelfConcordantOn f U) (hbar : ∀ y ∈ frontier U, Tendsto f (𝓝[U] y) atTop)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hpd : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) x₀ v v)
    {p : ℝ} (hp : ∀ y ∈ U, p ≤ f y) :
    (∃ k₀ : ℕ, (k₀ : ℝ) ≤ (f x₀ - p) / (1 / 4 - Real.log (5 / 4)) ∧
        ∀ j : ℕ, 2 * newtonDecrement f (dampedNewtonSeq f x₀ (k₀ + j)) ≤ (1 / 2) ^ (2 ^ j)) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ l : ℕ,
        (f x₀ - p) / (1 / 4 - Real.log (5 / 4)) + Real.logb 2 (Real.logb 2 (1 / ε)) ≤ l →
          ∀ y ∈ U, f (dampedNewtonSeq f x₀ l) - f y ≤ ε := by
  let X := dampedNewtonSeq f x₀
  have hX (k : ℕ) : X k ∈ U ∧ ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) (X k) v v := by
    induction k with
    | zero => simpa only [X, dampedNewtonSeq_zero] using And.intro hx₀ hpd
    | succ k ih =>
      have hy := dampedNewtonMap_mem hf hbar ih.1
      rw [show X (k + 1) = dampedNewtonMap f (X k) from dampedNewtonSeq_succ ..]
      refine ⟨hy, fun v hv ↦ ?_⟩
      have h := damped_localNorm_le hf ih.1 hy v
      have := newtonDecrement_nonneg f (X k)
      have hv' : 0 < localNorm f (X k) v := by
        rw [localNorm_def, Real.sqrt_pos]
        exact ih.2 v hv
      rw [← hf.sq_localNorm hy]
      exact pow_pos ((div_pos hv' (by positivity)).trans_le h) _
  have step (k : ℕ) := dampedNewtonMap_spec hf hbar (hX k).1
  obtain ⟨k, hk, hd⟩ := exists_small_decrement (F := fun k ↦ f (X k))
    (d := fun k ↦ newtonDecrement f (X k)) (fun k ↦ hp _ (hX k).1) fun k ↦ by
      simpa only [X, dampedNewtonSeq_succ] using (step k).2.1
  rw [show X 0 = x₀ from dampedNewtonSeq_zero ..] at hk
  have hq := quadratic_decay (d := fun k ↦ newtonDecrement f (X k))
    (fun k ↦ newtonDecrement_nonneg _ _)
    (fun k ↦ by simpa only [X, dampedNewtonSeq_succ] using (step k).2.2) hd
  refine ⟨⟨k, hk, hq⟩, fun ε hε hε' l hl y hy ↦ ?_⟩
  obtain ⟨j, rfl, hj⟩ := decay_index hε hε' ((add_le_add_left hk _).trans hl)
  have hsmall := (hq j).trans hj
  obtain ⟨hmem, hpos⟩ := hX (k + j)
  refine (hf.sub_le_of_newtonDecrement_lt_one hmem
    (ContinuousLinearMap.isInvertible_of_pos hpos) (by linarith) hy).trans ?_
  have hlog := Real.abs_log_le_two_mul_one_sub
    (show 1 / 2 ≤ 1 - newtonDecrement f (X (k + j)) by linarith)
    (by linarith [newtonDecrement_nonneg f (X (k + j))])
  linarith [neg_le_abs (Real.log (1 - newtonDecrement f (X (k + j))))]

end TauCeti
