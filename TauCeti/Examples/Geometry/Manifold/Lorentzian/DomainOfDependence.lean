/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Causal.Subset.Minkowski
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Causal curves and domains of dependence in a half-plane

Checks of the notions of `TauCeti.Geometry.Manifold.Lorentzian.Causal.Subset.DomainOfDependence` in
the closed half-plane `{t ≥ 0}` of the Minkowski plane.

* The future domain of dependence of the half-line `{t = 0, x ≥ 0}` is `{t ≥ 0, x ≥ t}`, and that of
  the segment `{t = 0, |x| ≤ 1}` is the triangle `{0 ≤ t ≤ 1 - |x|}`.
* A one-point curve on the initial line is past-inextendible in the half-plane.
* The curve `s ↦ (√s, 0)` on `(0, 1]`, called `sqrtCurve` in the theorem names, is a future causal
  curve in the half-plane. It is not Lipschitz near `s = 0`, but it has the past endpoint `(0, 0)`
  in the half-plane, so it is not past-inextendible. Past-inextendibility is therefore not the
  absence of an extension in the given parameter.
-/

public section

open Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold.HalfPlaneExample

open LorentzianMetric LorentzianMetric.TimeOrientation TimeOrientedLorentzianFieldOn

variable {k : ℕ∞ω} {T : (minkowskiMetric ℝ k).TimelikeVectorField}

/-- In the half-plane `{t ≥ 0}`, the future domain of dependence of `{t = 0, x ≥ 0}` is
`{t ≥ 0, x ≥ t}`. -/
example (hT : mk T = minkowskiTimeOrientation ℝ k) :
    (ofTimelikeVectorField T {p : ℝ × ℝ | 0 ≤ p.1}).futureDomainOfDependenceIn ({0} ×ˢ Ici 0) =
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2} := by
  rw [futureDomainOfDependenceIn_halfSpace_zero_prod_minkowski hT]
  ext p
  refine and_congr_right fun hp ↦ ?_
  rw [Real.closedBall_eq_Icc, Icc_subset_Ici_iff (by linarith), sub_nonneg]

/-- In the half-plane `{t ≥ 0}`, the future domain of dependence of `{t = 0, |x| ≤ 1}` is the
triangle `{0 ≤ t ≤ 1 - |x|}`. It is the same set in the whole Minkowski plane. -/
example (hT : mk T = minkowskiTimeOrientation ℝ k) :
    (ofTimelikeVectorField T {p : ℝ × ℝ | 0 ≤ p.1}).futureDomainOfDependenceIn
        ({0} ×ˢ {x | |x| ≤ 1}) = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 - |p.2|} ∧
      (ofTimelikeVectorField T (univ : Set (ℝ × ℝ))).futureDomainOfDependenceIn
        ({0} ×ˢ {x | |x| ≤ 1}) = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 - |p.2|} := by
  have hset : {x : ℝ | |x| ≤ 1} = Icc (-1) 1 := by
    ext x
    exact mem_ofPred_eq.to_iff.trans (abs_le.trans mem_Icc.symm)
  rw [futureDomainOfDependenceIn_halfSpace_zero_prod_minkowski hT,
    futureDomainOfDependenceIn_univ_zero_prod_minkowski hT, hset, and_self]
  ext p
  refine and_congr_right fun hp ↦ ?_
  rw [Real.closedBall_eq_Icc, Icc_subset_Icc_iff (by linarith),
    le_sub_comm (a := p.1) (b := 1) (c := |p.2|), abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A one-point curve on the initial line is past-inextendible in the half-plane `{t ≥ 0}`. -/
example (hT : mk T = minkowskiTimeOrientation ℝ k) (x a : ℝ) :
    (ofTimelikeVectorField T {p : ℝ × ℝ | 0 ≤ p.1}).IsPastInextendibleIn (fun _ ↦ (0, x)) {a} :=
  (isTimeFunction_fst_of_mk_eq_minkowskiTimeOrientation hT).isPastInextendibleIn isLeast_singleton
    fun _ hq ↦ hq

/-- The curve `s ↦ (√s, 0)` on `(0, 1]` is a future causal curve in the half-plane `{t ≥ 0}`. -/
theorem isFutureCausalCurveIn_sqrtCurve (hT : mk T = minkowskiTimeOrientation ℝ k) :
    (ofTimelikeVectorField T {p : ℝ × ℝ | 0 ≤ p.1}).IsFutureCausalCurveIn
      (fun s ↦ (√s, (0 : ℝ))) (Ioc 0 1) where
  ordConnected := ordConnected_Ioc
  mapsTo _ _ := Real.sqrt_nonneg _
  isLocallyLipschitzCurveOn := by
    refine (ContDiffOn.contMDiffOn fun s hs ↦ ?_).isLocallyLipschitzCurveOn (convex_Ioc 0 1)
    exact ((Real.contDiffAt_sqrt hs.1.ne').prodMk contDiffAt_const).contDiffWithinAt
  ae_isFutureCausal_curveVelocity := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    have hd : HasDerivAt (fun s : ℝ ↦ (√s, (0 : ℝ))) (1 / (2 * √s), 0) s :=
      (Real.hasDerivAt_sqrt hs.1.ne').prodMk (hasDerivAt_const s 0)
    have hpos : 0 < 1 / (2 * √s) := by have := Real.sqrt_pos.2 hs.1; positivity
    refine ⟨hd.differentiableAt.mdifferentiableAt, ?_⟩
    rw [isFutureCausal_ofTimelikeVectorField_iff, hT, isFutureCausal_minkowskiTimeOrientation_iff,
      curveVelocity_eq_deriv, hd.deriv]
    exact ⟨Real.sqrt_nonneg s, by simp, fun h ↦ hpos.ne' (congrArg Prod.fst h)⟩

/-- The curve `s ↦ (√s, 0)` on `(0, 1]` is not past-inextendible in the half-plane `{t ≥ 0}`: it has
the limit `(0, 0)` there. -/
theorem not_isPastInextendibleIn_sqrtCurve :
    ¬(ofTimelikeVectorField T {p : ℝ × ℝ | 0 ≤ p.1}).IsPastInextendibleIn
      (fun s ↦ (√s, (0 : ℝ))) (Ioc 0 1) := by
  rw [isPastInextendibleIn_Ioc_iff one_pos, not_not]
  have hcont : Continuous fun s : ℝ ↦ (√s, (0 : ℝ)) := by fun_prop
  exact ⟨(0, 0), mem_ofPred_eq.to_iff.2 le_rfl,
    by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds⟩

/-- The curve `s ↦ (√s, 0)` is not Lipschitz on `(0, 1]`. -/
theorem not_lipschitzOnWith_sqrtCurve (K : ℝ≥0) :
    ¬LipschitzOnWith K (fun s : ℝ ↦ (√s, (0 : ℝ))) (Ioc 0 1) := by
  intro h
  -- Compare the values at `u²` and `4u²` for a small `u > 0`: the quotient is `1 / (3u)`.
  set u : ℝ := 1 / (4 * (K + 1)) with hu
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have hu₀ : 0 < u := by positivity
  have huK : u * (4 * (K + 1)) = 1 := by rw [hu]; field_simp
  have hu₁ : 2 * u ≤ 1 := by nlinarith
  have hsq : 0 ≤ (2 * u) ^ 2 - u ^ 2 := by nlinarith
  have hd := h.dist_le_mul ((2 * u) ^ 2) ⟨by positivity, by nlinarith⟩ (u ^ 2)
    ⟨by positivity, by nlinarith⟩
  have hd' : u ≤ 3 * (K * u) * u := by
    simp only [Prod.dist_eq, Real.dist_eq, dist_self, abs_nonneg, sup_of_le_left,
      Real.sqrt_sq hu₀.le, Real.sqrt_sq (mul_pos two_pos hu₀).le, abs_of_nonneg hsq] at hd
    linarith [le_abs_self (2 * u - u)]
  have hlt : 3 * (K * u) < 1 := by linarith
  exact (mul_lt_of_lt_one_left hu₀ hlt).not_ge hd'

end TauCeti.Manifold.HalfPlaneExample
