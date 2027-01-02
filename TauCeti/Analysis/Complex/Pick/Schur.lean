/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate

/-!
# Schur functions on the unit disc

`IsSchurFunction` describes holomorphic functions from the open unit disc to the closed unit disc,
the basic objects of the Schur algorithm and Nevanlinna–Pick interpolation.
A Schur function with `‖f 0‖ = 1` is constant on the disc
(`IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one`), and the norm of its `n`-th derivative
at zero is at most `n.factorial` (`IsSchurFunction.norm_iteratedDeriv_zero_le_factorial`).
The Schur step `schurStep` agrees with a divided difference of the Schwarz–Pick conjugate
(`schurStep_eq_dslope_schwarzPickConjugate`). It is again a Schur function
(`IsSchurFunction.schurStep`), using divided-difference closure (`IsSchurFunction.dslope_zero`)
and vanishing at unit modulus (`IsSchurFunction.eqOn_schurStep_zero_of_norm_apply_zero_eq_one`).
Its value at `z` depends only on the germ at zero and the value at `z`
(`Filter.EventuallyEq.schurStep_apply_eq`).
The Schur functions form a convex set (`convex_setOf_isSchurFunction`), closed under products
(`IsSchurFunction.mul`).
A Schur function composed with a holomorphic self-map of the disc (`IsSchurFunction.comp`), and a
disc automorphism applied after such a self-map (`isSchurFunction_unitDiscMoebiusFormula_comp`),
are Schur functions. Every iterate of the Schur step of a Schur function is a Schur function
(`IsSchurFunction.iterate_schurStep`).
-/

public section

open Filter Metric Set Topology

namespace TauCeti

/-- A complex function is a Schur function if it is holomorphic on `ball 0 1` and maps that disc
into `closedBall 0 1`; see Simon, *OPUC on one foot*, (2.5). -/
structure IsSchurFunction (f : ℂ → ℂ) : Prop where
  /-- A Schur function is holomorphic on the open unit disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- A Schur function maps the open unit disc into `closedBall 0 1`. -/
  mapsTo : MapsTo f (ball 0 1) (closedBall 0 1)

/-- A Schur function is analytic at every point of the open unit disc. -/
theorem IsSchurFunction.analyticAt {f : ℂ → ℂ} (hf : IsSchurFunction f) {z : ℂ}
    (hz : z ∈ ball 0 1) : AnalyticAt ℂ f z :=
  hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz)

/-- A constant of norm at most one defines a Schur function. -/
theorem IsSchurFunction.const {c : ℂ} (hc : ‖c‖ ≤ 1) : IsSchurFunction (fun _ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ mem_closedBall_zero_iff.mpr hc⟩

/-- The identity is a Schur function. -/
theorem isSchurFunction_id : IsSchurFunction fun z ↦ z :=
  ⟨differentiableOn_id, ball_subset_closedBall⟩

/-- The product of two Schur functions is a Schur function. -/
theorem IsSchurFunction.mul {f g : ℂ → ℂ} (hf : IsSchurFunction f) (hg : IsSchurFunction g) :
    IsSchurFunction fun z ↦ f z * g z :=
  ⟨hf.differentiableOn.mul hg.differentiableOn, fun z hz ↦ by
    simpa using mul_le_mul (mem_closedBall_zero_iff.mp (hf.mapsTo hz))
      (mem_closedBall_zero_iff.mp (hg.mapsTo hz)) (norm_nonneg _) zero_le_one⟩

/-- The Schur functions form a convex set. -/
theorem convex_setOf_isSchurFunction : Convex ℝ {f : ℂ → ℂ | IsSchurFunction f} :=
  fun _ hf _ hg _ _ ha hb hab ↦
    ⟨(hf.differentiableOn.const_smul _).add (hg.differentiableOn.const_smul _),
      fun _ hz ↦ convex_closedBall 0 1 (hf.mapsTo hz) (hg.mapsTo hz) ha hb hab⟩

/-- A function that agrees with a Schur function on `ball 0 1` is also a Schur function. -/
theorem IsSchurFunction.congr {f g : ℂ → ℂ} (hf : IsSchurFunction f)
    (h : EqOn f g (ball 0 1)) : IsSchurFunction g :=
  ⟨hf.differentiableOn.congr h.symm, hf.mapsTo.congr h⟩

/-- A Schur function composed with a holomorphic self-map of the open unit disc is a Schur
function. -/
theorem IsSchurFunction.comp {f h : ℂ → ℂ} (hf : IsSchurFunction f)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hmaps : MapsTo h (ball 0 1) (ball 0 1)) :
    IsSchurFunction (f ∘ h) :=
  ⟨hf.differentiableOn.comp hh hmaps, hf.mapsTo.comp hmaps⟩

/-- The Moebius formula `w ↦ (w - b) / (1 - conj b * w)` with `‖b‖ < 1`, composed with a
holomorphic self-map of the open unit disc, is a Schur function. -/
theorem isSchurFunction_unitDiscMoebiusFormula_comp {b : ℂ} (hb : ‖b‖ < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1)) :
    IsSchurFunction fun z ↦ (f z - b) / (1 - (starRingEnd ℂ) b * f z) :=
  ⟨(differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hb).comp hf hmaps,
    ((mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb).comp hmaps).mono_right
      ball_subset_closedBall⟩

/-- A Schur function has norm at most one on the open unit disc. -/
theorem IsSchurFunction.norm_apply_le_one {f : ℂ → ℂ} (hf : IsSchurFunction f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp (hf.mapsTo hz)

/-- A Schur function with `‖f 0‖ = 1` is constant on the open unit disc. -/
theorem IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ = 1) :
    EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hmax : IsMaxOn (norm ∘ f) (ball 0 1) 0 := by
    refine isMaxOn_iff.mpr fun z hz ↦ ?_
    simpa only [Function.comp_apply, h₀] using hf.norm_apply_le_one hz
  exact Complex.eq_const_of_exists_max hf.differentiableOn hmem hmax

/-- The norm of the `n`-th derivative of a Schur function at zero is at most `n.factorial`. -/
theorem IsSchurFunction.norm_iteratedDeriv_zero_le_factorial {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial := by
  simpa only [one_pow, div_one, mul_one] using
    hf.differentiableOn.norm_iteratedDeriv_le_of_forall_mem_ball_norm_le zero_lt_one
      (fun _ hz ↦ hf.norm_apply_le_one hz) n

/-- A Schur function whose value at zero is in the open unit disc maps the entire open
unit disc into itself, by the maximum-modulus principle. -/
theorem IsSchurFunction.mapsTo_ball_of_norm_apply_zero_lt_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ < 1) :
    MapsTo f (ball 0 1) (ball 0 1) :=
  Complex.mapsTo_ball_of_forall_norm_le (convex_ball 0 1).isPreconnected isOpen_ball
    hf.differentiableOn (fun _ hz ↦ hf.norm_apply_le_one hz) (mem_ball_self one_pos)
    (mem_ball_zero_iff.mpr h₀)

/-- The divided difference at zero of a Schur function vanishing at zero is a Schur function. -/
theorem IsSchurFunction.dslope_zero {f : ℂ → ℂ} (hf : IsSchurFunction f) (h₀ : f 0 = 0) :
    IsSchurFunction (dslope f 0) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hmaps : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [h₀]
    exact hf.mapsTo
  refine ⟨(Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hmem)).mpr hf.differentiableOn,
    fun z hz ↦ mem_closedBall_zero_iff.mpr ?_⟩
  simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball hf.differentiableOn hmaps hz

/-- The Schur step divides the Möbius normalization of `f` at `f 0` by the input `z`.
At zero the divided difference uses `deriv f 0` in place of `(f z - f 0) / z`. -/
noncomputable def schurStep (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope f 0 z / (1 - (starRingEnd ℂ) (f 0) * f z)

/-- At zero the Schur step is the normalized derivative of `f`. -/
@[simp]
theorem schurStep_apply_zero (f : ℂ → ℂ) :
    schurStep f 0 = deriv f 0 / (1 - (starRingEnd ℂ) (f 0) * f 0) := by
  rw [schurStep, dslope_same]

/-- Away from zero the Schur step is the Möbius normalization divided by `z`. -/
@[simp]
theorem schurStep_apply_of_ne {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    schurStep f z = ((f z - f 0) / (1 - (starRingEnd ℂ) (f 0) * f z)) / z := by
  rw [schurStep, dslope_of_ne _ hz, slope_def_field, sub_zero, div_right_comm]

/-- Two functions that agree near zero and at `z` have Schur steps that agree at `z`. -/
theorem _root_.Filter.EventuallyEq.schurStep_apply_eq {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 0] g)
    (hz : f z = g z) : schurStep f z = schurStep g z := by
  rcases eq_or_ne z 0 with rfl | hne
  · rw [schurStep_apply_zero, schurStep_apply_zero, h.deriv_eq, hz]
  · rw [schurStep_apply_of_ne hne, schurStep_apply_of_ne hne, h.eq_of_nhds, hz]

/-- Two functions that agree on a neighborhood of zero have Schur steps that agree on that
neighborhood. -/
theorem eqOn_schurStep_of_eqOn {f g : ℂ → ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 0) (h : EqOn f g s) :
    EqOn (schurStep f) (schurStep g) s :=
  fun _ hz ↦ (h.eventuallyEq_of_mem hs).schurStep_apply_eq (h hz)

/-- The Schur step of a constant function is zero. -/
@[simp]
theorem schurStep_const (c : ℂ) : schurStep (fun _ ↦ c) = 0 := by
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · simp [schurStep_apply_of_ne hz]

/-- The Schur step of the zero function is zero. -/
@[simp]
theorem schurStep_zero : schurStep 0 = 0 :=
  schurStep_const 0

/-- The Schur step of the identity is the constant `1`. -/
@[simp]
theorem schurStep_id : schurStep (fun z ↦ z) = fun _ ↦ 1 := by
  ext z
  rcases eq_or_ne z 0 with rfl | hz <;> simp [*]

/-- The Schur step is the divided difference at zero of the Schwarz–Pick conjugate centered
at zero, including the totalized derivative at zero. -/
theorem schurStep_eq_dslope_schwarzPickConjugate (f : ℂ → ℂ) :
    schurStep f = dslope (schwarzPickConjugate f 0) 0 := by
  ext z
  rcases eq_or_ne z 0 with rfl | hne
  · rw [schurStep_apply_zero, dslope_same, deriv_schwarzPickConjugate_zero_center]
  · simp only [schurStep_apply_of_ne hne, dslope_of_ne _ hne, slope_def_field,
      schwarzPickConjugate_apply_zero, sub_zero, schwarzPickConjugate_zero_apply]

/-- If `‖f 0‖ = 1` for a Schur function `f`, its Schur step vanishes on the open unit disc. -/
theorem IsSchurFunction.eqOn_schurStep_zero_of_norm_apply_zero_eq_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ = 1) :
    EqOn (schurStep f) 0 (ball 0 1) := by
  rw [← schurStep_const (f 0)]
  exact eqOn_schurStep_of_eqOn (ball_mem_nhds 0 one_pos)
    (hf.eqOn_const_of_norm_apply_zero_eq_one h₀)

/-- The Schur step preserves holomorphic maps from the open unit disc into the closed unit disc.
For `‖f 0‖ < 1` this is the Schur algorithm step of Simon, *OPUC on one foot*, (3.1);
for `‖f 0‖ = 1` the step is zero on the disc. -/
theorem IsSchurFunction.schurStep {f : ℂ → ℂ} (hf : IsSchurFunction f) :
    IsSchurFunction (schurStep f) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  rcases (hf.norm_apply_le_one hmem).lt_or_eq with h₀ | h₀
  · have hnorm : ‖(0 : ℂ)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
    obtain ⟨hg, hmaps, hg₀⟩ :=
      differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate hf.differentiableOn
        (hf.mapsTo_ball_of_norm_apply_zero_lt_one h₀) hnorm
    have hs : IsSchurFunction (schwarzPickConjugate f 0) :=
      ⟨hg, hmaps.mono_right ball_subset_closedBall⟩
    rw [schurStep_eq_dslope_schwarzPickConjugate]
    exact hs.dslope_zero hg₀
  · have hzero : IsSchurFunction (0 : ℂ → ℂ) :=
      IsSchurFunction.const (c := 0) (by rw [norm_zero]; exact zero_le_one)
    exact hzero.congr (hf.eqOn_schurStep_zero_of_norm_apply_zero_eq_one h₀).symm

/-- Every iterate of the Schur step of a Schur function is a Schur function. -/
theorem IsSchurFunction.iterate_schurStep {f : ℂ → ℂ} (hf : IsSchurFunction f) (n : ℕ) :
    IsSchurFunction (TauCeti.schurStep^[n] f) :=
  Function.Iterate.rec IsSchurFunction hf (fun _ hg ↦ hg.schurStep) n

end TauCeti
