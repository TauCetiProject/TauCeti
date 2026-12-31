/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import TauCeti.Analysis.Distribution.TestFunction.Transport.Lp
public import TauCeti.Analysis.ODE.CenterEquation.SobolevSection
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Function.Lp.PointReflection

/-!
# The weighted spaces in the reversed coordinate and at a degenerate end at `-∞`

The spaces `W_u` and `L_u` of `TauCeti.Analysis.ODE.CenterEquation.WeightedSpace` are the
completions of the test functions on the line in norms built from weight data
`TauCeti.DegenerateEndWeight`: a weight `σ` and a family of operators `P`. The tail weight data
`TauCeti.DegenerateEndWeight.ofVelocity` of a trajectory treats a degenerate end at `+∞`, with a
nondegenerate end at `-∞`. This file reverses the coordinate, to treat a degenerate end at `-∞`;
the linearized operator there is studied in `TauCeti.Analysis.ODE.CenterEquation.NegativeEnd`, and
two degenerate ends are treated in `TauCeti.Analysis.ODE.CenterEquation.BothEnds.Basic` and
`TauCeti.Analysis.ODE.CenterEquation.BothEnds.Index`.

* **The reversed coordinate.** The reflected weight data `s ↦ (σ(-s), P(-s))`
  (`TauCeti.DegenerateEndWeight.reflect`) exchanges the two ends. The reflection `ξ ↦ ξ(-·)` of
  test functions extends to linear isometric equivalences from `W_u` and `L_u` onto the spaces of
  the reflected weight data (`TauCeti.DegenerateEndWeight.reflectWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.reflectWeightedLp`). When the weight data varies slowly, they
  conjugate the derivative `∂_s : W_u → L_u` to minus the derivative of the reflected weight
  data (`TauCeti.DegenerateEndWeight.derivCLM_reflectWeightedSobolev`). The section of a reflected
  element `x` of `W_u` is `s ↦ x(-s)`
  (`TauCeti.DegenerateEndWeight.evalCLM_reflectWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.evalCLM_reflectWeightedSobolev_symm`). Reflecting twice gives
  back the weight data (`TauCeti.DegenerateEndWeight.reflect_reflect`), and the inverse
  isometries are again the reflection on test functions
  (`TauCeti.DegenerateEndWeight.reflectWeightedSobolev_symm_toWeightedSobolev`,
  `TauCeti.DegenerateEndWeight.reflectWeightedLp_symm_toWeightedLp`). So statements about `∂_s`
  at a degenerate end at `+∞` transfer to one at `-∞`, and back.
* **A degenerate end at `-∞`.** The weight data
  `TauCeti.DegenerateEndWeight.ofVelocityAtBot` is the reflection of the tail weight data of the
  reversed velocity `s ↦ v (-s)` (`TauCeti.DegenerateEndWeight.reflect_ofVelocityAtBot`), so the
  reflections carry its spaces onto those of `TauCeti.DegenerateEndWeight.ofVelocity`. Its weight
  is `‖v‖⁻¹` near `-∞` and a constant near `+∞`. Under
  the fold estimates `s⁻² = O(‖v s‖)`, `v' = O(|s|⁻³)` at `-∞` and `v' = O(v)` at `+∞`, the
  derivative of test functions is bounded from `W_u` to `L_u`
  (`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityAtBot`).

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and *II*, arXiv:math/0505013 (degenerate ends at birth–death
  points).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv
open scoped ENNReal ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The test functions on the line. -/
local notation:max "𝓓ℝ" => 𝓓((⊤ : Opens ℝ), E)

/-- The class in `L^q(ℝ, E)` of a test function. -/
local notation:max "toLpℝ" q:max => TestFunction.ambientToLp ℝ q (volume : Measure ℝ)

/-- The reflection `ξ ↦ ξ (-·)` of test functions on the line. -/
local notation:max "𝓡" => ContinuousLinearEquiv.transportTestFunction (V := (⊤ : Opens ℝ))
  (Ω := (⊤ : Opens ℝ)) (F := E) ℝ (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) (Set.mapsTo_univ _ _)

namespace DegenerateEndWeight

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

private theorem ambientToLp_reflect (ξ : 𝓓ℝ) : toLpℝ q (𝓡 ξ) = Measure.negLp volume q (toLpℝ q ξ) :=
  (ContinuousLinearEquiv.ambientToLp_transportTestFunction _ _
    (Measure.measurePreserving_neg volume) ξ).trans (Measure.negLp_apply _ _ _).symm

variable (w : DegenerateEndWeight E)

/-- **The reflected weight data** `s ↦ (σ(-s), P(-s))`. It describes the weighted spaces in the
reversed coordinate `s ↦ -s`, which exchanges the two ends of the line. -/
def reflect : DegenerateEndWeight E where
  weight s := w.weight (-s)
  proj s := w.proj (-s)
  weight_pos s := w.weight_pos (-s)
  contDiff_sqrt_weight := w.contDiff_sqrt_weight.comp contDiff_neg
  contDiff_proj := w.contDiff_proj.comp contDiff_neg

/-- The reflected weight is `s ↦ σ(-s)`. -/
@[simp]
theorem reflect_weight (s : ℝ) : w.reflect.weight s = w.weight (-s) :=
  (rfl)

/-- The reflected operators are `s ↦ P(-s)`. -/
@[simp]
theorem reflect_proj (s : ℝ) : w.reflect.proj s = w.proj (-s) :=
  (rfl)

/-- Reflecting the weight data twice gives it back. -/
@[simp]
theorem reflect_reflect : w.reflect.reflect = w := by
  cases w
  simp [reflect]

/-- Multiplying a reflected test function by the square root of the reflected weight is the
reflection of multiplying the test function by the square root of the weight. -/
@[simp]
theorem reflect_sqrtWeightSMul (ξ : 𝓓ℝ) :
    w.reflect.sqrtWeightSMul (𝓡 ξ) = 𝓡 (w.sqrtWeightSMul ξ) := by
  ext s
  simp

/-- Multiplying a reflected test function by the reflected weight is the reflection of
multiplying the test function by the weight. -/
@[simp]
theorem reflect_weightSMul (ξ : 𝓓ℝ) : w.reflect.weightSMul (𝓡 ξ) = 𝓡 (w.weightSMul ξ) := by
  ext s
  simp

/-- Applying the reflected operators to a reflected test function is the reflection of applying
the operators to the test function. -/
@[simp]
theorem reflect_projApply (ξ : 𝓓ℝ) : w.reflect.projApply (𝓡 ξ) = 𝓡 (w.projApply ξ) := by
  ext s
  simp

/-- The reflection of the `ℓ¹` sum of three copies of `L^q(ℝ, E)` that carries the embedding of
`W_u` to that of the reflected weight data: the reflection on the first component, minus the
reflection on the two derivative components. -/
private def reflectSobolevAmbient :
    PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) ≃ₗᵢ[ℝ]
      PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ)) :=
  LinearIsometryEquiv.piLpCongrRight 1
    ![Measure.negLp volume q, (Measure.negLp volume q).trans (LinearIsometryEquiv.neg ℝ),
      (Measure.negLp volume q).trans (LinearIsometryEquiv.neg ℝ)]

/-- The reflection of the `ℓ¹` sum of two copies of `L^q(ℝ, E)`, componentwise. -/
private def reflectLpAmbient :
    PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) ≃ₗᵢ[ℝ]
      PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ)) :=
  LinearIsometryEquiv.piLpCongrRight 1 fun _ ↦ Measure.negLp volume q

private theorem reflectSobolevAmbient_weightedSobolevEmbedding (ξ : 𝓓ℝ) :
    reflectSobolevAmbient q (w.weightedSobolevEmbedding q ξ) =
      w.reflect.weightedSobolevEmbedding q (𝓡 ξ) := by
  ext i : 1
  fin_cases i <;>
    simp [reflectSobolevAmbient, ambientToLp_reflect]

private theorem reflectLpAmbient_weightedLpEmbedding (η : 𝓓ℝ) :
    reflectLpAmbient q (w.weightedLpEmbedding q η) = w.reflect.weightedLpEmbedding q (𝓡 η) := by
  ext i : 1
  fin_cases i <;>
    simp [reflectLpAmbient, ambientToLp_reflect]

private theorem reflect_reflect_apply (ξ : 𝓓ℝ) : 𝓡 (𝓡 ξ) = ξ :=
  ContinuousLinearEquiv.transportTestFunction_transportTestFunction_symm _ _ _ ξ

/-- Every test function is a reflected test function. -/
private theorem surjective_reflect : Function.Surjective (𝓡 : 𝓓ℝ → 𝓓ℝ) :=
  fun ξ ↦ ⟨𝓡 ξ, reflect_reflect_apply ξ⟩

/-- A linear isometric equivalence that carries the embedded test functions `f ξ` to the
embedded reflected test functions `g (R ξ)` carries the closure of the range of `f` onto that
of `g`. -/
private theorem image_closure_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Φ : X ≃ₗᵢ[ℝ] X) (f g : 𝓓ℝ →L[ℝ] X) (h : ∀ ξ, Φ (f ξ) = g (𝓡 ξ)) :
    Φ '' closure (Set.range f) = closure (Set.range g) := by
  have hrange : Φ '' Set.range f = Set.range g := by
    rw [← Set.range_comp, show ⇑Φ ∘ ⇑f = ⇑g ∘ 𝓡 from funext h,
      surjective_reflect.range_comp]
  rw [← hrange]
  exact Φ.toHomeomorph.image_closure _

private theorem map_weightedSobolev :
    (w.weightedSobolev q).map (reflectSobolevAmbient (E := E) q : _ →ₗ[ℝ] _) =
      w.reflect.weightedSobolev q := by
  refine SetLike.coe_injective ?_
  rw [Submodule.map_coe]
  have h (w' : DegenerateEndWeight E) :
      (w'.weightedSobolev q : Set _) = closure (Set.range (w'.weightedSobolevEmbedding q)) :=
    Set.ext fun _ ↦ w'.mem_weightedSobolev_iff q
  rw [h, h]
  exact image_closure_range _ _ _ (w.reflectSobolevAmbient_weightedSobolevEmbedding q)

private theorem map_weightedLp :
    (w.weightedLp q).map (reflectLpAmbient (E := E) q : _ →ₗ[ℝ] _) = w.reflect.weightedLp q := by
  refine SetLike.coe_injective ?_
  rw [Submodule.map_coe]
  have h (w' : DegenerateEndWeight E) :
      (w'.weightedLp q : Set _) = closure (Set.range (w'.weightedLpEmbedding q)) :=
    Set.ext fun _ ↦ w'.mem_weightedLp_iff q
  rw [h, h]
  exact image_closure_range _ _ _ (w.reflectLpAmbient_weightedLpEmbedding q)

/-- **The reflection `W_u ≅ W_u'`** of the weighted space `W_u` of `w` onto that of the reflected
weight data `w.reflect`, the continuous extension of `ξ ↦ ξ(-·)` on test functions
(`TauCeti.DegenerateEndWeight.reflectWeightedSobolev_toWeightedSobolev`). -/
def reflectWeightedSobolev : w.weightedSobolev q ≃ₗᵢ[ℝ] w.reflect.weightedSobolev q :=
  ((reflectSobolevAmbient q).submoduleMap (w.weightedSobolev q)).trans
    (LinearIsometryEquiv.ofEq _ _ (w.map_weightedSobolev q))

/-- **The reflection `L_u ≅ L_u'`** of the weighted space `L_u` of `w` onto that of the reflected
weight data `w.reflect`, the continuous extension of `η ↦ η(-·)` on test functions
(`TauCeti.DegenerateEndWeight.reflectWeightedLp_toWeightedLp`). -/
def reflectWeightedLp : w.weightedLp q ≃ₗᵢ[ℝ] w.reflect.weightedLp q :=
  ((reflectLpAmbient q).submoduleMap (w.weightedLp q)).trans
    (LinearIsometryEquiv.ofEq _ _ (w.map_weightedLp q))

private theorem coe_reflectWeightedSobolev (x : w.weightedSobolev q) :
    (w.reflectWeightedSobolev q x : PiLp 1 _) =
      reflectSobolevAmbient q (x : PiLp 1 (fun _ : Fin 3 ↦ Lp E q (volume : Measure ℝ))) :=
  (rfl)

private theorem coe_reflectWeightedLp (x : w.weightedLp q) :
    (w.reflectWeightedLp q x : PiLp 1 _) =
      reflectLpAmbient q (x : PiLp 1 (fun _ : Fin 2 ↦ Lp E q (volume : Measure ℝ))) :=
  (rfl)

/-- On a test function, the reflection of `W_u` is the reflection `ξ ↦ ξ(-·)`. -/
@[simp]
theorem reflectWeightedSobolev_toWeightedSobolev (ξ : 𝓓ℝ) :
    w.reflectWeightedSobolev q (w.toWeightedSobolev q ξ) = w.reflect.toWeightedSobolev q (𝓡 ξ) :=
  Subtype.ext (by
    rw [coe_reflectWeightedSobolev, coe_toWeightedSobolev, coe_toWeightedSobolev,
      w.reflectSobolevAmbient_weightedSobolevEmbedding q ξ])

/-- On a test function, the reflection of `L_u` is the reflection `η ↦ η(-·)`. -/
@[simp]
theorem reflectWeightedLp_toWeightedLp (η : 𝓓ℝ) :
    w.reflectWeightedLp q (w.toWeightedLp q η) = w.reflect.toWeightedLp q (𝓡 η) :=
  Subtype.ext (by
    rw [coe_reflectWeightedLp, coe_toWeightedLp, coe_toWeightedLp,
      w.reflectLpAmbient_weightedLpEmbedding q η])

/-- The inverse of the reflection of `W_u` is the reflection `ξ ↦ ξ(-·)` on test functions. -/
@[simp]
theorem reflectWeightedSobolev_symm_toWeightedSobolev (ξ : 𝓓ℝ) :
    (w.reflectWeightedSobolev q).symm (w.reflect.toWeightedSobolev q ξ) =
      w.toWeightedSobolev q (𝓡 ξ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, reflectWeightedSobolev_toWeightedSobolev,
    reflect_reflect_apply]

/-- The inverse of the reflection of `L_u` is the reflection `η ↦ η(-·)` on test functions. -/
@[simp]
theorem reflectWeightedLp_symm_toWeightedLp (η : 𝓓ℝ) :
    (w.reflectWeightedLp q).symm (w.reflect.toWeightedLp q η) = w.toWeightedLp q (𝓡 η) := by
  rw [LinearIsometryEquiv.symm_apply_eq, reflectWeightedLp_toWeightedLp, reflect_reflect_apply]

/-- If the square root of the weight of `w` varies slowly with constant `K`, so does that of the
reflected weight data: `|(√σ)'| ≤ K √σ` is preserved by `s ↦ -s`. -/
theorem abs_deriv_sqrt_reflect_weight_le {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s)) (s : ℝ) :
    |deriv (fun s ↦ √(w.reflect.weight s)) s| ≤ K * √(w.reflect.weight s) := by
  simpa only [reflect_weight, deriv_comp_neg (f := fun s : ℝ ↦ √(w.weight s)), abs_neg]
    using hρ (-s)

/-- If the operators of `w` vary slowly relative to its weight with constant `K`, so do those of
the reflected weight data: `σ ‖P'‖ ≤ K √σ` is preserved by `s ↦ -s`. -/
theorem reflect_weight_mul_norm_deriv_proj_le {K : ℝ}
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (s : ℝ) :
    w.reflect.weight s * ‖deriv w.reflect.proj s‖ ≤ K * √(w.reflect.weight s) := by
  have h : deriv w.reflect.proj s = -deriv w.proj (-s) := by
    rw [show w.reflect.proj = fun s ↦ w.proj (-s) from funext w.reflect_proj]
    exact deriv_comp_neg (f := w.proj) (x := s)
  simpa only [reflect_weight, h, norm_neg] using hP (-s)

variable [CompleteSpace E]

/-- **The derivative in the reversed coordinate.** If the weight data `w` varies slowly, the
reflections of `W_u` and `L_u` conjugate the derivative `∂_s : W_u → L_u` of `w` to minus that of
the reflected weight data: `∂_s (R ξ) = -R (∂_s ξ)`. So a statement about `∂_s` at a degenerate end
at `+∞` transfers to one at `-∞`. -/
theorem derivCLM_reflectWeightedSobolev {K : ℝ}
    (hρ : ∀ s, |deriv (fun s ↦ √(w.weight s)) s| ≤ K * √(w.weight s))
    (hP : ∀ s, w.weight s * ‖deriv w.proj s‖ ≤ K * √(w.weight s)) (x : w.weightedSobolev q) :
    w.reflect.derivCLM q (w.reflectWeightedSobolev q x) =
      -w.reflectWeightedLp q (w.derivCLM q x) := by
  have hρ' := w.abs_deriv_sqrt_reflect_weight_le hρ
  have hP' := w.reflect_weight_mul_norm_deriv_proj_le hP
  refine (w.denseRange_toWeightedSobolev q).induction_on (p := fun x ↦
    w.reflect.derivCLM q (w.reflectWeightedSobolev q x) = -w.reflectWeightedLp q (w.derivCLM q x))
    x (isClosed_eq
    ((w.reflect.derivCLM q).continuous.comp (w.reflectWeightedSobolev q).continuous)
    ((w.reflectWeightedLp q).continuous.comp (w.derivCLM q).continuous).neg) fun ξ ↦ ?_
  rw [reflectWeightedSobolev_toWeightedSobolev, w.reflect.derivCLM_toWeightedSobolev q hρ' hP',
    w.derivCLM_toWeightedSobolev q hρ hP]
  simp

/-- **Sections in the reversed coordinate.** The section of the reflection of an element `x` of
`W_u` is `s ↦ x(-s)`. -/
@[simp]
theorem evalCLM_reflectWeightedSobolev (s : ℝ) (x : w.weightedSobolev q) :
    w.reflect.evalCLM q s (w.reflectWeightedSobolev q x) = w.evalCLM q (-s) x := by
  refine congrFun ((w.denseRange_toWeightedSobolev q).equalizer
    ((w.reflect.evalCLM q s).continuous.comp (w.reflectWeightedSobolev q).continuous)
    (w.evalCLM q (-s)).continuous (funext fun ξ ↦ ?_)) x
  simp

/-- **Sections in the reversed coordinate, inversely.** The section of the inverse reflection of an
element `x` of the reflected `W_u` is `s ↦ x(-s)`. -/
@[simp]
theorem evalCLM_reflectWeightedSobolev_symm (s : ℝ) (x : w.reflect.weightedSobolev q) :
    w.evalCLM q s ((w.reflectWeightedSobolev q).symm x) = w.reflect.evalCLM q (-s) x := by
  conv_rhs => rw [← (w.reflectWeightedSobolev q).apply_symm_apply x]
  rw [evalCLM_reflectWeightedSobolev, neg_neg]

end DegenerateEndWeight

/-! ### The weight data of a degenerate end at `-∞` -/

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E} {c a : ℝ}

/-- **The weight data of a degenerate end at `-∞`**, in the reversed coordinate: the reflection of
the tail weight data `TauCeti.DegenerateEndWeight.ofVelocity` of the reversed velocity
`s ↦ v (-s)`. Its weight is `‖v s‖⁻¹` on `(-∞, -a - 1]` and the constant `c > 0` on `[-a, ∞)`,
and its operators are the longitudinal projections onto the lines `ℝ ∙ v s`. -/
def ofVelocityAtBot (v : ℝ → E) (c a : ℝ) (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c) : DegenerateEndWeight E :=
  (ofVelocity (fun s ↦ v (-s)) c a (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc).reflect

/-- The weight data of a degenerate end at `-∞` is the reflection of the tail weight data of the
reversed velocity. -/
theorem ofVelocityAtBot_def (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) :
    ofVelocityAtBot v c a hv hne hc =
      (ofVelocity (fun s ↦ v (-s)) c a (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc).reflect :=
  (rfl)

/-- Reflecting the weight data of a degenerate end at `-∞` gives the tail weight data of the
reversed velocity, so the reflections `TauCeti.DegenerateEndWeight.reflectWeightedSobolev` and
`TauCeti.DegenerateEndWeight.reflectWeightedLp` carry its spaces onto those of
`TauCeti.DegenerateEndWeight.ofVelocity`. -/
@[simp]
theorem reflect_ofVelocityAtBot (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) :
    (ofVelocityAtBot v c a hv hne hc).reflect =
      ofVelocity (fun s ↦ v (-s)) c a (hv.comp contDiff_neg) (fun s ↦ hne (-s)) hc := by
  rw [ofVelocityAtBot_def, reflect_reflect]

/-- The weight of a degenerate end at `-∞` is the reflected tail weight of the reversed
velocity. -/
@[simp]
theorem ofVelocityAtBot_weight (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (s : ℝ) :
    (ofVelocityAtBot v c a hv hne hc).weight s = tailWeight (fun s ↦ v (-s)) c a (-s) := by
  rw [ofVelocityAtBot, reflect_weight, ofVelocity_weight]

/-- The operators of a degenerate end at `-∞` are the longitudinal projections. -/
@[simp]
theorem ofVelocityAtBot_proj (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (hc : 0 < c) (s : ℝ) :
    (ofVelocityAtBot v c a hv hne hc).proj s = (ℝ ∙ v s).starProjection := by
  simp [ofVelocityAtBot]

/-- Under the fold estimates at `-∞` and `v' = O(v)` at `+∞`, the weight data of a degenerate end
at `-∞` varies slowly, uniformly on the line. -/
theorem exists_bound_ofVelocityAtBot (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) (htop : deriv v =O[atTop] v) :
    ∃ K, (∀ s, |deriv (fun s ↦ √((ofVelocityAtBot v c a hv hne hc).weight s)) s| ≤
        K * √((ofVelocityAtBot v c a hv hne hc).weight s)) ∧
      ∀ s, (ofVelocityAtBot v c a hv hne hc).weight s *
          ‖deriv (ofVelocityAtBot v c a hv hne hc).proj s‖ ≤
        K * √((ofVelocityAtBot v c a hv hne hc).weight s) := by
  have hderiv : deriv (fun s ↦ v (-s)) = fun s ↦ -deriv v (-s) :=
    funext fun s ↦ deriv_comp_neg (f := v) (x := s)
  obtain ⟨hfold₁, hfold₁'⟩ := isBigO_deriv_comp_neg_of_fold_atBot hfold hfold'
  have hbot₁ : deriv (fun s ↦ v (-s)) =O[atBot] fun s ↦ v (-s) := by
    simpa [Function.comp_def, hderiv] using htop.comp_tendsto tendsto_neg_atBot_atTop
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocity (a := a) (hv.comp contDiff_neg)
    (fun s ↦ hne (-s)) hc hfold₁ hfold₁' hbot₁
  exact ⟨K, abs_deriv_sqrt_reflect_weight_le _ hρ, reflect_weight_mul_norm_deriv_proj_le _ hP⟩

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- **The derivative is bounded from `W_u` to `L_u` along a degenerate end at `-∞`.** Let the
velocity `v = u_s` of a trajectory be smooth and never vanish, satisfy the fold estimates
`s⁻² = O(‖v s‖)` and `v' = O(|s|⁻³)` at `-∞`, and `v' = O(v)` at `+∞`, as at a nondegenerate end.
Then for the weight data `TauCeti.DegenerateEndWeight.ofVelocityAtBot`,
`‖ξ'‖_{L_u} ≤ C ‖ξ‖_{W_u}` for every test function `ξ`. -/
theorem exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityAtBot (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) (htop : deriv v =O[atTop] v) :
    ∃ C, ∀ ξ, ‖(ofVelocityAtBot v c a hv hne hc).weightedLpEmbedding q (∂_{(1 : ℝ)} ξ)‖ ≤
      C * ‖(ofVelocityAtBot v c a hv hne hc).weightedSobolevEmbedding q ξ‖ := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocityAtBot (a := a) hv hne hc hfold hfold' htop
  exact ⟨1 + 2 * K,
    (ofVelocityAtBot v c a hv hne hc).norm_weightedLpEmbedding_lineDerivOp_le q hρ hP⟩

/-- **The derivative `∂_s : W_u → L_u` on test functions along a degenerate end at `-∞`.** Under
the hypotheses of
`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityAtBot`,
the continuous extension `TauCeti.DegenerateEndWeight.derivCLM` is the derivative on test
functions. -/
theorem derivCLM_toWeightedSobolev_ofVelocityAtBot [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) (htop : deriv v =O[atTop] v)
    (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocityAtBot v c a hv hne hc).derivCLM q
        ((ofVelocityAtBot v c a hv hne hc).toWeightedSobolev q ξ) =
      (ofVelocityAtBot v c a hv hne hc).toWeightedLp q (∂_{(1 : ℝ)} ξ) := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocityAtBot (a := a) hv hne hc hfold hfold' htop
  exact (ofVelocityAtBot v c a hv hne hc).derivCLM_toWeightedSobolev q hρ hP ξ

end DegenerateEndWeight

end TauCeti
