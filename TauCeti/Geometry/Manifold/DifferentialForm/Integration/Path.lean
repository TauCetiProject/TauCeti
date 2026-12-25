/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Interval.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PiecewisePath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integration of one-forms along curves

The integral of a `1`-form `φ` on a manifold `M` along a curve `γ : ℝ → M` over the oriented
interval `a..b` is the interval integral of `φ` evaluated on the velocity of `γ`,

`∫_γ φ = ∫ t in a..b, φ (γ t) (γ' t)`,

where the velocity `TauCeti.Manifold.curveVelocity I γ t` is the manifold derivative of `γ` on
the unit vector. Equivalently, it is the interval integral of the pullback `γ^* φ`, a `1`-form on
`ℝ`, evaluated on the unit vector (`TauCeti.pathIntegral_eq_integral_mpullback`). For a
real-valued form and `a < b`, it is the canonical oriented integral over `[a, b]` of the pullback
of `φ` along `γ` (`TauCeti.integralTopForm_mpullback_Icc_eq_pathIntegral`).

Line integrals are the basic tool for detecting de Rham cohomology classes in degree one. The
integral of the differential of a `C¹` function is its endpoint difference
(`TauCeti.pathIntegral_mextDeriv_ofFunction`, `TauCeti.pathIntegral_mextDeriv`), so exact forms
integrate to zero around closed curves (`TauCeti.pathIntegral_eq_zero_of_mem_exactForms`). The
integral is invariant under `C¹` reparametrization (`TauCeti.pathIntegral_comp`), changes sign
when the curve is reversed (`TauCeti.pathIntegral_comp_sub_left`), is additive under
concatenation of curves (`TauCeti.pathIntegral_curveConcat`), is natural under pullback
(`TauCeti.pathIntegral_mpullback`), and only depends on the values of the form along the curve
(`TauCeti.pathIntegral_congr`) and on the curve away from the endpoints
(`TauCeti.pathIntegral_congr_of_eqOn_uIoo`).

Along a map `i : N → M` pulling `φ` back to the differential of `f`, the line integral of `φ` along
`i ∘ c` is the change of `f` along `c` (`TauCeti.pathIntegral_comp_eq_sub_of_mpullback_eq`). For a
family of such maps `i s` with primitives `f s`, along a curve `s ↦ i s (c s)` moving with the
family, the change of `f s (c s)` acquires a correction: the integral of the moving-primitive term
`φ(∂_s i) - ∂_s f` (`TauCeti.movingPrimitiveTerm`,
`TauCeti.pathIntegral_eq_sub_add_integral_movingPrimitiveTerm`). This is how the boundary of a
Floer strip contributes to its energy when the boundary Lagrangians move.

## Main declarations

* `TauCeti.pathIntegral φ γ a b`: the integral of the `1`-form `φ` along `γ` from `a` to `b`;
  `TauCeti.pathIntegralₗ`: along a `C¹` curve, the same integral as a linear map on smooth forms.
* `TauCeti.continuousAt_apply_curveVelocity` and
  `TauCeti.IsSmoothForm.continuous_apply_curveVelocity`: the integrand is continuous at every
  parameter where the curve is `C¹` and the form is continuous at the point of the curve, so for
  a continuous form along a `C¹` curve it is continuous.
* `TauCeti.pathIntegral_mextDeriv_ofFunction` and `TauCeti.pathIntegral_mextDeriv`: the
  fundamental theorem of calculus for line integrals.
* `TauCeti.pathIntegral_eq_zero_of_mem_exactForms`: exact `1`-forms integrate to zero around
  closed `C¹` curves.
* `TauCeti.pathIntegral_eq_sum_of_eqOn`: decomposition into integrable pieces, with
  `TauCeti.intervalIntegrable_apply_curveVelocity_of_contMDiffOn` providing integrability from
  regularity within each closed piece and continuity of the form along it.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.intervalIntegrable_apply_curveVelocity`: integrability
  along piecewise `C¹` curves.
* `Function.Periodic.pathIntegral_add_eq`: the integral over a period is independent of its origin.
* `TauCeti.pathIntegral_comp`, `TauCeti.pathIntegral_comp_of_contDiff`: invariance under `C¹`
  reparametrization.
* `TauCeti.pathIntegral_curveConcat`: additivity under concatenation of curves.
* `TauCeti.exists_contMDiff_loop_pathIntegral_eq_sub`: two smooth curves with common endpoints
  form a smooth loop whose line integral is the difference of theirs.
* `TauCeti.pathIntegral_mpullback`: naturality under pullback.
* `MDifferentiableAt.apply_curveVelocity_comp`: pointwise, the integrand along `f ∘ γ` is the
  pullback `f^*φ` on the velocity of `γ`, with
  `MDifferentiableAt.apply_curveVelocity_comp_of_hasDerivAt` for a curve in a normed space with a
  given derivative.
* `TauCeti.movingPrimitiveTerm` and `TauCeti.pathIntegral_eq_sub_add_integral_movingPrimitiveTerm`:
  the fundamental theorem of calculus along a moving family of maps with exact pullbacks.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 11, section
  *Line Integrals*.
-/

public section

noncomputable section

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a `1`-form `φ` along a curve `γ : ℝ → M` over the oriented interval `a..b`:
the interval integral of `φ` evaluated on the velocity of `γ`. -/
def pathIntegral (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) : F :=
  ∫ t in a..b, φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t

/-- The line integral is the interval integral of the form on the velocity of the curve. -/
theorem pathIntegral_def (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral φ γ a b = ∫ t in a..b, φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t :=
  (rfl)

/-- On a real normed space, the line integral of a rough `1`-form is the
interval integral of its ordinary derivative formula. -/
theorem pathIntegral_eq_integral_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : RoughForm 𝓘(ℝ, E) E F 1)
    (γ : ℝ → E) (a b : ℝ) :
    pathIntegral φ γ a b = ∫ x in a..b,
      (ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1)).symm (φ (γ x)) (deriv γ x) := by
  rw [pathIntegral_def]; simp only [Manifold.curveVelocity_eq_deriv]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  let ψ : E [⋀^Fin 1]→L[ℝ] F := φ (γ x)
  exact (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply ℝ E F (0 : Fin 1)
    ψ (deriv γ x)).symm

/-- The line integral is the interval integral of the pullback of the form to the parameter
line, evaluated on the unit vector. -/
theorem pathIntegral_eq_integral_mpullback (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral φ γ a b = ∫ t in a..b, mpullback 𝓘(ℝ, ℝ) I γ φ t fun _ ↦ 1 := by
  rw [pathIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Manifold.curveVelocity_apply]
  -- the unit tangent vector of the parameter line is the real number `1`
  exact (mpullback_apply γ φ t _).symm

/-- Line integrals only depend on the values of the form along the curve. -/
theorem pathIntegral_congr {φ ψ : RoughForm I M F 1} {γ : ℝ → M} {a b : ℝ}
    (h : ∀ t ∈ uIcc a b, φ (γ t) = ψ (γ t)) : pathIntegral φ γ a b = pathIntegral ψ γ a b := by
  simp only [pathIntegral_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by simp only [h t ht]

/-- A form evaluated on curve velocities agrees wherever the curves agree locally. -/
theorem _root_.Filter.EventuallyEq.apply_curveVelocity_eq
    {φ : RoughForm I M F 1} {γ γ' : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') :
    (φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) =
      φ (γ' t) fun _ ↦ Manifold.curveVelocity I γ' t := by
  simp only [Manifold.curveVelocity_apply, h.mfderiv_eq]
  exact RoughForm.apply_tangentSpaceCast h.eq_of_nhds.symm _

/-- Line integrals along two curves agree when the curves agree on the open interval between the
endpoints: the velocities then agree there, and the endpoints are a null set. -/
theorem pathIntegral_congr_of_eqOn_uIoo {φ : RoughForm I M F 1} {γ γ' : ℝ → M} {a b : ℝ}
    (h : EqOn γ γ' (uIoo a b)) : pathIntegral φ γ a b = pathIntegral φ γ' a b := by
  simp only [pathIntegral_def]
  exact intervalIntegral.integral_congr_uIoo fun _ ht ↦
    (h.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).apply_curveVelocity_eq

/-- Interval integrability of a form on curve velocities is unchanged when the curves agree on
the open interval between the endpoints. -/
theorem intervalIntegrable_apply_curveVelocity_congr_of_eqOn_uIoo
    {φ : RoughForm I M F 1} {γ γ' : ℝ → M} {a b : ℝ} (h : EqOn γ γ' (uIoo a b)) :
    IntervalIntegrable (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) volume a b ↔
      IntervalIntegrable (fun s ↦ φ (γ' s) fun _ ↦ Manifold.curveVelocity I γ' s) volume a b :=
  intervalIntegrable_congr_uIoo fun _ hs ↦
    (h.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)).apply_curveVelocity_eq

/-! ### The interval of integration -/

/-- The line integral over a degenerate interval vanishes. -/
@[simp]
theorem pathIntegral_same (φ : RoughForm I M F 1) (γ : ℝ → M) (a : ℝ) :
    pathIntegral φ γ a a = 0 :=
  intervalIntegral.integral_same

/-- Reversing the interval of integration changes the sign of the line integral. -/
theorem pathIntegral_symm (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral φ γ b a = -pathIntegral φ γ a b :=
  intervalIntegral.integral_symm a b

/-- Line integrals over adjacent intervals add up, as soon as the form evaluated on the velocity
is interval integrable on both intervals. For a continuous form along a `C¹` curve this is
`TauCeti.IsSmoothForm.intervalIntegrable_apply_curveVelocity`. -/
theorem pathIntegral_add_adjacent {φ : RoughForm I M F 1} {γ : ℝ → M} {a b c : ℝ}
    (hab : IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b)
    (hbc : IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume b c) :
    pathIntegral φ γ a b + pathIntegral φ γ b c = pathIntegral φ γ a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Line integrals over finitely many adjacent intervals sum to the integral over the whole
interval, provided the integrand is integrable on each piece. -/
theorem sum_pathIntegral_adjacent_intervals {φ : RoughForm I M F 1} {γ : ℝ → M}
    {t : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, IntervalIntegrable
      (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) volume (t i) (t (i + 1))) :
    ∑ i ∈ Finset.range n, pathIntegral φ γ (t i) (t (i + 1)) =
      pathIntegral φ γ (t 0) (t n) := by
  simpa only [pathIntegral_def] using intervalIntegral.sum_integral_adjacent_intervals h

/-- Integrability along curves that agree with integrable pieces on consecutive open intervals
implies integrability over the whole interval. -/
theorem intervalIntegrable_apply_curveVelocity_of_eqOn {φ : RoughForm I M F 1} {γ : ℝ → M}
    {f : ℕ → ℝ → M} {t : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i < n, IntervalIntegrable
      (fun s ↦ φ (f i s) fun _ ↦ Manifold.curveVelocity I (f i) s) volume (t i) (t (i + 1)))
    (hγ : ∀ i < n, EqOn γ (f i) (uIoo (t i) (t (i + 1)))) :
    IntervalIntegrable (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) volume
      (t 0) (t n) :=
  IntervalIntegrable.trans_iterate fun i hi ↦
    (intervalIntegrable_apply_curveVelocity_congr_of_eqOn_uIoo (hγ i hi)).mpr (hf i hi)

/-- The line integral along a curve given by integrable pieces is the sum of the line integrals
along the pieces. Agreement on the open subintervals suffices. -/
theorem pathIntegral_eq_sum_of_eqOn {φ : RoughForm I M F 1} {γ : ℝ → M}
    {f : ℕ → ℝ → M} {t : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i < n, IntervalIntegrable
      (fun s ↦ φ (f i s) fun _ ↦ Manifold.curveVelocity I (f i) s) volume (t i) (t (i + 1)))
    (hγ : ∀ i < n, EqOn γ (f i) (uIoo (t i) (t (i + 1)))) :
    pathIntegral φ γ (t 0) (t n) =
      ∑ i ∈ Finset.range n, pathIntegral φ (f i) (t i) (t (i + 1)) := by
  rw [← sum_pathIntegral_adjacent_intervals fun i hi ↦
    (intervalIntegrable_apply_curveVelocity_congr_of_eqOn_uIoo (hγ i hi)).mpr (hf i hi)]
  exact Finset.sum_congr rfl fun i hi ↦
    pathIntegral_congr_of_eqOn_uIoo (hγ i (Finset.mem_range.mp hi))

/-- The line integral along a constant curve vanishes. -/
@[simp]
theorem pathIntegral_const_curve (φ : RoughForm I M F 1) (x : M) (a b : ℝ) :
    pathIntegral φ (fun _ ↦ x) a b = 0 := by
  simp only [pathIntegral_def, Manifold.curveVelocity_const]
  exact (intervalIntegral.integral_congr fun _ _ ↦ (φ x).map_zero).trans
    intervalIntegral.integral_zero

/-! ### Linearity in the form -/

/-- The line integral of the zero form vanishes. -/
@[simp]
theorem pathIntegral_zero (γ : ℝ → M) (a b : ℝ) :
    pathIntegral (0 : RoughForm I M F 1) γ a b = 0 := by
  simp [pathIntegral_def]

/-- The line integral commutes with negation of the form. -/
@[simp]
theorem pathIntegral_neg (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral (-φ) γ a b = -pathIntegral φ γ a b := by
  simp [pathIntegral_def, intervalIntegral.integral_neg]

/-- The line integral commutes with scalar multiplication of the form. -/
@[simp]
theorem pathIntegral_smul (c : ℝ) (φ : RoughForm I M F 1) (γ : ℝ → M) (a b : ℝ) :
    pathIntegral (c • φ) γ a b = c • pathIntegral φ γ a b := by
  simp [pathIntegral_def, intervalIntegral.integral_smul]

/-- The line integral of a sum of forms is the sum of the line integrals, as soon as both forms
evaluated on the velocity are interval integrable. For continuous forms along a `C¹` curve this
is `TauCeti.IsSmoothForm.intervalIntegrable_apply_curveVelocity`. -/
theorem pathIntegral_add {φ ψ : RoughForm I M F 1} {γ : ℝ → M} {a b : ℝ}
    (hφ : IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b)
    (hψ : IntervalIntegrable (fun t ↦ ψ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b) :
    pathIntegral (φ + ψ) γ a b = pathIntegral φ γ a b + pathIntegral ψ γ a b := by
  simp only [pathIntegral_def, Pi.add_apply, _root_.add_apply]
  exact intervalIntegral.integral_add hφ hψ

/-- The line integral of a difference of forms is the difference of the line integrals, as soon
as both forms evaluated on the velocity are interval integrable. For continuous forms along a
`C¹` curve this is `TauCeti.IsSmoothForm.intervalIntegrable_apply_curveVelocity`. -/
theorem pathIntegral_sub {φ ψ : RoughForm I M F 1} {γ : ℝ → M} {a b : ℝ}
    (hφ : IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b)
    (hψ : IntervalIntegrable (fun t ↦ ψ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b) :
    pathIntegral (φ - ψ) γ a b = pathIntegral φ γ a b - pathIntegral ψ γ a b := by
  simp only [pathIntegral_def, Pi.sub_apply, _root_.sub_apply]
  exact intervalIntegral.integral_sub hφ hψ

/-- The line integral of a finite sum of forms is the sum of the line integrals, as soon as each
form evaluated on the velocity is interval integrable. For continuous forms along a `C¹` curve this
is `TauCeti.IsSmoothForm.intervalIntegrable_apply_curveVelocity`. -/
theorem pathIntegral_finsetSum {ι : Type*} {s : Finset ι} {φ : ι → RoughForm I M F 1}
    {γ : ℝ → M} {a b : ℝ}
    (hφ : ∀ i ∈ s,
      IntervalIntegrable (fun t ↦ φ i (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b) :
    pathIntegral (∑ i ∈ s, φ i) γ a b = ∑ i ∈ s, pathIntegral (φ i) γ a b := by
  simp only [pathIntegral_def, Finset.sum_apply, _root_.sum_apply]
  exact intervalIntegral.integral_finsetSum hφ

/-! ### Periodic curves -/

/-- A `1`-form evaluated on the velocity of a `T`-periodic curve is `T`-periodic. -/
theorem _root_.Function.Periodic.apply_curveVelocity {γ : ℝ → M} {T : ℝ}
    (hγ : Function.Periodic γ T) (φ : RoughForm I M F 1) :
    Function.Periodic (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) T := fun s ↦ by
  dsimp only
  rw [← Manifold.curveVelocity_comp_add_right]
  exact congrArg (fun δ : ℝ → M ↦ φ (δ s) fun _ ↦ Manifold.curveVelocity I δ s) hγ.funext

/-- The line integral of a `1`-form along a `T`-periodic curve over an interval of length `T`
does not depend on the interval. -/
theorem _root_.Function.Periodic.pathIntegral_add_eq {γ : ℝ → M} {T : ℝ}
    (hγ : Function.Periodic γ T) (φ : RoughForm I M F 1) (a b : ℝ) :
    pathIntegral φ γ a (a + T) = pathIntegral φ γ b (b + T) := by
  simpa only [pathIntegral_def] using (hγ.apply_curveVelocity φ).intervalIntegral_add_eq a b

/-- A `1`-form evaluated on the velocity of a `T`-periodic curve, integrable over one period, is
integrable over every interval. -/
theorem _root_.Function.Periodic.intervalIntegrable_apply_curveVelocity
    {φ : RoughForm I M F 1} {γ : ℝ → M} {T : ℝ} (hγ : Function.Periodic γ T)
    (hT : T ≠ 0) {a : ℝ}
    (h : IntervalIntegrable (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) volume a
      (a + T)) (b c : ℝ) :
    IntervalIntegrable (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) volume b c :=
  (hγ.apply_curveVelocity φ).intervalIntegrable hT h b c

section Continuous

variable [IsManifold I 1 M]

/-- A `1`-form evaluated on the velocity of a curve is continuous, as a function of the
parameter, at every parameter where the curve is `C¹` and the form is continuous at the point of
the curve. -/
theorem continuousAt_apply_curveVelocity {φ : RoughForm I M F 1} {γ : ℝ → M} {t : ℝ}
    (hφ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t) :
    ContinuousAt (fun u ↦ φ (γ u) fun _ ↦ Manifold.curveVelocity I γ u) t := by
  have h := RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
    (hφ.mpullback_form hγ (by norm_num)).contMDiffWithinAt
  refine ((h.contDiffAt univ_mem).continuousAt.eval_const fun _ ↦ (1 : ℝ)).congr
    (.of_forall fun u ↦ ?_)
  simp only [Manifold.curveVelocity_apply]
  -- the unit tangent vector of the parameter line is the real number `1`
  exact mpullback_apply γ φ u _

/-- Along a `C¹` curve, a continuous `1`-form evaluated on the velocity is a continuous function
of the parameter. -/
theorem IsSmoothForm.continuous_apply_curveVelocity {φ : RoughForm I M F 1}
    (hφ : IsSmoothForm I 0 φ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    Continuous fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t :=
  continuous_iff_continuousAt.2 fun t ↦ continuousAt_apply_curveVelocity (hφ.contMDiff _) (hγ t)

/-- A continuous `1`-form is interval integrable along a `C¹` curve. -/
theorem IsSmoothForm.intervalIntegrable_apply_curveVelocity {φ : RoughForm I M F 1}
    (hφ : IsSmoothForm I 0 φ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b :=
  (hφ.continuous_apply_curveVelocity hγ).intervalIntegrable a b

/-- The line integral along a `C¹` curve `γ` over the oriented interval `a..b`, as a linear map
on smooth `1`-forms (`TauCeti.pathIntegralₗ_apply`). -/
def pathIntegralₗ {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    SmoothForm I M F 1 →ₗ[ℝ] F where
  toFun φ := pathIntegral φ.val γ a b
  map_add' φ ψ := pathIntegral_add
    ((φ.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ a b)
    ((ψ.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ a b)
  map_smul' c φ := pathIntegral_smul c φ.val γ a b

/-- The linear map `TauCeti.pathIntegralₗ hγ a b` is the line integral along `γ` over `a..b`. -/
@[simp]
theorem pathIntegralₗ_apply {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ)
    (φ : SmoothForm I M F 1) :
    pathIntegralₗ hγ a b φ = pathIntegral φ.val γ a b :=
  (rfl)

/-- A form continuous at the points of a `C¹` arc is interval integrable along the arc.
The curve only needs to be `C¹` within the closed interval, including at its endpoints. -/
theorem intervalIntegrable_apply_curveVelocity_of_contMDiffOn {φ : RoughForm I M F 1}
    {γ : ℝ → M} {a b : ℝ}
    (hφ : ∀ t ∈ uIcc a b, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) (γ t))
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (uIcc a b)) :
    IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b := by
  obtain rfl | hab := eq_or_ne a b
  · exact IntervalIntegrable.refl
  have hc : ContinuousOn
      (fun t ↦ mpullbackWithin 𝓘(ℝ, ℝ) I γ (uIcc a b) φ t fun _ ↦ (1 : ℝ)) (uIcc a b) := by
    intro t ht
    have h := (hφ t ht).contMDiffWithinAt.mpullbackWithin_form (hγ t ht) (by norm_num)
      (mapsTo_univ γ _) ht (uniqueDiffOn_uIcc hab).uniqueMDiffOn
    exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace h).continuousWithinAt
      |>.eval_const (fun _ ↦ (1 : ℝ))
  exact hc.intervalIntegrable.congr_uIoo fun t ht ↦ by
    -- Evaluate explicitly on the scalar unit tangent to avoid matching across `TangentSpace`.
    have hm := mpullbackWithin_apply (I := 𝓘(ℝ, ℝ)) γ (uIcc a b) φ t (fun _ ↦ (1 : ℝ))
    have hn : uIcc a b ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := I) (f := γ) hn] at hm
    simpa only [Manifold.curveVelocity_apply] using hm

/-- A continuous `1`-form evaluated on the velocity of a curve agreeing with `C¹` pieces on
consecutive open intervals is integrable over the whole interval. Each piece only needs to be
`C¹` within its closed parameter interval. -/
theorem IsSmoothForm.intervalIntegrable_apply_curveVelocity_of_eqOn {φ : RoughForm I M F 1}
    (hφ : IsSmoothForm I 0 φ) {γ : ℝ → M} {f : ℕ → ℝ → M} {t : ℕ → ℝ} {n : ℕ}
    (hf : ∀ i < n, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (f i) (uIcc (t i) (t (i + 1))))
    (hγ : ∀ i < n, EqOn γ (f i) (uIoo (t i) (t (i + 1)))) :
    IntervalIntegrable (fun s ↦ φ (γ s) fun _ ↦ Manifold.curveVelocity I γ s) volume
      (t 0) (t n) :=
  TauCeti.intervalIntegrable_apply_curveVelocity_of_eqOn (fun i hi ↦
    intervalIntegrable_apply_curveVelocity_of_contMDiffOn (fun _ _ ↦ hφ.contMDiff _) (hf i hi)) hγ

/-- A form continuous at the points of a piecewise `C¹` curve is interval integrable along it. -/
theorem Manifold.IsPiecewiseContMDiffOn.intervalIntegrable_apply_curveVelocity
    {φ : RoughForm I M F 1} {γ : ℝ → M} {a b : ℝ}
    (hγ : Manifold.IsPiecewiseContMDiffOn I 1 γ a b)
    (hφ : ∀ t ∈ Icc a b, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] F)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] F) y (φ y)) (γ t)) :
    IntervalIntegrable (fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t) volume a b := by
  revert hφ
  refine hγ.induction_on ?_ ?_
  · intro u v huv hγ hφ
    exact intervalIntegrable_apply_curveVelocity_of_contMDiffOn
      (by simpa only [uIcc_of_le huv.le] using hφ) (by simpa only [uIcc_of_le huv.le] using hγ)
  · intro u v w huv hvw h₁ h₂ hφ
    exact (h₁ fun t ht ↦ hφ t ⟨ht.1, ht.2.trans hvw.le⟩).trans
      (h₂ fun t ht ↦ hφ t ⟨huv.le.trans ht.1, ht.2⟩)

/-- **Reparametrization invariance.** The line integral of a continuous form along `γ ∘ σ`, for
a `C¹` change of parameter `σ`, is the line integral along `γ` between the image endpoints. The
change of parameter need not be monotone. -/
theorem pathIntegral_comp {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {σ σ' : ℝ → ℝ} {a b : ℝ}
    (hσ : ∀ t ∈ uIcc a b, HasDerivAt σ (σ' t) t) (hσ' : ContinuousOn σ' (uIcc a b)) :
    pathIntegral φ (γ ∘ σ) a b = pathIntegral φ γ (σ a) (σ b) := by
  rw [pathIntegral_def, pathIntegral_def,
    ← intervalIntegral.integral_deriv_smul_comp hσ hσ' (hφ.continuous_apply_curveVelocity hγ)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Function.comp_apply, Manifold.curveVelocity_comp (hσ t ht)
    ((hγ (σ t)).mdifferentiableAt one_ne_zero)]
  simpa using (φ (γ (σ t))).map_smul_univ (fun _ ↦ σ' t) fun _ ↦ Manifold.curveVelocity I γ (σ t)

/-- The line integral along an affine reparametrization `t ↦ γ (c * t + d)` is the line integral
along `γ` between the image endpoints. -/
theorem pathIntegral_comp_mul_add {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (c d a b : ℝ) :
    pathIntegral φ (fun t ↦ γ (c * t + d)) a b = pathIntegral φ γ (c * a + d) (c * b + d) :=
  pathIntegral_comp hφ hγ (σ := fun t ↦ c * t + d) (σ' := fun _ ↦ c)
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul c).add_const d) continuousOn_const

/-- The line integral along a reparametrization `γ ∘ σ` by a `C¹` map `σ : ℝ → ℝ` is the line
integral along `γ` between the image endpoints. -/
theorem pathIntegral_comp_of_contDiff {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (a b : ℝ) :
    pathIntegral φ (γ ∘ σ) a b = pathIntegral φ γ (σ a) (σ b) :=
  pathIntegral_comp hφ hγ (σ' := deriv σ) (fun t _ ↦ (hσ.differentiable one_ne_zero t).hasDerivAt)
    (hσ.continuous_deriv le_rfl).continuousOn

/-- The line integral along the reversed curve `t ↦ γ (d - t)` is the negative of the line integral
along `γ` between the image endpoints. -/
theorem pathIntegral_comp_sub_left {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (d a b : ℝ) :
    pathIntegral φ (fun t ↦ γ (d - t)) a b = -pathIntegral φ γ (d - b) (d - a) := by
  have h := pathIntegral_comp_mul_add hφ hγ (-1) d a b
  simp only [neg_one_mul, neg_add_eq_sub] at h
  rw [h, pathIntegral_symm]

/-- The line integral along a concatenation of two `C¹` curves, constant near the junction point,
is the sum of the line integrals. -/
theorem pathIntegral_curveConcat {φ : RoughForm I M F 1} (hφ : IsSmoothForm I 0 φ)
    {γ₁ γ₂ : ℝ → M} {y : M} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ₂) (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y) :
    pathIntegral φ (curveConcat γ₁ γ₂) 0 1 = pathIntegral φ γ₁ 0 1 + pathIntegral φ γ₂ 0 1 := by
  have hi := hφ.intervalIntegrable_apply_curveVelocity
    (ContMDiff.curveConcat (n := 1) hγ₁ hγ₂ h₁ h₂)
  rw [← pathIntegral_add_adjacent (hi 0 (1 / 3)) (hi (1 / 3) 1),
    ← pathIntegral_add_adjacent (hi (1 / 3) (2 / 3)) (hi (2 / 3) 1)]
  -- The concatenation runs through `γ₁` on `[0, 1/3]`, rests on `[1/3, 2/3]`, and runs through
  -- `γ₂` on `[2/3, 1]`.
  have hl : pathIntegral φ (curveConcat γ₁ γ₂) 0 (1 / 3) = pathIntegral φ γ₁ 0 1 := by
    rw [pathIntegral_congr_of_eqOn_uIoo (γ' := fun t ↦ γ₁ (3 * t + 0)) fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simpa using eqOn_curveConcat_left h₁ h₂ (lt_trans ht.2 (by norm_num)),
      pathIntegral_comp_mul_add hφ hγ₁]
    norm_num
  have hm : pathIntegral φ (curveConcat γ₁ γ₂) (1 / 3) (2 / 3) = 0 := by
    rw [pathIntegral_congr_of_eqOn_uIoo (γ' := fun _ ↦ y) fun t ht ↦
        curveConcat_eq_of_mem_Icc h₁ h₂ (by
          rw [uIoo_of_le (by norm_num)] at ht; exact Ioo_subset_Icc_self ht),
      pathIntegral_const_curve]
  have hr : pathIntegral φ (curveConcat γ₁ γ₂) (2 / 3) 1 = pathIntegral φ γ₂ 0 1 := by
    rw [pathIntegral_congr_of_eqOn_uIoo (γ' := fun t ↦ γ₂ (3 * t + -2)) fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simpa [sub_eq_add_neg] using eqOn_curveConcat_right h₁ h₂ (lt_trans (by norm_num) ht.1),
      pathIntegral_comp_mul_add hφ hγ₂]
    norm_num
  rw [hl, hm, hr, zero_add]

/-- Two smooth curves from `x₀` to `y`, constant on `(-∞, 0]` and on `[1, ∞)`, form a smooth loop
at `x₀`, the first followed by the reversed second. The line integral of a continuous form along
this loop is the difference of the line integrals along the two curves. -/
theorem exists_contMDiff_loop_pathIntegral_eq_sub {φ : RoughForm I M F 1}
    (hφ : IsSmoothForm I 0 φ) {x₀ y : M} {γ γ' : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγ₀ : ∀ t ≤ 0, γ t = x₀) (hγ₁ : ∀ t, 1 ≤ t → γ t = y) (hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ')
    (hγ'₀ : ∀ t ≤ 0, γ' t = x₀) (hγ'₁ : ∀ t, 1 ≤ t → γ' t = y) :
    ∃ ℓ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ ℓ ∧ ℓ 0 = x₀ ∧ ℓ 1 = x₀ ∧
      pathIntegral φ ℓ 0 1 = pathIntegral φ γ 0 1 - pathIntegral φ γ' 0 1 := by
  have hrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t ↦ γ' (1 - t) :=
    hγ'.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦ 1 - t).contMDiff
  have h₂ : ∀ t ≤ 0, γ' (1 - t) = y := fun t ht ↦ hγ'₁ _ (by linarith)
  refine ⟨_, hγ.curveConcat_reverse hγ' hγ₁ hγ'₁, by rw [curveConcat_zero, hγ₀ 0 le_rfl],
    by rw [curveConcat_one, sub_self, hγ'₀ 0 le_rfl], ?_⟩
  rw [pathIntegral_curveConcat hφ (hγ.of_le (by simp)) (hrev.of_le (by simp)) hγ₁ h₂,
    pathIntegral_comp_sub_left hφ (hγ'.of_le (by simp)), sub_self, sub_zero, sub_eq_add_neg]

end Continuous

/-! ### Naturality -/

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A `1`-form `φ` on the velocity of a curve `f ∘ γ` is the pullback `f^*φ` on the velocity
of `γ`. -/
theorem _root_.MDifferentiableAt.apply_curveVelocity_comp {φ : RoughForm I' M' F 1} {f : M → M'}
    {γ : ℝ → M} {t : ℝ} (hf : MDifferentiableAt I I' f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    (φ (f (γ t)) fun _ ↦ Manifold.curveVelocity I' (f ∘ γ) t) =
      mpullback I I' f φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t := by
  have hv : Manifold.curveVelocity I' (f ∘ γ) t =
      mfderiv I I' f (γ t) (Manifold.curveVelocity I γ t) := by
    simpa only [Manifold.curveVelocityWithin_univ] using
      Manifold.curveVelocityWithin_map (s := univ) hf uniqueDiffWithinAt_univ
        hγ.mdifferentiableWithinAt
  rw [hv, mpullback_apply]

/-- A `1`-form `φ` on the velocity of a curve `f ∘ g`, for a curve `g` in a normed space with
derivative `w`, is the pullback `f^*φ` on `w`. -/
theorem _root_.MDifferentiableAt.apply_curveVelocity_comp_of_hasDerivAt {φ : RoughForm I M F 1}
    {f : E' → M} {g : ℝ → E'} {w : E'} {t : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, E') I f (g t))
    (hg : HasDerivAt g w t) :
    (φ (f (g t)) fun _ ↦ Manifold.curveVelocity I (f ∘ g) t) =
      mpullback 𝓘(ℝ, E') I f φ (g t) fun _ ↦ w := by
  rw [hf.apply_curveVelocity_comp hg.differentiableAt.mdifferentiableAt,
    Manifold.curveVelocity_eq_deriv, hg.deriv]

/-- **Naturality of line integrals.** The line integral of the pullback `f^* φ` along `γ` is the
line integral of `φ` along `f ∘ γ`, as soon as `f` and `γ` are differentiable along the interval
of integration. -/
theorem pathIntegral_mpullback {f : M → M'} (φ : RoughForm I' M' F 1) {γ : ℝ → M} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, MDifferentiableAt I I' f (γ t))
    (hγ : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    pathIntegral (mpullback I I' f φ) γ a b = pathIntegral φ (f ∘ γ) a b := by
  simp only [pathIntegral_def]
  exact intervalIntegral.integral_congr fun t ht ↦
    ((hf t ht).apply_curveVelocity_comp (hγ t ht)).symm

/-- The line integral of a one-form along the curve `t ↦ u (x, t)` is the integral of the pullback
of the form along `u` on the second coordinate vector. -/
theorem pathIntegral_apply_snd {α : RoughForm I M F 1} {u : ℝ × ℝ → M} {x a b : ℝ}
    (hu : ∀ t ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (x, t)) :
    pathIntegral α (fun t ↦ u (x, t)) a b =
      ∫ t in a..b, mpullback 𝓘(ℝ, ℝ × ℝ) I u α (x, t) fun _ ↦ (0, 1) := by
  rw [pathIntegral_def]
  exact intervalIntegral.integral_congr fun t ht ↦
    (hu t ht).apply_curveVelocity_comp_of_hasDerivAt (g := fun t ↦ (x, t))
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

/-- The line integral of a one-form along the curve `s ↦ u (s, y)` is the integral of the pullback
of the form along `u` on the first coordinate vector. -/
theorem pathIntegral_apply_fst {α : RoughForm I M F 1} {u : ℝ × ℝ → M} {y a b : ℝ}
    (hu : ∀ s ∈ uIcc a b, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (s, y)) :
    pathIntegral α (fun s ↦ u (s, y)) a b =
      ∫ s in a..b, mpullback 𝓘(ℝ, ℝ × ℝ) I u α (s, y) fun _ ↦ (1, 0) := by
  rw [pathIntegral_def]
  exact intervalIntegral.integral_congr fun s hs ↦
    (hu s hs).apply_curveVelocity_comp_of_hasDerivAt (g := fun s ↦ (s, y))
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))

end Pullback

/-! ### The fundamental theorem of calculus -/

section FTC

variable [CompleteSpace F]

/-- **The fundamental theorem of calculus for line integrals.** The line integral of the
differential of a `C¹` function along a `C¹` curve is the difference of the values of the
function at the endpoints. -/
theorem pathIntegral_mextDeriv_ofFunction {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 1 f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    pathIntegral (mextDeriv (RoughForm.ofFunction I f)) γ a b = f (γ b) - f (γ a) := by
  have hfγ : ContDiff ℝ 1 (f ∘ γ) := contMDiff_iff_contDiff.mp (hf.comp hγ)
  have hd (t : ℝ) : HasDerivAt (f ∘ γ) (mextDeriv (RoughForm.ofFunction I f) (γ t)
      fun _ ↦ Manifold.curveVelocity I γ t) t := by
    rw [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    exact Manifold.hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt one_ne_zero)
      (Manifold.hasMFDerivAt_curveVelocity ((hγ t).mdifferentiableAt one_ne_zero))
  have hderiv : deriv (f ∘ γ) = fun t ↦ mextDeriv (RoughForm.ofFunction I f) (γ t)
      fun _ ↦ Manifold.curveVelocity I γ t := funext fun t ↦ (hd t).deriv
  rw [pathIntegral_def]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) ?_
  rw [← hderiv]
  exact hfγ.continuous_deriv_one.intervalIntegrable a b

/-- **The fundamental theorem of calculus for line integrals**, for a `C¹` form `ψ` of degree
zero: the line integral of `dψ` along a `C¹` curve is the difference of the values of `ψ` at the
endpoints. -/
theorem pathIntegral_mextDeriv [IsManifold I 1 M] {ψ : RoughForm I M F 0}
    (hψ : IsSmoothForm I 1 ψ) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    pathIntegral (mextDeriv ψ) γ a b = ψ (γ b) 0 - ψ (γ a) 0 := by
  rw [RoughForm.eq_ofFunction ψ, isSmoothForm_ofFunction_iff] at hψ
  have h := pathIntegral_mextDeriv_ofFunction hψ hγ a b
  rwa [← RoughForm.eq_ofFunction] at h

/-- **The fundamental theorem of calculus along a map with an exact pullback.** If a
differentiable map `i : N → M` pulls the one-form `φ` back to the differential of a `C¹` function
`f` on `N`, then the line integral of `φ` along `i ∘ c`, for a `C¹` curve `c` in `N`, is the
difference of the values of `f` at the endpoints of `c`. For instance, `i` may be an exact
Lagrangian map and `f` its primitive. -/
theorem pathIntegral_comp_eq_sub_of_mpullback_eq {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {φ : RoughForm I M F 1} {i : N → M} {f : N → F}
    (hi : MDifferentiable J I i) (hf : ContMDiff J 𝓘(ℝ, F) 1 f)
    (hφ : mpullback J I i φ = mextDeriv (RoughForm.ofFunction J f)) {c : ℝ → N}
    (hc : ContMDiff 𝓘(ℝ, ℝ) J 1 c) (a b : ℝ) :
    pathIntegral φ (i ∘ c) a b = f (c b) - f (c a) := by
  rw [← pathIntegral_mpullback φ (fun t _ ↦ hi (c t))
    (fun t _ ↦ (hc t).mdifferentiableAt one_ne_zero), hφ, pathIntegral_mextDeriv_ofFunction hf hc]

/-- **A one-form integrates to zero along loops of a map with an exact pullback.** If a
differentiable map `i : N → M` pulls the one-form `φ` back to the differential of a `C¹` function on
`N`, and `γ` agrees on `[a, b]` with `i ∘ c` for a `C¹` curve `c` in `N` with `c a = c b`, then the
line integral of `φ` along `γ` over `[a, b]` vanishes. For instance, `γ` may be a loop on an exact
Lagrangian. -/
theorem pathIntegral_eq_zero_of_eqOn_comp_of_mpullback_eq {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] {φ : RoughForm I M F 1} {i : N → M} {f : N → F}
    (hi : MDifferentiable J I i) (hf : ContMDiff J 𝓘(ℝ, F) 1 f)
    (hφ : mpullback J I i φ = mextDeriv (RoughForm.ofFunction J f)) {c : ℝ → N}
    (hc : ContMDiff 𝓘(ℝ, ℝ) J 1 c) {a b : ℝ} (hab : c a = c b) {γ : ℝ → M}
    (hγ : EqOn γ (i ∘ c) (uIcc a b)) : pathIntegral φ γ a b = 0 := by
  rw [pathIntegral_congr_of_eqOn_uIoo (hγ.mono uIoo_subset_uIcc_self),
    pathIntegral_comp_eq_sub_of_mpullback_eq hi hf hφ hc, hab, sub_self]

end FTC

/-- Exact smooth `1`-forms integrate to zero around closed `C¹` curves. -/
theorem pathIntegral_eq_zero_of_mem_exactForms [IsManifold I 2 M] {φ : SmoothForm I M ℝ 1}
    (hφ : φ ∈ exactForms I M 1) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ}
    (hab : γ a = γ b) : pathIntegral (φ : RoughForm I M ℝ 1) γ a b = 0 := by
  rw [exactForms_succ, LinearMap.mem_range] at hφ
  obtain ⟨g, rfl⟩ := hφ
  have hg : IsSmoothForm I 1 g.val :=
    g.isSmoothForm.of_le (by exact_mod_cast le_top)
  rw [mextDerivₗ_apply, pathIntegral_mextDeriv hg hγ, hab, sub_self]

/-! ### Families of maps with exact pullbacks -/

section Family

variable {N : Type*}

/-- The **moving-primitive term** of a family of maps `i s : N → M` and functions `f s : N → F`,
at the parameter `s` and the point `y`:

`φ(∂_s i(s, y)) - ∂_s f(s, y)`.

When each `i s` pulls `φ` back to the differential of `f s`, as for a family of exact Lagrangians
with their primitives, this is the correction to the fundamental theorem of calculus along a curve
`s ↦ i s (c s)` which moves with the family
(`TauCeti.pathIntegral_eq_sub_add_integral_movingPrimitiveTerm`). It vanishes for a family
constant in `s` (`TauCeti.movingPrimitiveTerm_const`). -/
def movingPrimitiveTerm (φ : RoughForm I M F 1) (i : ℝ → N → M) (f : ℝ → N → F) (s : ℝ)
    (y : N) : F :=
  φ (i s y) (fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ y) s) - deriv (fun σ ↦ f σ y) s

theorem movingPrimitiveTerm_def (φ : RoughForm I M F 1) (i : ℝ → N → M) (f : ℝ → N → F)
    (s : ℝ) (y : N) :
    movingPrimitiveTerm φ i f s y =
      φ (i s y) (fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ y) s) - deriv (fun σ ↦ f σ y) s :=
  (rfl)

/-- A family constant in the parameter has no moving-primitive term. -/
@[simp]
theorem movingPrimitiveTerm_const (φ : RoughForm I M F 1) (i : N → M) (f : N → F) (s : ℝ)
    (y : N) : movingPrimitiveTerm φ (fun _ ↦ i) (fun _ ↦ f) s y = 0 := by
  rw [movingPrimitiveTerm_def, Manifold.curveVelocity_const, deriv_const, sub_zero]
  exact (φ (i y)).map_zero

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- **The derivative of a moving primitive along a curve.** Let `i σ : N → M` be a family of
maps and `f σ : N → F` a family of functions, both differentiable jointly in `(σ, y)` at
`(s, c s)`, such that `i s` pulls the one-form `φ` back to the differential of `f s`. Along a curve
`c` in `N`, differentiable at `s`, the derivative of `σ ↦ f σ (c σ)` at `s` is `φ` evaluated on the
velocity of `σ ↦ i σ (c σ)`, minus the moving-primitive term
`TauCeti.movingPrimitiveTerm φ i f s (c s)`. -/
theorem hasDerivAt_apply_sub_movingPrimitiveTerm {φ : RoughForm I M F 1} {i : ℝ → N → M}
    {f : ℝ → N → F} {c : ℝ → N} {s : ℝ}
    (hi : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I (Function.uncurry i) (s, c s))
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, F) (Function.uncurry f) (s, c s))
    (hφ : mpullback J I (i s) φ = mextDeriv (RoughForm.ofFunction J (f s)))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) J c s) :
    HasDerivAt (fun σ ↦ f σ (c σ))
      (φ (i s (c s)) (fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ (c σ)) s) -
        movingPrimitiveTerm φ i f s (c s)) s := by
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun σ ↦ f σ (c σ)) s :=
    hf.comp s (mdifferentiableAt_id.prodMk hc)
  refine (mdifferentiableAt_iff_differentiableAt.mp hg).hasDerivAt.congr_deriv ?_
  -- Both velocities split into the partial derivative in `s` and the derivative along `c`.
  rw [← Manifold.curveVelocity_eq_deriv, Manifold.curveVelocity_apply_curve hf hc,
    Manifold.curveVelocity_apply_curve hi hc, Manifold.curveVelocity_eq_deriv,
    movingPrimitiveTerm_def]
  -- Along the map `i s`, the form `φ` is the differential of `f s`.
  have hfib := mpullback_apply_one (i s) φ (c s) (Manifold.curveVelocity J c s)
  rw [hφ, mextDeriv_ofFunction_apply] at hfib
  have hadd := (φ (i s (c s))).map_update_add
    (fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ (c s)) s) 0
    (Manifold.curveVelocity I (fun σ ↦ i σ (c s)) s)
    (mfderiv J I (i s) (c s) (Manifold.curveVelocity J c s))
  simp only [Function.update_eq_const_of_subsingleton, Matrix.vec_single_eq_const] at hadd hfib
  -- The values live in `F`, read through different tangent spaces.
  have key (X Y Z W : F) (h : W = Z + Y) : X + Y = W - (Z - X) := by rw [h]; abel
  exact key _ _ _ _ (hadd.trans (congrArg (_ + ·) hfib.symm))

variable [CompleteSpace F]

/-- **The fundamental theorem of calculus along a moving family with exact pullbacks.** Let
`i s : N → M` be a family of maps, jointly differentiable in `(s, y)`, pulling the one-form `φ`
back to the differentials of the functions `f s`, jointly `C¹`. For a `C¹` curve `c` in `N`,
provided `φ` is interval-integrable along `s ↦ i s (c s)` on `[a, b]`, the line integral of `φ`
along `s ↦ i s (c s)` from `a` to `b` is the change of the moving primitive `f s (c s)`, plus the
integral of the moving-primitive term
`TauCeti.movingPrimitiveTerm φ i f s (c s) = φ(∂_s i) - ∂_s f`.
For a family constant in `s` this specialises `TauCeti.pathIntegral_comp_eq_sub_of_mpullback_eq`,
up to the integrability hypothesis, which that theorem does not need. -/
theorem pathIntegral_eq_sub_add_integral_movingPrimitiveTerm {φ : RoughForm I M F 1}
    {i : ℝ → N → M} {f : ℝ → N → F}
    (hi : MDifferentiable (𝓘(ℝ, ℝ).prod J) I (Function.uncurry i))
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, F) 1 (Function.uncurry f))
    (hφ : ∀ s, mpullback J I (i s) φ = mextDeriv (RoughForm.ofFunction J (f s))) {c : ℝ → N}
    (hc : ContMDiff 𝓘(ℝ, ℝ) J 1 c) {a b : ℝ}
    (hint : IntervalIntegrable
      (fun s ↦ φ (i s (c s)) fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ (c σ)) s) volume a b) :
    pathIntegral φ (fun s ↦ i s (c s)) a b =
      f b (c b) - f a (c a) + ∫ s in a..b, movingPrimitiveTerm φ i f s (c s) := by
  have hd (s : ℝ) := hasDerivAt_apply_sub_movingPrimitiveTerm (hi _)
    ((hf _).mdifferentiableAt one_ne_zero) (hφ s) ((hc s).mdifferentiableAt one_ne_zero)
  -- The derivative of `s ↦ f s (c s)` is continuous, since this function is `C¹`.
  have hg : ContDiff ℝ 1 fun s ↦ f s (c s) :=
    contMDiff_iff_contDiff.mp (hf.comp (contMDiff_id.prodMk hc))
  have hderiv : deriv (fun s ↦ f s (c s)) = fun s ↦
      φ (i s (c s)) (fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ (c σ)) s) -
        movingPrimitiveTerm φ i f s (c s) := funext fun s ↦ (hd s).deriv
  have hint' : IntervalIntegrable (fun s ↦
      φ (i s (c s)) (fun _ ↦ Manifold.curveVelocity I (fun σ ↦ i σ (c σ)) s) -
        movingPrimitiveTerm φ i f s (c s)) volume a b := by
    rw [← hderiv]
    exact (hg.continuous_deriv le_rfl).intervalIntegrable a b
  have hK : IntervalIntegrable (fun s ↦ movingPrimitiveTerm φ i f s (c s)) volume a b := by
    simpa using hint.sub hint'
  rw [pathIntegral_def, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hint',
    intervalIntegral.integral_sub hint hK, sub_add_cancel]

end Family

/-! ### Comparison with oriented interval integration -/

/-- For `a < b`, the line integral of a continuous real `1`-form along a `C¹` curve is the
canonical oriented integral over `[a, b]` of the pullback of the form along the curve. -/
theorem integralTopForm_mpullback_Icc_eq_pathIntegral [IsManifold I 1 M] {a b : ℝ}
    [Fact (a < b)] {φ : RoughForm I M ℝ 1} (hφ : IsSmoothForm I 0 φ) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    integralTopForm (Manifold.Orientation.interval a b)
      (mpullback (𝓡∂ 1) I (fun t : Icc a b ↦ γ t) φ) = pathIntegral φ γ a b := by
  have hc : mpullback (𝓡∂ 1) I (fun t : Icc a b ↦ γ t) φ =
      mpullback (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) (mpullback 𝓘(ℝ, ℝ) I γ φ) :=
    mpullback_comp ((contMDiff_subtypeVal_Icc (x := a) (y := b) (n := 1)).mdifferentiable
      one_ne_zero) (hγ.mdifferentiable one_ne_zero) φ
  have he : (fun t ↦ mpullback 𝓘(ℝ, ℝ) I γ φ t fun _ ↦ 1) =
      fun t ↦ φ (γ t) fun _ ↦ Manifold.curveVelocity I γ t := funext fun t ↦ by
    rw [Manifold.curveVelocity_apply]
    -- the unit tangent vector of the parameter line is the real number `1`
    exact mpullback_apply γ φ t _
  have hi : IntervalIntegrable (fun t ↦ mpullback 𝓘(ℝ, ℝ) I γ φ t fun _ ↦ 1) volume a b := by
    rw [he]
    exact hφ.intervalIntegrable_apply_curveVelocity hγ a b
  rw [hc, (integralTopForm_mpullback_subtypeVal_Icc _ hi).2,
    pathIntegral_eq_integral_mpullback]

end TauCeti
