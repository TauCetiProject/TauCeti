/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.MovingMetric
public import TauCeti.Geometry.Manifold.MFDeriv.Variation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Piecewise

/-!
# The reduced action and its intrinsic first variation

For a smooth family `g(t)` and terminal time `T`, the backward action of `γ` is
`∫ √τ (Scal_(g(T - τ))(γ(τ)) + g(T - τ)(γ'(τ), γ'(τ))) dτ`.
Under `τ = s²` and `γ = α ∘ sqrt`, it equals the regularized action
`∫ [g(T - s²)(α', α') / 2 + 2s² Scal_(g(T - s²))(α)] ds`.
This law permits initial square time zero; it uses differentiability only in the open segment.

For the backward action, agreement of the curves on `uIoo a b` gives agreement of the
densities there, equivalent interval integrability, and equality of their actions.

The kinetic term is half of `regularizedReducedEnergy`, which specializes to the squared
terminal speed at zero square time and is continuous for a `C¹` curve in a continuous metric
family.
The theorem `regularizedReducedActionDensity_eq_regularizedReducedEnergy_div_two_add`
expresses the density as this kinetic term plus the weighted scalar curvature.
`continuousOn_regularizedReducedActionDensity` gives continuity when both terms are continuous.

For the regularized action, agreement of curves on `uIoo a b` gives agreement of their
densities there, equivalent interval integrability, and equality of their actions.
Agreement outside a modified subinterval preserves integrability whenever the replacement
density is integrable there, and bounds the action difference using only the densities on
that subinterval.

The first variation has endpoint momentum `g(V, α')` and the interior
`regularizedReducedMetricEulerPairing`, which uses the square-time metric derivative
evaluated on the fixed central point, variation vector and velocity. The fixed-endpoint
formula retains only the interior integral. Under the contracted forward Ricci equation,
the square-time derivative contributes `4s Ric(V, α')` and the pairing agrees with
`regularizedReducedEulerCovector`. The metric and scalar curvature have explicit joint
`C¹` regularity along the central path.
The fixed-point square-time Ricci derivative is `TangentSpace.hasDerivAt_inner_comp_squareTime`.

The same derivative and integral stationarity at a local minimum hold for the backward action
of the reparametrized variation `F u ∘ sqrt` on `a²..b²`, for `0 ≤ a ≤ b`. These are statements
for smooth path segments and a supplied variation; they do not assert minimizer existence or a
pointwise Euler–Lagrange equation.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* The reduced-action development in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : ℝ → ℝ → M}
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

variable (g) in
/-- The squared speed of a square-time curve measured in its current metric slice. -/
def regularizedReducedEnergy (T : ℝ) (γ : ℝ → M) (s : ℝ) : ℝ :=
  (g (T - s ^ 2)).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s)

variable (g) in
/-- The squared speed in the metric at physical time `T - s²`. -/
theorem regularizedReducedEnergy_def (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    regularizedReducedEnergy g T γ s =
      (g (T - s ^ 2)).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s) := (rfl)

variable (g) in
/-- At zero square time, the energy is the squared speed in the terminal metric. -/
@[simp] theorem regularizedReducedEnergy_zero (T : ℝ) (γ : ℝ → M) :
    regularizedReducedEnergy g T γ 0 =
      (g T).inner (γ 0) (curveVelocity I γ 0) (curveVelocity I γ 0) := by
  simp [regularizedReducedEnergy_def]

variable (g) in
/-- The regularized energy is nonnegative, including at a zero velocity. -/
theorem regularizedReducedEnergy_nonneg (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    0 ≤ regularizedReducedEnergy g T γ s :=
  (g (T - s ^ 2)).toRiemannianMetric.inner_self_nonneg (γ s) (curveVelocity I γ s)

/-- The squared speed is continuous wherever the curve is `C¹` and the selected metric family
is continuous along the square-time window. -/
theorem continuousOn_regularizedReducedEnergy {T : ℝ} {γ : ℝ → M} {S U : Set ℝ}
    (hg : IsContinuousMetricFamilyOn g S) (hT : MapsTo (fun s ↦ T - s ^ 2) U S)
    (hγ : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ s) :
    ContinuousOn (regularizedReducedEnergy g T γ) U := by
  have hv : ContMDiffOn 𝓘(ℝ) I.tangent 0
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) U := by
    rw [← funext (curveVelocityLift_apply (I := I) γ)]
    intro s hs
    exact ((hγ s hs).contMDiffAt_curveVelocityLift (m := 0) (by norm_num)).contMDiffWithinAt
  have ht : Continuous (fun r : ℝ ↦ T - r ^ 2) :=
    continuous_const.sub (continuous_id.pow 2)
  exact hg.continuousOn_inner_comp ht.continuousOn hT hv.continuousOn hv.continuousOn

variable [FiniteDimensional ℝ E] [T2Space M]

variable (g) in
/-- The scalar-curvature and kinetic integrand of the ordinary backward reduced action. -/
def backwardReducedActionDensity (T : ℝ) (γ : ℝ → M) (s : ℝ) : ℝ :=
  Real.sqrt s * ((g (T - s)).scalarCurvature (γ s) +
    (g (T - s)).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s))

variable (g) in
/-- Evaluate the ordinary backward action density at a parameter. -/
theorem backwardReducedActionDensity_def (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    backwardReducedActionDensity g T γ s =
      Real.sqrt s * ((g (T - s)).scalarCurvature (γ s) +
        (g (T - s)).inner (γ s) (curveVelocity I γ s) (curveVelocity I γ s)) := (rfl)

variable (I g) in
/-- Perelman's backward path action, with the metric evaluated at `T - τ`. -/
def backwardReducedAction (T : ℝ) (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ τ in a..b, backwardReducedActionDensity g T γ τ

variable (I g) in
/-- The defining integral of the backward reduced action. -/
@[simp] theorem backwardReducedAction_def (T : ℝ) (γ : ℝ → M) (a b : ℝ) :
    backwardReducedAction I g T γ a b = ∫ s in a..b, backwardReducedActionDensity g T γ s :=
  (rfl)

variable (g) in
/-- The ordinary density at a parameter depends only on the germ of the spatial curve. -/
theorem backwardReducedActionDensity_congr {T s : ℝ} {γ δ : ℝ → M}
    (h : γ =ᶠ[𝓝 s] δ) :
    backwardReducedActionDensity g T γ s = backwardReducedActionDensity g T δ s := by
  simp only [backwardReducedActionDensity_def, h.curveVelocity_eq]
  -- Rewrite the base point through the tangent-space type synonym.
  erw [h.eq_of_nhds]

/-- Spatial curves agreeing on the unordered open interval have equal backward densities there. -/
theorem _root_.Set.EqOn.backwardReducedActionDensity_eqOn_uIoo {T a b : ℝ} {γ δ : ℝ → M}
    (h : EqOn γ δ (uIoo a b)) :
    EqOn (backwardReducedActionDensity g T γ) (backwardReducedActionDensity g T δ) (uIoo a b) :=
  fun _ hs ↦ backwardReducedActionDensity_congr g
    (h.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2))

/-- Agreement of spatial curves on the unordered open interval gives equal backward actions. -/
theorem _root_.Set.EqOn.backwardReducedAction_congr_uIoo {T a b : ℝ} {γ δ : ℝ → M}
    (h : EqOn γ δ (uIoo a b)) :
    backwardReducedAction I g T γ a b = backwardReducedAction I g T δ a b := by
  simp only [backwardReducedAction_def]
  exact intervalIntegral.integral_congr_uIoo h.backwardReducedActionDensity_eqOn_uIoo

/-- With respect to a measure with null singletons, interval integrability of the backward density
transfers to a spatial curve agreeing on the unordered open interval. -/
theorem _root_.IntervalIntegrable.backwardReducedActionDensity_congr_uIoo {T a b : ℝ} {γ δ : ℝ → M}
    {μ : Measure ℝ} [NullSingletonClass μ]
    (hγ : IntervalIntegrable (backwardReducedActionDensity g T γ) μ a b)
    (h : EqOn γ δ (uIoo a b)) :
    IntervalIntegrable (backwardReducedActionDensity g T δ) μ a b :=
  hγ.congr_uIoo h.backwardReducedActionDensity_eqOn_uIoo

variable (g) in
/-- The kinetic and scalar-curvature integrand of the square-time reduced action. -/
def regularizedReducedActionDensity (T : ℝ) (α : ℝ → M) (s : ℝ) : ℝ :=
  (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) / 2 +
    2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s)

variable (g) in
/-- Evaluate the square-time reduced action density at a parameter. -/
theorem regularizedReducedActionDensity_def (T : ℝ) (α : ℝ → M) :
    regularizedReducedActionDensity g T α = fun s ↦
      (g (T - s ^ 2)).inner (α s) (curveVelocity I α s) (curveVelocity I α s) / 2 +
        2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (α s) := (rfl)

/-- Reversing the curve parameter preserves the square-time density at the reversed time. -/
@[simp]
theorem regularizedReducedActionDensity_comp_neg {T : ℝ} (α : ℝ → M) (s : ℝ) :
    regularizedReducedActionDensity g T (fun r ↦ α (-r)) s =
      regularizedReducedActionDensity g T α (-s) := by
  have heq : (fun r : ℝ ↦ α (0 - r)) = fun r ↦ α (-r) := by
    funext r
    rw [zero_sub]
  have h : regularizedReducedActionDensity g T (fun r ↦ α (0 - r)) s =
      regularizedReducedActionDensity g T α (0 - s) := by
    have htime : (0 - s) ^ 2 = s ^ 2 := by simp
    simp only [regularizedReducedActionDensity_def, curveVelocity_comp_const_sub,
      map_neg, neg_apply, neg_neg, htime]
  rwa [heq, zero_sub] at h

/-- Integrability of a reversed curve's density is integrability on the reversed interval. -/
@[simp] theorem intervalIntegrable_regularizedReducedActionDensity_comp_neg_iff
    {T a c : ℝ} (α : ℝ → M) :
    IntervalIntegrable (regularizedReducedActionDensity g T (fun r ↦ α (-r))) volume a c ↔
      IntervalIntegrable (regularizedReducedActionDensity g T α) volume (-c) (-a) := by
  have hdensity : regularizedReducedActionDensity g T (fun r ↦ α (-r)) =
      (fun s ↦ regularizedReducedActionDensity g T α (-s)) :=
    funext (regularizedReducedActionDensity_comp_neg α)
  rw [hdensity]
  exact ⟨fun h ↦ by simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg).mp h.symm,
    fun h ↦ by simpa only [neg_neg] using (IntervalIntegrable.iff_comp_neg).mp h.symm⟩

variable (g) in
/-- The regularized action density is half the squared speed plus the scalar-curvature term. -/
theorem regularizedReducedActionDensity_eq_regularizedReducedEnergy_div_two_add
    (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    regularizedReducedActionDensity g T γ s = regularizedReducedEnergy g T γ s / 2 +
      2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature (γ s) := by
  rw [regularizedReducedActionDensity_def, regularizedReducedEnergy_def]

/-- The regularized density is continuous along a `C¹` curve when the metric and scalar
curvature vary continuously on the physical times reached by the square-time parameter. -/
theorem continuousOn_regularizedReducedActionDensity {T : ℝ} {γ : ℝ → M} {S U : Set ℝ}
    (hg : IsContinuousMetricFamilyOn g S) (hT : MapsTo (fun s ↦ T - s ^ 2) U S)
    (hγ : ∀ s ∈ U, ContMDiffAt 𝓘(ℝ) I 1 γ s)
    (hR : ContinuousOn (fun z : ℝ × M ↦ (g z.1).scalarCurvature z.2) (S ×ˢ univ)) :
    ContinuousOn (regularizedReducedActionDensity g T γ) U := by
  have ht : Continuous (fun s : ℝ ↦ T - s ^ 2) :=
    continuous_const.sub (continuous_id.pow 2)
  have hcont : ContinuousOn γ U := fun s hs ↦ (hγ s hs).continuousAt.continuousWithinAt
  have hpot : ContinuousOn (fun s ↦ (g (T - s ^ 2)).scalarCurvature (γ s)) U :=
    hR.comp (ht.continuousOn.prodMk hcont) (fun _ hs ↦ ⟨hT hs, mem_univ _⟩)
  rw [funext (regularizedReducedActionDensity_eq_regularizedReducedEnergy_div_two_add g T γ)]
  exact ((continuousOn_regularizedReducedEnergy hg hT hγ).div_const 2).add
    (((continuous_const.mul (continuous_id.pow 2)).continuousOn).mul hpot)

variable (g) in
/-- At zero square time, the density is half the squared speed in the terminal metric. -/
@[simp] theorem regularizedReducedActionDensity_zero (T : ℝ) (α : ℝ → M) :
    regularizedReducedActionDensity g T α 0 =
      (g T).inner (α 0) (curveVelocity I α 0) (curveVelocity I α 0) / 2 := by
  simp only [regularizedReducedActionDensity_def, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    mul_zero, zero_mul, add_zero]

variable (g) in
/-- The square-time density at a parameter depends only on the germ of the spatial curve. -/
theorem regularizedReducedActionDensity_congr {T s : ℝ} {γ δ : ℝ → M}
    (h : γ =ᶠ[𝓝 s] δ) :
    regularizedReducedActionDensity g T γ s = regularizedReducedActionDensity g T δ s := by
  simp only [regularizedReducedActionDensity_def, h.curveVelocity_eq]
  -- Rewrite the base point through the tangent-space type synonym.
  erw [h.eq_of_nhds]

/-- Spatial curves agreeing on the unordered open interval have equal densities there. -/
theorem _root_.Set.EqOn.regularizedReducedActionDensity_eqOn_uIoo {T a b : ℝ} {γ δ : ℝ → M}
    (h : EqOn γ δ (uIoo a b)) :
    EqOn (regularizedReducedActionDensity g T γ) (regularizedReducedActionDensity g T δ)
      (uIoo a b) :=
  fun _ hs ↦ regularizedReducedActionDensity_congr g
    (h.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2))

/-- With respect to a measure with null singletons, interval integrability of the square-time
density transfers to a spatial curve agreeing on the unordered open interval. -/
theorem _root_.IntervalIntegrable.regularizedReducedActionDensity_congr_uIoo
    {T a b : ℝ} {γ δ : ℝ → M} {μ : Measure ℝ} [NullSingletonClass μ]
    (hγ : IntervalIntegrable (regularizedReducedActionDensity g T γ) μ a b)
    (h : EqOn γ δ (uIoo a b)) :
    IntervalIntegrable (regularizedReducedActionDensity g T δ) μ a b :=
  hγ.congr_uIoo h.regularizedReducedActionDensity_eqOn_uIoo

variable (I g) in
/-- The square-time reduced action, whose kinetic density is regular at square time zero. -/
def regularizedReducedAction (T : ℝ) (α : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ s in a..b, regularizedReducedActionDensity g T α s

variable (I g) in
/-- The defining integral of the regularized reduced action. -/
theorem regularizedReducedAction_def (T : ℝ) (α : ℝ → M) (a b : ℝ) :
    regularizedReducedAction I g T α a b =
      ∫ s in a..b, regularizedReducedActionDensity g T α s :=
  (rfl)

variable (g) in
/-- The derivative of the regularized action divided by `2 * s` at nonzero square time, when
the action density is interval integrable from zero and continuous near `s`. -/
theorem hasDerivAt_regularizedReducedAction_div_two_mul
    (T : ℝ) (γ : ℝ → M) {s : ℝ} (hs0 : s ≠ 0)
    (hint : IntervalIntegrable (regularizedReducedActionDensity g T γ) volume 0 s)
    {N : Set ℝ} (hN : N ∈ 𝓝 s) (hden : ContinuousOn (regularizedReducedActionDensity g T γ) N) :
    HasDerivAt (fun r ↦ regularizedReducedAction I g T γ 0 r / (2 * r))
      ((regularizedReducedActionDensity g T γ s -
        regularizedReducedAction I g T γ 0 s / (2 * s) * 2) / (2 * s)) s := by
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    ((hden.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior s
      (mem_interior_iff_mem_nhds.mpr hN)) (hden.continuousAt hN)
  simp only [regularizedReducedAction_def]
  refine (hd.div ((hasDerivAt_id' s).const_mul 2) (mul_ne_zero two_ne_zero hs0)).congr_deriv ?_
  field_simp

/-- The regularized reduced action on an interval with equal endpoints is zero. -/
@[simp] theorem regularizedReducedAction_self (T : ℝ) (α : ℝ → M) (a : ℝ) :
    regularizedReducedAction I g T α a a = 0 := by
  rw [regularizedReducedAction_def, intervalIntegral.integral_same]

/-- Regularized reduced actions add over adjacent oriented intervals when both density
integrals exist. -/
theorem _root_.IntervalIntegrable.regularizedReducedAction_add_adjacent_intervals
    {T a b c : ℝ} {α : ℝ → M}
    (hab : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a b)
    (hbc : IntervalIntegrable (regularizedReducedActionDensity g T α) volume b c) :
    regularizedReducedAction I g T α a b + regularizedReducedAction I g T α b c =
      regularizedReducedAction I g T α a c := by
  simpa only [regularizedReducedAction_def] using
    intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Reversing the curve parameter reverses the endpoints of the square-time action interval. -/
@[simp] theorem regularizedReducedAction_comp_neg {T : ℝ} (α : ℝ → M) (a c : ℝ) :
    regularizedReducedAction I g T (fun r ↦ α (-r)) a c =
      regularizedReducedAction I g T α (-c) (-a) := by
  simp only [regularizedReducedAction_def, regularizedReducedActionDensity_comp_neg,
    intervalIntegral.integral_comp_neg]

/-- Replacing a curve on a subinterval changes its action by at most the absolute
replacement integral plus the integral of the original absolute density there.
Integrability of the replacement density on the modified interval suffices for
integrability on the entire interval. Agreement away from the modified interval is
needed only on the two open pieces. -/
theorem intervalIntegrable_and_abs_regularizedReducedAction_sub_le_of_eqOn_Ioo
    {α α' : ℝ → M} {T a t u b : ℝ} (hat : a ≤ t) (htu : t ≤ u) (hub : u ≤ b)
    (hαint : IntervalIntegrable (regularizedReducedActionDensity g T α) volume a b)
    (hnewint : IntervalIntegrable (regularizedReducedActionDensity g T α') volume t u)
    (hleft : EqOn α' α (Ioo a t)) (hright : EqOn α' α (Ioo u b)) :
    IntervalIntegrable (regularizedReducedActionDensity g T α') volume a b ∧
      |regularizedReducedAction I g T α' a b - regularizedReducedAction I g T α a b| ≤
        |∫ s in t..u, regularizedReducedActionDensity g T α' s| +
          ∫ s in t..u, |regularizedReducedActionDensity g T α s| := by
  have hdensity {x y : ℝ} (hxy : x ≤ y) (h : EqOn α' α (Ioo x y)) :
      EqOn (regularizedReducedActionDensity g T α') (regularizedReducedActionDensity g T α)
        (Ioo x y) := by
    have h' : EqOn α' α (uIoo x y) := uIoo_of_le hxy ▸ h
    simpa only [uIoo_of_le hxy] using h'.regularizedReducedActionDensity_eqOn_uIoo
  simpa only [regularizedReducedAction_def, Real.norm_eq_abs] using
    intervalIntegrable_and_norm_integral_sub_le_of_eqOn_Ioo hat htu hub hαint hnewint
      (hdensity hat hleft) (hdensity hub hright)

variable (I g) in
/-- The regularized reduced action is the moving-metric action at backward square time,
with scalar potential weighted by twice square time. -/
theorem regularizedReducedAction_eq_movingMetricAction (T : ℝ) (α : ℝ → M)
    (a b : ℝ) :
    regularizedReducedAction I g T α a b =
      movingMetricAction I (fun s ↦ g (T - s ^ 2))
        (fun s x ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x) α a b := by
  simp only [regularizedReducedAction_def, regularizedReducedActionDensity_def,
    movingMetricAction_def]

/-- Agreement on the unordered open interval gives equal square-time actions. -/
theorem _root_.Set.EqOn.regularizedReducedAction_congr_uIoo {T a b : ℝ} {γ δ : ℝ → M}
    (h : EqOn γ δ (uIoo a b)) :
    regularizedReducedAction I g T γ a b = regularizedReducedAction I g T δ a b := by
  simp only [regularizedReducedAction_def]
  exact intervalIntegral.integral_congr_uIoo (h.regularizedReducedActionDensity_eqOn_uIoo)

variable (I g) in
/-- The intrinsic Euler covector for the square-time reduced action, formed from the metric's
actual Levi-Civita acceleration, Ricci tensor and scalar-curvature differential. -/
def regularizedReducedEulerCovector (T : ℝ) (γ : ℝ → M) (s : ℝ) :
    TangentSpace I (γ s) →ₗ[ℝ] ℝ :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(g (T - s ^ 2)).toRiemannianMetric⟩
  (((g (T - s ^ 2)).inner (γ s)).flip
      (acceleration (leviCivitaConnection I M) γ s)).toLinearMap +
    (4 * s) • ((leviCivitaConnection I M).ricciTensor (γ s)).flip (curveVelocity I γ s) -
    (2 * s ^ 2) • (mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s)).toLinearMap

/-- Evaluation of the intrinsic reduced Euler covector. -/
@[simp]
theorem regularizedReducedEulerCovector_apply {T : ℝ} {γ : ℝ → M} (s : ℝ)
    (W : TangentSpace I (γ s)) :
    regularizedReducedEulerCovector I g T γ s W =
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
        inner ℝ W (acceleration (leviCivitaConnection I M) γ s) +
          4 * s * (leviCivitaConnection I M).ricciTensor (γ s) W (curveVelocity I γ s) -
          2 * s ^ 2 * mvfderiv I (g (T - s ^ 2)).scalarCurvature (γ s) W) := by
  rfl

/-- Square-time pullback preserves the metric and scalar-potential regularity along the path. -/
private theorem regularized_family_regularity {u s T : ℝ}
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (T - s ^ 2, F u s))
    (hR : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F u s)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g (T - p.1 ^ 2)).inner p.2)) (s, F u s) ∧
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ 2 * p.1 ^ 2 * (g (T - p.1 ^ 2)).scalarCurvature p.2) (s, F u s) := by
  have htime : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) 1
      (fun p : ℝ × M ↦ (T - p.1 ^ 2, p.2)) :=
    (contMDiff_const.sub (contMDiff_fst.pow 2)).prodMk contMDiff_snd
  exact ⟨hg.comp (s, F u s) (htime (s, F u s)),
    (contMDiffAt_const.mul (contMDiffAt_fst.pow 2)).mul
      (hR.comp (s, F u s) (htime (s, F u s)))⟩

/-- The square-time action density is jointly `C¹` at a variation point. -/
theorem _root_.ContMDiffAt.contDiffAt_regularizedReducedActionDensity {u s T : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (u, s))
    (hg : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (T - s ^ 2, F u s))
    (hR : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F u s)) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ regularizedReducedActionDensity g T (F z.1) z.2)
      (u, s) := by
  obtain ⟨hG, hU⟩ := regularized_family_regularity hg hR
  exact hF.contDiffAt_movingMetricAction_density
    (g := fun t ↦ g (T - t ^ 2))
    (U := fun t x ↦ 2 * t ^ 2 * (g (T - t ^ 2)).scalarCurvature x) hG hU

/-- Lowering the metric's regularity preserves its acceleration pairing; the square-time
potential differential has its expected scalar factor. -/
private theorem regularized_eulerPairing_ofLE (G :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α : ℝ → M) (s : ℝ) (W : TangentSpace I (α s)) (h : ℝ) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(G.ofLE (m := 1) (by norm_num)).toRiemannianMetric⟩;
      inner ℝ W (acceleration (leviCivitaConnection I M) α s) + h -
        mvfderiv I (fun x ↦ 2 * s ^ 2 * G.scalarCurvature x) (α s) W) =
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨G.toRiemannianMetric⟩;
      inner ℝ W (acceleration (leviCivitaConnection I M) α s) + h -
        2 * s ^ 2 * mvfderiv I G.scalarCurvature (α s) W) := by
  have hv : mvfderiv I (fun x ↦ 2 * s ^ 2 * G.scalarCurvature x) (α s) W =
      2 * s ^ 2 * mvfderiv I G.scalarCurvature (α s) W := by
    simpa only [Pi.smul_def, smul_eq_mul, smul_apply] using
      congrFun (congrArg DFunLike.coe
        (TauCeti.mvfderiv_const_smul_field (I := I) (R := ℝ)
          G.scalarCurvature (α s) (2 * s ^ 2))) W
  rw [hv]
  congr 2
  simp only [ContMDiffRiemannianMetric.inner_eq, ContMDiffRiemannianMetric.ofLE_inner]
  -- The installed bundle determines the native connection, including its instance arguments.
  have hconn :
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(G.ofLE (m := 1) (by norm_num)).toRiemannianMetric⟩;
        leviCivitaConnection I M) =
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨G.toRiemannianMetric⟩; leviCivitaConnection I M) := by
    congr! 1
    exact congrArg RiemannianBundle.mk
      (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE G _)
  exact congrArg (fun cov : CovariantDerivative I E (TangentSpace I) ↦
    G.inner (α s) W (acceleration cov α s)) hconn

variable (I g) in
/-- The Euler pairing for a time-dependent metric uses the metric's time derivative in
square time, evaluated at the fixed point, test vector and curve velocity. -/
def regularizedReducedMetricEulerPairing (T : ℝ) (γ : ℝ → M) (s : ℝ)
    (W : TangentSpace I (γ s)) : ℝ :=
  let G := g (T - s ^ 2)
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨G.toRiemannianMetric⟩
  G.inner (γ s) W (acceleration (leviCivitaConnection I M) γ s) +
    deriv (fun r ↦ (g (T - r ^ 2)).inner (γ s) W (curveVelocity I γ s)) s -
    2 * s ^ 2 * mvfderiv I G.scalarCurvature (γ s) W

/-- Evaluation of the square-time Euler pairing. -/
theorem regularizedReducedMetricEulerPairing_apply (T : ℝ) (γ : ℝ → M) (s : ℝ)
    (W : TangentSpace I (γ s)) :
    regularizedReducedMetricEulerPairing I g T γ s W =
      (let G := g (T - s ^ 2)
       letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨G.toRiemannianMetric⟩
       G.inner (γ s) W (acceleration (leviCivitaConnection I M) γ s) +
         deriv (fun r ↦ (g (T - r ^ 2)).inner (γ s) W (curveVelocity I γ s)) s -
         2 * s ^ 2 * mvfderiv I G.scalarCurvature (γ s) W) := by
  rfl

/-- The square-time Euler pairing is additive when both time pairings are differentiable. -/
theorem regularizedReducedMetricEulerPairing_add (T : ℝ) (γ : ℝ → M) (s : ℝ)
    (V W : TangentSpace I (γ s))
    (hV : DifferentiableAt ℝ (fun r ↦ (g (T - r ^ 2)).inner (γ s) V (curveVelocity I γ s)) s)
    (hW : DifferentiableAt ℝ (fun r ↦ (g (T - r ^ 2)).inner (γ s) W (curveVelocity I γ s)) s) :
    regularizedReducedMetricEulerPairing I g T γ s (V + W) =
      regularizedReducedMetricEulerPairing I g T γ s V +
        regularizedReducedMetricEulerPairing I g T γ s W := by
  have hd : deriv (fun r ↦ (g (T - r ^ 2)).inner (γ s) V (curveVelocity I γ s) +
      (g (T - r ^ 2)).inner (γ s) W (curveVelocity I γ s)) s = _ :=
    (hV.hasDerivAt.add hW.hasDerivAt).deriv
  simp only [regularizedReducedMetricEulerPairing_apply, map_add, add_apply, hd]
  ring

/-- Evaluation of the square-time Euler pairing is homogeneous in the test vector. -/
theorem regularizedReducedMetricEulerPairing_smul (T : ℝ) (γ : ℝ → M) (s c : ℝ)
    (W : TangentSpace I (γ s)) :
    regularizedReducedMetricEulerPairing I g T γ s (c • W) =
      c * regularizedReducedMetricEulerPairing I g T γ s W := by
  simp only [regularizedReducedMetricEulerPairing_apply, map_smul, smul_apply, smul_eq_mul,
    deriv_const_mul_field]
  ring

/-- The contracted forward Ricci derivative pulls back under square time with coefficient
`4s`, at the fixed point and tangent vectors. -/
theorem _root_.TangentSpace.hasDerivAt_inner_comp_squareTime {T s : ℝ} {x : M}
    (V W : TangentSpace I x)
    (hflow : HasDerivAt (fun r ↦ (g r).inner x V W)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x V W)) (T - s ^ 2)) :
    HasDerivAt (fun r ↦ (g (T - r ^ 2)).inner x V W)
      (4 * s * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor x V W)) s := by
  apply (hflow.comp s ((hasDerivAt_pow 2 s).const_sub T)).congr_deriv
  ring

/-- The metric Euler pairing agrees with the intrinsic Ricci covector when the forward
Ricci equation holds for the test vector and the central velocity at the point. -/
theorem regularizedReducedMetricEulerPairing_eq_regularizedReducedEulerCovector
    {T s : ℝ} {γ : ℝ → M}
    (W : TangentSpace I (γ s))
    (hflow : HasDerivAt (fun r ↦ (g r).inner (γ s) W (curveVelocity I γ s))
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
        (leviCivitaConnection I M).ricciTensor (γ s) W (curveVelocity I γ s))) (T - s ^ 2)) :
    regularizedReducedMetricEulerPairing I g T γ s W =
      regularizedReducedEulerCovector I g T γ s W := by
  simp only [regularizedReducedMetricEulerPairing_apply, regularizedReducedEulerCovector_apply,
    (W.hasDerivAt_inner_comp_squareTime (curveVelocity I γ s) hflow).deriv,
    ContMDiffRiemannianMetric.inner_eq]

/-- The square-time metric, potential and time derivative satisfy the moving-action hypotheses. -/
private theorem regularized_movingMetric_hypotheses {a b T : ℝ}
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s)) :
    let G := fun s ↦ (g (T - s ^ 2)).ofLE (m := 1) (by norm_num)
    let U := fun (s : ℝ) (x : M) ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x
    (∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((G p.1).inner p.2)) (s, F 0 s)) ∧
    (∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (fun p : ℝ × M ↦ U p.1 p.2) (s, F 0 s)) ∧
    (∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (G r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (deriv (fun r ↦ (G r).inner (F 0 s) (variationField I F s)
          (curveVelocity I (F 0) s)) s) s) := by
  dsimp only
  have hreg := fun s hs ↦ regularized_family_regularity (hg s hs) (hR s hs)
  have hG (s : ℝ) (hs : s ∈ uIcc a b) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 (((g (T - p.1 ^ 2)).ofLE (m := 1) (by norm_num)).inner p.2)) (s, F 0 s) := by
    simpa only [ContMDiffRiemannianMetric.ofLE_inner] using (hreg s hs).1
  exact ⟨hG, fun s hs ↦ (hreg s hs).2, fun s hs ↦
    (differentiableAt_movingMetric_timePairing (hG s hs) (hF s hs)).hasDerivAt⟩

/-- The moving-action interior term for square time is the metric Euler pairing. -/
private theorem regularized_movingMetric_eulerPairing_eq {T : ℝ} (s : ℝ) :
    let G := g (T - s ^ 2)
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(G.ofLE (m := 1) (by norm_num)).toRiemannianMetric⟩
     inner ℝ (variationField I F s) (acceleration (leviCivitaConnection I M) (F 0) s) +
       deriv (fun r ↦ ((g (T - r ^ 2)).ofLE (m := 1) (by norm_num)).inner
         (F 0 s) (variationField I F s) (curveVelocity I (F 0) s)) s -
       mvfderiv I (fun x ↦ 2 * s ^ 2 * G.scalarCurvature x) (F 0 s) (variationField I F s)) =
      regularizedReducedMetricEulerPairing I g T (F 0) s (variationField I F s) := by
  simpa only [ContMDiffRiemannianMetric.ofLE_inner, regularizedReducedMetricEulerPairing_apply,
    ContMDiffRiemannianMetric.inner_eq] using
    regularized_eulerPairing_ofLE (g (T - s ^ 2)) (F 0) s (variationField I F s)
      (deriv (fun r ↦ (g (T - r ^ 2)).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s)) s)

/-- First variation of the regularized action with endpoint momenta and the actual
square-time metric derivative in the interior pairing. -/
theorem hasDerivAt_regularizedReducedAction_metricPairing {a b T : ℝ}
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s)) :
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b)
      ((g (T - b ^ 2)).inner (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ s in a..b,
          regularizedReducedMetricEulerPairing I g T (F 0) s (variationField I F s)) 0 := by
  obtain ⟨hG, hU, hD⟩ := regularized_movingMetric_hypotheses hF hg hR
  have hd := hasDerivAt_movingMetricAction
    (g := fun s ↦ (g (T - s ^ 2)).ofLE (m := 1) (by norm_num))
    (U := fun s x ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x) hF hG hU hD
  simp only [movingMetricAction_ofLE, ← regularizedReducedAction_eq_movingMetricAction,
    ContMDiffRiemannianMetric.ofLE_inner] at hd
  refine hd.congr_deriv ?_
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simpa only [ContMDiffRiemannianMetric.ofLE_inner] using
      regularized_movingMetric_eulerPairing_eq (T := T) (g := g) (F := F) s

/-- The metric Euler pairing with a variation field is continuous along the central slice. -/
theorem continuousOn_regularizedReducedMetricEulerPairing_variationField {a b T : ℝ}
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s)) :
    ContinuousOn (fun s ↦
      regularizedReducedMetricEulerPairing I g T (F 0) s (variationField I F s)) (uIcc a b) := by
  obtain ⟨hG, hU, hD⟩ := regularized_movingMetric_hypotheses hF hg hR
  exact (continuousOn_movingMetricAction_eulerPairing
    (g := fun s ↦ (g (T - s ^ 2)).ofLE (m := 1) (by norm_num))
    (U := fun s x ↦ 2 * s ^ 2 * (g (T - s ^ 2)).scalarCurvature x) hF hG hU hD).congr
      fun s _ ↦ (regularized_movingMetric_eulerPairing_eq s).symm

/-- The first variation of the regularized reduced action, with both endpoint momenta,
under the actual forward Ricci equation contracted with the variation field and velocity. -/
theorem hasDerivAt_regularizedReducedAction {a b T : ℝ}
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b)
      ((g (T - b ^ 2)).inner (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ s in a..b,
          regularizedReducedEulerCovector I g T (F 0) s (variationField I F s)) 0 := by
  refine (hasDerivAt_regularizedReducedAction_metricPairing hF hg hR).congr_deriv ?_
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦
    regularizedReducedMetricEulerPairing_eq_regularizedReducedEulerCovector _ (hflow s hs)

/-- The intrinsic reduced Euler pairing with a variation field is continuous along the
central slice under the contracted Ricci identity. -/
theorem continuousOn_regularizedReducedEulerCovector_variationField {a b T : ℝ}
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    ContinuousOn (fun s ↦
      regularizedReducedEulerCovector I g T (F 0) s (variationField I F s)) (uIcc a b) := by
  exact (continuousOn_regularizedReducedMetricEulerPairing_variationField hF hg hR).congr fun s hs ↦
    (regularizedReducedMetricEulerPairing_eq_regularizedReducedEulerCovector _ (hflow s hs)).symm

/-- Square-time substitution identifies the backward action of `α ∘ sqrt` on `a²..b²`
with the regularized action of `α` on `a..b`, allowing `a = 0`. -/
theorem backwardReducedAction_comp_sqrt {α : ℝ → M} {a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hα : ∀ s ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I α s) :
    backwardReducedAction I g T (α ∘ Real.sqrt) (a ^ 2) (b ^ 2) =
      regularizedReducedAction I g T α a b := by
  let L : ℝ → ℝ := backwardReducedActionDensity g T (α ∘ Real.sqrt)
  have hpow : ContinuousOn (fun s : ℝ ↦ s ^ 2) (uIcc a b) :=
    continuousOn_pow 2
  have hderiv : ∀ s ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    intro s _
    simpa using hasDerivAt_pow 2 s
  have hnonneg : ∀ s ∈ Ioo (min a b) (max a b), 0 ≤ 2 * s := by
    intro s hs
    have hspos : 0 < s := ha.trans_lt (by simpa [min_eq_left hab] using hs.1)
    exact mul_nonneg (by norm_num) hspos.le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := a) (b := b) (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := L)
    hpow hderiv hnonneg
  rw [backwardReducedAction_def, ← hsub]
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro s hs
  have hspos : 0 < s := ha.trans_lt hs.1
  have hsqrt : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hspos.le
  have hα' : MDifferentiableAt 𝓘(ℝ, ℝ) I α (Real.sqrt (s ^ 2)) := by
    simpa only [hsqrt] using hα s hs
  have hvel : curveVelocity I (α ∘ Real.sqrt) (s ^ 2) =
      (1 / (2 * s)) • curveVelocity I α s := by
    have h := curveVelocity_comp
      (Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hspos))) hα'
    -- Function composition and the square-time point are hidden by the native chain rule.
    change curveVelocity I (α ∘ Real.sqrt) (s ^ 2) =
      (1 / (2 * Real.sqrt (s ^ 2))) • curveVelocity I α (Real.sqrt (s ^ 2)) at h
    rw [hsqrt] at h
    exact h
  dsimp only [L, Function.comp_apply]
  rw [backwardReducedActionDensity_def, regularizedReducedActionDensity_def, Function.comp_apply,
    hsqrt, hvel]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [ne_of_gt hspos]
  ring

/-- Joint `C¹` regularity along the central slice gives the square-time action identity for
all nearby variations, including initial square time zero. -/
theorem eventuallyEq_backwardReducedAction_comp_sqrt {a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s)) :
    (fun u ↦ backwardReducedAction I g T (F u ∘ Real.sqrt) (a ^ 2) (b ^ 2)) =ᶠ[𝓝 0]
      fun u ↦ regularizedReducedAction I g T (F u) a b := by
  filter_upwards [TauCeti.eventually_mdifferentiableAt_slice isCompact_uIcc hF] with u hu
  exact backwardReducedAction_comp_sqrt ha hab fun s hs ↦ hu s (by
    rw [uIcc_of_le hab]
    exact ⟨hs.1.le, hs.2.le⟩)

/-- For a fixed-endpoint variation the metric Euler pairing gives the first variation
without the endpoint momenta. -/
theorem IsFixedEndpointVariation.hasDerivAt_regularizedReducedAction_metricPairing {a b T : ℝ}
    (hF : IsFixedEndpointVariation I 2 F a b)
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s)) :
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b)
      (-∫ s in a..b,
        regularizedReducedMetricEulerPairing I g T (F 0) s (variationField I F s)) 0 := by
  refine (TauCeti.Manifold.hasDerivAt_regularizedReducedAction_metricPairing
    hF.contMDiffAt hg hR).congr_deriv ?_
  rw [hF.variationField_left_eq_zero, hF.variationField_right_eq_zero]
  simp only [map_zero, zero_apply, sub_self, zero_sub]

/-- For a fixed-endpoint variation, both momentum terms vanish in the reduced first variation. -/
theorem IsFixedEndpointVariation.hasDerivAt_regularizedReducedAction {a b T : ℝ}
    (hF : IsFixedEndpointVariation I 2 F a b)
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    HasDerivAt (fun u ↦ regularizedReducedAction I g T (F u) a b)
      (-∫ s in a..b,
          regularizedReducedEulerCovector I g T (F 0) s (variationField I F s)) 0 := by
  refine (TauCeti.Manifold.hasDerivAt_regularizedReducedAction
    hF.contMDiffAt hg hR hflow).congr_deriv ?_
  rw [hF.variationField_left_eq_zero, hF.variationField_right_eq_zero]
  simp only [map_zero, zero_apply, sub_self, zero_sub]

/-- At a local minimum of the regularized action along a fixed-endpoint variation,
the integral of the reduced Euler–Lagrange pairing with its variation field vanishes. -/
theorem IsFixedEndpointVariation.integral_eq_zero_of_isLocalMin_regularizedReducedAction {a b T : ℝ}
    (hF : IsFixedEndpointVariation I 2 F a b)
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2))
    (hmin : IsLocalMin (fun u ↦ regularizedReducedAction I g T (F u) a b) 0) :
    (∫ s in a..b,
      regularizedReducedEulerCovector I g T (F 0) s (variationField I F s)) = 0 := by
  exact neg_eq_zero.mp (hmin.hasDerivAt_eq_zero
    (IsFixedEndpointVariation.hasDerivAt_regularizedReducedAction hF hg hR hflow))

/-- The backward action of the square-time reparametrized variation has the same intrinsic
first variation, including both endpoint momenta. This permits initial square time zero. -/
theorem hasDerivAt_backwardReducedAction_comp_sqrt {a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hF : ∀ s ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, s))
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2)) :
    HasDerivAt (fun u ↦ backwardReducedAction I g T (F u ∘ Real.sqrt) (a ^ 2) (b ^ 2))
      ((g (T - b ^ 2)).inner (F 0 b) (variationField I F b) (curveVelocity I (F 0) b) -
        (g (T - a ^ 2)).inner (F 0 a) (variationField I F a) (curveVelocity I (F 0) a) -
        ∫ s in a..b,
          regularizedReducedEulerCovector I g T (F 0) s (variationField I F s)) 0 := by
  apply (hasDerivAt_regularizedReducedAction hF hg hR hflow).congr_of_eventuallyEq
  exact eventuallyEq_backwardReducedAction_comp_sqrt ha hab
    (fun s hs ↦ (hF s hs).of_le (by norm_num))

/-- At a local minimum of the backward action of `F u ∘ sqrt`, the intrinsic reduced
Euler–Lagrange pairing integrates to zero against the supplied fixed-endpoint variation. -/
theorem IsFixedEndpointVariation.integral_eq_zero_of_isLocalMin_backwardReducedAction_comp_sqrt
    {a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hF : IsFixedEndpointVariation I 2 F a b)
    (hg : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (T - s ^ 2, F 0 s))
    (hR : ∀ s ∈ uIcc a b,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (T - s ^ 2, F 0 s))
    (hflow : ∀ s ∈ uIcc a b,
      HasDerivAt (fun r ↦ (g r).inner (F 0 s) (variationField I F s)
        (curveVelocity I (F 0) s))
        (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g (T - s ^ 2)).toRiemannianMetric⟩;
          (leviCivitaConnection I M).ricciTensor (F 0 s) (variationField I F s)
            (curveVelocity I (F 0) s))) (T - s ^ 2))
    (hmin : IsLocalMin (fun u ↦ backwardReducedAction I g T (F u ∘ Real.sqrt) (a ^ 2) (b ^ 2)) 0) :
    (∫ s in a..b,
      regularizedReducedEulerCovector I g T (F 0) s (variationField I F s)) = 0 := by
  apply hF.integral_eq_zero_of_isLocalMin_regularizedReducedAction hg hR hflow
  apply hmin.congr
  exact eventuallyEq_backwardReducedAction_comp_sqrt ha hab
    (fun s hs ↦ (hF.contMDiffAt s hs).of_le (by norm_num))

end TauCeti.Manifold
