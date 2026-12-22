/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Velocity.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path

/-!
# One-forms on the velocity field of a diffeotopy

Let `φ_t`, `t ∈ [0, 1]`, be a smooth diffeotopy of `M`, with motion `Φ (x, t) = φ_t x` on the
cylinder `M × [0, 1]` and velocity field `X_t` (`TauCeti.Diffeotopy.velocity`). A one-form `θ` on
`M`, evaluated on the velocity along the trajectory of a point `x`, is the function of time

`u ↦ θ(X_u (φ_u x)) = θ(∂ₜ φ_u x)`.

On the cylinder this is the pullback `Φ^* θ` on the unit time vector `∂ₜ` at `(x, u)`
(`TauCeti.Diffeotopy.mpullback_cylinderMap_apply_unitTime`). For a smooth `θ` it is
continuous at interior times (`TauCeti.Diffeotopy.continuousAt_apply_velocity`) and interval
integrable over `[0, 1]` (`TauCeti.Diffeotopy.intervalIntegrable_apply_velocity`), being an
integrand of the homotopy operator of `Φ^* θ`. Such time integrals are the primitives of the
pullbacks `φ_t^* θ` along a Hamiltonian isotopy.

## Main results

* `TauCeti.Diffeotopy.isSmoothForm_mpullback_cylinderMap`: the pullback of a smooth form along the
  motion is smooth.
* `TauCeti.Diffeotopy.mpullback_cylinderMap_apply_unitTime`: `(Φ^* θ)(∂ₜ) = θ(X_u (φ_u x))`.
* `TauCeti.Diffeotopy.continuousAt_apply_velocity`: `u ↦ θ(X_u (φ_u x))` is continuous at interior
  times.
* `TauCeti.Diffeotopy.intervalIntegrable_apply_velocity`: `u ↦ θ(X_u (φ_u x))` is interval
  integrable on `[0, 1]`.
* `TauCeti.Diffeotopy.hasDerivAt_of_eq_add_integral`: a function of time
  `c + ∫₀ᵘ (θ(X_v (φ_v x)) - F (x, v)) dv` has the derivative `θ(X_t (φ_t x)) - F (x, t)` at
  interior times.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] (Φ : Diffeotopy J ∞ M)

/-- The pullback of a smooth form along the motion `(x, t) ↦ φ_t x` of a smooth diffeotopy is a
smooth form on the cylinder `M × [0, 1]`. -/
theorem isSmoothForm_mpullback_cylinderMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (θ : SmoothForm J M F k) :
    IsSmoothForm (J.prod (𝓡∂ 1)) ∞ (mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ.val) :=
  θ.isSmoothForm.mpullback (Φ.contMDiff_cylinderMap.of_le (by simp))

omit [IsManifold J ∞ M] in
/-- On the unit time vector `∂ₜ` at `(x, u)`, the pullback of a one-form `θ` along the motion
`(x, u) ↦ φ_u x` is `θ` on the velocity `X_u (φ_u x) = ∂ₜ φ_u x` of the trajectory of `x`. -/
theorem mpullback_cylinderMap_apply_unitTime (θ : RoughForm J M ℝ 1) (x : M) (u : ℝ) :
    mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ (x, projIcc 0 1 zero_le_one u)
        ![(((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u))) :
          TangentSpace (J.prod (𝓡∂ 1)) (x, projIcc 0 1 zero_le_one u))] =
      θ (Φ (projIcc 0 1 zero_le_one u, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x))) := by
  rw [mpullback_apply, Diffeotopy.velocity_apply, cylinderMap_apply]
  -- The family `![(0, ∂ₜ)]` has the single vector `(0, ∂ₜ)`.
  refine congrArg _ (funext fun i ↦ ?_)
  rw [Subsingleton.elim i 0]
  exact congrArg _ (Matrix.cons_val_zero _ _)

/-- At an interior time, a smooth one-form `θ` evaluated on the velocity field along the
trajectory of `x` is continuous in time. -/
theorem continuousAt_apply_velocity (θ : SmoothForm J M ℝ 1) (x : M) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun u ↦ θ.val (Φ (projIcc 0 1 zero_le_one u, x))
      (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x)))) t := by
  have hγ : ContMDiffAt 𝓘(ℝ) J 1 (fun u ↦ Φ (projIcc 0 1 zero_le_one u, x)) t :=
    (Φ.contMDiff.of_le (by simp)).contMDiffAt.comp t
      (((contMDiffOn_projIcc t (Ioo_subset_Icc_self ht)).contMDiffAt
        (Icc_mem_nhds ht.1 ht.2)).prodMk contMDiffAt_const)
  refine (continuousAt_apply_curveVelocity ((θ.isSmoothForm.of_le (by simp)).contMDiff _)
    hγ).congr ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  rw [Φ.curveVelocity_projIcc_eq_velocity (by simp) x hu]

/-- A smooth one-form `θ` evaluated on the velocity `X_u (φ_u x) = ∂ₜ φ_u x` along the
trajectory of `x` under a diffeotopy `φ_u` is interval integrable over the times `u ∈ [0, 1]`. -/
theorem intervalIntegrable_apply_velocity (θ : SmoothForm J M ℝ 1) (x : M) :
    IntervalIntegrable (fun u ↦ θ.val (Φ (projIcc 0 1 zero_le_one u, x))
      (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x))))
      MeasureTheory.volume 0 1 := by
  -- This is the integrand of the homotopy operator of `Φ^* θ` on the empty family of spatial
  -- vectors: the vectors `(0 i, 0)`, for `i : Fin 0`, form the empty family.
  have hf : (fun u ↦ θ.val (Φ (projIcc 0 1 zero_le_one u, x))
      (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one u) (Φ (projIcc 0 1 zero_le_one u, x)))) =
      fun u ↦ mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ.val (x, projIcc 0 1 zero_le_one u)
        (Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one u)))
          fun i ↦ (((0 : Fin 0 → E) i : E), (0 : EuclideanSpace ℝ (Fin 1)))) :=
    funext fun u ↦ (Φ.mpullback_cylinderMap_apply_unitTime θ.val x u).symm.trans
      (congrArg (mpullback (J.prod (𝓡∂ 1)) J Φ.cylinderMap θ.val (x, projIcc 0 1 zero_le_one u))
        (congrArg _ (Subsingleton.elim _ _)))
  rw [hf]
  exact intervalIntegrable_homotopyOperator_integrand_apply
    ((Φ.isSmoothForm_mpullback_cylinderMap θ).of_le (by simp)) x 0

/-- The fundamental theorem of calculus for the time integrals of `θ` on the velocity field: a
function of time given by `K u = c + ∫₀ᵘ (θ(X_v (φ_v x)) - F (x, v)) dv` on `[0, 1]` has, at
every interior time `t`, the derivative `θ(X_t (φ_t x)) - F (x, t)`. -/
theorem hasDerivAt_of_eq_add_integral (θ : SmoothForm J M ℝ 1)
    {F : M × unitInterval → ℝ} (hF : Continuous F) (x : M) {K : ℝ → ℝ} {c : ℝ}
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, K u = c +
      ∫ v in (0 : ℝ)..u, (θ.val (Φ (projIcc 0 1 zero_le_one v, x))
          (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one v) (Φ (projIcc 0 1 zero_le_one v, x))) -
        F (x, projIcc 0 1 zero_le_one v)))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt K (θ.val (Φ (projIcc 0 1 zero_le_one t, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one t) (Φ (projIcc 0 1 zero_le_one t, x))) -
      F (x, projIcc 0 1 zero_le_one t)) t := by
  have hFc : Continuous fun v ↦ F (x, projIcc 0 1 zero_le_one v) :=
    hF.comp (continuous_const.prodMk continuous_projIcc)
  have hint : IntervalIntegrable (fun v ↦ θ.val (Φ (projIcc 0 1 zero_le_one v, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one v) (Φ (projIcc 0 1 zero_le_one v, x))) -
      F (x, projIcc 0 1 zero_le_one v)) MeasureTheory.volume 0 t := by
    refine IntervalIntegrable.sub ((Φ.intervalIntegrable_apply_velocity θ x).mono_set ?_)
      (hFc.intervalIntegrable 0 t)
    rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2.le
  have hcont : ContinuousOn (fun v ↦ θ.val (Φ (projIcc 0 1 zero_le_one v, x))
        (fun _ ↦ Φ.velocity (projIcc 0 1 zero_le_one v) (Φ (projIcc 0 1 zero_le_one v, x))) -
      F (x, projIcc 0 1 zero_le_one v)) (Ioo 0 1) := fun v hv ↦
    ((Φ.continuousAt_apply_velocity θ x hv).sub hFc.continuousAt).continuousWithinAt
  -- The fundamental theorem of calculus, on the interior of `[0, 1]` where `K` is the integral.
  refine ((intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((Φ.continuousAt_apply_velocity θ x ht).sub hFc.continuousAt)).const_add
      c).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact hK u (Ioo_subset_Icc_self hu)

end Diffeotopy

end TauCeti
