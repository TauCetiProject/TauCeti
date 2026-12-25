/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.NormDet
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic

/-!
# Rauch and Jacobian comparison for the Riemannian exponential map

Let `v ∈ T_p M` lie in the natural domain of the Riemannian exponential map `exp_p`. Along the
radial geodesic `γ(t) = exp_p (t • v)`, the field `t ↦ d(exp_p)_{t • v} (t • w)` is the Jacobi
field with initial value `0` and initial covariant derivative `w`. When `w` is perpendicular to
`v`, Rauch comparison along `γ` bounds `‖d(exp_p)_v w‖` from below by
`curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖` whenever every radial plane along `γ` has sectional curvature
at most `κ` and `‖v‖ < π / √κ` (when `κ > 0`).

Combining this angular bound with Gauss's lemma yields two geometric consequences on `expDomain`
without any completeness or global curvature hypothesis:

1. **Nonsingularity before the model conjugate radius:** `d(exp_p)_v` is injective, so `exp_p` is a
   smooth local diffeomorphism at `v`. When `exp_p` is injective on an open tangent ball
   `ball 0 r ⊆ expDomain` with `r ≤ π / √κ` (for `κ > 0`), that ball is a normal domain.
2. **Exponential Jacobian comparison:** splitting `T_p M` into `ℝ ∙ v` and `(ℝ ∙ v)ᗮ`, Gauss's
   lemma makes `d(exp_p)_v` preserve radial length and radial-angular orthogonality, so the
   geometric Jacobian `normDet` of `d(exp_p)_v` is bounded below by
   `curvatureSine (κ * ‖v‖ ^ 2) 1 ^ (finrank ℝ E - 1)` (equivalently
   `(curvatureSine κ ‖v‖ / ‖v‖) ^ (finrank ℝ E - 1)` when `v ≠ 0`).

## Main results

* `TauCeti.Manifold.curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp`,
  `TauCeti.Manifold.curvatureSine_div_norm_mul_norm_le_norm_mfderiv_riemannianExp`: angular Rauch
  lower bounds on `‖d(exp_p)_v w‖` for `⟪w, v⟫ = 0`.
* `TauCeti.Manifold.injective_mfderiv_riemannianExp_of_sectionalCurvature_le`,
  `TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le`: nonsingularity and
  local invertibility of `exp_p` under a radial upper sectional curvature bound.
* `TauCeti.Manifold.isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos`: for
  nonpositive sectional curvature, `exp_p` is a local diffeomorphism on its whole natural domain
  (the nonsingularity step in the Cartan–Hadamard theorem).
* `TauCeti.Manifold.isNormalDomain_ball_of_sectionalCurvature_le`: an injective tangent ball of
  radius `r ≤ π / √κ` (when `κ > 0`) under radial sectional curvature `≤ κ` is a normal domain.
* `TauCeti.Manifold.curvatureSine_pow_le_normDet_mfderiv_riemannianExp`,
  `TauCeti.Manifold.curvatureSine_div_norm_pow_le_normDet_mfderiv_riemannianExp`: lower bounds on
  the Jacobian `normDet` of `d(exp_p)_v`.

## References

* K.-K. Kwong, *Quantitative comparison theorems in Riemannian and Kähler geometry*, Theorem 10(2).
* J.-H. Eschenburg, *Comparison Theorems in Riemannian Geometry*, §3.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 10–11.
-/

public section

open Bundle CovariantDerivative Real Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {v : TangentSpace I p} {κ r : ℝ}

/-! ### Angular Rauch lower bound for the exponential differential -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Translate the radius bound `0 < κ → ‖v‖ < π / √κ` into the rescaled parameter bound
`0 < κ * ‖v‖ ^ 2 → 1 < π / √(κ * ‖v‖ ^ 2)` on `[0, 1]`. -/
private theorem one_lt_pi_div_sqrt_mul_norm_sq (hbound : 0 < κ → ‖v‖ < π / √κ)
    (hpos : 0 < κ * ‖v‖ ^ 2) :
    (1 : ℝ) < π / √(κ * ‖v‖ ^ 2) := by
  have hv2 : 0 < ‖v‖ ^ 2 := by
    by_contra hle
    have h0 : ‖v‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hv : 0 < ‖v‖ := (norm_nonneg v).lt_of_ne' fun h0 ↦ by simp [h0] at hv2
  have hκ : 0 < κ := pos_of_mul_pos_left hpos hv2.le
  rw [Real.sqrt_mul hκ.le, Real.sqrt_sq hv.le,
    one_lt_div (mul_pos (Real.sqrt_pos.2 hκ) hv), mul_comm]
  exact (lt_div_iff₀ (Real.sqrt_pos.2 hκ)).mp (hbound hκ)

/-- **Angular Rauch lower bound for `d(exp_p)_v`**, at arbitrary initial velocity `v ∈ expDomain`
(including `v = 0`). If every plane containing the radial velocity along `(0, 1)` has sectional
curvature at most `κ`, `‖v‖ < π / √κ` when `κ > 0`, and `⟪w, v⟫ = 0`, then
`curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖ ≤ ‖d(exp_p)_v w‖`. -/
theorem curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp
    (hv : v ∈ expDomain I M p)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ
        ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ)
    (hbound : 0 < κ → ‖v‖ < π / √κ)
    (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
    curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  have hsub : Icc (0 : ℝ) 1 ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval (mem_expDomain_iff.1 hv)
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp (I := I) p v w
  have hvel0 : curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
      (geodesicInterval I M p v) 0 = v := by
    rw [curveVelocityWithin_of_mem_nhds
        (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval),
      curveVelocity_riemannianExp_smul_zero]
  have hK' : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ ![u, curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
        (geodesicInterval I M p v) t] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        (riemannianExp I M p (t • v)) u
        (curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
          (geodesicInterval I M p v) t) ≤ κ := by
    intro t ht
    have ht_mem : t ∈ geodesicInterval I M p v := hsub (Ioo_subset_Icc_self ht)
    have hvelt : curveVelocityWithin I (fun t : ℝ ↦ riemannianExp I M p (t • v))
        (geodesicInterval I M p v) t =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v := by
      rw [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht_mem),
        curveVelocity_riemannianExp_smul (mem_geodesicInterval_iff_smul_mem_expDomain.mp ht_mem)]
    rw [hvelt]
    exact hK t ht
  have hrauch := hJ.curvatureSine_mul_norm_alongCurveWithin_le_norm_of_sectionalCurvature_le
    zero_le_one hsub
    (by rw [zero_smul ℝ w]; exact (mfderiv 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p) (0 • v)).map_zero)
    (by rw [alongCurveWithin_mfderiv_riemannianExp_zero, hvel0, zero_smul, riemannianExp_zero];
        exact hw)
    hK'
    (by
      rw [hvel0, zero_smul, riemannianExp_zero, sub_zero]
      exact one_lt_pi_div_sqrt_mul_norm_sq hbound)
  -- At time `0`, `exp_p (0 • v) = p` transports the fibre metric back to `TangentSpace I p`.
  rw [alongCurveWithin_mfderiv_riemannianExp_zero, hvel0, sub_zero, zero_smul,
    riemannianExp_zero, one_smul, one_smul] at hrauch
  exact hrauch

/-- **Angular Rauch lower bound for `d(exp_p)_v`**, quotient form for `v ≠ 0`:
`(curvatureSine κ ‖v‖ / ‖v‖) * ‖w‖ ≤ ‖d(exp_p)_v w‖` for `⟪w, v⟫ = 0`. -/
theorem curvatureSine_div_norm_mul_norm_le_norm_mfderiv_riemannianExp
    (hv : v ∈ expDomain I M p) (hv0 : v ≠ 0)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ
        ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ)
    (hbound : 0 < κ → ‖v‖ < π / √κ)
    (w : TangentSpace I p) (hw : ⟪w, v⟫_ℝ = 0) :
    curvatureSine κ ‖v‖ / ‖v‖ * ‖w‖ ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ := by
  rw [← curvatureSine_mul_sq_one κ (norm_ne_zero_iff.mpr hv0)]
  exact curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp hv hK hbound w hw

/-! ### Nonsingularity, local diffeomorphism, and normal-ball criterion -/

/-- **Nonsingularity of `exp_p` before the model conjugate radius.** Under radial sectional
curvature at most `κ` along `(0, 1)` and `‖v‖ < π / √κ` (when `κ > 0`), the differential
`d(exp_p)_v` is injective. -/
theorem injective_mfderiv_riemannianExp_of_sectionalCurvature_le
    (hv : v ∈ expDomain I M p)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ
        ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ)
    (hbound : 0 < κ → ‖v‖ < π / √κ) :
    Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v) := by
  let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  -- Read `T_v (T_p M)` as `T_p M` so linearity and inner products use the tangent fibre at `p`.
  change Function.Injective L
  refine (injective_iff_map_eq_zero L).2 fun w hw ↦ ?_
  have horth : ⟪w, v⟫_ℝ = 0 := by
    rw [real_inner_comm, ← inner_mfderiv_riemannianExp_radial hv]
    -- Re-express `mfderiv ... v` as `L` across the definitional domain `T_v (T_p M) = T_p M`.
    change ⟪L v, L w⟫_ℝ = 0
    rw [hw, inner_zero_right]
  have hle : curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖ ≤ 0 := by
    have hr := curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp hv hK hbound w horth
    -- Re-express `mfderiv ... v w` as `L w` so `hw : L w = 0` applies.
    change curvatureSine (κ * ‖v‖ ^ 2) 1 * ‖w‖ ≤ ‖L w‖ at hr
    simpa [hw] using hr
  have hc : 0 < curvatureSine (κ * ‖v‖ ^ 2) 1 :=
    curvatureSine_mul_sq_one_pos (norm_nonneg v) hbound
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hc)

/-- Under radial sectional curvature at most `κ` along `(0, 1)` and `‖v‖ < π / √κ` (when `κ > 0`),
`exp_p` is a smooth local diffeomorphism at `v`. -/
theorem isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le
    (hv : v ∈ expDomain I M p)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ
        ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ)
    (hbound : 0 < κ → ‖v‖ < π / √κ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v :=
  isLocalDiffeomorphAt_of_injective_mfderiv (contMDiffOn_riemannianExp (I := I) p)
    (isOpen_expDomain (I := I) p) hv BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_riemannianExp_of_sectionalCurvature_le hv hK hbound)
    (TauCeti.finrank_tangentSpace p)

/-- **Normal-ball criterion under an upper sectional curvature bound.** Let `0 < r`, with
`r ≤ π / √κ` when `κ > 0`. If `Metric.ball 0 r ⊆ expDomain I M p`, `exp_p` is injective on
`Metric.ball 0 r`, and radial planes along every ray in `Metric.ball 0 r` have sectional curvature
at most `κ`, then `Metric.ball 0 r` is a normal domain at `p`. Notice `r = π / √κ` is included
because every vector in the open ball satisfies `‖v‖ < r ≤ π / √κ`. -/
theorem isNormalDomain_ball_of_sectionalCurvature_le
    (hr : 0 < r) (hbound : 0 < κ → r ≤ π / √κ)
    (hsub : Metric.ball (0 : TangentSpace I p) r ⊆ expDomain I M p)
    (hinj : InjOn (riemannianExp I M p) (Metric.ball 0 r))
    (hK : ∀ v ∈ Metric.ball (0 : TangentSpace I p) r, ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
        LinearIndependent ℝ
          ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • v)) u
            (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ) :
    IsNormalDomain I M p (Metric.ball 0 r) where
  isOpen := Metric.isOpen_ball
  zero_mem := Metric.mem_ball_self hr
  starConvex := (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr)
  subset_expDomain := hsub
  injOn := hinj
  isLocalDiffeomorphOn w := isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le
    (hsub w.property) (hK w.val w.property) fun hκ ↦ (mem_ball_zero_iff.mp w.property).trans_le
        (hbound hκ)

/-! ### Exponential Jacobian comparison -/

/-- **Exponential Jacobian comparison** (at arbitrary `v ∈ expDomain`, including `v = 0`): under
radial sectional curvature at most `κ` along `(0, 1)` and `‖v‖ < π / √κ` (when `κ > 0`),
`curvatureSine (κ * ‖v‖ ^ 2) 1 ^ (finrank ℝ E - 1) ≤ (d(exp_p)_v).normDet`. -/
theorem curvatureSine_pow_le_normDet_mfderiv_riemannianExp
    (hv : v ∈ expDomain I M p)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ
        ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ)
    (hbound : 0 < κ → ‖v‖ < π / √κ) :
    curvatureSine (κ * ‖v‖ ^ 2) 1 ^ (Module.finrank ℝ E - 1) ≤
      LinearMap.normDet (U := TangentSpace I p)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).toLinearMap := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [normDet_mfderiv_riemannianExp_zero]
  · have hdim : Module.finrank ℝ (ℝ ∙ v)ᗮ = Module.finrank ℝ E - 1 :=
      (Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hv0).trans
        (by rw [TauCeti.finrank_tangentSpace])
    rw [normDet_mfderiv_riemannianExp_eq_orthogonal hv hv0, ← hdim]
    let L : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
    refine (L.toLinearMap ∘ₗ (ℝ ∙ v)ᗮ.subtype).pow_finrank_le_normDet_of_mul_norm_le
      (curvatureSine_mul_sq_one_pos (norm_nonneg v) hbound).le fun w ↦ ?_
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
      ← Submodule.norm_coe]
    exact curvatureSine_mul_norm_le_norm_mfderiv_riemannianExp hv hK hbound w.val
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property)

/-- **Exponential Jacobian comparison**, quotient form for `v ≠ 0`:
`(curvatureSine κ ‖v‖ / ‖v‖) ^ (finrank ℝ E - 1) ≤ (d(exp_p)_v).normDet`. -/
theorem curvatureSine_div_norm_pow_le_normDet_mfderiv_riemannianExp
    (hv : v ∈ expDomain I M p) (hv0 : v ≠ 0)
    (hK : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : TangentSpace I (riemannianExp I M p (t • v)),
      LinearIndependent ℝ
        ![u, mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • v)) u
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) v) ≤ κ)
    (hbound : 0 < κ → ‖v‖ < π / √κ) :
    (curvatureSine κ ‖v‖ / ‖v‖) ^ (Module.finrank ℝ E - 1) ≤
      LinearMap.normDet (U := TangentSpace I p)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).toLinearMap := by
  rw [← curvatureSine_mul_sq_one κ (norm_ne_zero_iff.mpr hv0)]
  exact curvatureSine_pow_le_normDet_mfderiv_riemannianExp hv hK hbound

/-- On a manifold of nonpositive sectional curvature, the exponential map is a smooth local
diffeomorphism on its natural domain. This is the case `κ = 0` of
`TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le`, whose curvature
bound is only needed along the radial segment and whose length bound is only imposed for `κ > 0`;
neither completeness nor a dimension bound is assumed, and no global injectivity or covering
conclusion is asserted. -/
theorem isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos
    (hK : ∀ x : M, ∀ u w : TangentSpace I x, LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u w ≤ 0) (p : M) :
    IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)
      (expDomain I M p) :=
  fun v ↦ isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_le (κ := 0) v.property
    (fun t _ _ hu ↦ hK (riemannianExp I M p (t • v.val)) _ _ hu) fun h ↦ (lt_irrefl 0 h).elim

end TauCeti.Manifold
