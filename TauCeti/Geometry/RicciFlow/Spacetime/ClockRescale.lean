/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.Spacetime.Map
import Mathlib.Basic.Real.Pointwise
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Parabolic rescaling of spacetime clocks

Parabolic rescaling of a Ricci flow spacetime by `λ > 0` multiplies the metric by `λ²`, the time
function by `λ²` and the time vector field `∂ₜ` by `λ⁻²`. This file develops its temporal half
over `TauCeti.SpacetimeClock`, where no metric is involved. We parametrize by the time factor
`Q = λ² > 0`: `SpacetimeClock.parabolicRescale` multiplies the time by `Q` and `∂ₜ` by `Q⁻¹`, and
keeps the underlying manifold and its initial slice. The differential of time scales by
`Q`, so its kernel, the spatial tangent space at each point, is unchanged.

Integral curves of `∂ₜ` correspond to integral curves of `Q⁻¹ ∂ₜ` by reparametrizing time by `Q`
(`SpacetimeClock.isMIntegralCurveOn_parabolicRescale_iff`). Hence the survival interval of each
point is multiplied by `Q` (`SpacetimeClock.worldlineInterval_parabolicRescale`) and bad
worldlines are unchanged; neither needs a Hausdorff assumption. In a Hausdorff spacetime
(`[T2Space M]`), the worldline at time `t` of the rescaled clock is the original worldline at time
`Q⁻¹ t` (`SpacetimeClock.worldline_parabolicRescale`), and worldline images and product domains
over a time window `J` correspond to those over `Q⁻¹ J`.

Rescaling by `Q` and then by `Q'` is rescaling by `Q' Q`, and rescaling by `1` does nothing. A map
between two clocks is time- and `∂ₜ`-preserving exactly when it is so between the clocks rescaled
by the same factor, so the automorphism group of a clock is unchanged by rescaling. Rescaling
commutes with restriction to open subsets.

## References

* R. H. Bamler and B. Kleiner, *Uniqueness and stability of Ricci flow through singularities*,
  Definition 5.1.
* B. Kleiner and J. Lott, *Singular Ricci flows I*, Definition 1.2.
-/

public section

open Set Pointwise
open scoped ContDiff Manifold

namespace TauCeti

namespace SpacetimeClock

variable {n n' : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n' + 1)) M']
  [IsManifold (𝓡∂ (n' + 1)) ∞ M']
  (C : SpacetimeClock n M) (C' : SpacetimeClock n' M') {Q Q' : ℝ}

/-- The parabolic rescaling of a spacetime clock by a time factor `Q > 0`: the time function is
multiplied by `Q` and the time vector field `∂ₜ` by `Q⁻¹`. Rescaling a Ricci flow spacetime by
`λ > 0` rescales its clock with `Q = λ²`. -/
noncomputable def parabolicRescale (hQ : 0 < Q) : SpacetimeClock n M where
  time x := Q * C.time x
  timeVector x := Q⁻¹ • C.timeVector x
  contMDiff_time := (contDiff_const.mul contDiff_id).contMDiff.comp C.contMDiff_time
  contMDiff_timeVector := C.contMDiff_timeVector.const_smul_section
  time_nonneg x := mul_nonneg hQ.le (C.time_nonneg x)
  time_eq_zero_iff x := by rw [mul_eq_zero, or_iff_right hQ.ne', C.time_eq_zero_iff]
  mvfderiv_time_timeVector x := by
    have h : mvfderiv (𝓡∂ (n + 1)) (fun y ↦ Q * C.time y) x =
        Q • mvfderiv (𝓡∂ (n + 1)) C.time x :=
      mvfderiv_const_smul (C.contMDiff_time.mdifferentiable (by simp) x) Q
    simp [h, hQ.ne']

variable {C C'} {f : M → M'} {x : M} {t : ℝ} {J : Set ℝ} {S X : Set M} {γ : ℝ → M}

/-- The rescaled time is `Q` times the original time. -/
@[simp]
theorem parabolicRescale_time (hQ : 0 < Q) (x : M) :
    (C.parabolicRescale hQ).time x = Q * C.time x :=
  (rfl)

/-- The rescaled time vector is `Q⁻¹` times the original time vector. -/
@[simp]
theorem parabolicRescale_timeVector (hQ : 0 < Q) (x : M) :
    (C.parabolicRescale hQ).timeVector x = Q⁻¹ • C.timeVector x :=
  (rfl)

variable (C)

/-- The differential of absolute time transforms by the same factor as time. -/
@[simp]
theorem mvfderiv_parabolicRescale_time (hQ : 0 < Q) (x : M) :
    mvfderiv (𝓡∂ (n + 1)) (C.parabolicRescale hQ).time x =
      Q • mvfderiv (𝓡∂ (n + 1)) C.time x :=
  mvfderiv_const_smul (C.contMDiff_time.mdifferentiable (by simp) x) Q

/-- The spatial tangent spaces are invariant under parabolic rescaling. -/
@[simp↓]
theorem ker_mvfderiv_parabolicRescale_time (hQ : 0 < Q) (x : M) :
    LinearMap.ker (mvfderiv (𝓡∂ (n + 1)) (C.parabolicRescale hQ).time x).toLinearMap =
      LinearMap.ker (mvfderiv (𝓡∂ (n + 1)) C.time x).toLinearMap := by
  rw [mvfderiv_parabolicRescale_time]
  exact LinearMap.ker_smul _ Q hQ.ne'

/-- Rescaling by `1` leaves a clock unchanged. -/
@[simp]
theorem parabolicRescale_one : C.parabolicRescale one_pos = C := by
  ext <;> simp

/-- Rescaling by `Q` and then by `Q'` is rescaling by `Q' Q`. -/
@[simp]
theorem parabolicRescale_parabolicRescale (hQ : 0 < Q) (hQ' : 0 < Q') :
    (C.parabolicRescale hQ).parabolicRescale hQ' = C.parabolicRescale (mul_pos hQ' hQ) := by
  ext x
  · simp only [parabolicRescale_time, mul_assoc]
  · simp only [parabolicRescale_timeVector, smul_smul, mul_inv]

/-- Rescaling by `Q⁻¹` undoes rescaling by `Q`. -/
@[simp high]
theorem parabolicRescale_parabolicRescale_inv (hQ : 0 < Q) :
    (C.parabolicRescale hQ).parabolicRescale (inv_pos.2 hQ) = C := by
  ext <;> simp [hQ.ne']

variable {C}

/-! ## Integral curves and worldlines -/

/-- Reparametrizing time by the factor `Q` identifies the integral curves of `∂ₜ` on `s` with
the integral curves of the rescaled time vector field on `Q • s`. -/
theorem isMIntegralCurveOn_parabolicRescale_iff (hQ : 0 < Q) {s : Set ℝ} :
    IsMIntegralCurveOn (fun t ↦ γ (Q⁻¹ * t)) (C.parabolicRescale hQ).timeVector (Q • s) ↔
      IsMIntegralCurveOn γ C.timeVector s := by
  have hs : Q • s = {t | t * Q⁻¹ ∈ s} := by
    ext t
    rw [mem_smul_set_iff_inv_smul_mem₀ hQ.ne', smul_eq_mul, mul_comm]
    exact Iff.rfl
  have hγ : (fun t ↦ γ (Q⁻¹ * t)) = γ ∘ (· * Q⁻¹) := by
    ext t
    rw [Function.comp_apply, mul_comm]
  have hv : (C.parabolicRescale hQ).timeVector = Q⁻¹ • C.timeVector :=
    funext fun x ↦ C.parabolicRescale_timeVector hQ x
  rw [hs, hγ, hv]
  exact isMIntegralCurveOn_comp_mul_ne_zero (inv_ne_zero hQ.ne')

/-- A survival time `t` of `x` gives the survival time `Q t` of `x` for the rescaled clock. -/
private theorem mul_mem_worldlineInterval_parabolicRescale (hQ : 0 < Q)
    (ht : t ∈ C.worldlineInterval x) :
    Q * t ∈ (C.parabolicRescale hQ).worldlineInterval x := by
  obtain ⟨γ, hbase, hγ⟩ := C.mem_worldlineInterval_iff.mp ht
  refine (C.parabolicRescale hQ).mem_worldlineInterval_iff.mpr
    ⟨fun t ↦ γ (Q⁻¹ * t), by simpa [hQ.ne'] using hbase, ?_⟩
  have h := (isMIntegralCurveOn_parabolicRescale_iff hQ).mpr hγ
  simpa only [← image_smul, smul_eq_mul, image_const_mul_uIcc, parabolicRescale_time] using h

/-- A point survives to time `t` for the clock rescaled by `Q` exactly when it survives to
time `Q⁻¹ t` for the original clock. -/
@[simp↓]
theorem mem_worldlineInterval_parabolicRescale_iff (hQ : 0 < Q) :
    t ∈ (C.parabolicRescale hQ).worldlineInterval x ↔ Q⁻¹ * t ∈ C.worldlineInterval x := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · simpa only [parabolicRescale_parabolicRescale_inv] using
      mul_mem_worldlineInterval_parabolicRescale (inv_pos.2 hQ) ht
  · simpa only [mul_inv_cancel_left₀ hQ.ne'] using
      mul_mem_worldlineInterval_parabolicRescale hQ ht

/-- Parabolic rescaling by `Q` multiplies every survival interval by `Q`. -/
@[simp]
theorem worldlineInterval_parabolicRescale (hQ : 0 < Q) (x : M) :
    (C.parabolicRescale hQ).worldlineInterval x = Q • C.worldlineInterval x := by
  ext t
  rw [mem_worldlineInterval_parabolicRescale_iff, mem_smul_set_iff_inv_smul_mem₀ hQ.ne',
    smul_eq_mul]

/-- **Worldlines of a rescaled clock.** The worldline of `x` at time `t` for the clock rescaled
by `Q` is its original worldline at time `Q⁻¹ t`. Outside the survival interval both sides are
the default value `x`. -/
@[simp]
theorem worldline_parabolicRescale [T2Space M] (hQ : 0 < Q) (x : M) (t : ℝ) :
    (C.parabolicRescale hQ).worldline x t = C.worldline x (Q⁻¹ * t) := by
  by_cases ht : Q⁻¹ * t ∈ C.worldlineInterval x
  case neg =>
    rw [C.worldline_of_notMem ht, worldline_of_notMem]
    rwa [mem_worldlineInterval_parabolicRescale_iff]
  have hγ : IsMIntegralCurveOn (fun t ↦ C.worldline x (Q⁻¹ * t))
      (C.parabolicRescale hQ).timeVector ((C.parabolicRescale hQ).worldlineInterval x) := by
    rw [worldlineInterval_parabolicRescale, isMIntegralCurveOn_parabolicRescale_iff]
    exact C.isMIntegralCurveOn_worldline x
  refine ((C.parabolicRescale hQ).eqOn_worldline
    ((C.parabolicRescale hQ).ordConnected_worldlineInterval x)
    ((C.parabolicRescale hQ).time_mem_worldlineInterval x) hγ ?_
    ((mem_worldlineInterval_parabolicRescale_iff hQ).mpr ht)).symm
  rw [parabolicRescale_time, inv_mul_cancel_left₀ hQ.ne', C.worldline_time]

/-- Parabolic rescaling preserves bad worldlines. -/
@[simp]
theorem isBadWorldline_parabolicRescale_iff (hQ : 0 < Q) :
    (C.parabolicRescale hQ).IsBadWorldline x ↔ C.IsBadWorldline x := by
  simp only [isBadWorldline_iff, worldlineInterval_parabolicRescale,
    Real.sInf_smul_of_nonneg hQ.le, smul_pos_iff_of_pos_left hQ]

/-! ## Worldline images and product domains -/

/-- The worldline image of `S` over the time window `J` for the clock rescaled by `Q` is the
original worldline image of `S` over `Q⁻¹ J`. -/
@[simp]
theorem worldlineImage_parabolicRescale [T2Space M] (hQ : 0 < Q) (S : Set M) (J : Set ℝ) :
    (C.parabolicRescale hQ).worldlineImage S J = C.worldlineImage S (Q⁻¹ • J) := by
  ext y
  simp only [mem_worldlineImage_iff, mem_inter_iff, worldline_parabolicRescale]
  constructor
  · rintro ⟨x, hx, t, ⟨htJ, ht⟩, rfl⟩
    exact ⟨x, hx, Q⁻¹ * t, ⟨smul_mem_smul_set htJ,
      (mem_worldlineInterval_parabolicRescale_iff hQ).mp ht⟩, rfl⟩
  · rintro ⟨x, hx, t, ⟨htJ, ht⟩, rfl⟩
    refine ⟨x, hx, Q * t, ⟨?_, ?_⟩, ?_⟩
    · rwa [mem_inv_smul_set_iff₀ hQ.ne', smul_eq_mul] at htJ
    · rwa [mem_worldlineInterval_parabolicRescale_iff, inv_mul_cancel_left₀ hQ.ne']
    · rw [inv_mul_cancel_left₀ hQ.ne']

/-- A product domain over `J` is a product domain over `Q • J` for the clock rescaled by `Q`. -/
theorem IsProductDomain.parabolicRescale [T2Space M] (h : C.IsProductDomain X J) (hQ : 0 < Q) :
    (C.parabolicRescale hQ).IsProductDomain X (Q • J) where
  ordConnected := by
    have hJ : Q • J = (Q⁻¹ * ·) ⁻¹' J := by
      ext t
      rw [mem_smul_set_iff_inv_smul_mem₀ hQ.ne', smul_eq_mul, mem_preimage]
    rw [hJ]
    exact h.ordConnected.preimage_mono (monotone_mul_left_of_nonneg (inv_nonneg.2 hQ.le))
  mapsTo_time _ hx := by
    rw [parabolicRescale_time, ← smul_eq_mul]
    exact smul_mem_smul_set (h.mapsTo_time hx)
  survives _ hx := by
    rw [worldlineInterval_parabolicRescale]
    exact smul_set_mono (h.survives hx)
  worldline_mem := by
    rintro x hx _ ⟨t, ht, rfl⟩
    dsimp only
    rw [smul_eq_mul, worldline_parabolicRescale, inv_mul_cancel_left₀ hQ.ne']
    exact h.worldline_mem hx ht

/-- A set is a product domain over `J` for the clock rescaled by `Q` exactly when it is a
product domain over `Q⁻¹ J` for the original clock. -/
@[simp]
theorem isProductDomain_parabolicRescale_iff [T2Space M] (hQ : 0 < Q) :
    (C.parabolicRescale hQ).IsProductDomain X J ↔ C.IsProductDomain X (Q⁻¹ • J) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [parabolicRescale_parabolicRescale_inv] using h.parabolicRescale (inv_pos.2 hQ)
  · simpa only [smul_inv_smul₀ hQ.ne'] using h.parabolicRescale hQ

/-! ## Maps, automorphisms and restriction -/

/-- A map is time-preserving between two clocks rescaled by the same factor exactly when it is
time-preserving between the original clocks. -/
@[simp]
theorem isTimePreserving_parabolicRescale_iff (hQ : 0 < Q) :
    (C.parabolicRescale hQ).IsTimePreserving (C'.parabolicRescale hQ) f ↔
      C.IsTimePreserving C' f := by
  simp only [isTimePreserving_iff, parabolicRescale_time, mul_right_inj' hQ.ne']

/-- A map is `∂ₜ`-preserving between two clocks rescaled by the same factor exactly when it is
`∂ₜ`-preserving between the original clocks. -/
@[simp]
theorem isTimeVectorPreserving_parabolicRescale_iff (hQ : 0 < Q) :
    (C.parabolicRescale hQ).IsTimeVectorPreserving (C'.parabolicRescale hQ) f ↔
      C.IsTimeVectorPreserving C' f := by
  simp only [isTimeVectorPreserving_iff, parabolicRescale_timeVector, map_smul,
    smul_right_inj (inv_ne_zero hQ.ne')]

variable (C)

/-- Parabolic rescaling does not change the automorphism group of a clock. -/
@[simp]
theorem autSubgroup_parabolicRescale (hQ : 0 < Q) :
    (C.parabolicRescale hQ).autSubgroup = C.autSubgroup := by
  ext Φ
  simp only [mem_autSubgroup_iff, isTimePreserving_parabolicRescale_iff,
    isTimeVectorPreserving_parabolicRescale_iff]

/-- Restricting a rescaled clock to an open subset is rescaling the restricted clock. -/
theorem restrict_parabolicRescale (hQ : 0 < Q) (U : TopologicalSpace.Opens M) :
    (C.parabolicRescale hQ).restrict U = (C.restrict U).parabolicRescale hQ := by
  ext <;> simp

end SpacetimeClock

end TauCeti
