/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Mass
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay

/-!
# The ADM mass under a translation of the coordinates

Let `g : ℝⁿ → (Fin n → Fin n → ℝ)` be metric coefficients, `C²` on the exterior of a ball, whose
linearized scalar curvature `TauCeti.linearizedScalarCurvature g` is integrable there. Translating
the coordinates by `c` replaces `g` by `g (· + c)`, whose normalized ADM flux at radius `r` is the
flux of `g` through the sphere of radius `r` about `c` rather than about the origin. This file
shows that the two fluxes have the same behaviour as `r → ∞`: their difference tends to `0`
(`TauCeti.tendsto_normalizedCoordinateFlux_comp_add_right_sub`), so one converges to `m` exactly
when the other does (`TauCeti.tendsto_normalizedCoordinateFlux_comp_add_right_iff`).

If `φ` is an asymptotically Euclidean end of order `t` on the exterior of the ball of radius `R`,
then the translated parametrization `y ↦ φ (y + c)` is an end of the same order on the exterior
of the ball of radius `R + ‖c‖` (`TauCeti.IsAsymptoticallyEuclideanEnd.comp_add_right`), with the
translated coefficients `g (· + c)` (`TauCeti.pullbackMetricCoeff_comp_add_right`). When
`t > (n - 2) / 2` and the scalar curvature is integrable on the image of `φ`, the two ends
therefore have the same mass
(`TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_comp_add_right_iff`). A
change of asymptotically Euclidean coordinates is a rigid motion `x ↦ A x + c` up to an error of
order `|x| ^ (1 - t + ε)` (`TauCeti.exists_isSymbolAtInfinity_sub_of_pullback`); this is the
invariance of the mass under its translation part.

## The argument

The spheres about the origin and about `c` are not the boundaries of a common shell, so the
divergence identity `TauCeti.normalizedCoordinateFlux_sub_eq_setIntegral_linearizedScalarCurvature`
does not compare their fluxes directly. Instead, multiply `g` by a smooth cutoff vanishing near the
ball on which `g` may fail to be `C²` and equal to `1` far out. The result `g'` is `C²` on all of
`ℝⁿ`, agrees with `g` outside a larger ball, and has integrable linearized scalar curvature. The
flux of `g'` through the sphere of radius `r` is the integral of its linearized scalar curvature
over the ball of radius `r`, so it tends to the integral `I` over all of `ℝⁿ`
(`TauCeti.tendsto_normalizedCoordinateFlux_integral_linearizedScalarCurvature`). The translate
`g' (· + c)` has the translated linearized scalar curvature
(`TauCeti.linearizedScalarCurvature_comp_add_right`), whose integral is again `I` by translation
invariance of Lebesgue measure. For large radii the fluxes of `g` and `g (· + c)` are those of `g'`
and `g' (· + c)`, so both tend to `I` up to the same normalization.

## Main results

* `TauCeti.tendsto_normalizedCoordinateFlux_comp_add_right_sub`: the fluxes of `g (· + c)` and of
  `g` differ by a quantity tending to `0`.
* `TauCeti.tendsto_normalizedCoordinateFlux_comp_add_right_iff`: the flux of `g (· + c)` converges
  to `m` exactly when that of `g` does.
* `TauCeti.IsAsymptoticallyEuclideanEnd.comp_add_right`: a translated end is an end of the same
  order.
* `TauCeti.IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_comp_add_right_iff`:
  translating the parametrization of an end does not change its mass.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §4 (coordinate invariance of the mass).
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), Theorem 9.6.
-/

public section

noncomputable section

open Bornology Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ}

/-- **The flux under a translation of the coordinates.** If the metric coefficients `g` are `C²`
on the exterior `‖x‖ > R` and their linearized scalar curvature is integrable there, then for
every `c` the normalized ADM fluxes of the translated coefficients `y ↦ g (y + c)` and of `g` at
radius `r` differ by a quantity tending to `0` as `r → ∞`. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_right_sub
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {R : ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) (closedBall 0 R)ᶜ)
    (hL : IntegrableOn (linearizedScalarCurvature g) (closedBall 0 R)ᶜ)
    (c : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun r ↦ normalizedCoordinateFlux (fun y ↦ g (y + c)) r -
      normalizedCoordinateFlux g r) atTop (𝓝 0) := by
  -- Cut `g` off near the ball: `g'` is `C²` everywhere and agrees with `g` outside a larger ball.
  obtain ⟨g', hg', hgg'⟩ := exists_contDiff_eventually_eventuallyEq (n := 2) (f := g) <| by
    filter_upwards [(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).compl_mem_cocompact]
      with x hx
    exact contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦
      (hg i j).contDiffAt (isClosed_closedBall.isOpen_compl.mem_nhds hx)
  obtain ⟨R', -, hR'⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1
      (cobounded_eq_cocompact (α := EuclideanSpace ℝ (Fin n)) ▸ hgg')
  have hfar (x : EuclideanSpace ℝ (Fin n)) (hx : max R R' < ‖x‖) : g' =ᶠ[𝓝 x] g :=
    hR' (by simpa using (le_max_right R R').trans_lt hx)
  replace hg' (i j : Fin n) : ContDiff ℝ 2 fun y ↦ g' y i j := contDiff_pi.1 (contDiff_pi.1 hg' i) j
  -- The linearized scalar curvature of `g'` is continuous, and equal to that of `g` far out.
  have hLg' : Integrable (linearizedScalarCurvature g') := by
    have hcont : Continuous (linearizedScalarCurvature g') := continuous_iff_continuousAt.2
      fun x ↦ continuousAt_linearizedScalarCurvature fun i j ↦ (hg' i j).contDiffAt
    rw [← integrableOn_univ,
      ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R R'))]
    refine (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).union ?_
    have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R R'))ᶜ ⊆ (closedBall 0 R)ᶜ :=
      compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left R R'))
    refine (hL.mono_set hsub).congr_fun (fun x hx ↦ ?_) measurableSet_closedBall.compl
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    exact (linearizedScalarCurvature_congr_of_eventuallyEq (hfar x hx)).symm
  -- The translate of `g'` is `C²` everywhere, with the translated linearized scalar curvature.
  have hLc : linearizedScalarCurvature (fun y ↦ g' (y + c)) =
      fun x ↦ linearizedScalarCurvature g' (x + c) :=
    funext (linearizedScalarCurvature_comp_add_right g' c)
  have h₁ := tendsto_normalizedCoordinateFlux_integral_linearizedScalarCurvature hg' hLg'
  have h₂ := tendsto_normalizedCoordinateFlux_integral_linearizedScalarCurvature
    (g := fun y ↦ g' (y + c)) (fun i j ↦ (hg' i j).comp (contDiff_id.add contDiff_const))
    (hLc ▸ hLg'.comp_add_right c)
  rw [hLc, integral_add_right_eq_self (linearizedScalarCurvature g')] at h₂
  -- Far out, the fluxes of `g'` and of its translate are those of `g` and of its translate.
  refine (sub_self (_ : ℝ) ▸ h₂.sub h₁).congr' ?_
  filter_upwards [eventually_gt_atTop (max R R' + ‖c‖)] with r hr
  have hfarc (x : EuclideanSpace ℝ (Fin n)) (hx : max R R' + ‖c‖ < ‖x‖) : max R R' < ‖x + c‖ := by
    linarith [norm_le_add_norm_add x c]
  rw [normalizedCoordinateFlux_congr_of_eqOn (R := max R R' + ‖c‖)
      (fun x hx ↦ (hfar (x + c) (hfarc x hx)).eq_of_nhds) hr,
    normalizedCoordinateFlux_congr_of_eqOn (R := max R R')
      (fun x hx ↦ (hfar x hx).eq_of_nhds) (by linarith [norm_nonneg c])]

/-- **The mass under a translation of the coordinates.** If the metric coefficients `g` are `C²`
on the exterior `‖x‖ > R` and their linearized scalar curvature is integrable there, then for
every `c` the normalized ADM flux of the translated coefficients `y ↦ g (y + c)` converges to `m`
exactly when that of `g` does. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_right_iff
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {R : ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) (closedBall 0 R)ᶜ)
    (hL : IntegrableOn (linearizedScalarCurvature g) (closedBall 0 R)ᶜ)
    (c : EuclideanSpace ℝ (Fin n)) {m : ℝ} :
    Tendsto (normalizedCoordinateFlux fun y ↦ g (y + c)) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux g) atTop (𝓝 m) := by
  have h := tendsto_normalizedCoordinateFlux_comp_add_right_sub hg hL c
  refine ⟨fun hc ↦ ?_, fun h₀ ↦ ?_⟩
  · simpa using hc.sub h
  · simpa using h₀.add h

namespace IsAsymptoticallyEuclideanEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- **Translating an end.** If `φ` is an asymptotically Euclidean end of order `t` on the exterior
of the ball of radius `R`, then for every `c` the translated parametrization `y ↦ φ (y + c)` is an
end of the same order on the exterior of the ball of radius `R + ‖c‖`, which the translation maps
into the exterior of the ball of radius `R`. -/
theorem comp_add_right (h : IsAsymptoticallyEuclideanEnd I t R φ) (c : EuclideanSpace ℝ (Fin n)) :
    IsAsymptoticallyEuclideanEnd I t (R + ‖c‖) fun y ↦ φ (y + c) := by
  have hR := h.radius_pos
  have hmem {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closedBall 0 (R + ‖c‖))ᶜ) :
      R + ‖c‖ < ‖x‖ := by simpa using hx
  have hmaps : MapsTo (· + c) (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + ‖c‖))ᶜ
      (closedBall 0 R)ᶜ := fun x hx ↦ by
    simpa using (show R < ‖x + c‖ by linarith [hmem hx, norm_le_add_norm_add x c])
  obtain ⟨C, hC⟩ := h.exists_norm_iteratedFDeriv_le
  refine
    { radius_pos := add_pos_of_pos_of_nonneg hR (norm_nonneg c)
      dim_pos := h.dim_pos
      contMDiffOn := h.contMDiffOn.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
        hmaps
      injOn := fun x hx y hy hxy ↦ add_right_cancel (h.injOn (hmaps hx) (hmaps hy) hxy)
      isInvertible_mfderiv := fun x hx ↦ by
        rw [mfderiv_comp_add_right]
        exact h.isInvertible_mfderiv _ (hmaps hx)
      contDiffOn_pullbackMetricCoeff := fun i j ↦ by
        simp only [pullbackMetricCoeff_comp_add_right]
        exact (h.contDiffOn_pullbackMetricCoeff i j).comp
          (contDiff_id.add contDiff_const).contDiffOn hmaps
      exists_norm_iteratedFDeriv_le :=
        ⟨|C| * (2 * ((R + ‖c‖) / R)) ^ (|t| + 2), fun k hk i j x hx ↦ ?_⟩ }
  -- The coefficients of the translate are the translated coefficients, so their derivatives are
  -- bounded by `C ‖x + c‖ ^ (-t - k)`, which is comparable to `‖x‖ ^ (-t - k)`.
  have hcoeff : (fun y ↦ (pullbackMetricCoeff I (fun z ↦ φ (z + c)) y - 1) i j) =
      fun y ↦ (pullbackMetricCoeff I φ (y + c) - 1) i j :=
    funext fun y ↦ by rw [pullbackMetricCoeff_comp_add_right]
  -- With `K = (R + ‖c‖) / R`, `‖x + c‖ ≤ 2 K ‖x‖` and `‖x‖ ≤ 2 K ‖x + c‖`.
  have hxc : R < ‖x + c‖ := by simpa using hmaps hx
  have hx0 : 0 < ‖x‖ := by linarith [hmem hx, norm_nonneg c]
  have hK : 1 ≤ (R + ‖c‖) / R := by rw [le_div_iff₀ hR]; linarith [norm_nonneg c]
  have hle : ‖x‖ ≤ (R + ‖c‖) / R * ‖x + c‖ := by
    simpa using norm_le_add_norm_sub_div_mul_norm (w' := x) hR hxc.le
  have habs : |-t - k| ≤ |t| + 2 := (abs_sub _ _).trans (by
    rw [abs_neg, Nat.abs_cast]; gcongr; exact_mod_cast hk)
  have hpow : ‖x + c‖ ^ (-t - k) ≤ (2 * ((R + ‖c‖) / R)) ^ (|t| + 2) * ‖x‖ ^ (-t - k) := by
    refine (Real.rpow_le_rpow_abs_mul_rpow (hR.trans hxc) hx0 ?_ ?_ _).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) habs)
        (Real.rpow_nonneg hx0.le _))
    · calc ‖x + c‖ ≤ 2 * ‖x‖ := by linarith [norm_add_le x c, hmem hx]
        _ ≤ 2 * ((R + ‖c‖) / R) * ‖x‖ := by gcongr; linarith
    · exact hle.trans (by gcongr; linarith)
  rw [hcoeff,
    iteratedFDeriv_comp_add_right (f := fun w ↦ (pullbackMetricCoeff I φ w - 1) i j)]
  calc _ ≤ C * ‖x + c‖ ^ (-t - k) := hC k hk i j (x + c) (hmaps hx)
    _ ≤ |C| * ‖x + c‖ ^ (-t - k) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (hR.trans hxc).le _)
    _ ≤ |C| * ((2 * ((R + ‖c‖) / R)) ^ (|t| + 2) * ‖x‖ ^ (-t - k)) := by gcongr
    _ = |C| * (2 * ((R + ‖c‖) / R)) ^ (|t| + 2) * ‖x‖ ^ (-t - k) := (mul_assoc _ _ _).symm

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The mass of an end does not depend on the origin of its coordinates.** Let `φ` be an
asymptotically Euclidean end of order `t` with `2 t + 2 > n`, that is `t > (n - 2) / 2`, such that
the scalar curvature of `M` is integrable, for the Riemannian volume, on the image of the end.
Then for every `c` the normalized ADM flux of the translated parametrization `y ↦ φ (y + c)`
converges to `m` exactly when that of `φ` does: the translated parametrization has the mass of
`φ`. -/
theorem tendsto_normalizedCoordinateFlux_comp_add_right_iff
    (h : IsAsymptoticallyEuclideanEnd I t R φ) (htn : (n : ℝ) < 2 * t + 2)
    (hint : IntegrableOn (CovariantDerivative.leviCivitaConnection I M).scalarCurvature
      (φ '' (closedBall 0 R)ᶜ) (riemannianVolume I M))
    (c : EuclideanSpace ℝ (Fin n)) {m : ℝ} :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I fun y ↦ φ (y + c))) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ)) atTop (𝓝 m) := by
  -- In dimension one the normalization `2 (n - 1)` vanishes and both fluxes are `0`. Otherwise
  -- `t > (n - 2) / 2` is positive.
  rcases (Nat.succ_le_of_lt h.dim_pos).eq_or_lt with h₁ | hn
  · have h₀ (g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) :
        normalizedCoordinateFlux g = fun _ ↦ 0 :=
      funext fun r ↦ by simp [normalizedCoordinateFlux_def, ← h₁]
    exact Iff.of_eq (congrArg (Tendsto · atTop (𝓝 m)) ((h₀ _).trans (h₀ _).symm))
  have ht : 0 < t := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- The linearized scalar curvature is integrable at infinity.
  obtain ⟨s, hs, hL⟩ := integrableAtFilter_linearizedScalarCurvature ht htn
    h.isSymbolAtInfinity_pullbackMetricCoeff_sub_one
    (h.integrableAtFilter_coordinateScalarCurvature ht hint)
  obtain ⟨R', -, hR'⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : EuclideanSpace ℝ (Fin n))).mem_iff.1 hs
  have hRR' : (closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R R'))ᶜ ⊆ (closedBall 0 R)ᶜ :=
    compl_subset_compl.2 (closedBall_subset_closedBall (le_max_left R R'))
  rw [show pullbackMetricCoeff I (fun y ↦ φ (y + c)) = fun y ↦ pullbackMetricCoeff I φ (y + c) from
    funext fun y ↦ pullbackMetricCoeff_comp_add_right φ c y]
  exact TauCeti.tendsto_normalizedCoordinateFlux_comp_add_right_iff
    (fun i j ↦ (h.contDiffOn_pullbackMetricCoeff i j).mono hRR')
    (hL.mono_set ((compl_subset_compl.2 (closedBall_subset_closedBall (le_max_right R R'))).trans
      hR')) c

end IsAsymptoticallyEuclideanEnd

end TauCeti
