/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Mass
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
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
change of asymptotically Euclidean coordinates is a rigid motion `x ↦ A x + c` up to an error
decaying at infinity (`TauCeti.exists_isSymbolAtInfinity_sub_of_pullback`); this is the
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

/-- Metric coefficients `C²` on the exterior of a ball agree, outside a larger ball, with
coefficients `C²` on all of `ℝⁿ`: multiply them by a smooth cutoff vanishing near the ball and
equal to `1` far out. -/
private lemma exists_contDiff_eventuallyEq_of_contDiffOn
    {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {R : ℝ}
    (hg : ∀ i j, ContDiffOn ℝ 2 (fun y ↦ g y i j) (closedBall 0 R)ᶜ) :
    ∃ g' : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ, (∀ i j, ContDiff ℝ 2 fun y ↦ g' y i j) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), R + 1 ≤ ‖x‖ → g' =ᶠ[𝓝 x] g := by
  have hK : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ R} := by
    have h : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ R} = closedBall 0 R := by ext; simp
    exact h ▸ isCompact_closedBall 0 R
  obtain ⟨β, hβ, -, hβ0, hβ1, -⟩ :=
    hK.exists_contDiff_cutoff_superlevel continuous_norm (lt_add_one R)
  -- The cutoff vanishes near the ball, so its support lies in the exterior.
  have hsupp : tsupport β ⊆ (closedBall 0 R)ᶜ := fun x hx hxR ↦
    (notMem_tsupport_iff_eventuallyEq.2 (hβ0 x (mem_closedBall_zero_iff.1 hxR))) hx
  refine ⟨fun y i j ↦ β y * g y i j, fun i j ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [smul_eq_mul] using (hg i j).contDiff_smul_of_tsupport_subset
      isClosed_closedBall.isOpen_compl (hβ.of_le (by simp)).contDiffOn hsupp
  · filter_upwards [hβ1 x hx] with y hy
    simp [hy]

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
  obtain ⟨g', hg', hgg'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hg
  -- The linearized scalar curvature of `g'` is continuous, and equal to that of `g` far out.
  have hLg' : Integrable (linearizedScalarCurvature g') := by
    have hcont : Continuous (linearizedScalarCurvature g') := continuous_iff_continuousAt.2
      fun x ↦ continuousAt_linearizedScalarCurvature fun i j ↦ (hg' i j).contDiffAt
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1))]
    refine (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).union ?_
    have hsub : (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1))ᶜ ⊆ (closedBall 0 R)ᶜ :=
      compl_subset_compl.2 (closedBall_subset_closedBall (by linarith))
    refine (hL.mono_set hsub).congr_fun (fun x hx ↦ ?_) measurableSet_closedBall.compl
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    exact (linearizedScalarCurvature_congr_of_eventuallyEq (hgg' x hx.le)).symm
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
  filter_upwards [eventually_gt_atTop (R + 1 + ‖c‖)] with r hr
  have hfar (x : EuclideanSpace ℝ (Fin n)) (hx : R + 1 + ‖c‖ < ‖x‖) : R + 1 ≤ ‖x + c‖ := by
    linarith [norm_le_add_norm_add x c]
  rw [normalizedCoordinateFlux_congr_of_eqOn (R := R + 1 + ‖c‖)
      (fun x hx ↦ (hgg' (x + c) (hfar x hx)).eq_of_nhds) hr,
    normalizedCoordinateFlux_congr_of_eqOn (R := R + 1)
      (fun x hx ↦ (hgg' x (le_of_lt hx)).eq_of_nhds) (by linarith [norm_nonneg c])]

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

/-- On the exterior `‖x‖ > R + ‖c‖` of a ball of radius `R + ‖c‖`, `R > 0`, the translate `x + c`
lies outside the ball of radius `R`, and the powers `‖x + c‖ ^ (-t - k)`, `k ≤ 2`, are bounded by
a constant multiple of `‖x‖ ^ (-t - k)`, the constant depending only on `R`, `‖c‖` and `t`. -/
private lemma lt_norm_add_and_rpow_norm_add_le {E : Type*} [SeminormedAddCommGroup E] {R t : ℝ}
    (hR : 0 < R) {c x : E} (hx : R + ‖c‖ < ‖x‖) {k : ℕ} (hk : k ≤ 2) :
    R < ‖x + c‖ ∧
      ‖x + c‖ ^ (-t - k) ≤ (2 * ((R + ‖c‖) / R)) ^ (|t| + 2) * ‖x‖ ^ (-t - k) := by
  have h₁ := norm_le_add_norm_add x c
  have h₂ := norm_add_le x c
  have hxc : R < ‖x + c‖ := by linarith
  have hx0 : 0 < ‖x‖ := by linarith [norm_nonneg c]
  have hK : 1 ≤ (R + ‖c‖) / R := by rw [le_div_iff₀ hR]; linarith [norm_nonneg c]
  -- `‖x‖ ≤ K ‖x + c‖` with `K = (R + ‖c‖) / R`, since `‖c‖ ≤ (‖c‖ / R) ‖x + c‖`.
  have hle : ‖x‖ ≤ (R + ‖c‖) / R * ‖x + c‖ := by
    have : ‖c‖ ≤ ‖c‖ / R * ‖x + c‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      exact mul_le_mul_of_nonneg_left hxc.le (norm_nonneg c)
    rw [add_div, div_self hR.ne', add_mul, one_mul]
    linarith
  have habs : |-t - k| ≤ |t| + 2 := by
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    rw [abs_le]
    constructor <;> cases abs_cases t <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨hxc, (Real.rpow_le_rpow_abs_mul_rpow (hR.trans hxc) hx0 ?_ ?_ _).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) habs)
      (Real.rpow_nonneg hx0.le _))⟩
  · calc ‖x + c‖ ≤ 2 * ‖x‖ := by linarith
      _ ≤ 2 * ((R + ‖c‖) / R) * ‖x‖ := by gcongr; linarith
  · exact hle.trans (by gcongr; linarith)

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
    simpa using (lt_norm_add_and_rpow_norm_add_le (t := t) hR (hmem hx) (zero_le_two)).1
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
  obtain ⟨hxc, hpow⟩ := lt_norm_add_and_rpow_norm_add_le (t := t) hR (hmem hx) hk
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
  -- The linearized scalar curvature is the coordinate scalar curvature minus the quadratic
  -- remainder, and both are integrable at infinity.
  obtain ⟨s, hs, hL⟩ : IntegrableAtFilter
      (linearizedScalarCurvature (pullbackMetricCoeff I φ)) (cobounded _) := by
    have hS := (h.integrableAtFilter_coordinateScalarCurvature ht hint).sub
      (integrableAtFilter_coordinateScalarCurvature_sub_linearizedScalarCurvature ht htn
        h.isSymbolAtInfinity_pullbackMetricCoeff_sub_one)
    rwa [show coordinateScalarCurvature (pullbackMetricCoeff I φ) - _ =
      linearizedScalarCurvature (pullbackMetricCoeff I φ) from funext fun x ↦ sub_sub_cancel _ _]
      at hS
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
