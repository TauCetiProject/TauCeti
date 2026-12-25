/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.AmbientStability
import TauCeti.Analysis.Inequalities.Hardy.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Reduction
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.TotallyGeodesic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Strict stability of linear subspaces with the radial weight

Let `L : E → F` be a linear isometric embedding of Euclidean spaces, for instance the inclusion of
a hyperplane, and `n = dim E`. Its image is totally geodesic, hence stable. With the weight `|X|`
it is strictly stable exactly when `n ≥ 3`:

* for `n ≥ 3`, Hardy's inequality `((n - 2)/2)² ∫ ζ² / |X|² ≤ ∫ |∇ζ|²` holds for every test `ζ`
  (`TauCeti.isAmbientStrictlyStableWith_linearIsometry`);
* for `n ≤ 2` the integral `∫ ζ² / |X|²` is infinite whenever `ζ 0 ≠ 0`
  (`TauCeti.ambientTestWeightMass_linearIsometry_eq_top`).

So the plane `ℝ² × {0} ⊂ ℝ³` is stable and not strictly stable with weight `|X|`. The equivalence is
`TauCeti.isAmbientStrictlyStable_linearIsometry_iff`, and for hyperplanes
`TauCeti.isAmbientStrictlyStable_orthogonal_singleton_iff`.

The measure is the volume of `E`, which is its Riemannian volume
(`TauCeti.riemannianVolume_eq_volume`). Nothing is assumed about the codimension.

## References

* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, §1.
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory Module TauCeti.Manifold
open TauCeti.Manifold.Cone (ambientRadialWeight ambientRadialWeight_apply)
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- The second fundamental form of a linear isometric embedding vanishes. -/
theorem immersionSecondFundamentalFormAt_linearIsometry (L : E →ₗᵢ[ℝ] F) (x : E) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) ∇₀ L x = 0 :=
  immersionSecondFundamentalFormAt_continuousLinearMap L.toContinuousLinearMap x

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ F] in
/-- The squared gradient of a compactly supported smooth function along a linear isometric
embedding is integrable. -/
theorem integrable_norm_sq_mgradient_comp_linearIsometry (L : E →ₗᵢ[ℝ] F)
    (ζ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (hζ : HasCompactSupport ζ) :
    Integrable (fun x ↦ ‖mgradient 𝓘(ℝ, E) (ζ ∘ L) x‖ ^ 2) (volume : Measure E) := by
  have hu : ContDiff ℝ 1 (ζ ∘ L) :=
    (ζ.contMDiff.contDiff.of_le (mod_cast le_top)).comp L.contDiff
  have hc : HasCompactSupport (ζ ∘ L) := hζ.comp_isClosedEmbedding L.isometry.isClosedEmbedding
  simp only [norm_mgradient_eq_norm_fderiv]
  have hG : Continuous fun x ↦ ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2 :=
    (hu.continuous_fderiv one_ne_zero).norm.pow 2
  exact hG.integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))

omit [FiniteDimensional ℝ F] in
/-- The inverse-square weighted mass along a linear isometric embedding, for the weight `|X|`. -/
theorem ambientTestWeightMass_linearIsometry (L : E →ₗᵢ[ℝ] F) (ζ : F → ℝ) :
    ambientTestWeightMass L volume ambientRadialWeight ζ =
      ∫⁻ x, (‖x‖ₑ⁻¹) ^ 2 * ENNReal.ofReal (ζ (L x) ^ 2) := by
  rw [ambientTestWeightMass_def]
  simp only [ambientRadialWeight_apply, L.nnNorm_map, eNorm_eq_nnNorm]

omit [FiniteDimensional ℝ F] in
/-- **Infinite weighted mass on planes and lines.** In dimension at most two, a test `ζ` continuous
at `0` with `ζ 0 ≠ 0` has `∫ ζ² / |X|² = ∞` along a linear isometric embedding. -/
theorem ambientTestWeightMass_linearIsometry_eq_top (L : E →ₗᵢ[ℝ] F) (hn : finrank ℝ E ≤ 2)
    {ζ : F → ℝ} (hζ : ContinuousAt ζ 0) (h0 : ζ 0 ≠ 0) :
    ambientTestWeightMass L volume ambientRadialWeight ζ = ⊤ := by
  rw [ambientTestWeightMass_linearIsometry]
  exact lintegral_inv_enorm_sq_mul_sq_eq_top volume hn (ζ := ζ ∘ L)
    (ContinuousAt.comp (by rwa [L.map_zero]) L.continuous.continuousAt) (by simpa using h0)

/-- **Linear subspaces of dimension `n ≥ 3` are strictly stable with weight `|X|`**, with constant
`l / (1 + l)` where `l = ((n - 2)/2)²` is the constant in Hardy's inequality. -/
theorem isAmbientStrictlyStableWith_linearIsometry (L : E →ₗᵢ[ℝ] F) (hn : 3 ≤ finrank ℝ E) :
    IsAmbientStrictlyStableWith (I := 𝓘(ℝ, E)) ∇₀ L volume ambientRadialWeight
      ((((finrank ℝ E : ℝ) - 2) / 2).toNNReal ^ 2 /
        (1 + (((finrank ℝ E : ℝ) - 2) / 2).toNNReal ^ 2)) := by
  have hn' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hb : 0 < ((finrank ℝ E : ℝ) - 2) / 2 := by linarith
  have : 0 < (((finrank ℝ E : ℝ) - 2) / 2).toNNReal ^ 2 := by
    have := Real.toNNReal_pos.2 hb
    positivity
  rw [isAmbientStrictlyStableWith_def]
  refine ⟨by positivity, fun ζ hζ ↦ ?_⟩
  refine ambientTest_strictStability_of_le_weightMass
    (immersionSecondFundamentalFormAt_linearIsometry L)
    (integrable_norm_sq_mgradient_comp_linearIsometry L ζ hζ) ?_
  have hu : ContDiff ℝ 1 (ζ ∘ L) :=
    (ζ.contMDiff.contDiff.of_le (mod_cast le_top)).comp L.contDiff
  have hc : HasCompactSupport (ζ ∘ L) := hζ.comp_isClosedEmbedding L.isometry.isClosedEmbedding
  have h := ofReal_mul_lintegral_inv_enorm_sq_mul_sq_le (volume : Measure E) hn hu hc
  have hG := integrable_norm_sq_mgradient_comp_linearIsometry L ζ hζ
  simp only [norm_mgradient_eq_norm_fderiv] at hG ⊢
  rw [ambientTestWeightMass_linearIsometry, ofReal_integral_eq_lintegral_ofReal hG
    (.of_forall fun _ ↦ sq_nonneg _)]
  rw [ENNReal.ofReal_pow hb.le] at h
  exact_mod_cast h

/-- **Strict stability of linear subspaces.** The image of a linear isometric embedding `L : E → F`
is strictly stable with weight `|X|` exactly when `dim E ≥ 3`. In every dimension it is stable, by
`TauCeti.isAmbientStable_affine`. -/
theorem isAmbientStrictlyStable_linearIsometry_iff (L : E →ₗᵢ[ℝ] F) :
    IsAmbientStrictlyStable (I := 𝓘(ℝ, E)) ∇₀ L volume ambientRadialWeight ↔
      3 ≤ finrank ℝ E := by
  refine ⟨fun h ↦ ?_, fun hn ↦ (isAmbientStrictlyStable_def ..).2
    ⟨_, isAmbientStrictlyStableWith_linearIsometry L hn⟩⟩
  by_contra hn
  let b : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  refine h.ambientTestWeightMass_ne_top ∇₀ ⟨b, b.contDiff.contMDiff⟩ b.hasCompactSupport ?_
  refine ambientTestWeightMass_linearIsometry_eq_top L (by lia) b.continuous.continuousAt ?_
  have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  exact this.trans_ne one_ne_zero

/-- **Strict stability of hyperplanes.** The hyperplane orthogonal to `v ≠ 0` in a Euclidean space
of dimension `n + 1` is strictly stable with weight `|X|` exactly when `n ≥ 3`. -/
theorem isAmbientStrictlyStable_orthogonal_singleton_iff [MeasurableSpace F] [BorelSpace F] {n : ℕ}
    (hn : finrank ℝ F = n + 1) {v : F} (hv : v ≠ 0) :
    IsAmbientStrictlyStable (I := 𝓘(ℝ, (ℝ ∙ v)ᗮ)) ∇₀ (ℝ ∙ v)ᗮ.subtypeₗᵢ volume
      ambientRadialWeight ↔ 3 ≤ n := by
  have : Fact (finrank ℝ F = n + 1) := ⟨hn⟩
  rw [isAmbientStrictlyStable_linearIsometry_iff,
    Submodule.finrank_orthogonal_span_singleton (n := n) hv]

end TauCeti
