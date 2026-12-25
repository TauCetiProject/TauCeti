/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Analysis.Calculus.Hardy.HalfSpace
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Reduction
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.TotallyGeodesic
import TauCeti.Geometry.Manifold.Riemannian.Restriction.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Half-spaces and the choice of test functions

Let `L : E → F` be a linear isometric embedding of Euclidean spaces, `e` a nonzero vector of `E` and
`Σ = {L x | ⟪e, x⟫ > 0}`, an open half of a linear subspace, for instance the half-plane
`{x₃ = 0, x₂ > 0} ⊂ ℝ³`. Its singular set is the image of the hyperplane `⟪e, x⟫ = 0`. The weight
satisfies `w (L x) = |⟪e, x⟫|`; for a unit vector `e` this is the distance to that set along `Σ`.

* `Σ` is stable (`TauCeti.isAmbientStable_openHalfSpace`).
* If `‖e‖ = 1`, a test vanishing on the singular set satisfies the strict stability inequality with
  constant `1/5` (`TauCeti.ambientTest_strictStability_openHalfSpace`), by Hardy's inequality
  `¼ ∫ ζ² / ⟪e, x⟫² ≤ ∫ |∇ζ|²`.
* A test that is not zero at some point of the singular set has `∫ w⁻² ζ² = ∞`
  (`TauCeti.ambientTestWeightMass_openHalfSpace_eq_top`), so `Σ` is not strictly stable
  (`TauCeti.not_isAmbientStrictlyStable_openHalfSpace`).

So strict stability of a half-space depends on testing with functions on the ambient space that need
not vanish on the singular set.

## References

* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §1, inequality (1.2),
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold MeasureTheory Module Set TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal TauCeti

namespace TauCeti

attribute [local instance] instIsContinuousRiemannianBundleInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] (L : E →ₗᵢ[ℝ] F) {e : E}

local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- **Half-spaces are stable**: an open half of a linear subspace of a Euclidean space is stable in
the whole space. -/
theorem isAmbientStable_openHalfSpace :
    IsAmbientStable (I := 𝓘(ℝ, E)) ∇₀ (L ∘ (Subtype.val : openHalfSpace e → E))
      (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) :=
  isAmbientStable_continuousLinearMap_comp_subtypeVal L.toContinuousLinearMap (openHalfSpace e)

variable {w : C(F, ℝ≥0)}

omit [FiniteDimensional ℝ F] in
/-- The inverse-square weighted mass over the half-space. -/
private theorem ambientTestWeightMass_openHalfSpace (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊) {ζ : F → ℝ}
    (hζ : Measurable (ζ ∘ L)) :
    ambientTestWeightMass (L ∘ (Subtype.val : openHalfSpace e → E))
        (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w ζ =
      ∫⁻ x in openHalfSpace e, (‖⟪e, x⟫_ℝ‖ₑ⁻¹) ^ 2 * ENNReal.ofReal (ζ (L x) ^ 2) := by
  have hm : Measurable fun x : E ↦ (‖⟪e, x⟫_ℝ‖ₑ⁻¹) ^ 2 * ENNReal.ofReal (ζ (L x) ^ 2) :=
    ((continuous_const.inner continuous_id).measurable.eNorm.inv.pow_const 2).mul
      (hζ.pow_const 2).ennreal_ofReal
  rw [ambientTestWeightMass_def, ← riemannianVolume_eq_volume,
    ← riemannianVolume_map_subtypeVal, lintegral_map hm measurable_subtypeVal]
  simp only [Function.comp_apply, hw, eNorm_eq_nnNorm]

/-- **Tests vanishing on the boundary.** Let `e` be a unit vector and let the weight be the
distance to the boundary along the half-space, `w (L x) = |⟪e, x⟫|`. A smooth compactly supported
test vanishing on the image of the hyperplane `⟪e, x⟫ = 0` satisfies the strict stability inequality
on the half-space with constant `1/5`. -/
theorem ambientTest_strictStability_openHalfSpace (he : ‖e‖ = 1) (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊)
    (ζ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (hζ : HasCompactSupport ζ)
    (h0 : ∀ x, ⟪e, x⟫_ℝ = 0 → ζ (L x) = 0) :
    ((ambientTestSecondFundamentalEnergy (I := 𝓘(ℝ, E)) ∇₀
          (L ∘ (Subtype.val : openHalfSpace e → E))
          (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) ζ +
        ((1 / 5 : ℝ≥0) : ℝ≥0∞) * ambientTestWeightedEnergy 𝓘(ℝ, E)
          (L ∘ (Subtype.val : openHalfSpace e → E))
          (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w ζ : ℝ≥0∞) : EReal) ≤
      (ambientTestDirichletSubRicci (I := 𝓘(ℝ, E)) ∇₀
        (L ∘ (Subtype.val : openHalfSpace e → E))
        (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) ζ : EReal) := by
  have hu : ContDiff ℝ 1 (ζ ∘ L) :=
    (ζ.contMDiff.contDiff.of_le (mod_cast le_top)).comp L.contDiff
  have hc : HasCompactSupport (ζ ∘ L) := hζ.comp_isClosedEmbedding L.isometry.isClosedEmbedding
  have hemb : MeasurableEmbedding (Subtype.val : openHalfSpace e → E) :=
    .subtypeVal (openHalfSpace e).isOpen.measurableSet
  have hG : Integrable (fun x ↦ ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2) (volume : Measure E) :=
    (hu.continuous_fderiv one_ne_zero).integrable_norm_sq_of_hasCompactSupport (hc.fderiv ℝ)
  have hvol : (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)).map (Subtype.val : openHalfSpace e → E) =
      volume.restrict (openHalfSpace e : Set E) := by
    rw [riemannianVolume_map_subtypeVal, riemannianVolume_eq_volume]
  have hgrad (x : openHalfSpace e) :
      ‖mgradient 𝓘(ℝ, E) (ζ ∘ L ∘ (Subtype.val : openHalfSpace e → E)) x‖ ^ 2 =
        ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2 :=
    congrArg (· ^ 2) (norm_mgradient_comp_subtypeVal _ (ζ ∘ L) x)
  have hint : ∫ x : openHalfSpace e, ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2
      ∂riemannianVolume 𝓘(ℝ, E) (openHalfSpace e) =
        ∫ x in openHalfSpace e, ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2 := by
    rw [← hvol, hemb.integral_map]
  have h5 : (1 / 5 : ℝ≥0) = 1 / 4 / (1 + 1 / 4) := by
    apply NNReal.eq
    push_cast
    norm_num
  rw [h5]
  refine ambientTest_strictStability_of_mul_weightMass_le
    (immersionSecondFundamentalFormAt_linearIsometry_comp_subtypeVal L _) ?_ ?_
  · simp only [hgrad]
    refine (hemb.integrable_map_iff (g := fun x ↦ ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2)).1 ?_
    rw [hvol]
    exact hG.restrict
  · simp only [hgrad]
    rw [ambientTestWeightMass_openHalfSpace L hw hu.continuous.measurable, hint]
    refine le_of_eq_of_le ?_ (hu.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le
      (μ := volume) hc he h0)
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num

omit [FiniteDimensional ℝ F] in
/-- **Tests not vanishing on the boundary.** For the weight `w (L x) = |⟪e, x⟫|`, `e ≠ 0`,
a continuous test that is not zero at the image of a point of the hyperplane `⟪e, x⟫ = 0`
has infinite inverse-square weighted mass over the half-space. -/
theorem ambientTestWeightMass_openHalfSpace_eq_top (he : e ≠ 0)
    (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊) {ζ : F → ℝ} (hζ : Continuous ζ) {x₀ : E}
    (hx₀ : ⟪e, x₀⟫_ℝ = 0) (h0 : ζ (L x₀) ≠ 0) :
    ambientTestWeightMass (L ∘ (Subtype.val : openHalfSpace e → E))
      (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w ζ = ⊤ := by
  rw [ambientTestWeightMass_openHalfSpace L hw (hζ.comp L.continuous).measurable]
  exact setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top he hx₀ (u := ζ ∘ L)
    (hζ.comp L.continuous).continuousAt h0

/-- **Half-spaces are not strictly stable** with the weight `w (L x) = |⟪e, x⟫|`, `e ≠ 0`. For a
unit vector `e` this weight is the distance to the boundary along the half-space. -/
theorem not_isAmbientStrictlyStable_openHalfSpace (he : e ≠ 0)
    (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊) :
    ¬ IsAmbientStrictlyStable (I := 𝓘(ℝ, E)) ∇₀ (L ∘ (Subtype.val : openHalfSpace e → E))
      (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w := by
  intro h
  obtain ⟨χ, hχ, h1⟩ :=
    (isCompact_singleton (x := (0 : F))).exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, F)
  refine h.ambientTestWeightMass_ne_top ∇₀ χ hχ ?_
  refine ambientTestWeightMass_openHalfSpace_eq_top L he hw χ.contMDiff.continuous
    (inner_zero_right e) ?_
  rw [L.map_zero]
  exact (h1.self_of_nhdsSet 0 rfl).trans_ne one_ne_zero

end TauCeti
