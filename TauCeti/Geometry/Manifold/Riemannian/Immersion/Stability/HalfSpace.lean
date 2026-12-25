/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Analysis.Calculus.Hardy.HalfSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Immersion.SourceIsometry
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Hyperplane
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Reduction
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.TotallyGeodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Half-spaces and the choice of test functions

Let `L : E → F` be a linear isometric embedding of Euclidean spaces, `e` a unit vector of `E` and
`Σ = {L x | ⟪e, x⟫ > 0}`, an open half of a linear subspace, for instance the half-plane
`{x₃ = 0, x₂ > 0} ⊂ ℝ³`. Its singular set is the image of the hyperplane `⟪e, x⟫ = 0`. The weight is
the distance to that set along `Σ`, that is `w (L x) = |⟪e, x⟫|`.

* `Σ` is stable (`TauCeti.isAmbientStable_halfSpace`).
* A test vanishing on the singular set satisfies the strict stability inequality with constant
  `1/5` (`TauCeti.ambientTest_strictStability_halfSpace`), by Hardy's inequality
  `¼ ∫ ζ² / ⟪e, x⟫² ≤ ∫ |∇ζ|²`.
* A test that is not zero at some point of the singular set has `∫ w⁻² ζ² = ∞`
  (`TauCeti.ambientTestWeightMass_halfSpace_eq_top`), so `Σ` is not strictly stable
  (`TauCeti.not_isAmbientStrictlyStable_halfSpace`).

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

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The open half-space `{x | ⟪e, x⟫ > 0}`. -/
def openHalfSpace (e : E) : Opens E :=
  ⟨{x | 0 < ⟪e, x⟫_ℝ}, isOpen_lt continuous_const (continuous_const.inner continuous_id)⟩

/-- Membership in the open half-space. -/
@[simp]
theorem mem_openHalfSpace {e x : E} : x ∈ openHalfSpace e ↔ 0 < ⟪e, x⟫_ℝ := by
  rw [openHalfSpace]
  rfl

/-- The open half-space as a set. -/
theorem coe_openHalfSpace (e : E) : (openHalfSpace e : Set E) = {x | 0 < ⟪e, x⟫_ℝ} :=
  Set.ext fun _ ↦ mem_openHalfSpace

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

local notation "∇₀" => leviCivitaConnection 𝓘(ℝ, F) F

/-- The second fundamental form of a linear isometric embedding restricted to an open set
vanishes. -/
private theorem immersionSecondFundamentalFormAt_linearIsometry_comp_val (L : E →ₗᵢ[ℝ] F)
    (U : Opens E) (x : U) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, E)) ∇₀ (L ∘ (Subtype.val : U → E)) x = 0 := by
  ext v w
  rw [immersionSecondFundamentalFormAt_comp_subtypeVal U L.contDiff.contMDiff.contMDiffAt,
    immersionSecondFundamentalFormAt_linearIsometry]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

/-- The Riemannian volume of an open subset of a Euclidean space is the volume of `E` on it. -/
private theorem map_val_riemannianVolume_opens (U : Opens E) :
    (riemannianVolume 𝓘(ℝ, E) U).map (Subtype.val : U → E) = volume.restrict (U : Set E) := by
  have h : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) := .subtype_val U
  rw [h.riemannianVolume_map_eq_restrict_range Subtype.val_injective, Subtype.range_val,
    riemannianVolume_eq_volume]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The length of the gradient of a function restricted to an open subset. -/
private theorem norm_mgradient_comp_val (U : Opens E) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : U) :
    ‖mgradient 𝓘(ℝ, E) (u ∘ (Subtype.val : U → E)) x‖ = ‖fderiv ℝ u x‖ := by
  have h : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) := .subtype_val U
  rw [h.norm_mgradient_comp
    ((hu.differentiable one_ne_zero) x).mdifferentiableAt,
    norm_mgradient_eq_norm_fderiv]

variable (L : E →ₗᵢ[ℝ] F) {e : E}

/-- **Half-spaces are stable**: an open half of a linear subspace of a Euclidean space is stable in
the whole space. -/
theorem isAmbientStable_halfSpace :
    IsAmbientStable (I := 𝓘(ℝ, E)) ∇₀ (L ∘ (Subtype.val : openHalfSpace e → E))
      (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) :=
  isAmbientStable_of_immersionSecondFundamentalFormAt_eq_zero
    (immersionSecondFundamentalFormAt_linearIsometry_comp_val L _)

variable {w : C(F, ℝ≥0)}

omit [FiniteDimensional ℝ F] in
/-- The inverse-square weighted mass over the half-space. -/
private theorem ambientTestWeightMass_halfSpace (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊) {ζ : F → ℝ}
    (hζ : Measurable (ζ ∘ L)) :
    ambientTestWeightMass (L ∘ (Subtype.val : openHalfSpace e → E))
        (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w ζ =
      ∫⁻ x in {x | 0 < ⟪e, x⟫_ℝ}, (‖⟪e, x⟫_ℝ‖ₑ⁻¹) ^ 2 * ENNReal.ofReal (ζ (L x) ^ 2) := by
  have hm : Measurable fun x : E ↦ (‖⟪e, x⟫_ℝ‖ₑ⁻¹) ^ 2 * ENNReal.ofReal (ζ (L x) ^ 2) :=
    ((continuous_const.inner continuous_id).measurable.eNorm.inv.pow_const 2).mul
      (hζ.pow_const 2).ennreal_ofReal
  rw [ambientTestWeightMass_def, ← coe_openHalfSpace, ← map_val_riemannianVolume_opens,
    lintegral_map hm measurable_subtypeVal]
  simp only [Function.comp_apply, hw, eNorm_eq_nnNorm]

/-- **Tests vanishing on the boundary.** Let `e` be a unit vector and let the weight be the
distance to the boundary along the half-space, `w (L x) = |⟪e, x⟫|`. A smooth compactly supported
test vanishing on the image of the hyperplane `⟪e, x⟫ = 0` satisfies the strict stability inequality
on the half-space with constant `1/5`. -/
theorem ambientTest_strictStability_halfSpace (he : ‖e‖ = 1) (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊)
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
  have hG : Continuous fun x ↦ ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2 :=
    (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hGi : Integrable (fun x ↦ ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2) (volume : Measure E) :=
    hG.integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp))
  have hgrad (x : openHalfSpace e) :
      ‖mgradient 𝓘(ℝ, E) (ζ ∘ L ∘ (Subtype.val : openHalfSpace e → E)) x‖ ^ 2 =
        ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2 :=
    congrArg (· ^ 2) (norm_mgradient_comp_val _ hu x)
  have hint : ∫ x : openHalfSpace e, ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2
      ∂riemannianVolume 𝓘(ℝ, E) (openHalfSpace e) =
        ∫ x in {x | 0 < ⟪e, x⟫_ℝ}, ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2 := by
    rw [← coe_openHalfSpace, ← map_val_riemannianVolume_opens, hemb.integral_map]
  have h5 : (1 / 5 : ℝ≥0) = 1 / 4 / (1 + 1 / 4) := by
    apply NNReal.eq
    push_cast
    norm_num
  rw [h5]
  refine ambientTest_strictStability_of_le_weightMass
    (immersionSecondFundamentalFormAt_linearIsometry_comp_val L _) ?_ ?_
  · simp only [hgrad]
    refine (hemb.integrable_map_iff (g := fun x ↦ ‖fderiv ℝ (ζ ∘ L) x‖ ^ 2)).1 ?_
    rw [map_val_riemannianVolume_opens]
    exact hGi.restrict
  · simp only [hgrad]
    rw [ambientTestWeightMass_halfSpace L hw hu.continuous.measurable, hint]
    refine le_of_eq_of_le ?_ (hu.ofReal_mul_setLIntegral_inv_enorm_inner_sq_mul_sq_le
      (μ := volume) hc he h0)
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num

omit [FiniteDimensional ℝ F] in
/-- **Tests not vanishing on the boundary.** For the weight `w (L x) = |⟪e, x⟫|`, `e` a unit
vector, a continuous test that is not zero at the image of a point of the hyperplane `⟪e, x⟫ = 0`
has infinite inverse-square weighted mass over the half-space. -/
theorem ambientTestWeightMass_halfSpace_eq_top (he : ‖e‖ = 1)
    (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊) {ζ : F → ℝ} (hζ : Continuous ζ) {x₀ : E}
    (hx₀ : ⟪e, x₀⟫_ℝ = 0) (h0 : ζ (L x₀) ≠ 0) :
    ambientTestWeightMass (L ∘ (Subtype.val : openHalfSpace e → E))
      (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w ζ = ⊤ := by
  rw [ambientTestWeightMass_halfSpace L hw (hζ.comp L.continuous).measurable]
  exact setLIntegral_inv_enorm_inner_sq_mul_sq_eq_top he hx₀ (u := ζ ∘ L)
    (hζ.comp L.continuous).continuousAt h0

/-- **Half-spaces are not strictly stable** with the weight given by the distance to the
boundary. -/
theorem not_isAmbientStrictlyStable_halfSpace (he : ‖e‖ = 1)
    (hw : ∀ x, w (L x) = ‖⟪e, x⟫_ℝ‖₊) :
    ¬ IsAmbientStrictlyStable (I := 𝓘(ℝ, E)) ∇₀ (L ∘ (Subtype.val : openHalfSpace e → E))
      (riemannianVolume 𝓘(ℝ, E) (openHalfSpace e)) w := by
  intro h
  let b : ContDiffBump (0 : F) := ⟨1, 2, one_pos, one_lt_two⟩
  refine h.ambientTestWeightMass_ne_top ∇₀ ⟨b, b.contDiff.contMDiff⟩ b.hasCompactSupport ?_
  refine ambientTestWeightMass_halfSpace_eq_top L he hw b.continuous (inner_zero_right e) ?_
  have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  rw [L.map_zero]
  exact this.trans_ne one_ne_zero

end TauCeti
