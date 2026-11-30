/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.MeasureTheory.Integral.LocallyConvex
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrating compactly supported locally convex-valued functions

A continuous map of compact support on a possibly noncompact space takes values in a complete
Hausdorff locally convex space. Integrate its restriction to the compact support by the existing
compact-domain Riemann sums. The result is unchanged if any larger measurable compact carrier is
used, continuous linear functionals give the ordinary scalar Bochner integral, and continuous
seminorms satisfy the integral triangle inequality.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  (μ : Measure X)

/-- Restrict a continuous map to a compact set and integrate against the measure induced on
that set. -/
noncomputable def compactSetIntegral (f : C(X, E)) (K : Set X) : E :=
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  (f.comp ι).compactIntegral (Measure.comap (Subtype.val : K → X) μ)

/-- Integrate a continuous map over its compact support. -/
noncomputable def compactSupportIntegral (f : C(X, E)) : E :=
  f.compactSetIntegral μ (tsupport f)

variable [IsFiniteMeasureOnCompacts μ]

private theorem isFiniteMeasure_comap_compact {K : Set X} (hK : IsCompact K)
    (hKm : MeasurableSet K) : IsFiniteMeasure (Measure.comap (Subtype.val : K → X) μ) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtypeVal hKm).comap_apply, Subtype.coe_image_univ]
  exact hK.measure_lt_top

variable [OpensMeasurableSpace X] [IsUniformAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] [CompleteSpace E]

/-- A continuous linear map to a Banach space takes the integral on a compact carrier to the
Bochner integral on that carrier. -/
theorem apply_compactSetIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F) (f : C(X, E)) {K : Set X} (hK : IsCompact K)
    (hKm : MeasurableSet K) :
    L (f.compactSetIntegral μ K) = ∫ x in K, L (f x) ∂μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let : IsFiniteMeasure (Measure.comap (Subtype.val : K → X) μ) :=
    isFiniteMeasure_comap_compact μ hK hKm
  rw [compactSetIntegral, L.apply_compactIntegral]
  exact integral_subtype_comap hKm (fun x ↦ L (f x))

/-- A continuous linear map to a Banach space takes the compact-support integral to the
Bochner integral of the composite on the whole space. -/
theorem apply_compactSupportIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F) (f : C(X, E)) (hf : HasCompactSupport f) :
    L (f.compactSupportIntegral μ) = ∫ x, L (f x) ∂μ := by
  rw [compactSupportIntegral, apply_compactSetIntegral μ L f hf (isClosed_tsupport _).measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, map_zero]

/-- For Banach-valued functions, the compact-support integral is the Bochner integral. -/
theorem compactSupportIntegral_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : C(X, F)) (hf : HasCompactSupport f) :
    f.compactSupportIntegral μ = ∫ x, f x ∂μ := by
  simpa only [ContinuousLinearMap.id_apply] using
    apply_compactSupportIntegral μ (ContinuousLinearMap.id ℝ F) f hf

variable [T2Space E]

/-- Any measurable compact set containing the support gives the same integral. -/
theorem compactSetIntegral_eq_compactSupportIntegral (f : C(X, E)) (hf : HasCompactSupport f)
    {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K) (hs : tsupport f ⊆ K) :
    f.compactSetIntegral μ K = f.compactSupportIntegral μ := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro ℓ
  rw [apply_compactSetIntegral μ ℓ f hK hKm, apply_compactSupportIntegral μ ℓ f hf]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hs hx')), map_zero]

/-- The compact-support integral is additive. -/
theorem compactSupportIntegral_add {f g : C(X, E)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    (f + g).compactSupportIntegral μ =
      f.compactSupportIntegral μ + g.compactSupportIntegral μ := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro ℓ
  rw [map_add, apply_compactSupportIntegral μ ℓ (f + g) (hf.add hg),
    apply_compactSupportIntegral μ ℓ f hf, apply_compactSupportIntegral μ ℓ g hg]
  simp only [ContinuousMap.add_apply, map_add]
  have h₁ : Integrable (fun x ↦ ℓ (f x)) μ :=
    (ℓ.continuous.comp f.continuous).integrable_of_hasCompactSupport (hf.comp_left (map_zero ℓ))
  have h₂ : Integrable (fun x ↦ ℓ (g x)) μ :=
    (ℓ.continuous.comp g.continuous).integrable_of_hasCompactSupport (hg.comp_left (map_zero ℓ))
  exact integral_add h₁ h₂

omit [T2Space E] in
/-- Continuous linear maps between complete Hausdorff locally convex spaces commute with
compact-support integration. -/
theorem compactSupportIntegral_comp_comm {F : Type*} [AddCommGroup F] [Module ℝ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    [LocallyConvexSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F)
    (f : C(X, E)) (hf : HasCompactSupport f) :
    ((L : C(E, F)).comp f).compactSupportIntegral μ =
      L (f.compactSupportIntegral μ) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
  intro ℓ
  rw [apply_compactSupportIntegral μ ℓ _ (hf.comp_left (map_zero L)),
    ← ContinuousLinearMap.comp_apply, apply_compactSupportIntegral μ (ℓ.comp L) f hf]
  simp only [ContinuousMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.coe_ofClass]

omit [T2Space E] in
/-- A continuous seminorm of the compact-support integral is bounded by the ordinary integral
of that seminorm. -/
theorem seminorm_compactSupportIntegral_le (p : Seminorm ℝ E) (hp : Continuous p)
    (f : C(X, E)) (hf : HasCompactSupport f) :
    p (f.compactSupportIntegral μ) ≤ ∫ x, p (f x) ∂μ := by
  let K := tsupport f
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let : CompactSpace K := isCompact_iff_compactSpace.1 hf
  let : IsFiniteMeasure (Measure.comap (Subtype.val : K → X) μ) :=
    isFiniteMeasure_comap_compact μ hf hKm
  rw [compactSupportIntegral, compactSetIntegral]
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  refine (p.apply_compactIntegral_le (μ := Measure.comap (Subtype.val : K → X) μ)
    hp (f.comp ι)).trans_eq ?_
  have h : (∫ x : K, p ((f.comp ι) x) ∂(Measure.comap (Subtype.val : K → X) μ)) =
      ∫ x in K, p (f x) ∂μ := integral_subtype_comap hKm (fun x ↦ p (f x))
  rw [h]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, map_zero]


/-- Scalar multiplication by a compatible continuous action commutes with integration. -/
theorem compactSupportIntegral_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [SMulCommClass ℝ R E] [ContinuousConstSMul R E]
    (c : R) (f : C(X, E)) (hf : HasCompactSupport f) :
    (c • f).compactSupportIntegral μ = c • f.compactSupportIntegral μ := by
  let K := tsupport f
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let : CompactSpace K := isCompact_iff_compactSpace.1 hf
  let : IsFiniteMeasure (Measure.comap (Subtype.val : K → X) μ) :=
    isFiniteMeasure_comap_compact μ hf hKm
  have hs : tsupport (c • f) ⊆ K :=
    tsupport_smul_subset_right (fun _ : X ↦ c) (f : X → E)
  rw [← compactSetIntegral_eq_compactSupportIntegral μ (c • f) hf.smul_left hf hKm hs]
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  change (((c • f).comp ι).compactIntegral (Measure.comap (Subtype.val : K → X) μ)) =
    c • (f.comp ι).compactIntegral (Measure.comap (Subtype.val : K → X) μ)
  have he : (c • f).comp ι = c • f.comp ι := ext fun x ↦ rfl
  rw [he, compactIntegral_smul]

/-- Integrating a jointly continuous family on a fixed measurable compact carrier is continuous
in the parameter. Joint continuity is needed only on the carrier. -/
theorem continuous_compactSetIntegral_of_continuous_uncurry
    {Y : Type*} [TopologicalSpace Y] (f : Y → C(X, E))
    {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K)
    (hf : Continuous fun p : Y × K ↦ f p.1 p.2) :
    Continuous fun y ↦ (f y).compactSetIntegral μ K := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let : IsFiniteMeasure (Measure.comap (Subtype.val : K → X) μ) :=
    isFiniteMeasure_comap_compact μ hK hKm
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h : Continuous fun y ↦ (f y).comp ι := continuous_of_continuous_uncurry _ hf
  exact (continuous_compactIntegral (μ := Measure.comap (Subtype.val : K → X) μ)).comp h

end ContinuousMap
