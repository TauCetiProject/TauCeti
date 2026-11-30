/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.LocallyConvex.Basic
import TauCeti.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrating compactly supported locally convex-valued functions

Integrate a continuous map over its compact support by restricting it to that compact space.
Measurable compact supersets of the support give the same integral. Continuous linear
functionals characterize the integral by ordinary scalar Bochner integrals, and continuous
seminorms satisfy the integral triangle inequality.

This supplies the compactly supported integration in Automorphic Forms on Reductive Groups
§2.1, used by the smooth representation theory of §2.7.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  (μ : Measure X)

/-- Integrate the restriction of a continuous map to a compact carrier against its induced
measure. The carrier must be compact. The Bochner comparison additionally uses measurability. -/
@[expose] noncomputable def compactSetIntegral (f : C(X, E)) (K : Set X)
    (_hK : IsCompact K) : E :=
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  (f.comp ι).compactIntegral (Measure.comap (Subtype.val : K → X) μ)

/-- Integrate a compactly supported continuous map over its topological support. -/
@[expose] noncomputable def compactSupportIntegral (f : C(X, E)) (hf : HasCompactSupport f) : E :=
  f.compactSetIntegral μ (tsupport f) hf

variable [IsFiniteMeasureOnCompacts μ] [OpensMeasurableSpace X] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]

/-- A compatible continuous linear map to a Banach space takes the integral on a measurable
compact carrier to the Bochner integral on that carrier. -/
theorem _root_.ContinuousLinearMap.apply_compactSetIntegral {𝕜 F : Type*} [Semiring 𝕜]
    [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] [CompleteSpace F]
    (L : E →L[𝕜] F) (f : C(X, E)) {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K) :
    L (f.compactSetIntegral μ K hK) = ∫ x in K, L (f x) ∂μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [compactSetIntegral, L.apply_compactIntegral]
  exact integral_subtype_comap hKm (fun x ↦ L (f x))

/-- A compatible continuous linear map to a Banach space takes the compact-support integral
to the Bochner integral of the composite on the whole space. -/
theorem _root_.ContinuousLinearMap.apply_compactSupportIntegral {𝕜 F : Type*} [Semiring 𝕜]
    [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] [CompleteSpace F]
    (L : E →L[𝕜] F) (f : C(X, E)) (hf : HasCompactSupport f) :
    L (f.compactSupportIntegral μ hf) = ∫ x, L (f x) ∂μ := by
  rw [compactSupportIntegral, L.apply_compactSetIntegral μ f hf (isClosed_tsupport _).measurableSet]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, map_zero]

/-- For Banach-valued maps, the compact-support integral is the Bochner integral. -/
theorem compactSupportIntegral_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : C(X, F)) (hf : HasCompactSupport f) :
    f.compactSupportIntegral μ hf = ∫ x, f x ∂μ := by
  simpa only [ContinuousLinearMap.id_apply] using
    (ContinuousLinearMap.id ℝ F).apply_compactSupportIntegral μ f hf

variable [T2Space E]

/-- The compact-set integral is the unique vector whose image under each continuous real
linear functional is the scalar integral on the carrier. -/
theorem eq_compactSetIntegral_iff {f : C(X, E)} {v : E} {K : Set X}
    (hK : IsCompact K) (hKm : MeasurableSet K) :
    v = f.compactSetIntegral μ K hK ↔
      ∀ ℓ : E →L[ℝ] ℝ, ℓ v = ∫ x in K, ℓ (f x) ∂μ := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  simp only [ContinuousLinearMap.apply_compactSetIntegral μ _ f hK hKm]

/-- The compact-support integral is the unique vector whose image under each continuous real
linear functional is the corresponding scalar integral on the whole space. -/
theorem eq_compactSupportIntegral_iff {f : C(X, E)} {v : E} (hf : HasCompactSupport f) :
    v = f.compactSupportIntegral μ hf ↔
      ∀ ℓ : E →L[ℝ] ℝ, ℓ v = ∫ x, ℓ (f x) ∂μ := by
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  simp only [ContinuousLinearMap.apply_compactSupportIntegral μ _ f hf]

/-- Any measurable compact set containing the support gives the same integral. -/
theorem compactSetIntegral_eq_compactSupportIntegral (f : C(X, E))
    {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K) (hs : tsupport f ⊆ K) :
    f.compactSetIntegral μ K hK =
      f.compactSupportIntegral μ (hK.of_isClosed_subset (isClosed_tsupport _) hs) := by
  refine (eq_compactSupportIntegral_iff μ _).2 fun ℓ ↦ ?_
  rw [ℓ.apply_compactSetIntegral μ f hK hKm]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hs hx')), map_zero]

/-- The compact-support integral is additive. -/
@[simp] theorem compactSupportIntegral_add {f g : C(X, E)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    (f + g).compactSupportIntegral μ (hf.add hg) =
      f.compactSupportIntegral μ hf + g.compactSupportIntegral μ hg := by
  refine ((eq_compactSupportIntegral_iff μ (hf.add hg)).2 fun ℓ ↦ ?_).symm
  rw [map_add, ℓ.apply_compactSupportIntegral μ f hf, ℓ.apply_compactSupportIntegral μ g hg]
  simp only [ContinuousMap.add_apply, map_add]
  have h₁ : Integrable (fun x ↦ ℓ (f x)) μ :=
    (ℓ.continuous.comp f.continuous).integrable_of_hasCompactSupport (hf.comp_left (map_zero ℓ))
  have h₂ : Integrable (fun x ↦ ℓ (g x)) μ :=
    (ℓ.continuous.comp g.continuous).integrable_of_hasCompactSupport (hg.comp_left (map_zero ℓ))
  exact (integral_add h₁ h₂).symm

omit [T2Space E] in
/-- A compatible continuous linear map to a complete Hausdorff locally convex space commutes
with compact-support integration. -/
@[simp] theorem _root_.ContinuousLinearMap.compactSupportIntegral_comp_comm
    {𝕜 F : Type*} [Semiring 𝕜] [Module 𝕜 E] [AddCommGroup F] [Module ℝ F] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [LocallyConvexSpace ℝ F] [CompleteSpace F]
    (L : E →L[𝕜] F) (f : C(X, E)) (hf : HasCompactSupport f) :
    ((L : C(E, F)).comp f).compactSupportIntegral μ (hf.comp_left (map_zero L)) =
      L (f.compactSupportIntegral μ hf) := by
  let K := tsupport f
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  have hs : tsupport ((L : C(E, F)).comp f) ⊆ K :=
    tsupport_comp_subset (f := (f : X → E)) (g := L) (map_zero L)
  let : CompactSpace K := isCompact_iff_compactSpace.1 hf
  rw [← compactSetIntegral_eq_compactSupportIntegral μ _ hf hKm hs]
  simp only [compactSupportIntegral, compactSetIntegral]
  rw [← L.compactIntegral_comp_comm, ContinuousMap.comp_assoc]

omit [T2Space E] in
/-- A continuous seminorm of the compact-support integral is bounded by the ordinary integral
of that seminorm. -/
theorem _root_.Seminorm.apply_compactSupportIntegral_le (p : Seminorm ℝ E) (hp : Continuous p)
    (f : C(X, E)) (hf : HasCompactSupport f) :
    p (f.compactSupportIntegral μ hf) ≤ ∫ x, p (f x) ∂μ := by
  let K := tsupport f
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let : CompactSpace K := isCompact_iff_compactSpace.1 hf
  simp only [compactSupportIntegral, compactSetIntegral]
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
@[simp] theorem compactSupportIntegral_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [SMulCommClass ℝ R E] [ContinuousConstSMul R E]
    (c : R) (f : C(X, E)) (hf : HasCompactSupport f) :
    (c • f).compactSupportIntegral μ hf.smul_left = c • f.compactSupportIntegral μ hf := by
  let K := tsupport f
  have hKm : MeasurableSet K := (isClosed_tsupport _).measurableSet
  let : CompactSpace K := isCompact_iff_compactSpace.1 hf
  have hs : tsupport (c • f) ⊆ K :=
    tsupport_smul_subset_right (fun _ : X ↦ c) (f : X → E)
  rw [← compactSetIntegral_eq_compactSupportIntegral μ (c • f) hf hKm hs]
  simp only [compactSupportIntegral, compactSetIntegral]
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have he : (c • f).comp ι = c • f.comp ι := ext fun x ↦ rfl
  rw [he, compactIntegral_smul]

/-- Integrating a jointly continuous family on a fixed compact carrier is continuous
in the parameter. Joint continuity is needed only on the carrier. -/
theorem continuous_compactSetIntegral_of_continuous_uncurry
    {Y : Type*} [TopologicalSpace Y] (f : Y → C(X, E))
    {K : Set X} (hK : IsCompact K)
    (hf : Continuous fun p : Y × K ↦ f p.1 p.2) :
    Continuous fun y ↦ (f y).compactSetIntegral μ K hK := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ι : C(K, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h : Continuous fun y ↦ (f y).comp ι := continuous_of_continuous_uncurry _ hf
  exact (continuous_compactIntegral (μ := Measure.comap (Subtype.val : K → X) μ)).comp h

end ContinuousMap
