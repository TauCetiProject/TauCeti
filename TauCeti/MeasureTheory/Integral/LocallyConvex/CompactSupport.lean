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

This integrates compactly supported continuous test functions with values in a complete
locally convex space, such as `y ↦ a y • π y v` for a compactly supported scalar function `a` and
the orbit map `y ↦ π y v` of a representation `π` on such a space.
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
noncomputable def compactSetIntegral (f : C(X, E)) (K : Set X) (_hK : IsCompact K) : E :=
  (f.restrict K).compactIntegral (Measure.comap (Subtype.val : K → X) μ)

/-- The compact-set integral is the compact-domain integral of the restriction to the carrier. -/
theorem compactSetIntegral_def (f : C(X, E)) (K : Set X) (hK : IsCompact K) :
    f.compactSetIntegral μ K hK =
      (f.restrict K).compactIntegral (Measure.comap (Subtype.val : K → X) μ) :=
  (rfl)

/-- Integrate a compactly supported continuous map over its topological support. -/
noncomputable def compactSupportIntegral (f : C(X, E)) (hf : HasCompactSupport f) : E :=
  f.compactSetIntegral μ (tsupport f) hf.isCompact

/-- The compact-support integral is the compact-set integral over the topological support. -/
theorem compactSupportIntegral_def (f : C(X, E)) (hf : HasCompactSupport f) :
    f.compactSupportIntegral μ hf = f.compactSetIntegral μ (tsupport f) hf.isCompact :=
  (rfl)

omit [Module ℝ E] in
/-- A map vanishing at zero, composed with `f`, has the same integral over any carrier
containing the support of `f` as over the whole space. -/
private theorem setIntegral_comp_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} (hg : g 0 = 0) (f : C(X, E)) {K : Set X}
    (hs : tsupport f ⊆ K) : ∫ x in K, g (f x) ∂μ = ∫ x, g (f x) ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (hs hx'), hg]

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
  rw [compactSetIntegral_def, L.apply_compactIntegral]
  exact integral_subtype_comap hKm (fun x ↦ L (f x))

/-- A compatible continuous linear map to a Banach space takes the compact-support integral
to the Bochner integral of the composite on the whole space. -/
theorem _root_.ContinuousLinearMap.apply_compactSupportIntegral {𝕜 F : Type*} [Semiring 𝕜]
    [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] [CompleteSpace F]
    (L : E →L[𝕜] F) (f : C(X, E)) (hf : HasCompactSupport f) :
    L (f.compactSupportIntegral μ hf) = ∫ x, L (f x) ∂μ := by
  rw [compactSupportIntegral_def,
    L.apply_compactSetIntegral μ f hf.isCompact (isClosed_tsupport _).measurableSet]
  exact setIntegral_comp_eq_integral μ (g := L) (map_zero L) f subset_rfl

/-- For Banach-valued maps, the compact-support integral is the Bochner integral. -/
theorem compactSupportIntegral_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : C(X, F)) (hf : HasCompactSupport f) :
    f.compactSupportIntegral μ hf = ∫ x, f x ∂μ := by
  simpa only [ContinuousLinearMap.id_apply] using
    (ContinuousLinearMap.id ℝ F).apply_compactSupportIntegral μ f hf

/-- A continuous seminorm of the integral on a measurable compact carrier is bounded by the
integral of that seminorm on the carrier. -/
theorem _root_.Seminorm.apply_compactSetIntegral_le (p : Seminorm ℝ E) (hp : Continuous p)
    (f : C(X, E)) {K : Set X} (hK : IsCompact K) (hKm : MeasurableSet K) :
    p (f.compactSetIntegral μ K hK) ≤ ∫ x in K, p (f x) ∂μ := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  rw [compactSetIntegral_def]
  exact (p.apply_compactIntegral_le hp _).trans_eq (integral_subtype_comap hKm fun x ↦ p (f x))

/-- A continuous seminorm of the compact-support integral is bounded by the ordinary integral
of that seminorm. -/
theorem _root_.Seminorm.apply_compactSupportIntegral_le (p : Seminorm ℝ E) (hp : Continuous p)
    (f : C(X, E)) (hf : HasCompactSupport f) :
    p (f.compactSupportIntegral μ hf) ≤ ∫ x, p (f x) ∂μ := by
  rw [compactSupportIntegral_def]
  exact (p.apply_compactSetIntegral_le μ hp f hf.isCompact
    (isClosed_tsupport _).measurableSet).trans_eq
    (setIntegral_comp_eq_integral μ (g := p) (map_zero p) f subset_rfl)

omit [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] in
/-- A continuous real linear functional applied to a compactly supported continuous map is
integrable. -/
private theorem integrable_apply_of_hasCompactSupport (ℓ : E →L[ℝ] ℝ) {f : C(X, E)}
    (hf : HasCompactSupport f) : Integrable (fun x ↦ ℓ (f x)) μ :=
  (ℓ.continuous.comp f.continuous).integrable_of_hasCompactSupport (hf.comp_left (map_zero ℓ))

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
  exact setIntegral_comp_eq_integral μ (g := ℓ) (map_zero ℓ) f hs

/-- Integrating a jointly continuous family on a fixed compact carrier is continuous
in the parameter. Joint continuity is needed only on the carrier. -/
theorem continuous_compactSetIntegral_of_continuous_uncurry
    {Y : Type*} [TopologicalSpace Y] (f : Y → C(X, E))
    {K : Set X} (hK : IsCompact K)
    (hf : Continuous fun p : Y × K ↦ f p.1 p.2) :
    Continuous fun y ↦ (f y).compactSetIntegral μ K hK := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : Continuous fun y ↦ (f y).restrict K := continuous_of_continuous_uncurry _ hf
  simp only [compactSetIntegral_def]
  exact (continuous_compactIntegral (μ := Measure.comap (Subtype.val : K → X) μ)).comp h

/-- The integral on a fixed compact carrier is additive. -/
@[simp] theorem compactSetIntegral_add (f g : C(X, E)) {K : Set X} (hK : IsCompact K) :
    (f + g).compactSetIntegral μ K hK =
      f.compactSetIntegral μ K hK + g.compactSetIntegral μ K hK := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : (f + g).restrict K = f.restrict K + g.restrict K := by ext; simp
  simp only [compactSetIntegral_def, h, compactIntegral_add]

/-- Scalar multiplication by a compatible continuous action commutes with integration on a
fixed compact carrier. -/
@[simp] theorem compactSetIntegral_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [SMulCommClass ℝ R E] [ContinuousConstSMul R E]
    (c : R) (f : C(X, E)) {K : Set X} (hK : IsCompact K) :
    (c • f).compactSetIntegral μ K hK = c • f.compactSetIntegral μ K hK := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : (c • f).restrict K = c • f.restrict K := by ext; simp
  simp only [compactSetIntegral_def, h, compactIntegral_smul]

/-- The integral of zero on a fixed compact carrier is zero. -/
@[simp] theorem compactSetIntegral_zero {K : Set X} (hK : IsCompact K) :
    (0 : C(X, E)).compactSetIntegral μ K hK = 0 := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : (0 : C(X, E)).restrict K = 0 := by ext; simp
  simp only [compactSetIntegral_def, h, compactIntegral_zero]

/-- The integral on a fixed compact carrier commutes with negation. -/
@[simp] theorem compactSetIntegral_neg (f : C(X, E)) {K : Set X} (hK : IsCompact K) :
    (-f).compactSetIntegral μ K hK = -f.compactSetIntegral μ K hK := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : (-f).restrict K = -f.restrict K := by ext; simp
  simp only [compactSetIntegral_def, h, compactIntegral_neg]

/-- The integral on a fixed compact carrier commutes with subtraction. -/
@[simp] theorem compactSetIntegral_sub (f g : C(X, E)) {K : Set X} (hK : IsCompact K) :
    (f - g).compactSetIntegral μ K hK =
      f.compactSetIntegral μ K hK - g.compactSetIntegral μ K hK := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : (f - g).restrict K = f.restrict K - g.restrict K := by ext; simp
  simp only [compactSetIntegral_def, h, compactIntegral_sub]

omit [T2Space E] in
/-- A compatible continuous linear map to a Hausdorff uniform module commutes with integration
on a fixed compact carrier. -/
@[simp] theorem _root_.ContinuousLinearMap.compactSetIntegral_comp_comm
    {𝕜 F : Type*} [Semiring 𝕜] [Module 𝕜 E] [AddCommGroup F] [Module ℝ F] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] [UniformSpace F] [T2Space F]
    (L : E →L[𝕜] F) (f : C(X, E)) {K : Set X} (hK : IsCompact K) :
    ((ContinuousMap.ofClass L).comp f).compactSetIntegral μ K hK =
      L (f.compactSetIntegral μ K hK) := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h : ((ContinuousMap.ofClass L).comp f).restrict K =
      (ContinuousMap.ofClass L).comp (f.restrict K) := by
    ext; simp
  simp only [compactSetIntegral_def, h, L.compactIntegral_comp_comm]

/-- The compact-support integral of zero is zero. -/
@[simp] theorem compactSupportIntegral_zero :
    (0 : C(X, E)).compactSupportIntegral μ HasCompactSupport.zero = 0 :=
  ((eq_compactSupportIntegral_iff μ _).2 fun ℓ ↦ by simp).symm

/-- The compact-support integral is additive. -/
@[simp] theorem compactSupportIntegral_add {f g : C(X, E)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    (f + g).compactSupportIntegral μ (hf.add hg) =
      f.compactSupportIntegral μ hf + g.compactSupportIntegral μ hg := by
  refine ((eq_compactSupportIntegral_iff μ (hf.add hg)).2 fun ℓ ↦ ?_).symm
  rw [map_add, ℓ.apply_compactSupportIntegral μ f hf, ℓ.apply_compactSupportIntegral μ g hg]
  simp only [add_apply, map_add]
  exact (integral_add (integrable_apply_of_hasCompactSupport μ ℓ hf)
    (integrable_apply_of_hasCompactSupport μ ℓ hg)).symm

/-- The compact-support integral commutes with negation. -/
@[simp] theorem compactSupportIntegral_neg {f : C(X, E)} (hf : HasCompactSupport f) :
    (-f).compactSupportIntegral μ hf.neg = -f.compactSupportIntegral μ hf := by
  refine ((eq_compactSupportIntegral_iff μ hf.neg).2 fun ℓ ↦ ?_).symm
  rw [map_neg, ℓ.apply_compactSupportIntegral μ f hf]
  simp only [neg_apply, map_neg, integral_neg]

/-- The compact-support integral commutes with subtraction. -/
@[simp] theorem compactSupportIntegral_sub {f g : C(X, E)}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    (f - g).compactSupportIntegral μ (hf.sub hg) =
      f.compactSupportIntegral μ hf - g.compactSupportIntegral μ hg := by
  refine ((eq_compactSupportIntegral_iff μ (hf.sub hg)).2 fun ℓ ↦ ?_).symm
  rw [map_sub, ℓ.apply_compactSupportIntegral μ f hf, ℓ.apply_compactSupportIntegral μ g hg]
  simp only [sub_apply, map_sub]
  exact (integral_sub (integrable_apply_of_hasCompactSupport μ ℓ hf)
    (integrable_apply_of_hasCompactSupport μ ℓ hg)).symm

omit [T2Space E] in
/-- A compatible continuous linear map to a complete Hausdorff locally convex space commutes
with compact-support integration. -/
@[simp] theorem _root_.ContinuousLinearMap.compactSupportIntegral_comp_comm
    {𝕜 F : Type*} [Semiring 𝕜] [Module 𝕜 E] [AddCommGroup F] [Module ℝ F] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul ℝ F] [T2Space F] [LocallyConvexSpace ℝ F] [CompleteSpace F]
    (L : E →L[𝕜] F) (f : C(X, E)) (hf : HasCompactSupport f) :
    ((ContinuousMap.ofClass L).comp f).compactSupportIntegral μ (hf.comp_left (map_zero L)) =
      L (f.compactSupportIntegral μ hf) := by
  have hs : tsupport ((ContinuousMap.ofClass L).comp f) ⊆ tsupport f :=
    tsupport_comp_subset (f := (f : X → E)) (g := L) (map_zero L)
  rw [← compactSetIntegral_eq_compactSupportIntegral μ _ hf.isCompact
    (isClosed_tsupport _).measurableSet hs, compactSupportIntegral_def,
    L.compactSetIntegral_comp_comm μ]

/-- Scalar multiplication by a compatible continuous action commutes with integration. -/
@[simp] theorem compactSupportIntegral_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    [SMulCommClass ℝ R E] [ContinuousConstSMul R E]
    (c : R) (f : C(X, E)) (hf : HasCompactSupport f) :
    (c • f).compactSupportIntegral μ hf.smul_left = c • f.compactSupportIntegral μ hf := by
  have hs : tsupport (c • f) ⊆ tsupport f :=
    tsupport_smul_subset_right (fun _ : X ↦ c) (f : X → E)
  rw [← compactSetIntegral_eq_compactSupportIntegral μ (c • f) hf.isCompact
    (isClosed_tsupport _).measurableSet hs]
  simp only [compactSupportIntegral_def, compactSetIntegral_smul]

/-- If a continuous map with compact support takes its values in a closed subspace, then so does its
integral. -/
theorem compactSupportIntegral_mem {W : Submodule ℝ E} (hW : IsClosed (W : Set E)) {f : C(X, E)}
    (hf : HasCompactSupport f) (h : ∀ x, f x ∈ W) : f.compactSupportIntegral μ hf ∈ W := by
  have := hW.completeSpace_coe
  have : IsUniformAddGroup W := W.toAddSubgroup.isUniformAddGroup
  let g : C(X, W) := ⟨fun x ↦ ⟨f x, h x⟩, f.continuous.subtype_mk h⟩
  have hg : HasCompactSupport g :=
    hf.mono' fun x hx ↦ subset_closure fun h0 ↦ hx (Subtype.ext h0)
  have hfg : (ContinuousMap.ofClass W.subtypeL).comp g = f := by ext; simp [g]
  have hW := W.subtypeL.compactSupportIntegral_comp_comm μ g hg
  simp only [hfg, Submodule.subtypeL_apply] at hW
  exact hW ▸ Subtype.property _

end ContinuousMap
