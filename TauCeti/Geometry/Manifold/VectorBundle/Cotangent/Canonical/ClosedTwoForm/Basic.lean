/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Holomorphic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Contraction
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ModelSpace
public import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange

/-!
# Real parts of canonical two-forms

The inverse of real part on forms of type (2,0) is twice the native type projection
of the complex inclusion of a real form. On J-anti-invariant real two-forms this has
value α(v,w) − i α(Jv,w), with the smooth structure of the original form bundle.
-/

public noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CanonicalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

open SmoothAlmostComplexStructure

/-- The real two-forms anti-invariant under the native complex structure. -/
def antiInvariantForms : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ 2) where
  carrier := {α | ∀ x v w, α.val x ![ofComplexManifold E M x v,
    ofComplexManifold E M x w] = -α.val x ![v, w]}
  zero_mem' := by simp
  add_mem' := by
    intro α β hα hβ x v w
    change α.val x ![_, _] + β.val x ![_, _] = -(α.val x ![v, w] + β.val x ![v, w])
    rw [hα, hβ, neg_add]
  smul_mem' := by
    intro c α hα x v w
    change c • α.val x ![_, _] = -(c • α.val x ![v, w])
    rw [hα, smul_neg]

/-- The smooth candidate inverse of real part, on the original real form bundle. -/
@[expose]
def fromReal (α : SmoothForm 𝓘(ℝ, E) M ℝ 2) : SmoothForm 𝓘(ℝ, E) M ℂ 2 :=
  (2 : ℂ) • (ofComplexManifold E M).typeProjection 2 0
    (SmoothForm.mapCoeff Complex.ofRealCLM α)

/-- The inverse has pure type (2,0). -/
theorem isOfType_fromReal (α : SmoothForm 𝓘(ℝ, E) M ℝ 2) :
    (fromReal α).IsOfType (ofComplexManifold E M) 2 0 :=
  ((ofComplexManifold E M).isOfType_typeProjection (by decide) _).smul 2

/-- The pointwise formula for the candidate inverse before imposing anti-invariance. -/
theorem fromReal_apply (α : SmoothForm 𝓘(ℝ, E) M ℝ 2) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (fromReal α).val x ![v,w] = (2 : ℂ)⁻¹ *
      ((α.val x ![v,w] : ℂ) - α.val x ![ofComplexManifold E M x v,
        ofComplexManifold E M x w] - Complex.I *
        (α.val x ![ofComplexManifold E M x v,w] +
          α.val x ![v,ofComplexManifold E M x w])) := by
  simp only [fromReal, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    SmoothAlmostComplexStructure.coe_typeProjection, smul_apply,
    smul_eq_mul]
  rw [ContinuousLinearMap.typeProjection_two_zero_apply
    ((ofComplexManifold E M).apply_apply x)]
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

/-- Anti-invariance puts J in either argument with the same sign. -/
theorem apply_J_left_eq_apply_J_right
    (α : antiInvariantForms (E := E) (M := M)) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    α.val.val x ![ofComplexManifold E M x v,w] =
      α.val.val x ![v,ofComplexManifold E M x w] := by
  have h := α.property x v (ofComplexManifold E M x w)
  rw [(ofComplexManifold E M).apply_apply] at h
  have hn : α.val.val x ![ofComplexManifold E M x v,-w] =
      -α.val.val x ![ofComplexManifold E M x v,w] := by
    have he : Function.update ![ofComplexManifold E M x v,w] 1 (-w) =
        ![ofComplexManifold E M x v,-w] := by ext i; fin_cases i <;> rfl
    have he' : Function.update ![ofComplexManifold E M x v,w] 1 w =
        ![ofComplexManifold E M x v,w] := by ext i; fin_cases i <;> rfl
    simpa only [he, he', ContinuousAlternatingMap.coe_toAlternatingMap] using
      (α.val.val x).toAlternatingMap.map_update_neg ![ofComplexManifold E M x v,w] 1 w
  exact neg_injective (hn.symm.trans h)

/-- The inverse formula has the negative imaginary sign for the native J. -/
theorem fromReal_apply_antiInvariant (α : antiInvariantForms (E := E) (M := M)) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (fromReal α.val).val x ![v,w] = (α.val.val x ![v,w] : ℂ) -
      Complex.I * α.val.val x ![ofComplexManifold E M x v,w] := by
  rw [fromReal_apply, α.property, ← apply_J_left_eq_apply_J_right α]
  push_cast
  ring

/-- Taking the real part of the inverse recovers the original real form. -/
theorem realPart_fromReal (α : antiInvariantForms (E := E) (M := M)) :
    SmoothForm.mapCoeff Complex.reCLM (fromReal α.val) = α.val := by
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  rw [SmoothForm.mapCoeff_val_apply]
  change Complex.re ((fromReal α.val).val x ![v 0,v 1]) = α.val.val x ![v 0,v 1]
  rw [fromReal_apply_antiInvariant]
  simp

/-- A type (2,0) form is complex-linear in its first tangent argument. -/
theorem twoZero_apply_J_left {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    Ω.val x ![ofComplexManifold E M x v,w] = Complex.I * Ω.val x ![v,w] := by
  have he : Function.update ![v,w] 0 (ofComplexManifold E M x v) =
      ![ofComplexManifold E M x v,w] := by ext i; fin_cases i <;> rfl
  simpa only [Matrix.cons_val_zero, he, smul_eq_mul] using
    (hΩ.apply x).apply_update_eq_I_smul ((ofComplexManifold E M).apply_apply x) ![v,w] 0

/-- A type (2,0) form is complex-linear in its second tangent argument. -/
theorem twoZero_apply_J_right {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    Ω.val x ![v,ofComplexManifold E M x w] = Complex.I * Ω.val x ![v,w] := by
  have he : Function.update ![v,w] 1 (ofComplexManifold E M x w) =
      ![v,ofComplexManifold E M x w] := by ext i; fin_cases i <;> rfl
  simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, he, smul_eq_mul] using
    (hΩ.apply x).apply_update_eq_I_smul ((ofComplexManifold E M).apply_apply x) ![v,w] 1

/-- The real part of a type (2,0) form is anti-invariant. -/
theorem realPart_mem_antiInvariant {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) :
    SmoothForm.mapCoeff Complex.reCLM Ω ∈ antiInvariantForms (E := E) (M := M) := by
  intro x v w
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply]
  rw [twoZero_apply_J_left hΩ, twoZero_apply_J_right hΩ]
  simp [← mul_assoc]

/-- The inverse of real part recovers the original form of pure type (2,0). -/
theorem fromReal_realPart {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) :
    fromReal (SmoothForm.mapCoeff Complex.reCLM Ω) = Ω := by
  let α : antiInvariantForms (E := E) (M := M) := ⟨_,realPart_mem_antiInvariant hΩ⟩
  apply Subtype.ext
  funext x
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, fromReal_apply_antiInvariant α]
  simp only [α, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply]
  rw [twoZero_apply_J_left hΩ]
  apply Complex.ext <;> simp

/-- Real part identifies smooth forms of type (2,0) with anti-invariant real forms. -/
@[expose]
def smoothRealPartEquiv :
    (ofComplexManifold E M).typeForms (F := ℂ) 2 0 ≃ₗ[ℝ]
      antiInvariantForms (E := E) (M := M) where
  toFun Ω := ⟨SmoothForm.mapCoeff Complex.reCLM Ω.val,
    realPart_mem_antiInvariant ((ofComplexManifold E M).mem_typeForms 2 0 _ |>.1 Ω.property)⟩
  invFun α := ⟨fromReal α.val,
    ((ofComplexManifold E M).mem_typeForms 2 0 _).2 (isOfType_fromReal α.val)⟩
  left_inv Ω := Subtype.ext (fromReal_realPart
    ((ofComplexManifold E M).mem_typeForms 2 0 _ |>.1 Ω.property))
  right_inv α := Subtype.ext (realPart_fromReal α)
  map_add' Ω Ψ := Subtype.ext (map_add _ Ω.val Ψ.val)
  map_smul' c Ω := Subtype.ext (map_smul _ c Ω.val)

/-- On its original form carrier, the equivalence is coefficient real part. -/
@[simp]
theorem smoothRealPartEquiv_apply
    (Ω : (ofComplexManifold E M).typeForms (F := ℂ) 2 0) :
    (smoothRealPartEquiv Ω).val = SmoothForm.mapCoeff Complex.reCLM Ω.val := rfl

/-- On its original form carrier, the inverse is the native type projection. -/
@[simp]
theorem smoothRealPartEquiv_symm_apply (α : antiInvariantForms (E := E) (M := M)) :
    (smoothRealPartEquiv.symm α).val = fromReal α.val := rfl

/-- A real alternating form of type (k,0) is a complex alternating form on the same vectors. -/
@[expose]
def complexFormOfType {k : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℂ)
    (hφ : φ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) k 0) :
    E [⋀^Fin k]→L[ℂ] ℂ where
  toFun := φ
  map_update_add' := φ.map_update_add'
  map_update_smul' m i c x := by
    convert hφ.map_update_smul (Function.update m i x) i c using 1
    congr 1
    ext j
    by_cases hj : j = i <;> simp [Function.update, hj]
  map_eq_zero_of_eq' := φ.map_eq_zero_of_eq'
  cont := φ.cont

/-- The inverse native tangent charts over ℝ and ℂ act on the same vectors. -/
theorem symmL_tangent_real_eq_complex {x₀ x : M}
    (hx : x ∈ (chartAt E x₀).source) (v : E) :
    (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x v =
      (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ x v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,
    TangentBundle.symmL_trivializationAt_eq_core hx]
  change tangentCoordChange 𝓘(ℝ, E) x₀ x x v = tangentCoordChange 𝓘(ℂ, E) x₀ x x v
  exact tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ
    ⟨hx, mem_chart_source E x⟩ v

/-- A pure top-degree form determines a section of the existing complex canonical bundle.
This is the complex alternating map on the same native tangent vectors. -/
@[expose]
def canonicalSectionOfType
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0) :
    ∀ x, CanonicalBundle 𝓘(ℂ, E) M x := fun x ↦
  complexFormOfType (E := E) (Ω.val x) (by
    have hx := hΩ.apply x
    rwa [toEndomorphism_ofComplexManifold] at hx)

/-- The native canonical section and the original form evaluate on the same vectors. -/
@[simp]
theorem canonicalSectionOfType_apply
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (x : M) (v : Fin (Module.finrank ℂ E) → E) :
    canonicalSectionOfType Ω hΩ x v = Ω.val x v := rfl

/-- Scalar restriction of the native complex fibre recovers the original real fibre map. -/
theorem restrictScalars_canonicalSectionOfType
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0) (x : M) :
    (canonicalSectionOfType Ω hΩ x).restrictScalars ℝ = Ω.val x := by
  ext v
  rfl

/-- The existing canonical-bundle chart and the native real form chart agree by scalar
restriction, not by a replacement topology or atlas. -/
theorem canonicalSectionOfType_trivialization
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    {x₀ x : M} (hx : x ∈ (chartAt E x₀).source) :
    ((FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
      (CanonicalBundle 𝓘(ℂ, E) M) x₀ ⟨x, canonicalSectionOfType Ω hΩ x⟩).2).restrictScalars ℝ =
    (FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ)
      (fun y ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ)
      x₀ ⟨x, Ω.val x⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  ext v
  change Ω.val x
    (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ x (v i)) =
    Ω.val x (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x (v i))
  congr 1
  funext i
  exact (symmL_tangent_real_eq_complex hx (v i)).symm

/-- The canonical section is smooth over the underlying real manifold, with the existing
canonical-bundle topology and atlas. The chart inclusion is the scalar-restriction isometry. -/
theorem contMDiff_canonicalSectionOfType
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0) :
    ContMDiff 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
        x (canonicalSectionOfType Ω hΩ x)) := by
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  let L := ContinuousAlternatingMap.restrictScalarsLI ℝ
    (𝕜 := ℂ) (E := E) (F := ℂ) (ι := Fin (Module.finrank ℂ E))
  have hr := (Bundle.contMDiffAt_section_iff x₀).1 (Ω.contMDiff x₀)
  have hc : ContMDiffAt 𝓘(ℝ, E)
      𝓘(ℝ, E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ) ∞
      (fun x ↦ L ((FiberBundle.trivializationAt
        (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M) x₀
        ⟨x, canonicalSectionOfType Ω hΩ x⟩).2)) x₀ :=
    hr.congr_of_eventuallyEq ((chartAt E x₀).open_source.eventually_mem
      (mem_chart_source E x₀) |>.mono fun x hx ↦
        (canonicalSectionOfType_trivialization Ω hΩ hx))
  rw [contMDiffAt_iff_contDiffAt_comp_extChartAt_symm] at hc ⊢
  exact (L.comp_contDiffAt_iff L.isometry.isClosedEmbedding.isClosed_range).1 hc

/-- A pure top-degree smooth form, as a smooth section of the original canonical bundle. -/
@[expose]
def smoothCanonicalSectionOfType
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0) :
    ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) where
  toFun := canonicalSectionOfType Ω hΩ
  contMDiff_toFun := contMDiff_canonicalSectionOfType Ω hΩ

/-- Restrict a native complex canonical fibre to the actual real tangent fibre. -/
@[expose]
def realCanonicalFibre (x : M) (φ : CanonicalBundle 𝓘(ℂ, E) M x) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ :=
  (φ : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ).restrictScalars ℝ

/-- Restriction of an arbitrary native canonical section commutes with the existing charts. -/
theorem canonicalSection_trivialization_restrictScalars
    (s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) {x₀ x : M}
    (hx : x ∈ (chartAt E x₀).source) :
    ((FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
      (CanonicalBundle 𝓘(ℂ, E) M) x₀ ⟨x, s x⟩).2).restrictScalars ℝ =
    (FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ)
      (fun y ↦ TangentSpace 𝓘(ℝ, E) y [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ)
      x₀ ⟨x, realCanonicalFibre x (s x)⟩).2 := by
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  ext v
  change s x (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ x (v i)) =
    s x (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ x (v i))
  congr 1
  funext i
  exact (symmL_tangent_real_eq_complex hx (v i)).symm

/-- A smooth native canonical section gives a smooth form on the same underlying real manifold. -/
theorem isSmoothForm_restrictScalars_canonicalSection
    (s : ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    IsSmoothForm 𝓘(ℝ, E) ∞ (fun x ↦ realCanonicalFibre x (s x)) := by
  rw [isSmoothForm_def]
  intro x₀
  rw [Bundle.contMDiffAt_section_iff]
  let L := ContinuousAlternatingMap.restrictScalarsLI ℝ
    (𝕜 := ℂ) (E := E) (F := ℂ) (ι := Fin (Module.finrank ℂ E))
  have hs := (Bundle.contMDiffAt_section_iff x₀).1 (s.contMDiff x₀)
  exact (L.contDiff.comp_contMDiffAt hs).congr_of_eventuallyEq
    ((chartAt E x₀).open_source.eventually_mem (mem_chart_source E x₀) |>.mono fun x hx ↦
      (canonicalSection_trivialization_restrictScalars s hx).symm)

/-- The scalar-restricted native canonical section, as an actual smooth real-tangent form. -/
@[expose]
def smoothFormOfCanonicalSection
    (s : ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E) :=
  ⟨fun x ↦ realCanonicalFibre x (s x),
    (isSmoothForm_restrictScalars_canonicalSection s).mem_smoothBundleForms⟩

/-- A native complex alternating section has type (n,0) after scalar restriction. -/
theorem isOfType_smoothFormOfCanonicalSection
    (s : ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    (smoothFormOfCanonicalSection s).IsOfType (ofComplexManifold E M)
      (Module.finrank ℂ E) 0 := by
  apply SmoothForm.isOfType_iff_forall.2
  refine ⟨Nat.add_zero _, fun x ↦ ?_⟩
  rw [toEndomorphism_ofComplexManifold]
  apply ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul (V := E)
  intro v i
  change (s x : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
    (Function.update (v : Fin (Module.finrank ℂ E) → E) i (Complex.I • (v i : E))) =
    Complex.I • s x v
  convert (s x : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ).map_update_smul v i Complex.I (v i) using 1
  · congr 1
  · congr 2
    ext j
    by_cases hj : j = i
    · subst j
      simp [Function.update]
    · simp [Function.update, hj]

/-- The smooth-section-to-form and form-to-section constructions are inverse on actual forms. -/
theorem smoothFormOfCanonicalSection_smoothCanonicalSectionOfType
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0) :
    smoothFormOfCanonicalSection (smoothCanonicalSectionOfType Ω hΩ) = Ω := by
  apply Subtype.ext
  funext x
  exact restrictScalars_canonicalSectionOfType Ω hΩ x

/-- The inverse law also holds on the original native canonical section carrier. -/
theorem smoothCanonicalSectionOfType_smoothFormOfCanonicalSection
    (s : ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    smoothCanonicalSectionOfType (smoothFormOfCanonicalSection s)
      (isOfType_smoothFormOfCanonicalSection s) = s := by
  apply DFunLike.ext
  intro x
  ext v
  rfl

local instance canonicalVectorBundle_real :
    VectorBundle ℝ (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) (CanonicalBundle 𝓘(ℂ, E) M) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- Pure top-degree smooth forms and smooth sections of the native canonical bundle are
real-linearly equivalent, with their original smooth bundle charts. -/
@[expose]
def smoothCanonicalSectionEquiv :
    (ofComplexManifold E M).typeForms (F := ℂ) (Module.finrank ℂ E) 0 ≃ₗ[ℝ]
    ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) where
  toFun Ω := smoothCanonicalSectionOfType Ω.val
    (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property)
  invFun s := ⟨smoothFormOfCanonicalSection s,
    ((ofComplexManifold E M).mem_typeForms _ _ _).2 (isOfType_smoothFormOfCanonicalSection s)⟩
  left_inv Ω := Subtype.ext (smoothFormOfCanonicalSection_smoothCanonicalSectionOfType _ _)
  right_inv s := smoothCanonicalSectionOfType_smoothFormOfCanonicalSection s
  map_add' Ω Ψ := by
    apply DFunLike.ext
    intro x
    ext v
    rfl
  map_smul' c Ω := by
    apply DFunLike.ext
    intro x
    ext v
    rfl

/-- Transport only the degree index of the native smooth-section equivalence. -/
@[expose]
def smoothCanonicalSectionEquivOfDegree {k : ℕ} (hk : Module.finrank ℂ E = k) :
    (ofComplexManifold E M).typeForms (F := ℂ) k 0 ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) := by
  cases hk
  exact smoothCanonicalSectionEquiv

/-- Degree transport of the native smooth-section inverse preserves the same fibre form. -/
theorem smoothCanonicalSectionEquivOfDegree_symm_val {k : ℕ} (hk : Module.finrank ℂ E = k)
    (s : ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    ((smoothCanonicalSectionEquivOfDegree hk).symm s).val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hk
        (smoothFormOfCanonicalSection s) := by
  cases hk
  rfl

/-- The same native canonical-section equivalence in complex dimension two. The bundle,
its topology and its atlas are the original ones. -/
@[expose]
def surfaceSmoothCanonicalSectionEquiv (hE : Module.finrank ℂ E = 2) :
    (ofComplexManifold E M).typeForms (F := ℂ) 2 0 ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) := by
  exact smoothCanonicalSectionEquivOfDegree hE

/-- A holomorphic smooth section of the existing canonical bundle is smooth over the
underlying real manifold, with its original total-space topology and bundle atlas. -/
@[expose]
def realSmoothOfHolomorphicSection
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    ContMDiffSection 𝓘(ℝ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) :=
  ⟨s, by
    simpa only [ModelWithCorners.restrictScalars_prod,
      modelWithCornersSelf_restrictScalars] using s.contMDiff.restrictScalars ℝ⟩

/-- A type (3,0) form vanishes on an actual complex surface. -/
theorem eq_zero_of_type_three_zero (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 3}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 3 0) : Ω = 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  apply Subtype.ext
  funext x
  have hx := hΩ.apply x
  rw [toEndomorphism_ofComplexManifold] at hx
  have hzero := (complexFormOfType (E := E) (Ω.val x : E [⋀^Fin 3]→L[ℝ] ℂ) hx).eq_zero_of_finrank_lt
    (by simp [hE])
  ext v
  exact congrArg (fun φ : E [⋀^Fin 3]→L[ℂ] ℂ ↦ φ v) hzero

/-- On a complex surface the exterior derivative of a canonical type form is its ∂bar. -/
theorem mextDeriv_eq_delBar (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) :
    mextDerivₗ 𝓘(ℝ, E) 2 Ω = (ofComplexManifold E M).delBar Ω := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    eq_zero_of_type_three_zero hE hΩ.del, zero_add]

/-- The derivative of a canonical type form on a complex surface has type (2,1). -/
theorem isOfType_mextDeriv (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) :
    (mextDerivₗ 𝓘(ℝ, E) 2 Ω).IsOfType (ofComplexManifold E M) 2 1 := by
  rw [mextDeriv_eq_delBar hE hΩ]
  exact hΩ.delBar

/-- A pure type form whose real part vanishes is the negative of its coefficient conjugate. -/
theorem conjugate_eq_neg_of_realPart_eq_zero {k : ℕ} {Ω : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hΩ : SmoothForm.mapCoeff Complex.reCLM Ω = 0) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) Ω = -Ω := by
  apply Subtype.ext
  funext x
  ext v
  have h := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) M ℝ k ↦ φ.val x v) hΩ
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply] at h
  apply Complex.ext <;> simp [RoughForm.mapCoeff_apply, h]

/-- Closedness of the real part detects closedness of a canonical type form on a complex surface.
The two conjugate derivative types (2,1) and (1,2) are distinct. -/
theorem realPart_closed_iff (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) :
    mextDerivₗ 𝓘(ℝ, E) 2 (SmoothForm.mapCoeff Complex.reCLM Ω) = 0 ↔
      mextDerivₗ 𝓘(ℝ, E) 2 Ω = 0 := by
  constructor
  · intro hr
    have ht := isOfType_mextDeriv hE hΩ
    have hc := ht.mapCoeff_of_map_smul_conj
      (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (fun c z ↦ by simp [smul_eq_mul])
    rw [SmoothForm.mextDerivₗ_mapCoeff] at hr
    have hn := conjugate_eq_neg_of_realPart_eq_zero hr
    rw [hn] at hc
    have ht' := ht.smul (-1 : ℂ)
    have hneg : (-1 : ℂ) • mextDerivₗ 𝓘(ℝ, E) 2 Ω = -mextDerivₗ 𝓘(ℝ, E) 2 Ω := by
      apply Subtype.ext
      funext x
      ext v
      simp [SmoothForm.smul_toRoughForm]
    rw [hneg] at ht' 
    have h := ht'.eq_zero_of_ne hc (by decide)
    simpa only [neg_eq_zero] using h
  · intro hc
    rw [SmoothForm.mextDerivₗ_mapCoeff, hc, map_zero]

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {u : M → M'}

/-- The inverse of real part commutes with native pseudoholomorphic pullback. -/
theorem mpullback_fromReal (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ u)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') u)
    (α : SmoothForm 𝓘(ℝ, E') M' ℝ 2) :
    SmoothForm.mpullback u hu (fromReal α) = fromReal (SmoothForm.mpullback u hu α) := by
  rw [fromReal, SmoothForm.mpullback_smul,
    SmoothAlmostComplexStructure.mpullback_typeProjection hu hJ,
    SmoothForm.mpullback_mapCoeff]
  rfl

/-- The smooth real-part equivalence commutes with the native type-form pullback. -/
theorem smoothRealPartEquiv_mpullback (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ u)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') u)
    (Ω : (ofComplexManifold E' M').typeForms (F := ℂ) 2 0) :
    (smoothRealPartEquiv (SmoothAlmostComplexStructure.mpullbackType hu hJ 2 0 Ω)).val =
      SmoothForm.mpullback u hu (smoothRealPartEquiv Ω).val := by
  rw [smoothRealPartEquiv_apply, SmoothAlmostComplexStructure.coe_mpullbackType,
    smoothRealPartEquiv_apply, SmoothForm.mpullback_mapCoeff]

end Pullback

section CanonicalPullback

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

/-- Pullback of native canonical sections using the actual complex manifold derivative. -/
@[expose]
def canonicalPullback (u : M → N) (s : ∀ y, CanonicalBundle 𝓘(ℂ, E) N y) :
    ∀ x, CanonicalBundle 𝓘(ℂ, E) M x := fun x ↦
  (s (u x)).compContinuousLinearMap (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) u x)

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Complex canonical pullback and real-tangent pullback use the same derivative on every vector. -/
theorem realCanonicalFibre_canonicalPullback {u : M → N}
    (hu : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) u)
    (s : ∀ y, CanonicalBundle 𝓘(ℂ, E) N y) (x : M)
    (v : Fin (Module.finrank ℂ E) → E) :
    (realCanonicalFibre x (canonicalPullback u s x) : E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ) v =
    (realCanonicalFibre (u x) (s (u x)) : E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ)
      (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) u x (v i)) := by
  change s (u x) (fun i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) u x (v i)) =
    s (u x) (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) u x (v i))
  congr 1
  funext i
  exact ((hu x).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (v i)).symm

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- For an actual biholomorphism, restriction of canonical pullback is the real pullback. -/
theorem realCanonicalFibre_biholomorphicPullback
    (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ∀ y, CanonicalBundle 𝓘(ℂ, E) N y) (x : M)
    (v : Fin (Module.finrank ℂ E) → E) :
    (realCanonicalFibre x (canonicalPullback e s x) : E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ) v =
    (realCanonicalFibre (e x) (s (e x)) : E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ)
      (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (v i)) :=
  realCanonicalFibre_canonicalPullback (e.contMDiff.mdifferentiable (by simp)) s x v

end CanonicalPullback

/-- The scalar coefficient of a section in the existing canonical-bundle chart. -/
@[expose]
def canonicalCoefficient (s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) : M → ℂ := fun x ↦
  (FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
    (CanonicalBundle 𝓘(ℂ, E) M) x₀ ⟨x, s x⟩).2 b

/-- In a native canonical chart the section is its scalar coefficient times the native frame. -/
theorem canonicalSection_eq_coefficient_smul (s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x)
    (x₀ : M) (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) {x : M}
    (hx : x ∈ (chartAt E x₀).source) :
    s x = canonicalCoefficient s x₀ b x • coordForm 𝓘(ℂ, E) x₀ b x :=
  eq_smul_coordForm hx (s x)

/-- Holomorphicity of an actual canonical section is detected by its native chart coefficient. -/
theorem mdifferentiableAt_canonicalSection_iff_coefficient
    (s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiableAt 𝓘(ℂ, E)
      (𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ))
      (fun x ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) x (s x)) x₀ ↔
    MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) (canonicalCoefficient s x₀ b) x₀ := by
  rw [mdifferentiableAt_section_iff 𝓘(ℂ, E) s]
  constructor
  · intro h
    have hc := b.topFormEquiv.toContinuousLinearMap.mdifferentiableAt.comp x₀ h
    convert hc using 1
    funext x
    exact (Module.Basis.topFormEquiv_apply b _).symm
  · intro h
    have hc := b.topFormEquiv.symm.toContinuousLinearMap.mdifferentiableAt.comp x₀ h
    simpa only [canonicalCoefficient, Function.comp_def, ← Module.Basis.topFormEquiv_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hc

section OpenCoefficients

variable {U : TopologicalSpace.Opens E}

/-- A native open-domain form read in its original model fibre. -/
@[expose]
def opensModelForm (η : SmoothForm 𝓘(ℝ, E) U ℂ 2) (z : U) : E [⋀^Fin 2]→L[ℝ] ℂ := η.val z

/-- A coefficient of a pure two-form, as an actual smooth zero-form on the same open domain. -/
@[expose]
def opensCoefficient (v w : E) (η : SmoothForm 𝓘(ℝ, E) U ℂ 2) :
    SmoothForm 𝓘(ℝ, E) U ℂ 0 :=
  (4 : ℂ)⁻¹ • SmoothForm.holInteriorOpens w (SmoothForm.holInteriorOpens v η)

/-- The smooth zero-form is the actual coefficient of the pure two-form on constant vectors. -/
theorem opensCoefficient_apply (v w : E) {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0) (z : U) :
    (opensCoefficient v w η).val z 0 = η.val z ![v,w] := by
  have hz : (opensModelForm η z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 2 0 := by
    have h := hη.apply z
    rwa [toEndomorphism_ofComplexManifold] at h
  simp only [opensCoefficient, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    SmoothForm.holInteriorOpens_val]
  change (4 : ℂ)⁻¹ • (ContinuousAlternatingMap.holCurry w
    (ContinuousAlternatingMap.holCurry v (opensModelForm η z))) 0 = opensModelForm η z ![v,w]
  rw [(hz.holCurry v).holCurry_eq_two_smul_curryLeft,
    smul_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    hz.holCurry_eq_two_smul_curryLeft, smul_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  have ht : Matrix.vecCons v (Matrix.vecCons w (0 : Fin 0 → E)) = ![v,w] := by
    ext i
    fin_cases i <;> rfl
  rw [ht]
  norm_num [smul_smul]; ring

/-- Exterior differentiation of the coefficient is obtained by two native holomorphic
contractions, with the two anticommutation signs cancelling. -/
theorem delBar_opensCoefficient (v w : E) (η : SmoothForm 𝓘(ℝ, E) U ℂ 2) :
    (ofComplexManifold E U).delBar (opensCoefficient v w η) =
      (4 : ℂ)⁻¹ • SmoothForm.holInteriorOpens w
        (SmoothForm.holInteriorOpens v ((ofComplexManifold E U).delBar η)) := by
  rw [opensCoefficient, map_smul, SmoothForm.delBar_holInteriorOpens,
    SmoothForm.delBar_holInteriorOpens, map_neg, _root_.neg_neg]

/-- A closed Dolbeault two-form gives a holomorphic native smooth coefficient zero-form. -/
theorem mdifferentiable_opensCoefficient_of_delBar_eq_zero
    (v w : E) {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hd : (ofComplexManifold E U).delBar η = 0) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : U ↦ (opensCoefficient v w η).val z 0) := by
  apply (delBar_ofComplexManifold_eq_zero_iff _).1
  rw [delBar_opensCoefficient, hd, map_zero, map_zero, smul_zero]

/-- A constant complex alternating frame on the same native open domain. -/
@[expose]
def opensConstantFrame (A : E [⋀^Fin 2]→L[ℂ] ℂ) : SmoothForm 𝓘(ℝ, E) U ℂ 2 :=
  ⟨fun _ ↦ A.restrictScalars ℝ, ((isSmoothForm_opens_iff
    (ω₀ := fun _ : E ↦ A.restrictScalars ℝ) (fun _ ↦ rfl)).2
    contDiffOn_const).mem_smoothBundleForms⟩

/-- Constant canonical frames are closed on their actual open domain. -/
theorem mextDeriv_opensConstantFrame (A : E [⋀^Fin 2]→L[ℂ] ℂ) :
    mextDerivₗ 𝓘(ℝ, E) 2 (opensConstantFrame (U := U) A) = 0 := by
  apply Subtype.ext
  rw [mextDerivₗ_apply]
  funext z
  change mextDeriv (I := 𝓘(ℝ, E)) (fun _ : U ↦ A.restrictScalars ℝ) z = 0
  rw [mextDeriv_opens_eq_extDeriv (ω₀ := fun _ : E ↦ A.restrictScalars ℝ)
    (fun _ ↦ rfl)]
  exact congrFun (ContinuousAlternatingMap.extDeriv_const (A.restrictScalars ℝ)) (z : E)

/-- The actual constant frame is of pure canonical type. -/
theorem isOfType_opensConstantFrame (A : E [⋀^Fin 2]→L[ℂ] ℂ) :
    (opensConstantFrame (U := U) A).IsOfType (ofComplexManifold E U) 2 0 := by
  apply SmoothForm.isOfType_iff_forall.2
  refine ⟨by decide, fun z ↦ ?_⟩
  rw [toEndomorphism_ofComplexManifold]
  apply ContinuousAlternatingMap.isOfType_of_apply_update_eq_I_smul (V := E)
  intro v i
  change A (Function.update v i (Complex.I • v i)) = Complex.I • A v
  simpa only [Function.update_eq_self] using A.map_update_smul v i Complex.I (v i)

/-- Constant canonical frames have vanishing Dolbeault derivative on a complex surface. -/
theorem delBar_opensConstantFrame (hE : Module.finrank ℂ E = 2)
    (A : E [⋀^Fin 2]→L[ℂ] ℂ) :
    (ofComplexManifold E U).delBar (opensConstantFrame (U := U) A) = 0 := by
  rw [← mextDeriv_eq_delBar hE (isOfType_opensConstantFrame A)]
  exact mextDeriv_opensConstantFrame A

/-- Native complex two-forms are their coefficient times the determinant frame. -/
theorem opensModelForm_eq_coefficient_det
    (b : Module.Basis (Fin 2) ℂ E) {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0) (z : U) (v : Fin 2 → E) :
    opensModelForm η z v = (opensCoefficient (b 0) (b 1) η).val z 0 * b.det v := by
  let : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  have hz : (opensModelForm η z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 2 0 := by
    have h := hη.apply z
    rwa [toEndomorphism_ofComplexManifold] at h
  have h := (complexFormOfType (opensModelForm η z) hz).apply_eq_det_mul b v
  rw [opensCoefficient_apply _ _ hη]
  have hb : (b : Fin 2 → E) = ![b 0,b 1] := by ext i; fin_cases i <;> rfl
  change opensModelForm η z v = opensModelForm η z ![b 0,b 1] * b.det v
  change opensModelForm η z v = b.det v * opensModelForm η z b at h
  rw [hb] at h
  exact h.trans (mul_comm _ _)

/-- Multiplication by a zero-form in the certified original model fibre. -/
theorem opensModelForm_wedge_zero_apply
    (f : SmoothForm 𝓘(ℝ, E) U ℂ 0) (A : SmoothForm 𝓘(ℝ, E) U ℂ 2)
    (z : U) (v : Fin 2 → E) :
    opensModelForm (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) f A) z v =
      f.val z 0 * opensModelForm A z v := by
  have h := RoughForm.wedgeWith_apply_zero_left (ContinuousLinearMap.mul ℝ ℂ) f.val A.val z v
  have hs := congrArg (fun θ : RoughForm 𝓘(ℝ, E) U ℂ 2 ↦
    (θ z : E [⋀^Fin 2]→L[ℝ] ℂ) v)
    (SmoothForm.coe_wedgeWith (ContinuousLinearMap.mul ℝ ℂ) f A)
  have hh := hs.trans h
  change opensModelForm (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) f A) z v =
    (ContinuousLinearMap.mul ℝ ℂ) (f.val z 0)
      (opensModelForm A z (v ∘ Fin.cast (Nat.zero_add 2).symm)) at hh
  have hv : v ∘ Fin.cast (Nat.zero_add 2).symm = v := by ext i; rfl
  rw [ContinuousLinearMap.mul_apply', hv] at hh
  exact hh

/-- Evaluation of a constant frame in the certified original model fibre. -/
theorem opensModelForm_constant_apply (A : E [⋀^Fin 2]→L[ℂ] ℂ) (z : U) (v : Fin 2 → E) :
    opensModelForm (opensConstantFrame A) z v = A v := rfl

/-- On the actual open domain, the pure form is the product of its smooth coefficient and
its constant determinant frame. -/
theorem opens_eq_coefficient_wedge_frame
    (b : Module.Basis (Fin 2) ℂ E) {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0) :
    η = SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      (opensCoefficient (b 0) (b 1) η) (opensConstantFrame b.continuousDet) := by
  apply Subtype.ext
  funext z
  change opensModelForm η z = opensModelForm
    (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      (opensCoefficient (b 0) (b 1) η) (opensConstantFrame b.continuousDet)) z
  ext v
  rw [opensModelForm_wedge_zero_apply, opensModelForm_constant_apply,
    Module.Basis.continuousDet_apply]
  exact opensModelForm_eq_coefficient_det b hη z v

/-- Vanishing Dolbeault derivative of the actual smooth coefficient implies vanishing of
that of the pure canonical two-form on the same open domain. -/
theorem delBar_eq_zero_of_opensCoefficient
    (hE : Module.finrank ℂ E = 2) (b : Module.Basis (Fin 2) ℂ E)
    {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0)
    (hf : (ofComplexManifold E U).delBar (opensCoefficient (b 0) (b 1) η) = 0) :
    (ofComplexManifold E U).delBar η = 0 := by
  have hd := (ofComplexManifold E U).delBar_wedgeWith
    (μ := ContinuousLinearMap.mul ℝ ℂ)
    (fun c a b ↦ by simp [smul_eq_mul, mul_assoc])
    (fun c a b ↦ by simp [smul_eq_mul, mul_left_comm])
    (opensCoefficient (b 0) (b 1) η) (opensConstantFrame (U := U) b.continuousDet)
  rw [← opens_eq_coefficient_wedge_frame b hη, hf,
    delBar_opensConstantFrame hE] at hd
  simpa using hd

/-- The native degree-zero Cauchy–Riemann criterion detects closed canonical forms on a
complex surface, using their original smooth coefficient zero-form. -/
theorem closed_iff_mdifferentiable_opensCoefficient
    (hE : Module.finrank ℂ E = 2) (b : Module.Basis (Fin 2) ℂ E)
    {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0) :
    mextDerivₗ 𝓘(ℝ, E) 2 η = 0 ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
        (fun z : U ↦ (opensCoefficient (b 0) (b 1) η).val z 0) := by
  rw [mextDeriv_eq_delBar hE hη]
  constructor
  · exact mdifferentiable_opensCoefficient_of_delBar_eq_zero _ _
  · intro hf
    exact delBar_eq_zero_of_opensCoefficient hE b hη
      ((delBar_ofComplexManifold_eq_zero_iff _).2 hf)

/-- Evaluation of a three-form on two holomorphic coordinate directions and one
antiholomorphic direction. Output-scaled contractions insert twice each projected vector;
the cyclic order `(v,w,u)` has the same alternating sign as `(u,v,w)`. -/
@[expose]
def opensMixedCoefficient (ψ : SmoothForm 𝓘(ℝ, E) U ℂ 3) (z : U) (u v w : E) : ℂ :=
  let γ := ContinuousAlternatingMap.holCurry w
    (ContinuousAlternatingMap.holCurry v (ψ.val z : E [⋀^Fin 3]→L[ℝ] ℂ))
  γ ![u] + Complex.I * γ ![Complex.I • u]

/-- The `(2,1)` coefficient test is eight times the antiholomorphic derivative of the
actual smooth canonical coefficient. The three factors of two come from the projected vectors. -/
theorem opensMixedCoefficient_delBar (v w u : E)
    (η : SmoothForm 𝓘(ℝ, E) U ℂ 2) (z : U) :
    opensMixedCoefficient ((ofComplexManifold E U).delBar η) z u v w =
      8 * ((ofComplexManifold E U).delBar (opensCoefficient v w η)).val z ![u] := by
  let f := opensCoefficient v w η
  let γ : E [⋀^Fin 1]→L[ℝ] ℂ := ContinuousAlternatingMap.holCurry w
    (ContinuousAlternatingMap.holCurry v
      (((ofComplexManifold E U).delBar η).val z : E [⋀^Fin 3]→L[ℝ] ℂ))
  have he (a : E) : ((ofComplexManifold E U).delBar f).val z ![a] =
      (4 : ℂ)⁻¹ * γ ![a] := by
    have h := congrArg (fun θ : SmoothForm 𝓘(ℝ, E) U ℂ 1 ↦ θ.val z ![a])
      (delBar_opensCoefficient v w η)
    simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply,
      SmoothForm.holInteriorOpens_val] at h
    change ((ofComplexManifold E U).delBar f).val z ![a] = (4 : ℂ)⁻¹ * γ ![a] at h
    exact h
  have hI := (SmoothForm.isOfType_zero_one_iff.1
    ((SmoothForm.isOfType_zero_zero f (ofComplexManifold E U)).delBar)) z u
  change ((ofComplexManifold E U).delBar f).val z
    ![(ofComplexManifold E U).toEndomorphism z u] =
    -Complex.I • ((ofComplexManifold E U).delBar f).val z ![u] at hI
  rw [toEndomorphism_ofComplexManifold_apply] at hI
  change ((ofComplexManifold E U).delBar f).val z ![Complex.I • u] =
    -Complex.I * ((ofComplexManifold E U).delBar f).val z ![u] at hI
  have hg (a : E) : γ ![a] = 4 * ((ofComplexManifold E U).delBar f).val z ![a] := by
    have h := he a
    linear_combination -4 * h
  change γ ![u] + Complex.I * γ ![Complex.I • u] =
    8 * ((ofComplexManifold E U).delBar f).val z ![u]
  rw [hg, hg, hI]
  ring_nf
  simp
  ring

/-- The mixed coordinate tests vanish exactly when the native smooth coefficient is
holomorphic. Each test uses one antiholomorphic and two holomorphic tangent directions. -/
theorem mdifferentiable_opensCoefficient_iff_mixed (v w : E)
    (η : SmoothForm 𝓘(ℝ, E) U ℂ 2) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : U ↦ (opensCoefficient v w η).val z 0) ↔
      ∀ (z : U) (u : E), opensMixedCoefficient ((ofComplexManifold E U).delBar η) z u v w = 0 := by
  rw [← delBar_ofComplexManifold_eq_zero_iff]
  constructor
  · intro hf z u
    rw [opensMixedCoefficient_delBar, hf]
    simp
  · intro hm
    apply Subtype.ext
    funext z
    let ψ : E [⋀^Fin 1]→L[ℝ] ℂ := ((ofComplexManifold E U).delBar (opensCoefficient v w η)).val z
    change ψ = (0 : E [⋀^Fin 1]→L[ℝ] ℂ)
    ext a
    have ha : a = ![a 0] := by ext i; fin_cases i; rfl
    rw [ha]
    have h := hm z (a 0)
    rw [opensMixedCoefficient_delBar] at h
    change ((ofComplexManifold E U).delBar (opensCoefficient v w η)).val z ![a 0] = 0
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- On a complex surface the actual canonical two-form is closed exactly when all of its
one-antiholomorphic/two-holomorphic coordinate coefficient tests vanish. -/
theorem closed_iff_opensMixedCoefficient
    (hE : Module.finrank ℂ E = 2) (b : Module.Basis (Fin 2) ℂ E)
    {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0) :
    mextDerivₗ 𝓘(ℝ, E) 2 η = 0 ↔ ∀ (z : U) (u : E),
      opensMixedCoefficient ((ofComplexManifold E U).delBar η) z u (b 0) (b 1) = 0 := by
  rw [closed_iff_mdifferentiable_opensCoefficient hE b hη,
    mdifferentiable_opensCoefficient_iff_mixed]

end OpenCoefficients

end TauCeti.CanonicalBundle
