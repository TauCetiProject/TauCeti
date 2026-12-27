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
  change Ω.val x (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ x (v i)) =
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

/-- The actual inverse native chart on its open target. -/
@[expose]
def canonicalChartInverse (x₀ : M) : extChartTargetOpens 𝓘(ℂ, E) x₀ → M :=
  fun z ↦ ((extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀).symm z : M)

/-- The native chart inverse is holomorphic on its actual open domain. -/
theorem contMDiff_canonicalChartInverse_complex (x₀ : M) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (canonicalChartInverse (E := E) x₀) :=
  contMDiff_subtypeVal.comp (extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀).symm.contMDiff

/-- The same native chart inverse is smooth over the underlying real manifold. -/
theorem contMDiff_canonicalChartInverse_real (x₀ : M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (canonicalChartInverse (E := E) x₀) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_canonicalChartInverse_complex (E := E) x₀).restrictScalars ℝ

/-- The inverse native chart is the restriction of the actual ambient inverse chart. -/
theorem canonicalChartInverse_eq (x₀ : M) :
    canonicalChartInverse (E := E) x₀ = (extChartAt 𝓘(ℂ, E) x₀).symm ∘
      (Subtype.val : extChartTargetOpens 𝓘(ℂ, E) x₀ → E) := by
  funext z
  exact coe_extChartAtDiffeomorph_symm_apply (n := ∞) x₀ z

/-- The inverse chart takes values in the source of the same original chart. -/
theorem canonicalChartInverse_mem_source (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    canonicalChartInverse (E := E) x₀ z ∈ (chartAt E x₀).source := by
  simpa only [canonicalChartInverse, mem_chartSourceOpens] using
    ((extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀).symm z).property

/-- The actual native chart and its inverse agree on the original open target. -/
theorem extChartAt_canonicalChartInverse (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    extChartAt 𝓘(ℂ, E) x₀ (canonicalChartInverse (E := E) x₀ z) = z := by
  rw [canonicalChartInverse_eq]
  exact (extChartAt 𝓘(ℂ, E) x₀).right_inv (mem_extChartTargetOpens.1 z.property)

/-- The actual complex derivative of the native inverse chart is the inverse original
canonical tangent trivialization. -/
theorem mfderiv_canonicalChartInverse_complex (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (canonicalChartInverse (E := E) x₀) z =
      (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℂ, E)) x₀).symmL ℂ
        (canonicalChartInverse (E := E) x₀ z) := by
  rw [TangentBundle.symmL_trivializationAt (canonicalChartInverse_mem_source x₀ z),
    extChartAt_canonicalChartInverse]
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [canonicalChartInverse_eq]
  ext v
  exact TauCeti.Manifold.mfderiv_comp_subtype_val_apply v

/-- The real derivative of the same inverse native chart is the inverse original real
tangent trivialization on the same vectors. -/
theorem mfderiv_canonicalChartInverse_real_apply (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (canonicalChartInverse (E := E) x₀) z v =
      (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
        (canonicalChartInverse (E := E) x₀ z) v := by
  have hf := ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)) z
  have h := congrArg (fun L : E →L[ℂ] E ↦ L v) (mfderiv_canonicalChartInverse_complex x₀ z)
  exact (hf.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).trans
    (h.trans (symmL_tangent_real_eq_complex (canonicalChartInverse_mem_source x₀ z) v).symm)

/-- Native chart pullback of a smooth form in the original canonical top degree. -/
@[expose]
def canonicalChartTopForm
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)) (x₀ : M) :
    SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x₀) ℂ (Module.finrank ℂ E) :=
  SmoothForm.mpullback (canonicalChartInverse (E := E) x₀)
    (contMDiff_canonicalChartInverse_real (E := E) x₀) Ω

/-- Evaluation of the actual chart pullback uses the original inverse tangent trivialization. -/
theorem canonicalChartTopForm_apply
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)) (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) (v : Fin (Module.finrank ℂ E) → E) :
    (canonicalChartTopForm Ω x₀).val z v = Ω.val (canonicalChartInverse (E := E) x₀ z)
      (fun i ↦ (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL ℝ
        (canonicalChartInverse (E := E) x₀ z) (v i)) := by
  have h := SmoothForm.mpullback_apply (canonicalChartInverse (E := E) x₀)
    (contMDiff_canonicalChartInverse_real (E := E) x₀) Ω z v
  refine h.trans ?_
  congr 1
  funext i
  exact mfderiv_canonicalChartInverse_real_apply x₀ z (v i)

/-- The coefficient of the actual native canonical section equals that of the actual native
chart pullback, read on the same basis vectors. -/
theorem canonicalCoefficient_eq_chartTopForm
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (x₀ : M) (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) :
    canonicalCoefficient (canonicalSectionOfType Ω hΩ) x₀ b
      (canonicalChartInverse (E := E) x₀ z) = (canonicalChartTopForm Ω x₀).val z b := by
  have h := canonicalSectionOfType_trivialization Ω hΩ (canonicalChartInverse_mem_source x₀ z)
  have he := congrArg (fun A : E [⋀^Fin (Module.finrank ℂ E)]→L[ℝ] ℂ ↦ A b) h
  rw [canonicalChartTopForm_apply]
  simpa only [canonicalCoefficient,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
    ContinuousAlternatingMap.coe_restrictScalars,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using he

/-- In complex dimension two, closed native top-degree forms have vanishing Dolbeault
derivative, retaining their original degree and carrier. -/
theorem delBar_eq_zero_of_top_closed (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0) :
    (ofComplexManifold E M).delBar Ω = 0 := by
  have H : ∀ η : SmoothForm 𝓘(ℝ, E) M ℂ 2,
      η.IsOfType (ofComplexManifold E M) 2 0 →
      mextDerivₗ 𝓘(ℝ, E) 2 η = (ofComplexManifold E M).delBar η :=
    fun η hη ↦ mextDeriv_eq_delBar hE hη
  rw [← hE] at H
  exact (H Ω hΩ).symm.trans hd

/-- Closedness makes every coefficient of the actual top-degree chart pullback holomorphic. -/
theorem mdifferentiable_canonicalChartTopForm_coeff_of_closed
    (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0)
    (x₀ : M) (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
      (fun z : extChartTargetOpens 𝓘(ℂ, E) x₀ ↦ (canonicalChartTopForm Ω x₀).val z b) := by
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.2
    ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp))
  have ht := hΩ.mpullback (contMDiff_canonicalChartInverse_real (E := E) x₀) hJ
  apply ht.mdifferentiable_apply_of_delBar_eq_zero
  rw [← SmoothAlmostComplexStructure.mpullback_delBar
    (ofComplexManifold E (extChartTargetOpens 𝓘(ℂ, E) x₀))
    (contMDiff_canonicalChartInverse_real (E := E) x₀) hJ,
    delBar_eq_zero_of_top_closed hE hΩ hd, map_zero]

/-- A closed native canonical type-form gives a holomorphic section of the existing
canonical bundle. Local holomorphic coefficients are transported by the actual chart diffeomorphism. -/
theorem mdifferentiable_canonicalSectionOfType_of_closed
    (hE : Module.finrank ℂ E = 2)
    {Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E)}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0) :
    MDifferentiable 𝓘(ℂ, E)
      (𝓘(ℂ, E).prod 𝓘(ℂ, E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ))
      (fun x ↦ Bundle.TotalSpace.mk' (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
        x (canonicalSectionOfType Ω hΩ x)) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  intro x₀
  let b := Module.finBasis ℂ E
  apply (mdifferentiableAt_canonicalSection_iff_coefficient _ x₀ b).2
  let e := extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x₀
  have hc := (mdifferentiable_canonicalChartTopForm_coeff_of_closed hE hΩ hd x₀ b).comp
    (e.contMDiff.mdifferentiable (by simp))
  have he : (fun p : chartSourceOpens E x₀ ↦ (canonicalChartTopForm Ω x₀).val (e p) b) =
      canonicalCoefficient (canonicalSectionOfType Ω hΩ) x₀ b ∘ Subtype.val := by
    funext p
    rw [← canonicalCoefficient_eq_chartTopForm Ω hΩ x₀ b]
    have hi : canonicalChartInverse (E := E) x₀ (e p) = (p : M) := by
      change (e.symm (e p) : M) = (p : M)
      rw [e.symm_apply_apply]
    rw [hi]
    rfl
  change MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
    (fun p : chartSourceOpens E x₀ ↦ (canonicalChartTopForm Ω x₀).val (e p) b) at hc
  rw [he] at hc
  let p : chartSourceOpens E x₀ := ⟨x₀, mem_chartSourceOpens.2 (mem_chart_source E x₀)⟩
  exact TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.1 (hc p)

/-- A closed type-form gives an actual native holomorphic smooth canonical section. -/
@[expose]
def holomorphicCanonicalSectionOfClosed (hE : Module.finrank ℂ E = 2)
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hΩ : Ω.IsOfType (ofComplexManifold E M) (Module.finrank ℂ E) 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0) :
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) := by
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  exact ⟨canonicalSectionOfType Ω hΩ,
    (mdifferentiable_canonicalSectionOfType_of_closed hE hΩ hd).contMDiff⟩

/-- A native holomorphic canonical section has holomorphic coefficients in every original
canonical trivialization on its actual chart source. -/
theorem mdifferentiableOn_canonicalCoefficient
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (canonicalCoefficient s x₀ b) (chartAt E x₀).source := by
  have h := ((FiberBundle.trivializationAt (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ)
    (CanonicalBundle 𝓘(ℂ, E) M) x₀).contMDiffOn_section_iff
      (chartAt E x₀).open_source (by simp)).1 s.contMDiff.contMDiffOn
  have hc := b.topFormEquiv.toContinuousLinearMap.mdifferentiable.comp_mdifferentiableOn
    (h.mdifferentiableOn (by simp))
  apply hc.congr
  intro x _
  exact (Module.Basis.topFormEquiv_apply b _).symm

/-- Restriction of the real-smooth native holomorphic section to a chart has holomorphic
canonical-form coefficients in the original open chart target. -/
theorem mdifferentiable_chartTopForm_of_holomorphicSection
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) (x₀ : M)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : extChartTargetOpens 𝓘(ℂ, E) x₀ ↦
      (canonicalChartTopForm (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) x₀).val z b) := by
  let Ω := smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)
  have hΩ := isOfType_smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)
  have hs : canonicalSectionOfType Ω hΩ = (s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) := by
    funext x
    ext v
    rfl
  have hc : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
      (canonicalCoefficient s x₀ b ∘ canonicalChartInverse (E := E) x₀) := by
    intro z
    have h := (mdifferentiableOn_canonicalCoefficient s x₀ b).mdifferentiableAt
      ((chartAt E x₀).open_source.mem_nhds (canonicalChartInverse_mem_source x₀ z))
    exact h.comp z (((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)) z)
  convert hc using 1
  funext z
  have h := canonicalCoefficient_eq_chartTopForm Ω hΩ x₀ b z
  rw [hs] at h
  exact h.symm

/-- A pure native two-form on an open model domain is closed when its actual basis
coefficient is holomorphic. -/
theorem closed_of_mdifferentiable_opens_basis
    (hE : Module.finrank ℂ E = 2) {U : TopologicalSpace.Opens E}
    (b : Module.Basis (Fin 2) ℂ E) {η : SmoothForm 𝓘(ℝ, E) U ℂ 2}
    (hη : η.IsOfType (ofComplexManifold E U) 2 0)
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z : U ↦ η.val z b)) :
    mextDerivₗ 𝓘(ℝ, E) 2 η = 0 := by
  apply (closed_iff_mdifferentiable_opensCoefficient hE b hη).2
  convert hf using 1
  funext z
  rw [opensCoefficient_apply _ _ hη]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- A holomorphic native canonical section gives a closed form in every actual canonical chart. -/
theorem closed_chartTopForm_of_holomorphicSection
    (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) (x₀ : M) :
    mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E)
      (canonicalChartTopForm (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) x₀) = 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [hE]; decide)
  have H : ∀ (b : Module.Basis (Fin 2) ℂ E)
      (η : SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x₀) ℂ 2),
      η.IsOfType (ofComplexManifold E (extChartTargetOpens 𝓘(ℂ, E) x₀)) 2 0 →
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (fun z ↦ η.val z b) → mextDerivₗ 𝓘(ℝ, E) 2 η = 0 :=
    fun b η hη hf ↦ closed_of_mdifferentiable_opens_basis hE b hη hf
  rw [← hE] at H
  apply H (Module.finBasis ℂ E)
  · exact (isOfType_smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)).mpullback
      (contMDiff_canonicalChartInverse_real (E := E) x₀)
      (isPseudoholomorphic_ofComplexManifold_iff.2
        ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)))
  · exact mdifferentiable_chartTopForm_of_holomorphicSection s x₀ _

/-- The real inverse-chart derivative read as an endomorphism of the same model space. -/
@[expose]
def canonicalChartRealDerivative (x₀ : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x₀) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (canonicalChartInverse (E := E) x₀) z

/-- The inverse native chart fixes tangent vectors at its own centre. -/
theorem mfderiv_canonicalChartInverse_centre (x : M)
    (z : extChartTargetOpens 𝓘(ℂ, E) x)
    (hz : canonicalChartInverse (E := E) x z = x) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (canonicalChartInverse (E := E) x) z v = v := by
  have h := mfderiv_canonicalChartInverse_real_apply x z v
  change canonicalChartRealDerivative x z v =
    (FiberBundle.trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ
      (canonicalChartInverse (E := E) x z) v at h
  rw [hz, TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source E x)] at h
  change canonicalChartRealDerivative x z v = tangentCoordChange 𝓘(ℝ, E) x x x v at h
  rw [tangentCoordChange_self (mem_extChartAt_source x)] at h
  exact h

/-- Closedness of the actual native canonical chart pullbacks implies closedness on the
original manifold. Each centre has the same tangent vectors and the native chart inverse derivative. -/
theorem closed_of_canonicalChartTopForms
    (Ω : SmoothForm 𝓘(ℝ, E) M ℂ (Module.finrank ℂ E))
    (hd : ∀ x₀ : M, mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) (canonicalChartTopForm Ω x₀) = 0) :
    mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω = 0 := by
  apply Subtype.ext
  funext x
  let A : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ :=
    (mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω).val x
  change A = (0 : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ)
  ext v
  let e := extChartAtDiffeomorph (I := 𝓘(ℂ, E)) ∞ x
  let p : chartSourceOpens E x := ⟨x, mem_chartSourceOpens.2 (mem_chart_source E x)⟩
  let z := e p
  have hz : canonicalChartInverse (E := E) x z = x := by
    change (e.symm (e p) : M) = x
    rw [e.symm_apply_apply]
  have h := hd x
  rw [canonicalChartTopForm, SmoothForm.mextDerivₗ_mpullback] at h
  have hc := congrArg (fun η : SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x) ℂ
    (Module.finrank ℂ E + 1) ↦ (η.val z : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ) v) h
  have hp := SmoothForm.mpullback_apply (canonicalChartInverse (E := E) x)
    (contMDiff_canonicalChartInverse_real (E := E) x)
    (mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω) z v
  have he := hp.symm.trans hc
  change ((mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E) Ω).val
    (canonicalChartInverse (E := E) x z) : E [⋀^Fin (Module.finrank ℂ E + 1)]→L[ℝ] ℂ)
      (fun i ↦ canonicalChartRealDerivative x z (v i)) = 0 at he
  have hv : (fun i ↦ canonicalChartRealDerivative x z (v i)) = v := by
    funext i
    exact mfderiv_canonicalChartInverse_centre x z hz (v i)
  rw [hz, hv] at he
  exact he

/-- A holomorphic section of the native canonical bundle gives a closed complex two-form
on the same underlying real manifold. -/
theorem closed_smoothFormOfHolomorphicSection
    (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    mextDerivₗ 𝓘(ℝ, E) (Module.finrank ℂ E)
      (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) = 0 :=
  closed_of_canonicalChartTopForms _ (closed_chartTopForm_of_holomorphicSection hE s)

/-- Native canonical type-forms that are closed, with their original smooth-form carrier. -/
@[expose]
def closedCanonicalTypeForms (k : ℕ) : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℂ k) :=
  ((ofComplexManifold E M).typeForms (F := ℂ) k 0).restrictScalars ℝ ⊓
    LinearMap.ker (mextDerivₗ 𝓘(ℝ, E) k)

/-- Closed native canonical type-forms and actual native holomorphic canonical sections
are real-linearly equivalent, on the original bundle and manifold. -/
@[expose]
def closedCanonicalSectionEquiv (hE : Module.finrank ℂ E = 2) :
    closedCanonicalTypeForms (E := E) (M := M) (Module.finrank ℂ E) ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) where
  toFun Ω := holomorphicCanonicalSectionOfClosed hE Ω.val
    (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property.1)
    (LinearMap.mem_ker.1 Ω.property.2)
  invFun s := ⟨smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s),
    ⟨((ofComplexManifold E M).mem_typeForms _ _ _).2
      (isOfType_smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)),
      LinearMap.mem_ker.2 (closed_smoothFormOfHolomorphicSection hE s)⟩⟩
  left_inv Ω := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    ext v
    rfl
  right_inv s := by
    apply DFunLike.ext
    intro x
    ext v
    rfl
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

/-- Transport only the degree index of the native closed-section equivalence. -/
@[expose]
def closedCanonicalSectionEquivOfDegree
    (hE : Module.finrank ℂ E = 2) {k : ℕ} (hk : Module.finrank ℂ E = k) :
    closedCanonicalTypeForms (E := E) (M := M) k ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) := by
  cases hk
  exact closedCanonicalSectionEquiv hE

/-- Degree transport of the inverse preserves the original native fibre form. -/
theorem closedCanonicalSectionEquivOfDegree_symm_val
    (hE : Module.finrank ℂ E = 2) {k : ℕ} (hk : Module.finrank ℂ E = k)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    ((closedCanonicalSectionEquivOfDegree hE hk).symm s).val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hk
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) := by
  cases hk
  rfl

/-- The native closed-section equivalence in degree two on an actual complex surface. -/
@[expose]
def surfaceClosedCanonicalSectionEquiv (hE : Module.finrank ℂ E = 2) :
    closedCanonicalTypeForms (E := E) (M := M) 2 ≃ₗ[ℝ]
      ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
        (CanonicalBundle 𝓘(ℂ, E) M) := by
  exact closedCanonicalSectionEquivOfDegree hE hE

/-- Closed native real two-forms that are anti-invariant under the original complex structure. -/
@[expose]
def closedAntiInvariantForms : Submodule ℝ (SmoothForm 𝓘(ℝ, E) M ℝ 2) :=
  antiInvariantForms (E := E) (M := M) ⊓ LinearMap.ker (mextDerivₗ 𝓘(ℝ, E) 2)

/-- Real part and the native inverse identify closed canonical type-forms with closed real
J-anti-invariant two-forms on the same manifold. -/
@[expose]
def closedRealPartEquiv (hE : Module.finrank ℂ E = 2) :
    closedCanonicalTypeForms (E := E) (M := M) 2 ≃ₗ[ℝ]
      closedAntiInvariantForms (E := E) (M := M) where
  toFun Ω := ⟨SmoothForm.mapCoeff Complex.reCLM Ω.val,
    ⟨realPart_mem_antiInvariant (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property.1),
      LinearMap.mem_ker.2 (by
        have hd := LinearMap.mem_ker.1 Ω.property.2
        rw [SmoothForm.mextDerivₗ_mapCoeff, hd, map_zero])⟩⟩
  invFun α := ⟨fromReal α.val,
    ⟨((ofComplexManifold E M).mem_typeForms _ _ _).2 (isOfType_fromReal α.val),
      LinearMap.mem_ker.2 (by
        apply (realPart_closed_iff hE (isOfType_fromReal α.val)).1
        rw [realPart_fromReal ⟨α.val,α.property.1⟩]
        exact LinearMap.mem_ker.1 α.property.2)⟩⟩
  left_inv Ω := Subtype.ext (fromReal_realPart
    (((ofComplexManifold E M).mem_typeForms _ _ _).1 Ω.property.1))
  right_inv α := Subtype.ext (realPart_fromReal ⟨α.val,α.property.1⟩)
  map_add' Ω Ψ := Subtype.ext (map_add _ Ω.val Ψ.val)
  map_smul' c Ω := Subtype.ext (map_smul _ c Ω.val)

/-- Holomorphic sections of the existing canonical bundle are real-linearly equivalent to
closed real J-anti-invariant two-forms on the same underlying manifold. No metric or compactness
assumption is used. -/
@[expose]
def holomorphicRealPartEquiv (hE : Module.finrank ℂ E = 2) :
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) ≃ₗ[ℝ] closedAntiInvariantForms (E := E) (M := M) :=
  (surfaceClosedCanonicalSectionEquiv hE).symm.trans (closedRealPartEquiv hE)

/-- The inverse surface equivalence is the real-smooth native canonical fibre form, with
only the degree equality transported. -/
theorem surfaceClosedCanonicalSectionEquiv_symm_val
    (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    ((surfaceClosedCanonicalSectionEquiv hE).symm s).val =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hE
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) :=
  closedCanonicalSectionEquivOfDegree_symm_val hE hE s

/-- The equivalence is exactly real part of the same native complex canonical fibre form. -/
theorem holomorphicRealPartEquiv_apply (hE : Module.finrank ℂ E = 2)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M)) :
    (holomorphicRealPartEquiv hE s).val = SmoothForm.mapCoeff Complex.reCLM
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hE
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s))) := by
  change SmoothForm.mapCoeff Complex.reCLM ((surfaceClosedCanonicalSectionEquiv hE).symm s).val = _
  rw [surfaceClosedCanonicalSectionEquiv_symm_val]

/-- On the actual section inverse, the degree-two fibre form is the original native inverse
of real part, not an auxiliary section with a replacement carrier. -/
theorem holomorphicRealPartEquiv_symm_form
    (hE : Module.finrank ℂ E = 2) (α : closedAntiInvariantForms (E := E) (M := M)) :
    ((surfaceClosedCanonicalSectionEquiv hE).symm ((holomorphicRealPartEquiv hE).symm α)).val =
      fromReal α.val := by
  have h := (surfaceClosedCanonicalSectionEquiv hE).symm_apply_apply ((closedRealPartEquiv hE).symm α)
  exact congrArg Subtype.val h

/-- The inverse actual holomorphic section has the required negative imaginary fibre formula. -/
theorem holomorphicRealPartEquiv_symm_apply
    (hE : Module.finrank ℂ E = 2) (α : closedAntiInvariantForms (E := E) (M := M))
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (((surfaceClosedCanonicalSectionEquiv hE).symm ((holomorphicRealPartEquiv hE).symm α)).val).val x ![v,w] =
      (α.val.val x ![v,w] : ℂ) - Complex.I * α.val.val x ![ofComplexManifold E M x v,w] := by
  rw [holomorphicRealPartEquiv_symm_form]
  exact fromReal_apply_antiInvariant ⟨α.val,α.property.1⟩ x v w

section HolomorphicNaturality

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

omit [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] in
/-- Real smoothness of an actual native biholomorphism. -/
theorem contMDiff_real_biholomorphism (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e := by
  simpa only [modelWithCornersSelf_restrictScalars] using e.contMDiff.restrictScalars ℝ

/-- Pullback of closed canonical type-forms by the same actual biholomorphism. -/
@[expose]
def closedCanonicalPullback (k : ℕ) (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N) :
    closedCanonicalTypeForms (E := E) (M := N) k →ₗ[ℝ]
      closedCanonicalTypeForms (E := E) (M := M) k where
  toFun Ω := ⟨SmoothForm.mpullback e (contMDiff_real_biholomorphism e) Ω.val,
    ⟨((ofComplexManifold E M).mem_typeForms _ _ _).2
      ((((ofComplexManifold E N).mem_typeForms _ _ _).1 Ω.property.1).mpullback
        (contMDiff_real_biholomorphism e)
        (isPseudoholomorphic_ofComplexManifold_iff.2 (e.contMDiff.mdifferentiable (by simp)))),
      LinearMap.mem_ker.2 (by
        have hd := LinearMap.mem_ker.1 Ω.property.2
        rw [SmoothForm.mextDerivₗ_mpullback, hd, map_zero])⟩⟩
  map_add' Ω Ψ := Subtype.ext (map_add _ Ω.val Ψ.val)
  map_smul' c Ω := Subtype.ext (map_smul _ c Ω.val)

/-- Native holomorphic canonical-section pullback, constructed through the verified closed
form equivalence and the actual smooth pullback. -/
@[expose]
def holomorphicCanonicalPullback (hE : Module.finrank ℂ E = 2)
    (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N) :
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N) →ₗ[ℝ]
    ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) M) :=
  (closedCanonicalSectionEquiv (M := M) hE).toLinearMap.comp
    ((closedCanonicalPullback (Module.finrank ℂ E) e).comp
      (closedCanonicalSectionEquiv (M := N) hE).symm.toLinearMap)

/-- This is the canonical pullback by the actual complex derivative of the biholomorphism. -/
theorem holomorphicCanonicalPullback_eq (hE : Module.finrank ℂ E = 2)
    (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N)) :
    (holomorphicCanonicalPullback hE e s : ∀ x, CanonicalBundle 𝓘(ℂ, E) M x) =
      canonicalPullback e s := by
  funext x
  let A : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ := holomorphicCanonicalPullback hE e s x
  let B : E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ := canonicalPullback e s x
  change A = B
  ext v
  change (SmoothForm.mpullback e (contMDiff_real_biholomorphism e)
    (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s))).val x v =
      s (e x) (fun i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x (v i))
  have hp := SmoothForm.mpullback_apply e (contMDiff_real_biholomorphism e)
    (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) x v
  refine hp.trans ?_
  change s (e x) (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x (v i)) = _
  congr 1
  funext i
  exact ((e.contMDiff.mdifferentiable (by simp) x).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (v i))

/-- The canonical form of the native holomorphic section pullback is the actual real smooth
pullback of the same complex fibre form. -/
theorem smoothFormOfHolomorphicCanonicalPullback
    (hE : Module.finrank ℂ E = 2) (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N)) :
    smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection (holomorphicCanonicalPullback hE e s)) =
      SmoothForm.mpullback e (contMDiff_real_biholomorphism e)
        (smoothFormOfCanonicalSection (realSmoothOfHolomorphicSection s)) := by
  have h := (closedCanonicalSectionEquiv (M := M) hE).symm_apply_apply
    (closedCanonicalPullback (Module.finrank ℂ E) e ((closedCanonicalSectionEquiv (M := N) hE).symm s))
  exact congrArg Subtype.val h

/-- The real comparison intertwines the actual biholomorphic canonical pullback and native
pullback of closed real forms. This includes marked holomorphic deck actions. -/
theorem holomorphicRealPartEquiv_mpullback
    (hE : Module.finrank ℂ E = 2) (e : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ N)
    (s : ContMDiffSection 𝓘(ℂ, E) (E [⋀^Fin (Module.finrank ℂ E)]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, E) N)) :
    (holomorphicRealPartEquiv hE (holomorphicCanonicalPullback hE e s)).val =
      SmoothForm.mpullback e (contMDiff_real_biholomorphism e) (holomorphicRealPartEquiv hE s).val := by
  rw [holomorphicRealPartEquiv_apply, holomorphicRealPartEquiv_apply,
    SmoothForm.mpullback_mapCoeff, SmoothForm.mpullback_cast,
    smoothFormOfHolomorphicCanonicalPullback]

end HolomorphicNaturality

/-- The actual two-form in a native canonical chart, on that chart's open target. -/
@[expose]
def canonicalChartTwoForm (Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2) (x₀ : M) :
    SmoothForm 𝓘(ℝ, E) (extChartTargetOpens 𝓘(ℂ, E) x₀) ℂ 2 :=
  SmoothForm.mpullback (canonicalChartInverse (E := E) x₀) (contMDiff_canonicalChartInverse_real (E := E) x₀) Ω

/-- Native canonical-chart pullback preserves type (2,0). -/
theorem isOfType_canonicalChartTwoForm {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0) (x₀ : M) :
    (canonicalChartTwoForm Ω x₀).IsOfType
      (ofComplexManifold E (extChartTargetOpens 𝓘(ℂ, E) x₀)) 2 0 :=
  hΩ.mpullback (contMDiff_canonicalChartInverse_real (E := E) x₀)
    (isPseudoholomorphic_ofComplexManifold_iff.2
      ((contMDiff_canonicalChartInverse_complex (E := E) x₀).mdifferentiable (by simp)))

/-- Closedness gives holomorphic native chart coefficients by the existing degree-zero CR
criterion, without compactness or a metric. -/
theorem mdifferentiable_canonicalChart_coeff_of_closed
    (hE : Module.finrank ℂ E = 2) {Ω : SmoothForm 𝓘(ℝ, E) M ℂ 2}
    (hΩ : Ω.IsOfType (ofComplexManifold E M) 2 0)
    (hd : mextDerivₗ 𝓘(ℝ, E) 2 Ω = 0) (x₀ : M) (w : Fin 2 → E) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ)
      (fun z : extChartTargetOpens 𝓘(ℂ, E) x₀ ↦ (canonicalChartTwoForm Ω x₀).val z w) := by
  apply (isOfType_canonicalChartTwoForm hΩ x₀).mdifferentiable_apply_of_delBar_eq_zero
  rw [← mextDeriv_eq_delBar hE (isOfType_canonicalChartTwoForm hΩ x₀),
    canonicalChartTwoForm, SmoothForm.mextDerivₗ_mpullback, hd, map_zero]

namespace FlatChecks

/-- The actual flat canonical form dz₁ ∧ dz₂ on ℂ². -/
@[expose]
def flatTwoForm : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ 2 :=
  SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
    (SmoothForm.dz (0 : Fin 2)) (SmoothForm.dz (1 : Fin 2))

/-- The actual flat form read in its native model fibre. -/
@[expose]
def flatModelForm (z : Fin 2 → ℂ) : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ := flatTwoForm.val z

/-- Native coordinate covectors evaluate as the actual coordinate projections. -/
theorem dz_apply (i : Fin 2) (z v : Fin 2 → ℂ) :
    ((SmoothForm.dz i).val z : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ) ![v] = v i := by
  have h := congrArg (fun φ : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℂ ↦ φ ![v])
    (SmoothForm.dz_val i z)
  exact h.trans (by simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Matrix.cons_val_zero, ContinuousLinearMap.proj_apply])

/-- The native wedge is the usual two-coordinate determinant. -/
theorem flatTwoForm_apply (z v w : Fin 2 → ℂ) :
    (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![v,w] = v 0 * w 1 - w 0 * v 1 := by
  have h := SmoothForm.wedgeWith_apply_one_one (ContinuousLinearMap.mul ℝ ℂ)
    (SmoothForm.dz (0 : Fin 2)) (SmoothForm.dz (1 : Fin 2)) z v w
  refine h.trans ?_
  rw [dz_apply, dz_apply, dz_apply, dz_apply]
  rfl

/-- The actual flat canonical form has native type (2,0). -/
theorem isOfType_flatTwoForm :
    flatTwoForm.IsOfType (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) 2 0 :=
  (SmoothForm.isOfType_dz (0 : Fin 2)).wedgeWith
    (μ := ContinuousLinearMap.mul ℝ ℂ) (fun c a b ↦ by simp [smul_eq_mul, mul_assoc])
    (fun c a b ↦ by simp [smul_eq_mul, mul_left_comm]) (SmoothForm.isOfType_dz (1 : Fin 2))

/-- The actual flat canonical form is closed. -/
theorem mextDeriv_flatTwoForm : mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 flatTwoForm = 0 := by
  have hc : flatTwoForm = SmoothForm.const (flatModelForm 0) := by
    apply Subtype.ext
    funext z
    ext v
    have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, SmoothForm.const_apply]
    simp only [NormedSpace.fromTangentSpace_apply]
    change (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![v 0,v 1] =
      (flatTwoForm.val 0 : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![v 0,v 1]
    exact (flatTwoForm_apply z (v 0) (v 1)).trans (flatTwoForm_apply 0 (v 0) (v 1)).symm
  apply (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
  rw [hc]
  exact SmoothForm.isClosed_const _

/-- The real part of the actual flat canonical form is closed. -/
theorem mextDeriv_realPart_flatTwoForm :
    mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 (SmoothForm.mapCoeff Complex.reCLM flatTwoForm) = 0 :=
  (realPart_closed_iff (by simp) isOfType_flatTwoForm).2 mextDeriv_flatTwoForm

/-- The native complex structure has the positive imaginary sign on the first coordinate. -/
theorem flatTwoForm_nativeJ (z : Fin 2 → ℂ) :
    (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ) ![
      ((ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).toEndomorphism z :
        (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ)) (Pi.single 0 1), Pi.single 1 1] = Complex.I := by
  rw [toEndomorphism_ofComplexManifold]
  change (flatTwoForm.val z : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ)
    ![Complex.I • (Pi.single (0 : Fin 2) (1 : ℂ)), Pi.single (1 : Fin 2) (1 : ℂ)] = Complex.I
  have he : (Complex.I • (Pi.single (0 : Fin 2) (1 : ℂ)) : Fin 2 → ℂ) 0 *
      (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 - (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 *
      (Complex.I • (Pi.single (0 : Fin 2) (1 : ℂ)) : Fin 2 → ℂ) 1 = Complex.I := by simp
  exact (flatTwoForm_apply z (Complex.I • Pi.single 0 1) (Pi.single 1 1)).trans he

/-- The real-linear model field of conjugate(z₁) dz₁ ∧ dz₂. -/
@[expose]
def badComplexModel : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ((ContinuousLinearMap.lsmul ℝ ℂ).flip (flatModelForm 0)).comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0))

/-- The nonholomorphic canonical coefficient still gives an actual smooth form on the same carrier. -/
@[expose]
def badComplex : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℂ 2 :=
  ⟨badComplexModel, (isSmoothForm_modelSpace_iff.2 badComplexModel.contDiff).mem_smoothBundleForms⟩

/-- The negative example is precisely conjugate(z₁) times the native flat canonical form. -/
theorem badComplexModel_apply (z v w : Fin 2 → ℂ) :
    badComplexModel z ![v,w] = star (z 0) * (v 0 * w 1 - w 0 * v 1) := by
  change star (z 0) * flatModelForm 0 ![v,w] = _
  exact congrArg (fun c : ℂ ↦ star (z 0) * c) (flatTwoForm_apply 0 v w)

/-- The conjugate coefficient does not change the native canonical type of the smooth form. -/
theorem isOfType_badComplex :
    badComplex.IsOfType (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) 2 0 := by
  apply SmoothForm.isOfType_iff_forall.2
  refine ⟨by decide, fun z ↦ ?_⟩
  rw [toEndomorphism_ofComplexManifold]
  have h := isOfType_flatTwoForm.apply 0
  rw [toEndomorphism_ofComplexManifold] at h
  change (badComplexModel z).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)) 2 0
  have hp : badComplexModel z = star (z 0) • flatModelForm 0 := rfl
  rw [hp]
  exact h.smul (star (z 0))

/-- The conjugate coefficient determines an actual real-smooth section of the original
canonical bundle, on the same flat complex carrier. -/
@[expose]
def badCanonicalSection :
    ContMDiffSection 𝓘(ℝ, Fin 2 → ℂ)
      ((Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ)) :=
  surfaceSmoothCanonicalSectionEquiv (by simp)
    ⟨badComplex, ((ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).mem_typeForms _ _ _).2 isOfType_badComplex⟩

/-- The real part of the negative example is an actual native smooth real two-form. -/
@[expose]
def badReal : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 2 :=
  SmoothForm.mapCoeff Complex.reCLM badComplex

/-- The native exterior derivative of the negative example is the flat exterior derivative
of the same linear model field. -/
theorem mextDeriv_badComplex (z : Fin 2 → ℂ) :
    (mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badComplex).val z = extDeriv badComplexModel z := by
  rw [mextDerivₗ_apply]
  exact mextDeriv_eq_extDeriv _ _

/-- The actual flat derivative of the conjugate-coefficient two-form on three tangent vectors. -/
theorem extDeriv_badComplexModel_apply (z u v w : Fin 2 → ℂ) :
    extDeriv badComplexModel z ![u,v,w] =
      star (u 0) * (v 0 * w 1 - w 0 * v 1) -
      star (v 0) * (u 0 * w 1 - w 0 * u 1) +
      star (w 0) * (u 0 * v 1 - v 0 * u 1) := by
  simp only [extDeriv_apply_triple, ContinuousLinearMap.fderiv, badComplexModel_apply]

/-- The actual real coordinate covectors on the flat complex model. -/
@[expose]
def flatDx (i : Fin 2) : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 1 :=
  SmoothForm.mapCoeff Complex.reCLM (SmoothForm.dz i)

@[expose]
def flatDy (i : Fin 2) : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 1 :=
  SmoothForm.mapCoeff Complex.imCLM (SmoothForm.dz i)

/-- Real-coordinate evaluation in the actual native tangent fibre. -/
theorem flatDx_apply (i : Fin 2) (z v : Fin 2 → ℂ) :
    (flatDx i).val z ![v] = (v i).re := by
  rw [flatDx, SmoothForm.mapCoeff_val_apply]
  exact congrArg Complex.re (dz_apply i z v)

/-- Imaginary-coordinate evaluation in the actual native tangent fibre. -/
theorem flatDy_apply (i : Fin 2) (z v : Fin 2 → ℂ) :
    (flatDy i).val z ![v] = (v i).im := by
  rw [flatDy, SmoothForm.mapCoeff_val_apply]
  exact congrArg Complex.im (dz_apply i z v)

/-- A flat real form read in its original model fibre. -/
@[expose]
def flatRealModel {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ k) (z : Fin 2 → ℂ) :
    (Fin 2 → ℂ) [⋀^Fin k]→L[ℝ] ℝ := α.val z

/-- The native real wedge of a covector and a two-form has the alternating triple formula. -/
theorem flat_wedge_one_two_apply
    (α : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 1)
    (β : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 2)
    (z u v w : Fin 2 → ℂ) :
    (SmoothForm.wedge α β).val z ![u,v,w] =
      α.val z ![u] * β.val z ![v,w] - α.val z ![v] * β.val z ![u,w] +
        α.val z ![w] * β.val z ![u,v] := by
  let A : (Fin 2 → ℂ) [⋀^Fin 1]→L[ℝ] ℝ := α.val z
  let B : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := β.val z
  let a : (Fin 2 → ℂ) →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm A
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply a B ![u,v,w]
  have h₀ : (0 : Fin 3).removeNth ![u,v,w] = ![v,w] := by ext i; fin_cases i <;> rfl
  have h₁ : (1 : Fin 3).removeNth ![u,v,w] = ![u,w] := by ext i; fin_cases i <;> rfl
  have h₂ : (2 : Fin 3).removeNth ![u,v,w] = ![u,v] := by ext i; fin_cases i <;> rfl
  have ha : ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) a = A :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).apply_symm_apply A
  have hv : ![u,v,w] ∘ Fin.cast (show 1 + 2 = 2 + 1 by rfl) = ![u,v,w] := by ext i; rfl
  rw [ha, hv] at h
  have he (t : Fin 2 → ℂ) : a t = A ![t] := by
    have ht : (fun _ : Fin 1 ↦ t) = ![t] := by ext i; fin_cases i; rfl
    simpa only [a, ht] using (ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply
      ℝ (Fin 2 → ℂ) ℝ (0 : Fin 1) A t)
  have hs := SmoothForm.coe_wedge α β
  rw [RoughForm.wedge_def] at hs
  have hm : flatRealModel (SmoothForm.wedge α β) z =
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ A B := by
    exact (congrFun hs z).trans
      (RoughForm.wedgeWith_apply' (ContinuousLinearMap.mul ℝ ℝ) α.val β.val z)
  have hp : ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ := by
    ext
    simp [smul_eq_mul]
  rw [hp] at h
  change flatRealModel (SmoothForm.wedge α β) z ![u,v,w] =
    A ![u] * B ![v,w] - A ![v] * B ![u,w] + A ![w] * B ![u,v]
  rw [hm, ← h]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
    ContinuousLinearMap.smulRight_apply, h₀, h₁, h₂, he, sub_eq_add_neg]

/-- The negative-example volume form is the actual wedge of native real coordinate covectors. -/
@[expose]
def badRealVolume : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) ℝ 3 :=
  SmoothForm.wedge (flatDx 0) (SmoothForm.wedge (flatDy 0) (flatDy 1))

/-- The actual real wedge evaluates to the real-coordinate determinant. -/
theorem badRealVolume_apply (z u v w : Fin 2 → ℂ) :
    badRealVolume.val z ![u,v,w] =
      (u 0).re * ((v 0).im * (w 1).im - (w 0).im * (v 1).im) -
        (v 0).re * ((u 0).im * (w 1).im - (w 0).im * (u 1).im) +
        (w 0).re * ((u 0).im * (v 1).im - (v 0).im * (u 1).im) := by
  rw [badRealVolume, flat_wedge_one_two_apply]
  have h (a b : Fin 2 → ℂ) :
      (SmoothForm.wedge (flatDy 0) (flatDy 1)).val z ![a,b] =
        (a 0).im * (b 1).im - (b 0).im * (a 1).im := by
    have he := SmoothForm.wedge_apply_one_one (flatDy 0) (flatDy 1) z a b
    simpa only [flatDy_apply] using he
  rw [h, h, h, flatDx_apply, flatDx_apply, flatDx_apply]

/-- The derivative of the real part is −2 dx₁ ∧ dy₁ ∧ dy₂, evaluated on arbitrary vectors. -/
theorem mextDeriv_badReal_apply (z u v w : Fin 2 → ℂ) :
    ((mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal).val z :
      (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ) ![u,v,w] = -2 *
      ((u 0).re * ((v 0).im * (w 1).im - (w 0).im * (v 1).im) -
        (v 0).re * ((u 0).im * (w 1).im - (w 0).im * (u 1).im) +
        (w 0).re * ((u 0).im * (v 1).im - (v 0).im * (u 1).im)) := by
  rw [badReal, SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.mapCoeff_val_apply, mextDeriv_badComplex]
  change Complex.re (extDeriv badComplexModel z ![u,v,w]) = _
  rw [extDeriv_badComplexModel_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_im]
  ring

/-- The native exterior derivative is exactly −2 dx₁ ∧ dy₁ ∧ dy₂. -/
theorem mextDeriv_badReal :
    mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal = (-2 : ℝ) • badRealVolume := by
  apply Subtype.ext
  funext z
  let A : (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ := (mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal).val z
  let B : (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ := badRealVolume.val z
  change A = (-2 : ℝ) • B
  ext v
  have hv : v = ![v 0,v 1,v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, smul_apply, smul_eq_mul]
  have h := badRealVolume_apply z (v 0) (v 1) (v 2)
  change B ![v 0,v 1,v 2] = _ at h
  rw [h]
  exact mextDeriv_badReal_apply z (v 0) (v 1) (v 2)

/-- The negative example has nonzero derivative on the native coordinate triple. -/
theorem mextDeriv_badReal_coordinateTriple :
    ((mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal).val 0 :
      (Fin 2 → ℂ) [⋀^Fin 3]→L[ℝ] ℝ)
      ![Pi.single 0 1, Pi.single 0 Complex.I, Pi.single 1 Complex.I] = -2 := by
  simpa using mextDeriv_badReal_apply 0 (Pi.single 0 1)
    (Pi.single 0 Complex.I) (Pi.single 1 Complex.I)

/-- A smooth canonical coefficient need not give a closed real two-form. -/
theorem badReal_not_closed : mextDerivₗ 𝓘(ℝ, Fin 2 → ℂ) 2 badReal ≠ 0 := by
  intro h
  have ht := mextDeriv_badReal_coordinateTriple
  rw [h] at ht
  norm_num at ht

/-- The actual smooth canonical section with conjugate coefficient is not holomorphic on
the same original canonical bundle and manifold. -/
theorem badCanonicalSection_not_holomorphic :
    ¬ MDifferentiable 𝓘(ℂ, Fin 2 → ℂ)
      (𝓘(ℂ, Fin 2 → ℂ).prod
        𝓘(ℂ, (Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ))
      (fun z ↦ Bundle.TotalSpace.mk'
        ((Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ) z (badCanonicalSection z)) := by
  intro hh
  let s : ContMDiffSection 𝓘(ℂ, Fin 2 → ℂ)
      ((Fin 2 → ℂ) [⋀^Fin (Module.finrank ℂ (Fin 2 → ℂ))]→L[ℂ] ℂ) ∞
      (CanonicalBundle 𝓘(ℂ, Fin 2 → ℂ) (Fin 2 → ℂ)) := ⟨badCanonicalSection, hh.contMDiff⟩
  have hs : realSmoothOfHolomorphicSection s = badCanonicalSection := by
    apply DFunLike.ext
    intro z
    rfl
  let hE : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  have hp := (surfaceSmoothCanonicalSectionEquiv hE).symm_apply_apply
    ⟨badComplex, ((ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)).mem_typeForms _ _ _).2 isOfType_badComplex⟩
  have hv := congrArg Subtype.val hp
  change ((surfaceSmoothCanonicalSectionEquiv hE).symm badCanonicalSection).val = badComplex at hv
  have he : (holomorphicRealPartEquiv hE s).val = badReal := by
    rw [holomorphicRealPartEquiv_apply,
      ← smoothCanonicalSectionEquivOfDegree_symm_val, hs]
    change SmoothForm.mapCoeff Complex.reCLM ((surfaceSmoothCanonicalSectionEquiv hE).symm badCanonicalSection).val = badReal
    rw [hv]
    rfl
  have hd := LinearMap.mem_ker.1 (holomorphicRealPartEquiv hE s).property.2
  rw [he] at hd
  exact badReal_not_closed hd

end FlatChecks

end TauCeti.CanonicalBundle
