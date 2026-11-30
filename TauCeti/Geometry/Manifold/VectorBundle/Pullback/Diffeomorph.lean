/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Pullback of sections and tangent forms along a diffeomorphism

A smooth diffeomorphism identifies dependent sections of a bundle with those of its
pullback. Tangent forms pull back by precomposition with the tangent derivative.
Pullback preserves regularity and gives real-linear equivalences of tangent form
fields and their smooth sections.
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace Diffeomorph

variable {E E' H H' M N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : N → Type*}
  [∀ y, Nonempty (V y)] [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  (φ : M ≃ₘ^∞⟮I, J⟯ N)

local notation "PB" => ((φ : M → N) *ᵖ V)

/-- Pullback along a diffeomorphism identifies dependent sections of the original and pullback
bundles. -/
def sectionPullbackEquiv : (∀ y, V y) ≃ (∀ x, PB x) :=
  Equiv.piCongrLeft' V φ.toEquiv.symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] in
@[simp]
theorem sectionPullbackEquiv_apply (σ : ∀ y, V y) (x : M) :
    φ.sectionPullbackEquiv σ x = σ (φ x) := (rfl)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] in
@[simp]
theorem sectionPullbackEquiv_symm_apply_image (σ : ∀ x, PB x) (x : M) :
    φ.sectionPullbackEquiv.symm σ (φ x) = σ x :=
  Equiv.piCongrLeft'_symm_apply_apply V φ.toEquiv.symm σ x

section SectionScalars

variable (R : Type*) [Semiring R] [∀ y, Module R (V y)]

/-- Pullback along a diffeomorphism is linear on sections of a module bundle. -/
def sectionPullbackLinearEquiv : (∀ y, V y) ≃ₗ[R] (∀ x, PB x) :=
  LinearEquiv.piCongrLeft' R V φ.toEquiv.symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, Module ℝ (V y)] in
@[simp]
theorem sectionPullbackLinearEquiv_apply (σ : ∀ y, V y) :
    φ.sectionPullbackLinearEquiv R σ = φ.sectionPullbackEquiv σ := (rfl)

end SectionScalars

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] [∀ y, Module ℝ (V y)] in
/-- The inverse section pullback preserves addition. -/
@[simp]
theorem sectionPullbackEquiv_symm_add (σ σ' : ∀ x, PB x) :
    φ.sectionPullbackEquiv.symm (σ + σ') =
      φ.sectionPullbackEquiv.symm σ + φ.sectionPullbackEquiv.symm σ' :=
  (φ.sectionPullbackLinearEquiv ℤ).symm.map_add σ σ'

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] in
/-- The inverse section pullback transports a real scalar function along `φ.symm`. -/
@[simp]
theorem sectionPullbackEquiv_symm_smul (g : M → ℝ) (σ : ∀ x, PB x) :
    φ.sectionPullbackEquiv.symm (g • σ) = (g ∘ φ.symm) • φ.sectionPullbackEquiv.symm σ := by
  apply funext
  have h (x : M) : φ.sectionPullbackEquiv.symm (g • σ) (φ x) =
      ((g ∘ φ.symm) • φ.sectionPullbackEquiv.symm σ) (φ x) := by
    simp only [Pi.smul_apply', Function.comp_apply, Diffeomorph.symm_apply_apply,
      sectionPullbackEquiv_symm_apply_image]
    -- Both scalar actions at `x` use the original fibre over `φ x`.
    rfl
  exact φ.surjective.forall.2 h

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] [∀ y, Module ℝ (V y)] in
/-- The inverse section pullback commutes with multiplication by a constant scalar. -/
@[simp]
theorem sectionPullbackEquiv_symm_const_smul {R : Type*} [Semiring R] [∀ y, Module R (V y)]
    (c : R) (σ : ∀ x, PB x) :
    φ.sectionPullbackEquiv.symm (c • σ) = c • φ.sectionPullbackEquiv.symm σ :=
  (φ.sectionPullbackLinearEquiv R).symm.map_smul c σ

section Sections

variable {n : ℕ∞ω}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- Smoothness of sections is equivalent to smoothness of their pullback by the diffeomorphism. -/
theorem contMDiff_sectionPullbackEquiv_iff (hn : n ≤ ∞) (σ : ∀ y, V y) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n
        (fun x ↦ TotalSpace.mk' F (E := PB) x (φ.sectionPullbackEquiv σ x)) ↔
      ContMDiff J (J.prod 𝓘(ℝ, F)) n (T% σ) :=
  (IsLocalDiffeomorph.contMDiff_section_iff_pullback (f := φ)
    φ.isLocalDiffeomorph φ.surjective hn).symm

section ComplexSections

variable [∀ y, Module ℂ (V y)] [NormedSpace ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [IsScalarTower ℝ ℂ F] [∀ y, IsScalarTower ℝ ℂ (V y)]

/-- Pullback of smooth sections along a diffeomorphism is a complex-linear equivalence onto
the smooth sections of the actual pullback bundle. -/
def smoothSectionPullbackEquiv :
    Cₛ^∞⟮J; F, V⟯ ≃ₗ[ℂ] Cₛ^∞⟮I; F, PB⟯ where
  toFun σ := ⟨φ.sectionPullbackEquiv σ,
    (φ.contMDiff_sectionPullbackEquiv_iff le_rfl _).2 σ.contMDiff⟩
  invFun σ := ⟨φ.sectionPullbackEquiv.symm σ, (φ.contMDiff_sectionPullbackEquiv_iff le_rfl _).1
    (by simpa only [Equiv.apply_symm_apply] using σ.contMDiff)⟩
  left_inv σ := ContMDiffSection.ext fun y ↦ congrFun (φ.sectionPullbackEquiv.symm_apply_apply _) y
  right_inv σ := ContMDiffSection.ext fun x ↦ congrFun (φ.sectionPullbackEquiv.apply_symm_apply _) x
  map_add' _ _ := ContMDiffSection.ext fun _ ↦ rfl
  map_smul' _ _ := ContMDiffSection.ext fun _ ↦ rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, IsScalarTower ℝ ℂ (V y)]
  [∀ y, Nonempty (V y)] in
@[simp]
theorem smoothSectionPullbackEquiv_apply (σ : Cₛ^∞⟮J; F, V⟯) (x : M) :
    φ.smoothSectionPullbackEquiv σ x = σ (φ x) := (rfl)

end ComplexSections

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- If a pulled-back section is differentiable at `x`, the original is differentiable at `φ x`. -/
theorem mdifferentiableAt_of_sectionPullbackEquiv {σ : ∀ y, V y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := PB) y (φ.sectionPullbackEquiv σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (T% σ) (φ x) := by
  have hl := (Pullback.contMDiff_lift (F := F) (E := V) φ φ.contMDiff).mdifferentiable (by simp)
  have h := (hl _).comp x hσ
  exact (φ.mdifferentiableAt_comp_diffeomorph_iff (by simp)).1 h

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- Differentiability of a section of the pullback bundle implies differentiability of the
corresponding original section at the image point. -/
theorem mdifferentiableAt_sectionPullbackEquiv_symm {σ : ∀ x, PB x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := PB) y (σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (T% (φ.sectionPullbackEquiv.symm σ)) (φ x) :=
  φ.mdifferentiableAt_of_sectionPullbackEquiv (by simpa only [Equiv.apply_symm_apply] using hσ)


end Sections

section Forms

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]

/-- The field of tangent forms pulls back by composing at each point with the differential.
The coefficient fibre of the pullback bundle at `x` is `V (φ x)`. -/
def formPullback (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M) : TangentSpace I x →L[ℝ] PB x :=
  (η (φ x)).comp (mfderiv I J φ x)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
@[simp]
theorem formPullback_apply (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M)
    (v : TangentSpace I x) :
    φ.formPullback η x v = η (φ x) (mfderiv I J φ x v) :=
  (rfl)

private def tangentPrecompEquiv (x : M) :
    (TangentSpace J (φ x) →L[ℝ] V (φ x)) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] PB x) :=
  ContinuousLinearEquiv.arrowCongrEquivₛₗ
    (φ.mfderivToContinuousLinearEquiv (by simp) x).symm
    (ContinuousLinearEquiv.refl ℝ (V (φ x)))

/-- Pullback by a diffeomorphism is a real-linear equivalence on fields of tangent forms. -/
def formPullbackEquiv :
    (∀ y, TangentSpace J y →L[ℝ] V y) ≃ₗ[ℝ] (∀ x, TangentSpace I x →L[ℝ] PB x) :=
  (LinearEquiv.piCongrLeft' (R := ℝ) (φ := fun y ↦ TangentSpace J y →L[ℝ] V y)
    φ.toEquiv.symm).trans (LinearEquiv.piCongrRight (φ.tangentPrecompEquiv (V := V)))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] in
@[simp]
theorem formPullbackEquiv_apply (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    φ.formPullbackEquiv η = φ.formPullback η := by
  funext x
  ext v
  -- Reindex to the fibre over `φ x`, then apply the precomposition equivalence.
  change (η (φ x)) ((φ.mfderivToContinuousLinearEquiv (by simp) x : _ →L[ℝ] _) v) = _
  rw [Diffeomorph.mfderivToContinuousLinearEquiv_coe, formPullback_apply]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] in
/-- Inverse form pullback at an image point is precomposition with the inverse differential. -/
@[simp]
theorem formPullbackEquiv_symm_apply_image (η : ∀ x, TangentSpace I x →L[ℝ] PB x) (x : M) :
    φ.formPullbackEquiv.symm η (φ x) =
      (η x).comp ((φ.mfderivToContinuousLinearEquiv (by simp) x).symm : _ →L[ℝ] _) := by
  let θ := (LinearEquiv.piCongrRight (φ.tangentPrecompEquiv (V := V))).symm η
  -- First undo the base reindexing at the image point. The remaining map is the
  -- fibrewise inverse of precomposition used in `tangentPrecompEquiv`.
  change (Equiv.piCongrLeft' (fun y ↦ TangentSpace J y →L[ℝ] V y) φ.toEquiv.symm).symm θ (φ x) = _
  refine (Equiv.piCongrLeft'_symm_apply_apply (fun y ↦ TangentSpace J y →L[ℝ] V y)
    φ.toEquiv.symm θ x).trans ?_
  ext v
  rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] in
/-- The zero tangent form pulls back to zero. -/
@[simp]
theorem formPullback_zero : φ.formPullback (0 : ∀ y, TangentSpace J y →L[ℝ] V y) = 0 := by
  simpa only [formPullbackEquiv_apply] using (φ.formPullbackEquiv (V := V)).map_zero

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] in
/-- Pullback commutes with addition of tangent forms. -/
@[simp]
theorem formPullback_add (η θ : ∀ y, TangentSpace J y →L[ℝ] V y) :
    φ.formPullback (η + θ) = φ.formPullback η + φ.formPullback θ := by
  simpa only [formPullbackEquiv_apply] using (φ.formPullbackEquiv (V := V)).map_add η θ

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] in
/-- Pullback commutes with real scalar multiplication of tangent forms. -/
@[simp]
theorem formPullback_smul (c : ℝ) (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    φ.formPullback (c • η) = c • φ.formPullback η := by
  simpa only [formPullbackEquiv_apply] using (φ.formPullbackEquiv (V := V)).map_smul c η

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] in
/-- A tangent form field is zero exactly when its pullback is zero. -/
@[simp]
theorem formPullback_eq_zero_iff (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    φ.formPullback η = 0 ↔ η = 0 := by
  simpa only [formPullbackEquiv_apply] using (φ.formPullbackEquiv (V := V)).map_eq_zero_iff (x := η)

section SmoothForms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {n : ℕ∞ω}

/-- A tangent form field is of class `Cⁿ` exactly when its pullback is, provided the
diffeomorphism is of class `Cⁿ⁺¹`. -/
theorem contMDiff_formPullback_iff (hn : n + 1 ≤ ∞)
    (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (φ.formPullback η x)) ↔
      ContMDiff J (J.prod 𝓘(ℝ, E' →L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (E' →L[ℝ] F) y (η y)) := by
  let eval (p : TangentBundle J N) : TotalSpace F V := ⟨p.proj, η p.proj p.snd⟩
  let evalPB (p : TangentBundle I M) : TotalSpace F PB :=
    ⟨p.proj, φ.formPullback η p.proj p.snd⟩
  have hEval : Pullback.lift φ ∘ evalPB = eval ∘ tangentMap I J φ := by
    funext p
    -- The lift keeps the evaluated fibre value and replaces its base point by `φ p.proj`.
    change (⟨φ p.proj, φ.formPullback η p.proj p.snd⟩ : TotalSpace F V) =
      ⟨φ p.proj, η (φ p.proj) (mfderiv I J φ p.proj p.snd)⟩
    exact congrArg (TotalSpace.mk' F (φ p.proj)) (φ.formPullback_apply η p.proj p.snd)
  have hφn := φ.contMDiff.of_le (le_self_add.trans hn)
  have ht := φ.contMDiff.contMDiff_tangentMap hn
  have hts := φ.symm.contMDiff.contMDiff_tangentMap hn
  have htInv : tangentMap I J φ ∘ tangentMap J I φ.symm = id :=
    funext fun z ↦ φ.tangentMap_apply_symm (by simp) z
  rw [contMDiff_hom_bundle_iff, contMDiff_hom_bundle_iff]
  -- The Hom regularity criteria use the total-space evaluation maps defined above.
  change ContMDiff I.tangent (I.prod 𝓘(ℝ, F)) n evalPB ↔
    ContMDiff J.tangent (J.prod 𝓘(ℝ, F)) n eval
  rw [Pullback.contMDiff_iff φ hφn]
  -- The two pullback components are the tangent projection and the lifted evaluation.
  change (ContMDiff I.tangent I n (fun p : TangentBundle I M ↦ p.proj) ∧
    ContMDiff I.tangent (J.prod 𝓘(ℝ, F)) n (Pullback.lift φ ∘ evalPB)) ↔ _
  rw [hEval, and_iff_right (Bundle.contMDiff_proj (TangentSpace I : M → Type _))]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp ht⟩
  have h' := h.comp hts
  rwa [Function.comp_assoc, htInv, Function.comp_id] at h'

/-- The pullback equivalence of tangent forms restricts to a real-linear equivalence of
smooth sections of the native Hom bundles. -/
def smoothFormPullbackEquiv :
    Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯ ≃ₗ[ℝ]
      Cₛ^∞⟮I; E →L[ℝ] F, fun x ↦ TangentSpace I x →L[ℝ] PB x⟯ where
  toFun η := ⟨φ.formPullbackEquiv η, by
    rw [φ.formPullbackEquiv_apply]
    exact (φ.contMDiff_formPullback_iff (by simp) _).2 η.contMDiff⟩
  invFun η := ⟨φ.formPullbackEquiv.symm η, (φ.contMDiff_formPullback_iff (by simp) _).1
    (by simpa only [← φ.formPullbackEquiv_apply, LinearEquiv.apply_symm_apply] using η.contMDiff)⟩
  left_inv η := ContMDiffSection.ext fun y ↦ congrFun (φ.formPullbackEquiv.symm_apply_apply _) y
  right_inv η := ContMDiffSection.ext fun x ↦ congrFun (φ.formPullbackEquiv.apply_symm_apply _) x
  map_add' η θ := ContMDiffSection.ext fun x ↦ congrFun (φ.formPullbackEquiv.map_add η θ) x
  map_smul' c η := ContMDiffSection.ext fun x ↦ congrFun (φ.formPullbackEquiv.map_smul c η) x

omit [∀ y, Nonempty (V y)] in
@[simp]
theorem smoothFormPullbackEquiv_apply
    (η : Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯) (x : M) :
    φ.smoothFormPullbackEquiv η x = φ.formPullback η x :=
  congrFun (φ.formPullbackEquiv_apply η) x

end SmoothForms

end Forms

end Diffeomorph
