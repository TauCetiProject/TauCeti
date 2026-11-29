/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Pulling back Cauchy–Riemann operators along a diffeomorphism

A smooth pseudoholomorphic diffeomorphism identifies sections and type `(0,1)` forms with
coefficients in a vector bundle with those of its pullback bundle. These identifications
transport real and complex linear Cauchy–Riemann operators, their regularity and their smooth
kernels.
-/

public noncomputable section

open Bundle Set TauCeti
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
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)]
  (φ : M ≃ₘ^∞⟮I, J⟯ N)

local notation "PB" => ((φ : M → N) *ᵖ V)

/-- Pullback along a diffeomorphism identifies dependent sections of the original and pullback
bundles. -/
def sectionPullbackEquiv : (∀ y, V y) ≃ (∀ x, PB x) :=
  Equiv.piCongrLeft' V φ.toEquiv.symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] in
@[simp]
theorem sectionPullbackEquiv_apply (σ : ∀ y, V y) (x : M) :
    φ.sectionPullbackEquiv σ x = σ (φ x) := (rfl)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, TopologicalSpace (V y)]
  [∀ y, Nonempty (V y)] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] in
@[simp]
theorem sectionPullbackEquiv_symm_apply_image (σ : ∀ x, PB x) (x : M) :
    φ.sectionPullbackEquiv.symm σ (φ x) = σ x :=
  Equiv.piCongrLeft'_symm_apply_apply V φ.toEquiv.symm σ x

section Sections

variable {n : ℕ∞ω}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] in
/-- Smoothness of sections is equivalent to smoothness of their pullback by the diffeomorphism. -/
theorem contMDiff_sectionPullbackEquiv_iff (hn : n ≤ ∞) (σ : ∀ y, V y) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n
        (fun x ↦ TotalSpace.mk' F (E := PB) x (φ.sectionPullbackEquiv σ x)) ↔
      ContMDiff J (J.prod 𝓘(ℝ, F)) n (T% σ) :=
  (IsLocalDiffeomorph.contMDiff_section_iff_pullback (f := φ)
    φ.isLocalDiffeomorph φ.surjective hn).symm

section ComplexSections

variable [NormedSpace ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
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
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] in
/-- If a pulled-back section is differentiable at `x`, the original is differentiable at `φ x`. -/
theorem mdifferentiableAt_of_sectionPullbackEquiv {σ : ∀ y, V y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := PB) y (φ.sectionPullbackEquiv σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (T% σ) (φ x) := by
  have hl := (Pullback.contMDiff_lift (F := F) (E := V) φ φ.contMDiff).mdifferentiable (by simp)
  have h := (hl _).comp x hσ
  exact (φ.mdifferentiableAt_comp_diffeomorph_iff (by simp)).1 h

end Sections

section Forms

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]

/-- The field of tangent forms pulls back by composing at each point with the differential. -/
def formPullback (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M) : TangentSpace I x →L[ℝ] PB x :=
  (η (φ x)).comp (mfderiv I J φ x)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
@[simp]
theorem formPullback_apply (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M)
    (v : TangentSpace I x) :
    φ.formPullback η x v = η (φ x) (mfderiv I J φ x v) := by
  unfold formPullback
  rfl

private def tangentPrecompEquiv (x : M) :
    (TangentSpace J (φ x) →L[ℝ] V (φ x)) ≃ (TangentSpace I x →L[ℝ] PB x) :=
  let e := φ.mfderivToContinuousLinearEquiv (by simp) x
  { toFun := fun a ↦ a.comp (e : _ →L[ℝ] _)
    invFun := fun a ↦ a.comp (e.symm : _ →L[ℝ] _)
    left_inv := fun a ↦ ContinuousLinearMap.ext fun w ↦ by
      change a (e (e.symm w)) = a w
      exact congrArg a (e.apply_symm_apply w)
    right_inv := fun a ↦ ContinuousLinearMap.ext fun v ↦ by
      change a (e.symm (e v)) = a v
      exact congrArg a (e.symm_apply_apply v) }

/-- Pullback by a diffeomorphism is bijective on fields of tangent forms. -/
def formPullbackEquiv :
    (∀ y, TangentSpace J y →L[ℝ] V y) ≃ (∀ x, TangentSpace I x →L[ℝ] PB x) :=
  (Equiv.piCongrLeft' (fun y ↦ TangentSpace J y →L[ℝ] V y) φ.toEquiv.symm).trans
    (Equiv.piCongrRight (φ.tangentPrecompEquiv (V := V)))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
@[simp]
theorem formPullbackEquiv_apply (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    φ.formPullbackEquiv η = φ.formPullback η := by
  funext x
  simp only [formPullbackEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply,
    tangentPrecompEquiv, formPullback, Diffeomorph.mfderivToContinuousLinearEquiv_coe]
  rfl

variable {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}

private theorem differential_commutes (hφ : IsPseudoholomorphic j j' φ) (x : M)
    (v : TangentSpace I x) :
    mfderiv I J φ x (j x v) = j' (φ x) (mfderiv I J φ x v) :=
  ((isPseudoholomorphic_iff.1 hφ) x).mfderiv_apply_commute v

omit [∀ y, Nonempty (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- A pseudoholomorphic diffeomorphism pulls a form of type `(0,1)` back to a form of the same
type, and the form type can be checked after the pullback. -/
theorem isZeroOneForm_formPullback_iff (hφ : IsPseudoholomorphic j j' φ)
    {η : ∀ y, TangentSpace J y →L[ℝ] V y} {x : M} :
    j.IsZeroOneForm (φ.formPullback η x) ↔ j'.IsZeroOneForm (η (φ x)) := by
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff,
    SmoothAlmostComplexStructure.isZeroOneForm_iff]
  simp only [formPullback_apply, φ.differential_commutes hφ x]
  refine ⟨fun h w ↦ ?_, fun h v ↦ h (mfderiv I J φ x v)⟩
  obtain ⟨v, rfl⟩ := (φ.isInvertible_mfderiv (x := x) (by simp)).surjective w
  exact h v

omit [∀ y, Nonempty (V y)] in
/-- The real-function term of the Cauchy–Riemann rule pulls back by the manifold chain rule. -/
theorem formPullback_dbarSMulRight (hφ : IsPseudoholomorphic j j' φ) (g : N → ℝ)
    (σ : ∀ y, V y) {x : M} (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x)) :
    φ.formPullback (j'.dbarSMulRight g σ) x =
      j.dbarSMulRight (g ∘ φ) (φ.sectionPullbackEquiv σ) x := by
  ext v
  have hcomp := mvfderiv_comp x hg (φ.contMDiff.mdifferentiableAt (by simp))
  simp only [formPullback_apply, SmoothAlmostComplexStructure.dbarSMulRight_apply,
    hcomp, ContinuousLinearMap.comp_apply, φ.differential_commutes hφ,
    sectionPullbackEquiv_apply]
  rfl

section SmoothForms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {n : ℕ∞ω}

omit [∀ y, Module ℂ (V y)] in
/-- Smoothness of tangent forms is equivalent to that of their pullback. Evaluating on
tangent vectors reduces this assertion to composition with the two smooth tangent maps. -/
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
    change (⟨φ p.proj, φ.formPullback η p.proj p.snd⟩ : TotalSpace F V) =
      ⟨φ p.proj, η (φ p.proj) (mfderiv I J φ p.proj p.snd)⟩
    exact congrArg (TotalSpace.mk' F (φ p.proj)) (φ.formPullback_apply η p.proj p.snd)
  have hφn := φ.contMDiff.of_le (le_self_add.trans hn)
  have ht := φ.contMDiff.contMDiff_tangentMap hn
  have hts := φ.symm.contMDiff.contMDiff_tangentMap hn
  have htInv : tangentMap I J φ ∘ tangentMap J I φ.symm = id := by
    rw [← tangentMap_comp (φ.contMDiff.mdifferentiable (by simp))
      (φ.symm.contMDiff.mdifferentiable (by simp))]
    rw [show (φ : M → N) ∘ φ.symm = id from funext φ.apply_symm_apply, tangentMap_id]
  rw [contMDiff_hom_bundle_iff, contMDiff_hom_bundle_iff]
  change ContMDiff I.tangent (I.prod 𝓘(ℝ, F)) n evalPB ↔
    ContMDiff J.tangent (J.prod 𝓘(ℝ, F)) n eval
  rw [Pullback.contMDiff_iff φ hφn]
  change (ContMDiff I.tangent I n (fun p : TangentBundle I M ↦ p.proj) ∧
    ContMDiff I.tangent (J.prod 𝓘(ℝ, F)) n (Pullback.lift φ ∘ evalPB)) ↔ _
  rw [hEval, and_iff_right (Bundle.contMDiff_proj (TangentSpace I : M → Type _))]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp ht⟩
  have h' := h.comp hts
  rwa [Function.comp_assoc, htInv, Function.comp_id] at h'

/-- The pullback bijection of tangent forms restricts to smooth sections of the native Hom
bundles. -/
def smoothFormPullbackEquiv :
    Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯ ≃
      Cₛ^∞⟮I; E →L[ℝ] F, fun x ↦ TangentSpace I x →L[ℝ] PB x⟯ where
  toFun η := ⟨φ.formPullback η, (φ.contMDiff_formPullback_iff (by simp) _).2 η.contMDiff⟩
  invFun η := ⟨φ.formPullbackEquiv.symm η, (φ.contMDiff_formPullback_iff (by simp) _).1
    (by rw [← φ.formPullbackEquiv_apply, Equiv.apply_symm_apply]; exact η.contMDiff)⟩
  left_inv η := ContMDiffSection.ext fun y ↦ by
    change φ.formPullbackEquiv.symm (φ.formPullback η) y = η y
    rw [← φ.formPullbackEquiv_apply, Equiv.symm_apply_apply]
  right_inv η := ContMDiffSection.ext fun x ↦ by
    change φ.formPullback (φ.formPullbackEquiv.symm η) x = η x
    rw [← φ.formPullbackEquiv_apply, Equiv.apply_symm_apply]

omit [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)] in
@[simp]
theorem smoothFormPullbackEquiv_apply
    (η : Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯) (x : M) :
    φ.smoothFormPullbackEquiv η x = φ.formPullback η x := (rfl)

/-- Pullback by a pseudoholomorphic diffeomorphism identifies the smooth forms of type
(0,1) in the original and pullback bundles. -/
def smoothZeroOneFormPullbackEquiv (hφ : IsPseudoholomorphic j j' φ) :
    {η : Cₛ^∞⟮J; E' →L[ℝ] F, fun y ↦ TangentSpace J y →L[ℝ] V y⟯ //
      ∀ y, j'.IsZeroOneForm (η y)} ≃
    {η : Cₛ^∞⟮I; E →L[ℝ] F, fun x ↦ TangentSpace I x →L[ℝ] PB x⟯ //
      ∀ x, j.IsZeroOneForm (η x)} :=
  φ.smoothFormPullbackEquiv.subtypeEquiv fun η ↦ by
    simp only [smoothFormPullbackEquiv_apply, φ.isZeroOneForm_formPullback_iff hφ]
    exact φ.surjective.forall

end SmoothForms

end Forms

section Operators

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]
  {j : SmoothAlmostComplexStructure I M} {j' : SmoothAlmostComplexStructure J N}

/-- Transport a section operator along a diffeomorphism by applying it to the original section
and pulling back the resulting tangent form. -/
def pullbackCauchyRiemannOperator
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ x, PB x) :
    ∀ x, TangentSpace I x →L[ℝ] PB x :=
  φ.formPullback (D (φ.sectionPullbackEquiv.symm σ))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- Pullback of sections and forms intertwines the original operator and its transport. -/
theorem pullbackCauchyRiemannOperator_sectionPullbackEquiv
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ y, V y) :
    φ.pullbackCauchyRiemannOperator D (φ.sectionPullbackEquiv σ) = φ.formPullback (D σ) := by
  simp only [pullbackCauchyRiemannOperator, Equiv.symm_apply_apply]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, Module ℂ (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
/-- The original section satisfies its Cauchy–Riemann equation exactly when its pullback
satisfies the transported equation. -/
theorem pullbackCauchyRiemannOperator_sectionPullbackEquiv_eq_zero_iff
    (D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y) (σ : ∀ y, V y) :
    φ.pullbackCauchyRiemannOperator D (φ.sectionPullbackEquiv σ) = 0 ↔ D σ = 0 := by
  have h0 : φ.formPullback (0 : ∀ y, TangentSpace J y →L[ℝ] V y) = 0 := by
    funext x
    simp only [formPullback, Pi.zero_apply, ContinuousLinearMap.zero_comp]
    rfl
  rw [φ.pullbackCauchyRiemannOperator_sectionPullbackEquiv, ← h0,
    ← φ.formPullbackEquiv_apply, ← φ.formPullbackEquiv_apply, φ.formPullbackEquiv.injective.eq_iff]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V] in
private theorem mdifferentiableAt_sectionPullbackEquiv_symm {σ : ∀ x, PB x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := PB) y (σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (T% (φ.sectionPullbackEquiv.symm σ)) (φ x) :=
  φ.mdifferentiableAt_of_sectionPullbackEquiv (by simpa only [Equiv.apply_symm_apply] using hσ)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, Module ℝ (V y)] [∀ y, Module ℂ (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
private theorem sectionPullbackEquiv_symm_add (σ σ' : ∀ x, PB x) :
    φ.sectionPullbackEquiv.symm (σ + σ') =
      φ.sectionPullbackEquiv.symm σ + φ.sectionPullbackEquiv.symm σ' := by
  funext y
  obtain ⟨x, hx⟩ := φ.surjective y
  change φ x = y at hx
  subst y
  simp only [Pi.add_apply, sectionPullbackEquiv_symm_apply_image]
  rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, Nonempty (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, Module ℂ (V y)] [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] in
private theorem sectionPullbackEquiv_symm_smul (g : M → ℝ) (σ : ∀ x, PB x) :
    φ.sectionPullbackEquiv.symm (g • σ) = (g ∘ φ.symm) • φ.sectionPullbackEquiv.symm σ := by
  funext y
  obtain ⟨x, hx⟩ := φ.surjective y
  change φ x = y at hx
  subst y
  simp only [Pi.smul_apply', sectionPullbackEquiv_symm_apply_image, Function.comp_apply,
    Diffeomorph.symm_apply_apply]
  rfl

omit [VectorBundle ℝ F V] in
/-- A pseudoholomorphic change of base preserves the Cauchy–Riemann Leibniz rule. -/
theorem isRealCauchyRiemannOperator_pullback (hφ : IsPseudoholomorphic j j' φ)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : IsRealCauchyRiemannOperator F j' D) :
    IsRealCauchyRiemannOperator (V := PB) F j (φ.pullbackCauchyRiemannOperator D) where
  isZeroOneForm σ x := (φ.isZeroOneForm_formPullback_iff hφ).2 (hD.isZeroOneForm _ _)
  add {σ σ' x} hσ hσ' := by
    ext v
    simp only [pullbackCauchyRiemannOperator, sectionPullbackEquiv_symm_add, formPullback_apply,
      hD.add (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ)
        (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ'), add_apply]
    rfl
  leibniz {σ g x} hσ hg := by
    have hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g (φ.symm (φ x)) := by
      rwa [φ.symm_apply_apply]
    have hτg : MDifferentiableAt J 𝓘(ℝ, ℝ) (g ∘ φ.symm) (φ x) :=
      hg'.comp (φ x) (φ.symm.contMDiff.mdifferentiableAt (by simp))
    have hgg : (g ∘ φ.symm) ∘ φ = g := funext fun y ↦ congrArg g (φ.symm_apply_apply y)
    have hd := φ.formPullback_dbarSMulRight hφ (g ∘ φ.symm)
      (φ.sectionPullbackEquiv.symm σ) hτg
    rw [hgg, Equiv.apply_symm_apply] at hd
    ext v
    simp only [pullbackCauchyRiemannOperator, sectionPullbackEquiv_symm_smul, formPullback_apply,
      hD.leibniz (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ) hτg, add_apply,
      Function.comp_apply, Diffeomorph.symm_apply_apply]
    rw [← hd, formPullback_apply]
    rfl

omit [VectorBundle ℝ F V] in
/-- Pullback preserves complex linearity of a Cauchy–Riemann operator. -/
theorem isComplexLinearOperator_pullback [∀ y, IsScalarTower ℝ ℂ (V y)]
    [∀ y, ContinuousSMul ℂ (V y)] (hφ : IsPseudoholomorphic j j' φ)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : IsRealCauchyRiemannOperator F j' D) (hDℂ : IsComplexLinearOperator F D) :
    IsComplexLinearOperator (V := PB) F (φ.pullbackCauchyRiemannOperator D) := by
  apply (φ.isRealCauchyRiemannOperator_pullback hφ hD).isComplexLinearOperator
  intro σ x hσ
  have hs : φ.sectionPullbackEquiv.symm (Complex.I • σ) =
      Complex.I • φ.sectionPullbackEquiv.symm σ := by
    funext y
    obtain ⟨z, hz⟩ := φ.surjective y
    change φ z = y at hz
    subst y
    simp only [Pi.smul_apply, sectionPullbackEquiv_symm_apply_image]
    rfl
  ext v
  simp only [pullbackCauchyRiemannOperator, hs, formPullback_apply,
    hDℂ.complex_I_smul (φ.mdifferentiableAt_sectionPullbackEquiv_symm hσ)]
  rfl

omit [∀ y, Module ℂ (V y)] in
/-- The transported operator takes sections of class C^(n + 1) to forms of class C^n. -/
theorem contMDiffCovariantDerivativeOn_pullback [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    {D : (∀ y, V y) → ∀ y, TangentSpace J y →L[ℝ] V y}
    (hD : ContMDiffCovariantDerivativeOn F n D univ) :
    ContMDiffCovariantDerivativeOn (V := PB) F n (φ.pullbackCauchyRiemannOperator D) univ where
  contMDiff {σ} hσ := by
    have hσ' := (φ.contMDiff_sectionPullbackEquiv_iff hn (φ.sectionPullbackEquiv.symm σ)).1
      (by simpa only [Equiv.apply_symm_apply] using contMDiffOn_univ.1 hσ)
    exact contMDiffOn_univ.2 <| (φ.contMDiff_formPullback_iff hn _).2
      (contMDiffOn_univ.1 (hD.contMDiff hσ'.contMDiffOn))

end Operators

end Diffeomorph
