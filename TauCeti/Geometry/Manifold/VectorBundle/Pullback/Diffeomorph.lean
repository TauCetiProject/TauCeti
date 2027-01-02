/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Topology.FiberBundle.Pullback.Section
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Pullback of sections and tangent forms along a diffeomorphism

An equivalence `e : M ≃ N` identifies dependent sections of a family `V` over `N` with those of
its pullback `e *ᵖ V` (`Equiv.sectionPullbackEquiv`), linearly over any scalar ring; it is the
pullback of sections `TauCeti.sectionPullback` along `e`
(`Equiv.sectionPullbackEquiv_eq_sectionPullback`). Along any
map `f : M → N`, tangent forms pull back by precomposition with the derivative
(`TauCeti.formPullback`), and the pullback along a smooth map of a form which is `Cⁿ` at `f x` is
`Cⁿ` at `x` (`TauCeti.contMDiffAt_formPullback`). Along a smooth diffeomorphism these
identifications preserve `Cⁿ` regularity of sections on a set and everywhere
(`Diffeomorph.contMDiffOn_sectionPullbackEquiv_iff`,
`Diffeomorph.contMDiff_sectionPullbackEquiv_iff`) and of tangent forms at a point and everywhere
(`Diffeomorph.contMDiffAt_formPullback_iff`, `Diffeomorph.contMDiff_formPullback_iff`);
differentiability of a pulled-back section at a point gives differentiability of the original
section at the image point. They give real-linear equivalences of tangent form fields and of their
smooth sections.
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace Equiv

variable {M N : Type*} {V : N → Type*} (e : M ≃ N)

/-- An equivalence of index types identifies dependent functions on the target with sections of
the pulled-back family. -/
def sectionPullbackEquiv : (∀ y, V y) ≃ (∀ x, ((e : M → N) *ᵖ V) x) :=
  Equiv.piCongrLeft' V e.symm

@[simp]
theorem sectionPullbackEquiv_apply (σ : ∀ y, V y) (x : M) :
    e.sectionPullbackEquiv σ x = σ (e x) := (rfl)

/-- The identification of sections along an equivalence is the pullback of sections. -/
theorem sectionPullbackEquiv_eq_sectionPullback (σ : ∀ y, V y) :
    e.sectionPullbackEquiv σ = sectionPullback e σ :=
  funext fun x ↦ (e.sectionPullbackEquiv_apply σ x).trans (sectionPullback_apply e σ x).symm

@[simp]
theorem sectionPullbackEquiv_symm_apply_image (σ : ∀ x, ((e : M → N) *ᵖ V) x) (x : M) :
    e.sectionPullbackEquiv.symm σ (e x) = σ x :=
  Equiv.piCongrLeft'_symm_apply_apply V e.symm σ x

section Scalars

variable (R : Type*) [Semiring R] [∀ y, AddCommMonoid (V y)] [∀ y, Module R (V y)]

/-- Section pullback along an equivalence is linear on families of modules. -/
def sectionPullbackLinearEquiv : (∀ y, V y) ≃ₗ[R] (∀ x, ((e : M → N) *ᵖ V) x) :=
  LinearEquiv.piCongrLeft' R V e.symm

@[simp]
theorem sectionPullbackLinearEquiv_apply (σ : ∀ y, V y) :
    e.sectionPullbackLinearEquiv R σ = e.sectionPullbackEquiv σ := (rfl)

@[simp]
theorem sectionPullbackLinearEquiv_symm_apply (σ : ∀ x, ((e : M → N) *ᵖ V) x) :
    (e.sectionPullbackLinearEquiv R).symm σ = e.sectionPullbackEquiv.symm σ := (rfl)

end Scalars

/-- The inverse section pullback preserves addition. -/
@[simp]
theorem sectionPullbackEquiv_symm_add [∀ y, AddCommMonoid (V y)]
    (σ σ' : ∀ x, ((e : M → N) *ᵖ V) x) :
    e.sectionPullbackEquiv.symm (σ + σ') =
      e.sectionPullbackEquiv.symm σ + e.sectionPullbackEquiv.symm σ' :=
  (e.sectionPullbackLinearEquiv ℕ).symm.map_add σ σ'

/-- The inverse section pullback commutes with multiplication by a constant scalar. -/
@[simp]
theorem sectionPullbackEquiv_symm_const_smul {R : Type*} [Semiring R] [∀ y, AddCommMonoid (V y)]
    [∀ y, Module R (V y)] (c : R) (σ : ∀ x, ((e : M → N) *ᵖ V) x) :
    e.sectionPullbackEquiv.symm (c • σ) = c • e.sectionPullbackEquiv.symm σ :=
  (e.sectionPullbackLinearEquiv R).symm.map_smul c σ

/-- The inverse section pullback transports a scalar function along `e.symm`. -/
@[simp]
theorem sectionPullbackEquiv_symm_smul {R : Type*} [Semiring R] [∀ y, AddCommMonoid (V y)]
    [∀ y, Module R (V y)] (g : M → R) (σ : ∀ x, ((e : M → N) *ᵖ V) x) :
    e.sectionPullbackEquiv.symm (g • σ) = (g ∘ e.symm) • e.sectionPullbackEquiv.symm σ := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [sectionPullbackEquiv_symm_apply_image, Pi.smul_apply', Function.comp_apply,
    symm_apply_apply]
  -- Both scalar actions at `x` are the action on the fibre `V (e x)`.
  rfl

end Equiv

namespace TauCeti

section FormPullback

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {V : N → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  (f : M → N)

/-- The field of tangent forms pulls back along any map by composing at each point with its
differential. The coefficient fibre of the pullback family at `x` is `V (f x)`. -/
def formPullback (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M) :
    TangentSpace I x →L[ℝ] (f *ᵖ V) x :=
  (η (f x)).comp (mfderiv I J f x)

variable {I J f}

@[simp]
theorem formPullback_apply (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M)
    (v : TangentSpace I x) :
    formPullback I J f η x v = η (f x) (mfderiv I J f x v) :=
  (rfl)

/-- The pullback of a tangent form field at `x` depends only on the form at `f x`. -/
theorem formPullback_congr_apply {η θ : ∀ y, TangentSpace J y →L[ℝ] V y} {x : M}
    (h : η (f x) = θ (f x)) : formPullback I J f η x = formPullback I J f θ x :=
  congrArg (fun A ↦ A.comp (mfderiv I J f x)) h

/-- The zero tangent form pulls back to zero. -/
@[simp]
theorem formPullback_zero : formPullback I J f (0 : ∀ y, TangentSpace J y →L[ℝ] V y) = 0 := by
  ext x v
  -- Both sides are zero in the fibre `V (f x)`.
  rfl

/-- Pullback commutes with addition of tangent forms. -/
@[simp]
theorem formPullback_add [∀ y, IsTopologicalAddGroup (V y)]
    (η θ : ∀ y, TangentSpace J y →L[ℝ] V y) :
    formPullback I J f (η + θ) = formPullback I J f η + formPullback I J f θ := by
  ext x v
  -- The addition on the pullback fibre at `x` is the one on `V (f x)`.
  rfl

/-- Pullback commutes with multiplication of tangent forms by a constant scalar. -/
@[simp]
theorem formPullback_const_smul {R : Type*} [CommSemiring R] [Algebra ℝ R] [TopologicalSpace R]
    [∀ y, Module R (V y)] [∀ y, IsScalarTower ℝ R (V y)] [∀ y, ContinuousSMul R (V y)]
    (c : R) (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    formPullback I J f (c • η) = c • formPullback I J f η := by
  ext x v
  -- The scalar action on the pullback fibre at `x` is the one on `V (f x)`.
  rfl

/-- **Pullback of tangent forms is functorial**: the pullback along `f ∘ a` at `x` is the pullback
along `f` at `a x`, composed with the differential of `a`. -/
theorem formPullback_comp_apply {E'' H'' L : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace L]
    [ChartedSpace H'' L] {a : L → M} {x : L} (hf : MDifferentiableAt I J f (a x))
    (ha : MDifferentiableAt K I a x) (η : ∀ y, TangentSpace J y →L[ℝ] V y)
    (v : TangentSpace K x) :
    formPullback K J (f ∘ a) η x v = formPullback I J f η (a x) (mfderiv K I a x v) :=
  -- Both sides are values of `η (f (a x))`.
  congrArg (η (f (a x))) (congrArg (fun T ↦ T v) (mfderiv_comp x hf ha))

end FormPullback

/-- The pullback along a smooth map `f` of a tangent form field which is `C^n` at `f x` is `C^n` at
`x`, for `n + 1 ≤ ∞`. -/
theorem contMDiffAt_formPullback {E E' H H' M N F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : N → Type*} [TopologicalSpace (TotalSpace F V)] [∀ y, TopologicalSpace (V y)]
    [FiberBundle F V] [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
    [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)] [VectorBundle ℝ F V]
    {f : C^∞⟮I, M; J, N⟯} {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    {η : ∀ y, TangentSpace J y →L[ℝ] V y} {x : M}
    (hη : ContMDiffAt J (J.prod 𝓘(ℝ, E' →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' (E' →L[ℝ] F) (E := fun y ↦ TangentSpace J y →L[ℝ] V y) y (η y))
      (f x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun x ↦ TangentSpace I x →L[ℝ] ((f : M → N) *ᵖ V) x) x
        (formPullback I J f η x)) x := by
  have hfn := f.contMDiff.of_le (le_self_add.trans hn)
  rw [contMDiffAt_hom_bundle_iff] at hη ⊢
  intro v
  refine (Pullback.contMDiffAt_iff f (hfn _)).2
    ⟨(Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt, ?_⟩
  -- The evaluation of the pullback is that of `η` read through the tangent map of `f`.
  exact ((hη (mfderiv I J f x v)).comp (⟨x, v⟩ : TangentBundle I M)
    (f.contMDiff.contMDiff_tangentMap hn _)).congr_of_eventuallyEq (.of_forall fun p ↦
      congrArg (TotalSpace.mk' F (f p.proj)) (formPullback_apply η p.proj p.snd))

end TauCeti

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

section Sections

variable {n : ℕ∞ω}

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ y, Nonempty (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] in
/-- The total-space lift of a pulled-back section is the original section read through `φ`. -/
theorem lift_comp_sectionPullbackEquiv (σ : ∀ y, V y) :
    Pullback.lift φ ∘ (fun x ↦ TotalSpace.mk' F (E := PB) x (φ.toEquiv.sectionPullbackEquiv σ x)) =
      T% σ ∘ φ :=
  funext fun x ↦ Pullback.lift_mk (F := F) (E := V) φ x (σ (φ x))

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- A section is of class `Cⁿ` on a set exactly when its pullback is of class `Cⁿ` on the preimage
of that set. -/
theorem contMDiffOn_sectionPullbackEquiv_iff (hn : n ≤ ∞) (σ : ∀ y, V y) {s : Set N} :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) n
        (fun x ↦ TotalSpace.mk' F (E := PB) x (φ.toEquiv.sectionPullbackEquiv σ x)) (φ ⁻¹' s) ↔
      ContMDiffOn J (J.prod 𝓘(ℝ, F)) n (T% σ) s := by
  have hφ := φ.contMDiff.of_le hn
  have hcomp : ContMDiffOn I (J.prod 𝓘(ℝ, F)) n (T% σ ∘ φ) (φ ⁻¹' s) ↔
      ContMDiffOn J (J.prod 𝓘(ℝ, F)) n (T% σ) s := by
    have hid : (φ : M → N) ∘ φ.symm = id := funext φ.apply_symm_apply
    rw [φ.contMDiffOn_comp_diffeomorph_iff hn, ← Set.preimage_comp, hid, Set.preimage_id]
  rw [← hcomp, ← φ.lift_comp_sectionPullbackEquiv]
  refine forall₂_congr fun x _ ↦ ?_
  rw [Pullback.contMDiffWithinAt_iff φ (hφ x)]
  exact and_iff_right contMDiffWithinAt_id

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- A section is of class `Cⁿ` exactly when its pullback is of class `Cⁿ`. -/
theorem contMDiff_sectionPullbackEquiv_iff (hn : n ≤ ∞) (σ : ∀ y, V y) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) n
        (fun x ↦ TotalSpace.mk' F (E := PB) x (φ.toEquiv.sectionPullbackEquiv σ x)) ↔
      ContMDiff J (J.prod 𝓘(ℝ, F)) n (T% σ) := by
  simpa only [Set.preimage_univ, contMDiffOn_univ] using
    φ.contMDiffOn_sectionPullbackEquiv_iff hn σ (s := Set.univ)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- If a pulled-back section is differentiable at `x`, the original is differentiable at `φ x`. -/
theorem mdifferentiableAt_of_sectionPullbackEquiv {σ : ∀ y, V y} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := PB) y (φ.toEquiv.sectionPullbackEquiv σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (T% σ) (φ x) := by
  have hl := (Pullback.contMDiff_lift (F := F) (E := V) φ φ.contMDiff).mdifferentiable (by simp)
  have h := (hl _).comp x hσ
  rw [φ.lift_comp_sectionPullbackEquiv] at h
  exact ((φ.isLocalDiffeomorph x).mdifferentiableAt_comp_iff (by simp)).1 h

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)] in
/-- Differentiability of a section of the pullback bundle implies differentiability of the
corresponding original section at the image point. -/
theorem mdifferentiableAt_sectionPullbackEquiv_symm {σ : ∀ x, PB x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := PB) y (σ y)) x) :
    MDifferentiableAt J (J.prod 𝓘(ℝ, F)) (T% (φ.toEquiv.sectionPullbackEquiv.symm σ)) (φ x) :=
  φ.mdifferentiableAt_of_sectionPullbackEquiv (by simpa only [Equiv.apply_symm_apply] using hσ)

end Sections

section Forms

variable [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [VectorBundle ℝ F V]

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
    φ.formPullbackEquiv η = formPullback I J φ η := by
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
/-- A tangent form field is zero exactly when its pullback by a diffeomorphism is zero. -/
@[simp]
theorem formPullback_eq_zero_iff (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    formPullback I J φ η = 0 ↔ η = 0 := by
  simpa only [formPullbackEquiv_apply] using (φ.formPullbackEquiv (V := V)).map_eq_zero_iff (x := η)

section SmoothForms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {n : ℕ∞ω}

/-- A tangent form field is of class `Cⁿ` at `φ x` exactly when its pullback is of class `Cⁿ` at
`x`, for any `n` with `n + 1 ≤ ∞`. -/
theorem contMDiffAt_formPullback_iff (hn : n + 1 ≤ ∞)
    (η : ∀ y, TangentSpace J y →L[ℝ] V y) (x : M) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (formPullback I J φ η x)) x ↔
      ContMDiffAt J (J.prod 𝓘(ℝ, E' →L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (E' →L[ℝ] F) y (η y)) (φ x) := by
  let eval (p : TangentBundle J N) : TotalSpace F V := ⟨p.proj, η p.proj p.snd⟩
  let evalPB (p : TangentBundle I M) : TotalSpace F PB :=
    ⟨p.proj, formPullback I J φ η p.proj p.snd⟩
  have hEval : Pullback.lift φ ∘ evalPB = eval ∘ tangentMap I J φ := by
    funext p
    -- The lift keeps the evaluated fibre value and replaces its base point by `φ p.proj`.
    change (⟨φ p.proj, formPullback I J φ η p.proj p.snd⟩ : TotalSpace F V) =
      ⟨φ p.proj, η (φ p.proj) (mfderiv I J φ p.proj p.snd)⟩
    exact congrArg (TotalSpace.mk' F (φ p.proj)) (formPullback_apply η p.proj p.snd)
  have hφn := φ.contMDiff.of_le (le_self_add.trans hn)
  have hts := φ.symm.contMDiff.contMDiff_tangentMap hn
  have htInv : tangentMap I J φ ∘ tangentMap J I φ.symm = id :=
    funext fun z ↦ φ.tangentMap_apply_symm (by simp) z
  have htInv' (p : TangentBundle I M) : tangentMap J I φ.symm (tangentMap I J φ p) = p :=
    φ.symm.tangentMap_apply_symm (by simp) p
  -- At each tangent vector, the evaluation of the pullback is the original evaluation read
  -- through the tangent map of `φ`, so regularity of the former gives that of the latter.
  have key (p : TangentBundle I M) (h : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, F)) n evalPB p) :
      ContMDiffAt J.tangent (J.prod 𝓘(ℝ, F)) n eval (tangentMap I J φ p) := by
    rw [Pullback.contMDiffAt_iff φ (hφn _), and_iff_right
      ((Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt)] at h
    -- `change` only folds the lambda produced by `Pullback.contMDiffAt_iff` into a composition.
    change ContMDiffAt I.tangent (J.prod 𝓘(ℝ, F)) n (Pullback.lift φ ∘ evalPB) p at h
    rw [hEval] at h
    have h' := (h.comp_of_eq (hts _) (htInv' p))
    rwa [Function.comp_assoc, htInv, Function.comp_id] at h'
  refine ⟨fun h ↦ ?_, contMDiffAt_formPullback (f := φ.toContMDiffMap) hn⟩
  rw [contMDiffAt_hom_bundle_iff] at h ⊢
  intro w
  obtain ⟨v, rfl⟩ := (φ.isInvertible_mfderiv (x := x) (by simp)).surjective w
  exact key ⟨x, v⟩ (h v)

/-- A tangent form field is of class `Cⁿ` exactly when its pullback is, for any `n` with
`n + 1 ≤ ∞`. -/
theorem contMDiff_formPullback_iff (hn : n + 1 ≤ ∞)
    (η : ∀ y, TangentSpace J y →L[ℝ] V y) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) x (formPullback I J φ η x)) ↔
      ContMDiff J (J.prod 𝓘(ℝ, E' →L[ℝ] F)) n
        (fun y ↦ TotalSpace.mk' (E' →L[ℝ] F) y (η y)) :=
  (forall_congr' fun x ↦ φ.contMDiffAt_formPullback_iff hn η x).trans φ.surjective.forall.symm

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
    φ.smoothFormPullbackEquiv η x = formPullback I J φ η x :=
  congrFun (φ.formPullbackEquiv_apply η) x

@[simp]
theorem smoothFormPullbackEquiv_symm_apply_image
    (η : Cₛ^∞⟮I; E →L[ℝ] F, fun x ↦ TangentSpace I x →L[ℝ] PB x⟯) (x : M) :
    φ.smoothFormPullbackEquiv.symm η (φ x) =
      (η x).comp ((φ.mfderivToContinuousLinearEquiv (by simp) x).symm : _ →L[ℝ] _) :=
  φ.formPullbackEquiv_symm_apply_image η x

end SmoothForms

end Forms

end Diffeomorph
