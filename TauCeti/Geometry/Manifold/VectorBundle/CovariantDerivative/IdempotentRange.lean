/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Summand
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.IdempotentRange
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The connection on the range of a smooth family of projections

For a smooth family `p` of idempotent operators on a fixed space `F`, the ranges of `p x` form a
smooth subbundle of the trivial bundle (`TauCeti.rangeContMDiffVectorBundle`). Differentiating a
section as a function to `F` and projecting gives its connection `p ∘ d`. The operators may be
linear over an extension `𝕜'` of `ℝ`, for instance over `ℂ`, while differentiation is real.

## Main definitions

* `TauCeti.rangeInclusion`, `TauCeti.rangeRetraction`: the inclusion of the range bundle in the
  trivial bundle, and the projection onto it.
* `TauCeti.rangeConnection`: the connection `p ∘ d`.
* `TauCeti.rangeInnerProductSpace`: the real inner product that the ranges inherit.

## Main results

* `TauCeti.contMDiffAt_range_section_iff`: a section is smooth exactly when it is smooth as a
  function to `F`.
* `TauCeti.contMDiff_rangeInclusion`, `TauCeti.contMDiff_rangeRetraction`: both maps are smooth.
* `TauCeti.contMDiffCovariantDerivative_rangeConnection`: the connection is smooth.
* `TauCeti.isMetricCompatible_rangeConnection`: for self-adjoint projections it is metric.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

section Section

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] [CompleteSpace F]
  {n : ℕ∞ω} {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜 𝕜' F']

/-- A section of the range bundle is smooth at a point exactly when it is smooth there as a
function to the ambient space. -/
theorem contMDiffAt_range_section_iff
    (hp : ContMDiff I 𝓘(𝕜, F →L[𝕜'] F) n p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) {s : Π x, (p x).range} {x : B} :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
    ContMDiffAt I (I.prod 𝓘(𝕜, F')) n
      (fun y ↦ TotalSpace.mk' F' (E := fun x ↦ (p x).range) y (s y)) x ↔
      ContMDiffAt I 𝓘(𝕜, F) n (fun y ↦ (s y : F)) x := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars 𝕜 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  have h := contMDiffAt_range_iff (J := I) hp hidem hF'
    (f := fun y ↦ (⟨y, s y⟩ : TotalSpace F' fun x ↦ (p x).range)) (x := x)
  exact ⟨fun hs ↦ (h.1 hs).snd, fun hs ↦ h.2 (contMDiffAt_id.prodMk hs)⟩

end Section

section Connection

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜' F']
  [IsScalarTower ℝ 𝕜' F'] [FiniteDimensional ℝ F']

variable (p) in
/-- The inclusion of the range bundle of `p` in the trivial bundle, over `ℝ`. -/
def rangeInclusion (x : B) : (p x).range →L[ℝ] Bundle.Trivial B F x :=
  (p x).range.subtypeL.restrictScalars ℝ

variable (p) in
/-- The projection of the trivial bundle onto the range bundle of `p`, over `ℝ`. -/
def rangeRetraction (x : B) : Bundle.Trivial B F x →L[ℝ] (p x).range :=
  (p x).rangeRestrict.restrictScalars ℝ

omit [TopologicalSpace B] [T2Space B] [CompleteSpace F] in
/-- The inclusion of the range bundle, on vectors. -/
@[simp]
theorem rangeInclusion_apply (x : B) (a : (p x).range) : rangeInclusion p x a = (a : F) := (rfl)

omit [TopologicalSpace B] [T2Space B] [CompleteSpace F] in
/-- The projection onto the range bundle is `p`. -/
@[simp]
theorem coe_rangeRetraction_apply (x : B) (w : F) : (rangeRetraction p x w : F) = p x w := (rfl)

omit [TopologicalSpace B] [T2Space B] [CompleteSpace F] in
/-- Retracting to the range and then including in the ambient space gives the original map,
viewed as a real operator. -/
theorem rangeInclusion_comp_rangeRetraction (x : B) :
    (rangeInclusion p x).comp (rangeRetraction p x) = (p x).restrictScalars ℝ :=
  ContinuousLinearMap.ext fun w ↦
    (rangeInclusion_apply (p := p) x (rangeRetraction p x w)).trans
      (coe_rangeRetraction_apply (p := p) x w)

omit [TopologicalSpace B] [T2Space B] [CompleteSpace F] in
/-- The projection onto the range bundle fixes its vectors. -/
theorem rangeRetraction_coe (hidem : ∀ x, IsIdempotentElem (p x)) (x : B) (a : (p x).range) :
    rangeRetraction p x (a : F) = a :=
  Subtype.ext (ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hidem x) a)

omit [TopologicalSpace B] [T2Space B] [CompleteSpace F] in
/-- The projection onto the range bundle is a left inverse of the inclusion. -/
theorem rangeRetraction_rangeInclusion (hidem : ∀ x, IsIdempotentElem (p x)) (x : B)
    (a : (p x).range) : rangeRetraction p x (rangeInclusion p x a) = a :=
  rangeRetraction_coe hidem x a

/-- The inclusion of the range bundle in the trivial bundle is smooth. -/
theorem contMDiff_rangeInclusion
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] F)) ∞ fun x ↦ TotalSpace.mk' (F' →L[ℝ] F)
      (E := fun x ↦ (p x).range →L[ℝ] Bundle.Trivial B F x) x (rangeInclusion p x) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  exact (Manifold.contMDiff_hom_iff _).2 fun _ hs ↦ Bundle.Trivial.contMDiff_mk_iff.2
    ⟨contMDiff_id, fun x ↦ (contMDiffAt_range_section_iff hp hidem hF').1 (hs x)⟩

/-- A differentiable section of the range bundle is differentiable in the ambient space. -/
theorem mdifferentiableAt_coe_range
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) {s : Π x, (p x).range} {x : B} :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    MDifferentiableAt I (I.prod 𝓘(ℝ, F'))
      (fun y ↦ TotalSpace.mk' F' (E := fun y ↦ (p y).range) y (s y)) x →
      MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ (s y : F)) x := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  intro hs
  exact Bundle.Trivial.mdifferentiableAt_section_iff.1
    (((contMDiff_rangeInclusion hp hidem hF').mdifferentiable (by simp) x).clm_bundle_apply hs)

omit [FiniteDimensional ℝ F'] in
/-- The projection of the trivial bundle onto the range bundle is smooth. -/
theorem contMDiff_rangeRetraction [FiniteDimensional ℝ F]
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F')) ∞ fun x ↦ TotalSpace.mk' (F →L[ℝ] F')
      (E := fun x ↦ Bundle.Trivial B F x →L[ℝ] (p x).range) x (rangeRetraction p x) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  dsimp only
  have hpr : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ fun x ↦ (p x).restrictScalars ℝ :=
    (ContinuousLinearMap.restrictScalarsIsometry 𝕜' F F ℝ ℝ
      ).toContinuousLinearMap.contDiff.comp_contMDiff hp
  exact (Manifold.contMDiff_hom_iff _).2 fun _ hs x ↦
    (contMDiffAt_range_section_iff hp hidem hF').2
      ((hpr x).clm_apply ((Bundle.Trivial.contMDiff_mk_iff.1 hs).2 x))

/-- The **connection `p ∘ d` on the range bundle** of a smooth family `p` of projections. -/
def rangeConnection
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative I F' (fun x ↦ (p x).range) :=
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  (CovariantDerivative.trivial (I := I) (M := B) F).summand (rangeInclusion p) (rangeRetraction p)
    ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable (by simp))
    (rangeRetraction_rangeInclusion hidem)

/-- The connection of the range bundle is the one induced on a direct summand of the trivial
bundle. -/
theorem rangeConnection_eq_summand
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    rangeConnection hp hidem hF' =
      (CovariantDerivative.trivial (I := I) (M := B) F).summand
        (rangeInclusion p) (rangeRetraction p)
        ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable (by simp))
        (rangeRetraction_rangeInclusion hidem) := (rfl)

/-- The connection of the range bundle differentiates a section as a function to the ambient space
and projects. -/
theorem coe_rangeConnection_apply
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) (s : Π x, (p x).range) (x : B)
    (v : TangentSpace I x) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    (rangeConnection hp hidem hF' s x v : F) = p x (mvfderiv I (fun y ↦ (s y : F)) x v) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  refine (congrArg Subtype.val (CovariantDerivative.summand_apply
    (CovariantDerivative.trivial (I := I) (M := B) F)
    ((contMDiff_rangeInclusion hp hidem hF').mdifferentiable (by simp))
    (rangeRetraction_rangeInclusion hidem) s x v)).trans ?_
  exact congrArg (fun L : TangentSpace I x →L[ℝ] F ↦ p x (L v))
    (CovariantDerivative.trivial_apply (I := I) F (fun y ↦ (s y : F)) x)

/-- The connection of the range bundle is smooth. -/
theorem contMDiffCovariantDerivative_rangeConnection [FiniteDimensional ℝ F]
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    CovariantDerivative.ContMDiffCovariantDerivative (rangeConnection hp hidem hF') ∞ := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  dsimp only
  exact CovariantDerivative.ContMDiffCovariantDerivative.summand _
    ((contMDiff_rangeInclusion hp hidem hF').of_le (by simp))
    (contMDiff_rangeRetraction hp hidem hF')
    (rangeRetraction_rangeInclusion hidem)

end Connection

section Metric

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra ℝ 𝕜']
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold I ∞ B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedSpace 𝕜' F]
  [IsScalarTower ℝ 𝕜' F] [CompleteSpace F] [FiniteDimensional ℝ F] {p : B → F →L[𝕜'] F}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜' F']
  [IsScalarTower ℝ 𝕜' F'] [FiniteDimensional ℝ F']

variable (p) in
/-- The real inner product that the range of `p x` inherits from the ambient space. -/
abbrev rangeInnerProductSpace (x : B) : InnerProductSpace ℝ (p x).range :=
  inferInstanceAs (InnerProductSpace ℝ ((p x).range.restrictScalars ℝ))

omit [FiniteDimensional ℝ EB] [T2Space B] [IsManifold I ∞ B] [FiniteDimensional ℝ F] in
/-- The metric that the range bundle inherits from the ambient space is smooth. -/
theorem isContMDiffRiemannianBundle_range
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range)) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    let _ := rangeInnerProductSpace p
    IsContMDiffRiemannianBundle I ∞ F' (fun x ↦ (p x).range) := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  let _ := rangeInnerProductSpace p
  dsimp only
  exact ⟨⟨fun x ↦ innerSL ℝ, fun x ↦ Manifold.contMDiffAt_bilinearField_of_apply₂ fun U W hU hW ↦
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiffAt
      (((contMDiffAt_range_section_iff hp hidem hF').1 hU).prodMk_space
        ((contMDiffAt_range_section_iff hp hidem hF').1 hW)), fun _ _ _ ↦ rfl⟩⟩

/-- **The connection of the range bundle is metric** when the projections are self-adjoint. -/
theorem isMetricCompatible_rangeConnection
    (hp : ContMDiff I 𝓘(ℝ, F →L[𝕜'] F) ∞ p) (hidem : ∀ x, IsIdempotentElem (p x))
    (hF' : ∀ x, Nonempty (F' ≃L[𝕜'] (p x).range))
    (hsymm : ∀ x v w, ⟪p x v, w⟫_ℝ = ⟪v, p x w⟫_ℝ) :
    let _ := rangeFiberBundle hp.continuous hidem hF'
    let _ := rangeVectorBundle hp.continuous hidem hF'
    let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
    let _ := rangeInnerProductSpace p
    let _ := rangeContMDiffVectorBundle hp hidem hF'
    let _ := isContMDiffRiemannianBundle_range hp hidem hF'
    CovariantDerivative.IsMetricCompatible (rangeConnection hp hidem hF') := by
  let _ := rangeFiberBundle hp.continuous hidem hF'
  let _ := rangeVectorBundle hp.continuous hidem hF'
  let _ := VectorBundle.restrictScalars ℝ 𝕜' F' (fun x ↦ (p x).range)
  let _ := rangeContMDiffVectorBundle hp hidem hF'
  let _ := rangeInnerProductSpace p
  have := isContMDiffRiemannianBundle_range hp hidem hF'
  have : IsContMDiffRiemannianBundle I 1 F' (fun x ↦ (p x).range) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F' (fun x ↦ (p x).range) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : IsManifold I 1 B := IsManifold.of_le (n := ∞) (by simp)
  dsimp only
  rw [rangeConnection_eq_summand]
  refine CovariantDerivative.isMetricCompatible_trivial.summand _ _ fun x a b ↦ ?_
  have h : p x (a : F) = a := ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hidem x) a
  exact (congrArg (fun w : F ↦ ⟪w, b⟫_ℝ) h).symm.trans (hsymm x a b)

end Metric

end TauCeti
