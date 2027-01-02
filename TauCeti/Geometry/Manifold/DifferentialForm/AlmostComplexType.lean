/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.AlmostComplexType
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Symplectic.Complex.Complexification
public import TauCeti.Topology.Algebra.Module.Alternating.BaseChange.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The `(p,q)` type of complex-valued smooth forms on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M` and let `F` be a complex normed
space. This file decomposes the complex-valued smooth forms `SmoothForm I M F k` into their
components of type `(p,q)`, `p + q = k`, by applying the fibrewise type decomposition of
`TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType` in every tangent space.

A smooth endomorphism field `A` of the tangent bundle acts on complex-valued forms as the
derivation `ContMDiffSection.alternatingDerivation A`, which is
`ContinuousLinearMap.alternatingDerivation (A x)` in the fibre at `x`. In bundle coordinates this
derivation is a continuous bilinear expression in the coordinates of `A` and of the form, namely
Mathlib's derivative `ContinuousAlternatingMap.fderivCompContinuousLinearMap` of pullback at the
identity, so it preserves smoothness. A form has type `(p,q)` for `J`
(`TauCeti.SmoothForm.IsOfType`) when `p + q = k` and the derivation of `J` acts on it as
multiplication by `(p - q) * I`; equivalently, `p + q = k` and its value at every point has type
`(p,q)` for the almost complex structure of that tangent space. A one-form has type `(1,0)`
exactly when its complex-linear extension to the complexified tangent space vanishes on the vectors
of type `(0,1)` (the `-i`-eigenvectors of the complexification of `J`) at every point, and type
`(0,1)` exactly when it vanishes on the vectors of type `(1,0)`.

The type projections `TauCeti.SmoothAlmostComplexStructure.typeProjection J p q` are the fibrewise
type polynomials evaluated at the derivation of `J`. Hence they are complex-linear endomorphisms
of the space of smooth forms, given at every point by the fibrewise type projections. They are
complementary idempotents summing to the identity, whose ranges are the forms of each type.
They commute with complex-linear coefficient maps and with pullback along pseudoholomorphic smooth
maps, while conjugate-linear coefficient maps, such as complex conjugation of complex-valued
forms, exchange the types `(p,q)` and `(q,p)`.

The exterior derivative of a form of type `(p,q)` has components of the four types `(p+2,q-1)`,
`(p+1,q)`, `(p,q+1)` and `(p-1,q+2)` only. This is the pointwise statement
`ContinuousAlternatingMap.IsOfType.typeProjection_alternatizeUncurryFin_eq_zero` applied in charts,
and it holds at boundary and corner points as well.

## Main declarations

* `IsSmoothForm.alternatingDerivation`, `ContMDiffWithinAt.alternatingDerivation_sectionAlong`: the
  derivation along a `C^n` endomorphism field preserves `C^n` forms, and `C^n` families of forms
  along a map.
* `ContMDiffSection.alternatingDerivation`, `ContMDiffSection.realAlternatingDerivation`: the
  derivation of complex- and real-valued smooth forms along a smooth endomorphism field of the
  tangent bundle.
* `TauCeti.SmoothAlmostComplexStructure.covectorComplexStructure`: the dual almost complex structure
  on smooth real one-forms.
* `TauCeti.SmoothForm.IsOfType`: a smooth form has type `(p,q)`.
* `TauCeti.SmoothAlmostComplexStructure.typeProjection`: the projection onto smooth forms of type
  `(p,q)`.
* `TauCeti.SmoothAlmostComplexStructure.sum_typeProjection`,
  `TauCeti.SmoothAlmostComplexStructure.typeProjection_eq_of_sum_eq`: existence and uniqueness of
  the type decomposition.
* `TauCeti.SmoothAlmostComplexStructure.map_eq_of_forall_isOfType`: additive maps agreeing on the
  forms of each type agree.
* `TauCeti.SmoothAlmostComplexStructure.typeProjection_eq_zero_of_alternatingDerivation_eq_smul`:
  an eigenform of the derivation of `J` has no component of a type of another eigenvalue.
* `TauCeti.SmoothForm.isOfType_one_zero_iff_eigenspace_le_ker`,
  `TauCeti.SmoothForm.isOfType_zero_one_iff_eigenspace_le_ker`: one-forms of type `(1,0)` and
  `(0,1)` through their complex-linear extensions to the complexified tangent spaces.
* `TauCeti.SmoothForm.isOfType_one_one_iff`,
  `TauCeti.SmoothForm.isOfType_mapCoeff_ofRealCLM_one_one_iff`: a two-form, or the complexification
  of a real two-form, has type `(1,1)` exactly when it is invariant under `J`.
* `TauCeti.SmoothAlmostComplexStructure.mapCoeff_typeProjection_of_map_smul_conj`: conjugation.
* `TauCeti.SmoothAlmostComplexStructure.mpullback_typeProjection`: pullback along
  pseudoholomorphic maps.
* `TauCeti.SmoothAlmostComplexStructure.mpullbackType`: pullback along a pseudoholomorphic map as
  a complex-linear map between the forms of type `(p,q)`, with `mpullbackType_id`,
  `mpullbackType_comp` and, for commutative squares, `mpullbackType_mpullbackType_of_comp_eq`.
* `TauCeti.SmoothAlmostComplexStructure.mpullbackTypeEquiv`: pullback along a pseudoholomorphic
  diffeomorphism as a complex-linear equivalence between the forms of type `(p,q)`.
* `TauCeti.SmoothForm.IsOfType.alternatingDerivation_fderivWithin_inChartAt`: the derivative of
  the type equation in a chart.
* `TauCeti.SmoothForm.IsOfType.inChartAt`: chart coordinates preserve the type for the almost
  complex structure read in the chart.
* `TauCeti.SmoothForm.IsOfType.typeProjection_mextDerivₗ_eq_zero`,
  `TauCeti.SmoothForm.IsOfType.mextDerivₗ_eq_typeProjection_add`: the exterior derivative of a form
  of type `(p,q)` splits into its four bidegrees.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
* [Paul-Lez/HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Hodge/HolomorphicPoincare.lean#L146),
  `chartEvaluation_fixedChartTransition`, describes the related covariance of form evaluation
  under holomorphic chart transitions.
-/

public section

noncomputable section

open Bundle Polynomial
open scoped ContDiff Manifold Topology ComplexConjugate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

namespace TauCeti

variable [IsManifold I 1 M]

/-- In the trivialization of the tangent bundle at `x₀`, the coordinates of the derivation of a
form `φ` on `T_y M` along an endomorphism field are the derivative of pullback at the identity,
applied to the coordinates of the form in the direction of the coordinates of the endomorphism. -/
theorem inCoordinates_alternatingDerivation
    (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x) (x₀ y : M)
    (φ : TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M F y)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContinuousAlternatingMap.inCoordinates E F x₀ y x₀ y ((A y).alternatingDerivation φ) =
      (ContinuousAlternatingMap.inCoordinates E F x₀ y x₀ y φ).fderivCompContinuousLinearMap
        (.id ℝ E) (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          x₀ y x₀ y (A y)) := by
  rw [← ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap]
  simp only [ContinuousAlternatingMap.inCoordinates]
  rw [← ContinuousLinearMap.alternatingDerivation_compContinuousAlternatingMap]
  refine (ContinuousLinearMap.alternatingDerivation_compContinuousLinearMap (fun w ↦ ?_) _).symm
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact (Trivialization.symmL_continuousLinearMapAt _ hy _).symm

/-- The derivation of a `C^n` family of forms along a map `b : N → M`, by a `C^n` endomorphism
field of the tangent bundle read along the same map, is `C^n`, within an arbitrary set. For `b` the
identity this is the derivation of a `C^n` form; for `b` the projection of the bundle of forms it is
the fibrewise derivation as a map of total spaces. -/
theorem _root_.ContMDiffWithinAt.alternatingDerivation_sectionAlong {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : WithTop ℕ∞}
    {b : N → M} {s : Set N} {z₀ : N} {A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {φ : (z : N) → TangentSpace I (b z) [⋀^Fin k]→L[ℝ] Bundle.Trivial M F (b z)}
    (hA : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b z) (A (b z))) s z₀)
    (hφ : ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Bundle.Trivial M F x) (b z) (φ z)) s z₀) :
    ContMDiffWithinAt IN (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) n
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Bundle.Trivial M F x) (b z)
        ((A (b z)).alternatingDerivation (φ z))) s z₀ := by
  rw [contMDiffWithinAt_hom_bundle] at hA
  rw [contMDiffWithinAt_continuousAlternatingMap_bundle] at hφ ⊢
  refine ⟨hφ.1, ?_⟩
  have h := ((ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM F
    (ContinuousLinearMap.id ℝ E) (ι := Fin k)).contDiff.comp_contMDiffWithinAt hφ.2).clm_apply hA.2
  refine h.congr_of_eventuallyEq ?_ (inCoordinates_alternatingDerivation A _ _ (φ z₀)
    (FiberBundle.mem_baseSet_trivializationAt E _ _))
  filter_upwards [hφ.1.continuousWithinAt.preimage_mem_nhdsWithin
    ((trivializationAt E (TangentSpace I) (b z₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (b z₀)))] with z hz
  exact inCoordinates_alternatingDerivation A _ _ (φ z) hz

/-- The derivation of a `C^n` form along a `C^n` endomorphism field of the tangent bundle is a
`C^n` form. -/
theorem IsSmoothForm.alternatingDerivation {n : WithTop ℕ∞}
    {A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I n φ) :
    IsSmoothForm I n (fun y ↦ (A y).alternatingDerivation (φ y)) := by
  rw [isSmoothForm_def] at hφ ⊢
  exact fun y ↦ contMDiffWithinAt_univ.mp
    ((hA y).contMDiffWithinAt.alternatingDerivation_sectionAlong (hφ y).contMDiffWithinAt)

end TauCeti

namespace ContMDiffSection

open TauCeti

variable [IsManifold I 1 M]

/-- A smooth endomorphism field `A` of the tangent bundle acts on complex-valued smooth forms as a
derivation, by `ContinuousLinearMap.alternatingDerivation` of `A x` in the fibre at each `x`. -/
def alternatingDerivation
    (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :
    Module.End ℂ (SmoothForm I M F k) where
  toFun φ := ⟨fun x ↦ (A x).alternatingDerivation (φ.val x),
    (φ.isSmoothForm.alternatingDerivation A.contMDiff).mem_smoothBundleForms⟩
  map_add' φ ψ := Subtype.ext <| funext fun x ↦ map_add _ (φ.val x) (ψ.val x)
  map_smul' c φ := Subtype.ext <| funext fun x ↦ map_smul _ c (φ.val x)

variable (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)

/-- At every point, the derivation of smooth forms is the fibrewise derivation. -/
@[simp]
theorem coe_alternatingDerivation (φ : SmoothForm I M F k) :
    (A.alternatingDerivation φ).val = fun x ↦ (A x).alternatingDerivation (φ.val x) :=
  (rfl)

/-- Evaluation at a point intertwines every polynomial in the derivation of smooth forms with the
same polynomial in the fibrewise derivation. -/
theorem aeval_alternatingDerivation_apply (g : ℂ[X]) (φ : SmoothForm I M F k) (x : M) :
    (aeval A.alternatingDerivation g φ).val x = aeval (A x).alternatingDerivation g (φ.val x) := by
  let ev : SmoothForm I M F k →ₗ[ℂ] TangentSpace I x [⋀^Fin k]→L[ℝ] F :=
    { toFun φ := φ.val x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (LinearMap.congr_fun (Module.End.aeval_comp_of_comp_eq (f := ev)
    (g := A.alternatingDerivation) (g₂ := (A x).alternatingDerivation) (LinearMap.ext
    fun φ ↦ rfl) g) φ).symm

/-- A smooth endomorphism field `A` of the tangent bundle acts on real-valued smooth `k`-forms as a
derivation, obtained by restricting `ContMDiffSection.alternatingDerivation` from complexified
forms. -/
def realAlternatingDerivation
    (A : ContMDiffSection I (E →L[ℝ] E) ∞ fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :
    Module.End ℝ (SmoothForm I M ℝ k) :=
  SmoothForm.mapCoeff Complex.reCLM ∘ₗ
    (A.alternatingDerivation (F := ℂ) (k := k)).restrictScalars ℝ ∘ₗ
      SmoothForm.mapCoeff Complex.ofRealCLM

/-- At every point, `realAlternatingDerivation` sums the form over replacing one tangent argument
by its image under `A`. -/
@[simp]
theorem realAlternatingDerivation_apply (φ : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (A.realAlternatingDerivation φ).val x v =
      ∑ i, φ.val x (Function.update v i (A x (v i))) := by
  rw [realAlternatingDerivation, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    A.coe_alternatingDerivation, ContinuousLinearMap.alternatingDerivation_apply, map_sum]
  simp

end ContMDiffSection

namespace TauCeti

variable [IsManifold I ∞ M]

/-! ### Forms of type `(p,q)` -/

namespace SmoothForm

variable {φ ψ : SmoothForm I M F k} {J : SmoothAlmostComplexStructure I M} {p q : ℕ}

/-- A complex-valued smooth `k`-form `φ` has type `(p,q)` for a smooth almost complex structure
`J` when `p + q = k` and the derivation induced by `J` acts on `φ` as multiplication by
`(p - q) * I`. -/
def IsOfType (φ : SmoothForm I M F k) (J : SmoothAlmostComplexStructure I M) (p q : ℕ) : Prop :=
  p + q = k ∧ J.toEndomorphism.alternatingDerivation φ = (((p : ℂ) - q) * Complex.I) • φ

theorem isOfType_iff : φ.IsOfType J p q ↔
    p + q = k ∧ J.toEndomorphism.alternatingDerivation φ = (((p : ℂ) - q) * Complex.I) • φ :=
  Iff.rfl

/-- A smooth form has type `(p,q)` exactly when `p + q = k` and its value at every point has
type `(p,q)` for the almost complex structure of that tangent space. -/
theorem isOfType_iff_forall : φ.IsOfType J p q ↔
    p + q = k ∧ ∀ x, (φ.val x).IsOfType (J.toEndomorphism x) p q := by
  simp only [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨fun h ↦ ⟨h.1, fun x ↦ ⟨h.1, congrArg (fun ψ : SmoothForm I M F k ↦ ψ.val x) h.2⟩⟩,
    fun h ↦ ⟨h.1, Subtype.ext <| funext fun x ↦ (h.2 x).2⟩⟩

theorem IsOfType.add_eq (h : φ.IsOfType J p q) : p + q = k :=
  h.1

/-- The value of a form of type `(p,q)` at a point has type `(p,q)`. -/
theorem IsOfType.apply (h : φ.IsOfType J p q) (x : M) :
    (φ.val x).IsOfType (J.toEndomorphism x) p q :=
  (isOfType_iff_forall.1 h).2 x

@[simp]
theorem isOfType_zero_iff : (0 : SmoothForm I M F k).IsOfType J p q ↔ p + q = k := by
  simp [isOfType_iff]

theorem IsOfType.add (h : φ.IsOfType J p q) (h' : ψ.IsOfType J p q) :
    (φ + ψ).IsOfType J p q :=
  ⟨h.1, by rw [map_add, h.2, h'.2, smul_add]⟩

theorem IsOfType.smul (h : φ.IsOfType J p q) (c : ℂ) : (c • φ).IsOfType J p q :=
  ⟨h.1, by rw [map_smul, h.2, smul_comm]⟩

/-- Multiplication by a smooth real function preserves the type of a form. -/
theorem IsOfType.funSMul (h : φ.IsOfType J p q) (g : C^∞⟮I, M; ℝ⟯) :
    (SmoothForm.funSMulₗ g φ).IsOfType J p q :=
  isOfType_iff_forall.2 ⟨h.add_eq, fun x ↦ by
    simpa only [coe_funSMulₗ, Complex.coe_smul] using (h.apply x).smul (g x : ℂ)⟩

/-- Every complex-valued smooth function, as a `0`-form, has type `(0,0)`. -/
theorem isOfType_zero_zero (φ : SmoothForm I M F 0) (J : SmoothAlmostComplexStructure I M) :
    φ.IsOfType J 0 0 :=
  isOfType_iff_forall.2 ⟨rfl, fun x ↦ (φ.val x).isOfType_zero_zero _⟩

/-- A smooth one-form has type `(1,0)` exactly when it is complex-linear for `J` at every point. -/
theorem isOfType_one_zero_iff {α : SmoothForm I M F 1} :
    α.IsOfType J 1 0 ↔ ∀ x v, α.val x ![J x v] = Complex.I • α.val x ![v] := by
  simp only [isOfType_iff_forall, ContinuousAlternatingMap.isOfType_one_zero_iff, true_and]

/-- A smooth one-form has type `(0,1)` exactly when it is conjugate-linear for `J` at every
point. -/
theorem isOfType_zero_one_iff {α : SmoothForm I M F 1} :
    α.IsOfType J 0 1 ↔ ∀ x v, α.val x ![J x v] = -Complex.I • α.val x ![v] := by
  simp only [isOfType_iff_forall, ContinuousAlternatingMap.isOfType_zero_one_iff, true_and]

/-- A smooth two-form has type `(1,1)` exactly when it is invariant under `J` at every point. -/
theorem isOfType_one_one_iff {α : SmoothForm I M F 2} :
    α.IsOfType J 1 1 ↔
      ∀ x (v w : TangentSpace I x), α.val x ![J x v, J x w] = α.val x ![v, w] :=
  isOfType_iff_forall.trans <| (and_iff_right rfl).trans <| forall_congr' fun x ↦
    ContinuousAlternatingMap.isOfType_one_one_iff (J.apply_apply x)

/-- The complexification of a real two-form has type `(1,1)` exactly when the form is invariant
under `J` at every point. -/
theorem isOfType_mapCoeff_ofRealCLM_one_one_iff {α : SmoothForm I M ℝ 2} :
    (α.mapCoeff Complex.ofRealCLM).IsOfType J 1 1 ↔
      ∀ x (v w : TangentSpace I x), α.val x ![J x v, J x w] = α.val x ![v, w] := by
  simp [isOfType_one_one_iff]

/-- A smooth one-form has type `(1,0)` exactly when, at every point, its complex-linear extension
vanishes on the complexified tangent vectors of type `(0,1)`. -/
theorem isOfType_one_zero_iff_eigenspace_le_ker {α : SmoothForm I M F 1} :
    α.IsOfType J 1 0 ↔ ∀ x, Module.End.eigenspace
      ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) (-Complex.I) ≤
        LinearMap.ker ((α.val x).liftBaseChangeFinOne ℂ) := by
  simp_rw [isOfType_one_zero_iff, ContinuousAlternatingMap.liftBaseChangeFinOne_def,
    AlmostComplexStructure.eigenspace_neg_I_le_ker_liftBaseChange_iff]
  simp [Matrix.vec_single_eq_const]

/-- A smooth one-form has type `(0,1)` exactly when, at every point, its complex-linear extension
vanishes on the complexified tangent vectors of type `(1,0)`. -/
theorem isOfType_zero_one_iff_eigenspace_le_ker {α : SmoothForm I M F 1} :
    α.IsOfType J 0 1 ↔ ∀ x, Module.End.eigenspace
      ((J.almostComplexStructureAt x).toLinearMap.baseChange ℂ) Complex.I ≤
        LinearMap.ker ((α.val x).liftBaseChangeFinOne ℂ) := by
  simp_rw [isOfType_zero_one_iff, ContinuousAlternatingMap.liftBaseChangeFinOne_def,
    AlmostComplexStructure.eigenspace_I_le_ker_liftBaseChange_iff]
  simp [Matrix.vec_single_eq_const]

end SmoothForm

/-! ### The type projections -/

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) {φ : SmoothForm I M F k} {p q p' q' : ℕ}

/-- The complex submodule of smooth forms of type `(p,q)`, inside the generic smooth
`(p + q)`-form carrier. -/
def typeForms (p q : ℕ) : Submodule ℂ (SmoothForm I M F (p + q)) :=
  Module.End.eigenspace J.toEndomorphism.alternatingDerivation (((p : ℂ) - q) * Complex.I)

/-- Membership in the type submodule is the existing pointwise type condition. -/
@[simp]
theorem mem_typeForms (p q : ℕ) (φ : SmoothForm I M F (p + q)) :
    φ ∈ J.typeForms p q ↔ φ.IsOfType J p q := by
  simp [typeForms, SmoothForm.isOfType_iff]

/-- A smooth form has type `(p,q)` exactly when its value at every point lies in the forms of
type `(p,q)` for the almost complex structure of that tangent space. -/
theorem mem_typeForms_iff_forall_mem (p q : ℕ) (φ : SmoothForm I M F (p + q)) :
    φ ∈ J.typeForms p q ↔ ∀ x, φ.val x ∈ (J.toEndomorphism x).typeForms p q := by
  simp [SmoothForm.isOfType_iff_forall]

/-- The projection of complex-valued smooth `k`-forms onto the forms of type `(p,q)` for `J`. It
is the fibrewise type polynomial evaluated at the derivation induced by `J`, and it vanishes
unless `p + q = k`. -/
def typeProjection (p q : ℕ) : Module.End ℂ (SmoothForm I M F k) :=
  aeval J.toEndomorphism.alternatingDerivation (ContinuousLinearMap.typePolynomial k p q)

/-- At every point, the type projection of smooth forms is the fibrewise type projection. -/
@[simp]
theorem coe_typeProjection (p q : ℕ) (φ : SmoothForm I M F k) :
    (J.typeProjection p q φ).val = fun x ↦ (J.toEndomorphism x).typeProjection p q (φ.val x) := by
  funext x
  rw [typeProjection, ContMDiffSection.aeval_alternatingDerivation_apply,
    ContinuousLinearMap.typeProjection_eq_aeval]

/-- Every complex-valued smooth form is the sum of its components of each type. -/
theorem sum_typeProjection (φ : SmoothForm I M F k) :
    ∑ pq ∈ Finset.antidiagonal k, J.typeProjection pq.1 pq.2 φ = φ := by
  refine Subtype.ext <| funext fun x ↦ ?_
  simp only [Submodule.coe_sum, Finset.sum_apply, coe_typeProjection,
    ContinuousLinearMap.sum_typeProjection]

/-- The type-`(p,q)` component of a smooth form has type `(p,q)`. -/
theorem isOfType_typeProjection (hpq : p + q = k) (φ : SmoothForm I M F k) :
    (J.typeProjection p q φ).IsOfType J p q :=
  SmoothForm.isOfType_iff_forall.2 ⟨hpq, fun x ↦ by
    simpa only [coe_typeProjection] using
      ContinuousLinearMap.isOfType_typeProjection (J.apply_apply x) hpq (φ.val x)⟩

/-- Two additive maps out of the smooth `k`-forms agree if they agree on the forms of each type
`(p,q)`, `p + q = k`. -/
theorem map_eq_of_forall_isOfType {G 𝓕 𝓖 : Type*} [AddCommMonoid G]
    [FunLike 𝓕 (SmoothForm I M F k) G] [AddMonoidHomClass 𝓕 (SmoothForm I M F k) G]
    [FunLike 𝓖 (SmoothForm I M F k) G] [AddMonoidHomClass 𝓖 (SmoothForm I M F k) G]
    {f : 𝓕} {g : 𝓖}
    (h : ∀ p q, p + q = k → ∀ ψ : SmoothForm I M F k, ψ.IsOfType J p q → f ψ = g ψ)
    (φ : SmoothForm I M F k) : f φ = g φ := by
  rw [← J.sum_typeProjection φ, map_sum, map_sum]
  exact Finset.sum_congr rfl fun pq hpq ↦ h _ _ (Finset.mem_antidiagonal.1 hpq) _
    (J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hpq) φ)

/-- An additive map out of the smooth `k`-forms vanishes if it vanishes on the forms of each type
`(p,q)`, `p + q = k`. -/
theorem map_eq_zero_of_forall_isOfType {G 𝓕 : Type*} [AddCommMonoid G]
    [FunLike 𝓕 (SmoothForm I M F k) G] [AddMonoidHomClass 𝓕 (SmoothForm I M F k) G] {f : 𝓕}
    (h : ∀ p q, p + q = k → ∀ ψ : SmoothForm I M F k, ψ.IsOfType J p q → f ψ = 0)
    (φ : SmoothForm I M F k) : f φ = 0 :=
  J.map_eq_of_forall_isOfType (g := (0 : SmoothForm I M F k →+ G)) h φ

/-- The type-`(p,q)` projection of smooth `k`-forms vanishes unless `p + q = k`. -/
@[simp]
theorem typeProjection_eq_zero (hpq : p + q ≠ k) :
    (J.typeProjection p q : Module.End ℂ (SmoothForm I M F k)) = 0 := by
  ext φ x : 3
  simp [ContinuousLinearMap.typeProjection_eq_zero (J.apply_apply x) hpq]

/-- The type projections of smooth forms are complementary idempotents. -/
@[simp]
theorem typeProjection_typeProjection (φ : SmoothForm I M F k) :
    J.typeProjection p' q' (J.typeProjection p q φ) =
      if (p', q') = (p, q) then J.typeProjection p q φ else 0 := by
  refine Subtype.ext <| funext fun x ↦ ?_
  split_ifs with h <;>
  simp [ContinuousLinearMap.typeProjection_typeProjection (J.apply_apply x), h]

/-- The type-`(p,q)` component of an eigenform of the derivation induced by `J` vanishes unless its
eigenvalue is `(p - q) * I`, the eigenvalue on the forms of type `(p,q)`. -/
theorem typeProjection_eq_zero_of_alternatingDerivation_eq_smul {c : ℂ}
    (hφ : J.toEndomorphism.alternatingDerivation φ = c • φ) (hc : c ≠ ((p : ℂ) - q) * Complex.I) :
    J.typeProjection p q φ = 0 := by
  refine Subtype.ext <| funext fun x ↦ ?_
  rw [coe_typeProjection]
  exact (J.toEndomorphism x).typeProjection_eq_zero_of_alternatingDerivation_eq_smul
    (J.apply_apply x) (congrArg (·.val x) hφ) hc

end SmoothAlmostComplexStructure

namespace SmoothForm

open SmoothAlmostComplexStructure

variable {φ : SmoothForm I M F k} {J : SmoothAlmostComplexStructure I M} {p q p' q' : ℕ}

/-- The projection onto type `(p,q)` fixes the smooth forms of type `(p,q)`. -/
@[simp]
theorem IsOfType.typeProjection_self (h : φ.IsOfType J p q) : J.typeProjection p q φ = φ :=
  Subtype.ext <| funext fun x ↦ by simp [(h.apply x).typeProjection_self]

/-- The projection onto any other type annihilates the smooth forms of type `(p,q)`. -/
theorem IsOfType.typeProjection_of_ne (h : φ.IsOfType J p q) (hne : (p', q') ≠ (p, q)) :
    J.typeProjection p' q' φ = 0 :=
  Subtype.ext <| funext fun x ↦ by simp [(h.apply x).typeProjection_of_ne hne]

/-- A smooth form of two different types vanishes. -/
theorem IsOfType.eq_zero_of_ne (h : φ.IsOfType J p q) (h' : φ.IsOfType J p' q')
    (hne : (p, q) ≠ (p', q')) : φ = 0 := by
  rw [← h.typeProjection_self, h'.typeProjection_of_ne hne]

/-- A smooth form has type `(p,q)` exactly when `p + q = k` and its type-`(p,q)` component is the
whole form. -/
theorem isOfType_iff_typeProjection_eq :
    φ.IsOfType J p q ↔ p + q = k ∧ J.typeProjection p q φ = φ :=
  ⟨fun h ↦ ⟨h.1, h.typeProjection_self⟩,
    fun ⟨hpq, h⟩ ↦ h ▸ J.isOfType_typeProjection hpq φ⟩

/-- The components of a sum of smooth forms of each type are its type components. -/
theorem typeProjection_eq_of_sum_eq {η : ℕ × ℕ → SmoothForm I M F k}
    (hη : ∀ pq ∈ Finset.antidiagonal k, (η pq).IsOfType J pq.1 pq.2)
    (hφ : ∑ pq ∈ Finset.antidiagonal k, η pq = φ) (hpq : p + q = k) :
    J.typeProjection p q φ = η (p, q) := by
  rw [← hφ, map_sum, Finset.sum_eq_single (p, q)]
  · exact (hη (p, q) (by simpa using hpq)).typeProjection_self
  · intro pq hpq' hne
    exact (hη pq hpq').typeProjection_of_ne (Ne.symm hne)
  · intro h
    exact absurd (by simpa using hpq) h

/-- For a form `φ` of type `(p,q)` and a family `f` vanishing at `0`, the sum over all types of `f`
applied to the type components of `φ` reduces to its `(p,q)` term. -/
theorem IsOfType.sum_typeProjection_eq {G : Type*} [AddCommMonoid G]
    (h : φ.IsOfType J p q) (f : ℕ × ℕ → SmoothForm I M F k → G)
    (hf : ∀ pq, f pq 0 = 0) :
    ∑ pq ∈ Finset.antidiagonal k, f pq (J.typeProjection pq.1 pq.2 φ) = f (p, q) φ := by
  rw [Finset.sum_eq_single (p, q), h.typeProjection_self]
  · intro pq _ hne
    rw [h.typeProjection_of_ne hne, hf]
  · intro hpq
    exact absurd (by simpa using h.add_eq) hpq

/-- Transporting a form across an equality of total degrees preserves its type. -/
theorem IsOfType.cast {l : ℕ} {φ : SmoothForm I M F k} {p q : ℕ}
    (hφ : φ.IsOfType J p q) (h : k = l) :
    (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h φ).IsOfType J p q := by
  subst l
  exact hφ

end SmoothForm

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- Type projection commutes with transport across an equality of form degrees. -/
theorem typeProjection_cast {l : ℕ} (h : k = l) (p q : ℕ) (φ : SmoothForm I M F k) :
    J.typeProjection p q
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h
        (J.typeProjection p q φ) := by
  subst l
  rfl

/-- On one-forms, the type-`(1,0)` projection sends `α` to `(α - I • α ∘ J) / 2`. -/
theorem typeProjection_one_zero :
    (J.typeProjection 1 0 : Module.End ℂ (SmoothForm I M F 1)) =
      (2 : ℂ)⁻¹ • (1 - Complex.I • J.toEndomorphism.alternatingDerivation) := by
  ext α x : 3
  simp [ContinuousLinearMap.typeProjection_one_zero]

/-- On one-forms, the type-`(0,1)` projection sends `α` to `(α + I • α ∘ J) / 2`. -/
theorem typeProjection_zero_one :
    (J.typeProjection 0 1 : Module.End ℂ (SmoothForm I M F 1)) =
      (2 : ℂ)⁻¹ • (1 + Complex.I • J.toEndomorphism.alternatingDerivation) := by
  ext α x : 3
  simp [ContinuousLinearMap.typeProjection_zero_one]

/-- A smooth one-form is the sum of its components of types `(1,0)` and `(0,1)`. -/
theorem typeProjection_one_zero_add_zero_one (α : SmoothForm I M F 1) :
    J.typeProjection 1 0 α + J.typeProjection 0 1 α = α := by
  conv_rhs => rw [← J.sum_typeProjection α]
  simp [Finset.Nat.sum_antidiagonal_succ, add_comm]

end SmoothAlmostComplexStructure

/-! ### Coefficient maps and pullback -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M) {p q : ℕ}

/-- A complex-linear coefficient map commutes with the type projections of smooth forms. -/
theorem mapCoeff_typeProjection {L : F →L[ℝ] G} (hL : ∀ (c : ℂ) v, L (c • v) = c • L v)
    (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.typeProjection p q φ) =
      J.typeProjection p q (SmoothForm.mapCoeff L φ) :=
  Subtype.ext <| funext fun x ↦ by
    simp [-SmoothForm.coe_mapCoeff, SmoothForm.mapCoeff_val_apply,
      ContinuousLinearMap.typeProjection_compContinuousAlternatingMap hL]

/-- A conjugate-linear coefficient map, such as complex conjugation, sends the type-`(p,q)`
component of a smooth form to the type-`(q,p)` component of its image. -/
theorem mapCoeff_typeProjection_of_map_smul_conj {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v) (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.typeProjection p q φ) =
      J.typeProjection q p (SmoothForm.mapCoeff L φ) :=
  Subtype.ext <| funext fun x ↦ by
    simp [-SmoothForm.coe_mapCoeff, SmoothForm.mapCoeff_val_apply,
      ContinuousLinearMap.typeProjection_compContinuousAlternatingMap_of_map_smul_conj hL]

end SmoothAlmostComplexStructure

namespace SmoothForm

variable {φ : SmoothForm I M F k} {J : SmoothAlmostComplexStructure I M} {p q : ℕ}

/-- A complex-linear coefficient map preserves the type of smooth forms. -/
theorem IsOfType.mapCoeff {L : F →L[ℝ] G} (hL : ∀ (c : ℂ) v, L (c • v) = c • L v)
    (h : φ.IsOfType J p q) : (mapCoeff L φ).IsOfType J p q :=
  isOfType_iff_forall.2 ⟨h.1, fun x ↦ by
    rw [mapCoeff_val_apply]
    exact (h.apply x).compContinuousAlternatingMap hL⟩

/-- A conjugate-linear coefficient map, such as complex conjugation, exchanges the types `(p,q)`
and `(q,p)` of smooth forms. -/
theorem IsOfType.mapCoeff_of_map_smul_conj {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v) (h : φ.IsOfType J p q) :
    (SmoothForm.mapCoeff L φ).IsOfType J q p :=
  isOfType_iff_forall.2 ⟨by rw [add_comm, h.1], fun x ↦ by
    rw [mapCoeff_val_apply]
    exact (h.apply x).compContinuousAlternatingMap_of_map_smul_conj hL⟩

end SmoothForm

/-- A complex-linear coefficient map preserves the submodule of forms of type `(p,q)`. -/
theorem SmoothAlmostComplexStructure.mapCoeff_mem_typeForms
    (J : SmoothAlmostComplexStructure I M) {L : F →L[ℝ] G}
    (hL : ∀ (c : ℂ) v, L (c • v) = c • L v) {p q : ℕ}
    {φ : SmoothForm I M F (p + q)} (hφ : φ ∈ J.typeForms p q) :
    SmoothForm.mapCoeff L φ ∈ J.typeForms p q :=
  (J.mem_typeForms p q _).2 (((J.mem_typeForms p q _).1 hφ).mapCoeff hL)

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' M'} {u : M → M'}
  {p q : ℕ}

/-- Pullback of smooth forms along a smooth pseudoholomorphic map commutes with the type
projections. -/
theorem SmoothAlmostComplexStructure.mpullback_typeProjection (hu : ContMDiff I I' ∞ u)
    (hJ : IsPseudoholomorphic J J' u) (φ : SmoothForm I' M' F k) :
    SmoothForm.mpullback u hu (J'.typeProjection p q φ) =
      J.typeProjection p q (SmoothForm.mpullback u hu φ) :=
  Subtype.ext <| funext fun x ↦ by
    simp only [SmoothForm.coe_mpullback, coe_typeProjection,
      mpullback_apply_eq_compContinuousLinearMapCLM,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    exact (ContinuousLinearMap.typeProjection_compContinuousLinearMap
      (fun w ↦ ((isPseudoholomorphic_iff.1 hJ x).mfderiv_apply_commute w).symm) _).symm

/-- Pullback along a smooth pseudoholomorphic map preserves the type of smooth forms. -/
theorem SmoothForm.IsOfType.mpullback {φ : SmoothForm I' M' F k} (hu : ContMDiff I I' ∞ u)
    (hJ : IsPseudoholomorphic J J' u) (h : φ.IsOfType J' p q) :
    (SmoothForm.mpullback u hu φ).IsOfType J p q :=
  SmoothForm.isOfType_iff_forall.2 ⟨h.1, fun x ↦ by
    rw [SmoothForm.coe_mpullback, mpullback_apply_eq_compContinuousLinearMapCLM,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    exact (h.apply (u x)).compContinuousLinearMap fun w ↦
      ((isPseudoholomorphic_iff.1 hJ x).mfderiv_apply_commute w).symm⟩

namespace SmoothAlmostComplexStructure

/-- Pullback along a smooth pseudoholomorphic map, as a complex-linear map between the
submodules of forms of type `(p,q)`. -/
def mpullbackType (hu : ContMDiff I I' ∞ u) (hJ : IsPseudoholomorphic J J' u) (p q : ℕ) :
    J'.typeForms (F := F) p q →ₗ[ℂ] J.typeForms (F := F) p q where
  toFun φ := ⟨SmoothForm.mpullback u hu φ.val,
    (J.mem_typeForms p q _).2 (((J'.mem_typeForms p q _).1 φ.property).mpullback hu hJ)⟩
  map_add' φ ψ := Subtype.ext <| map_add _ φ.val ψ.val
  map_smul' c φ := Subtype.ext <| SmoothForm.mpullback_smul u hu c φ.val

/-- The underlying smooth form of the pullback of a type form is its pullback. -/
@[simp]
theorem coe_mpullbackType (hu : ContMDiff I I' ∞ u) (hJ : IsPseudoholomorphic J J' u)
    (p q : ℕ) (φ : J'.typeForms (F := F) p q) :
    (mpullbackType hu hJ p q φ : SmoothForm I M F (p + q)) = SmoothForm.mpullback u hu φ.val :=
  (rfl)

/-- Pullback of type forms along the identity is the identity. -/
@[simp]
theorem mpullbackType_id (J : SmoothAlmostComplexStructure I M) (p q : ℕ) :
    mpullbackType (F := F) contMDiff_id (isPseudoholomorphic_id J) p q = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.congr_fun SmoothForm.mpullback_id φ.val

/-- Pullback of type forms reverses composition. -/
theorem mpullbackType_comp {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M'']
    [ChartedSpace H'' M''] [IsManifold I'' ∞ M''] {J'' : SmoothAlmostComplexStructure I'' M''}
    {v : M' → M''} (hu : ContMDiff I I' ∞ u) (hJ : IsPseudoholomorphic J J' u)
    (hv : ContMDiff I' I'' ∞ v) (hJ' : IsPseudoholomorphic J' J'' v) (p q : ℕ) :
    mpullbackType (F := F) (hv.comp hu) (hJ'.comp hJ) p q =
      mpullbackType hu hJ p q ∘ₗ mpullbackType hv hJ' p q :=
  LinearMap.ext fun φ ↦ Subtype.ext <|
    LinearMap.congr_fun (SmoothForm.mpullback_comp u v hu hv) φ.val

/-- Pullback of type forms depends only on the map. -/
theorem mpullbackType_congr {u' : M → M'} (h : u = u') (hu : ContMDiff I I' ∞ u)
    (hJ : IsPseudoholomorphic J J' u) (hu' : ContMDiff I I' ∞ u')
    (hJ' : IsPseudoholomorphic J J' u') (p q : ℕ) :
    mpullbackType (F := F) hu hJ p q = mpullbackType hu' hJ' p q := by
  subst h
  rfl

/-- **Pullback of type forms along a commutative square.** If `v ∘ u = v' ∘ u'`, then pulling back
along `v` and then `u` is pulling back along `v'` and then `u'`. -/
theorem mpullbackType_mpullbackType_of_comp_eq {E'' H'' M'' E₁ H₁ M₁ : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
    [IsManifold I'' ∞ M''] {J'' : SmoothAlmostComplexStructure I'' M''}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁] {J₁ : SmoothAlmostComplexStructure I₁ M₁}
    {v : M' → M''} {u' : M → M₁} {v' : M₁ → M''} (h : v ∘ u = v' ∘ u')
    (hu : ContMDiff I I' ∞ u) (hJu : IsPseudoholomorphic J J' u)
    (hv : ContMDiff I' I'' ∞ v) (hJv : IsPseudoholomorphic J' J'' v)
    (hu' : ContMDiff I I₁ ∞ u') (hJu' : IsPseudoholomorphic J J₁ u')
    (hv' : ContMDiff I₁ I'' ∞ v') (hJv' : IsPseudoholomorphic J₁ J'' v') (p q : ℕ)
    (φ : J''.typeForms (F := F) p q) :
    mpullbackType hu hJu p q (mpullbackType hv hJv p q φ) =
      mpullbackType hu' hJu' p q (mpullbackType hv' hJv' p q φ) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← mpullbackType_comp, ← mpullbackType_comp,
    mpullbackType_congr h]

/-- Pullback along a pseudoholomorphic diffeomorphism, as a complex-linear equivalence between the
submodules of forms of type `(p,q)`. -/
def mpullbackTypeEquiv (Φ : M ≃ₘ⟮I, I'⟯ M') (hJ : IsPseudoholomorphic J J' Φ) (p q : ℕ) :
    J'.typeForms (F := F) p q ≃ₗ[ℂ] J.typeForms (F := F) p q :=
  LinearEquiv.ofLinearMap (mpullbackType Φ.contMDiff hJ p q)
    (mpullbackType Φ.symm.contMDiff (hJ.diffeomorph_symm (by simp)) p q)
    (by
      rw [← mpullbackType_comp, mpullbackType_congr (by ext; simp) _ _ contMDiff_id
        (isPseudoholomorphic_id _), mpullbackType_id])
    (by
      rw [← mpullbackType_comp, mpullbackType_congr (by ext; simp) _ _ contMDiff_id
        (isPseudoholomorphic_id _), mpullbackType_id])

/-- The pullback equivalence along `Φ` is pullback of type forms along `Φ`. -/
@[simp]
theorem mpullbackTypeEquiv_apply (Φ : M ≃ₘ⟮I, I'⟯ M') (hJ : IsPseudoholomorphic J J' Φ)
    (p q : ℕ) (φ : J'.typeForms (F := F) p q) :
    mpullbackTypeEquiv Φ hJ p q φ = mpullbackType Φ.contMDiff hJ p q φ :=
  (rfl)

/-- The inverse of the pullback equivalence along `Φ` is pullback of type forms along `Φ⁻¹`. -/
@[simp]
theorem mpullbackTypeEquiv_symm_apply (Φ : M ≃ₘ⟮I, I'⟯ M') (hJ : IsPseudoholomorphic J J' Φ)
    (p q : ℕ) (φ : J.typeForms (F := F) p q) :
    (mpullbackTypeEquiv Φ hJ p q).symm φ =
      mpullbackType Φ.symm.contMDiff (hJ.diffeomorph_symm (by simp)) p q φ :=
  (rfl)

end SmoothAlmostComplexStructure

/-! ### The four bidegrees of the exterior derivative -/

namespace SmoothForm

variable {J : SmoothAlmostComplexStructure I M} {φ : SmoothForm I M F k} {p q P Q : ℕ}

/-- In the chart at `x`, the coordinate expression of a form of type `(p,q)` has type `(p,q)`
for the almost complex structure read in that chart. -/
theorem IsOfType.inChartAt (hφ : φ.IsOfType J p q)
    (x : M) {z : E} (hz : z ∈ (extChartAt I x).target) :
    (RoughForm.inChartAt φ.val x z).IsOfType (J.inChart x z) p q := by
  refine ContinuousAlternatingMap.isOfType_iff.2 ⟨hφ.1, ?_⟩
  rw [ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap]
  have hy := (extChartAt I x).map_target hz
  have hy' := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  have h₁ := inCoordinates_alternatingDerivation (fun y ↦ J.toEndomorphism y) x _ (φ.val _) hy'
  have h₂ := RoughForm.inCoordinates_eq_inChartAt ((((p : ℂ) - q) * Complex.I) • φ.val) hy
  have h₃ := RoughForm.inCoordinates_eq_inChartAt φ.val hy
  rw [(hφ.apply _).alternatingDerivation_eq] at h₁
  rw [RoughForm.inChartAt_smul] at h₂
  simp only [Pi.smul_apply, (extChartAt I x).right_inv hz] at h₂
  rw [(extChartAt I x).right_inv hz] at h₃
  rw [h₃] at h₁
  rw [J.inChart_def]
  exact h₁.symm.trans h₂

/-- **Differentiating the type equation in a chart.** The coordinate expression `φ'` of a form of
type `(p,q)` in the chart at `x` and the almost complex structure `J'` read in that chart satisfy
`J'.alternatingDerivation φ' = (p - q) * I • φ'` near the chart point; differentiating in the
direction `v` gives `J'.alternatingDerivation (Dφ' v) + (DJ' v).alternatingDerivation φ' =
(p - q) * I • Dφ' v` at the chart point. Together with `fderivWithin_inChart_apply_apply`, this
makes `(Dφ', DJ')` a first-order variation of the pair `(φ x, J x)` preserving the type. -/
theorem IsOfType.alternatingDerivation_fderivWithin_inChartAt (hφ : φ.IsOfType J p q) (x : M)
    (v : E) :
    (J.inChart x (extChartAt I x x)).alternatingDerivation
        (fderivWithin ℝ (RoughForm.inChartAt φ.val x) (Set.range I) (extChartAt I x x) v) +
      (fderivWithin ℝ (J.inChart x) (Set.range I) (extChartAt I x x) v).alternatingDerivation
        (RoughForm.inChartAt φ.val x (extChartAt I x x)) =
      (((p : ℂ) - q) * Complex.I) •
        fderivWithin ℝ (RoughForm.inChartAt φ.val x) (Set.range I) (extChartAt I x x) v := by
  set z₀ := extChartAt I x x
  have hd : DifferentiableWithinAt ℝ (RoughForm.inChartAt φ.val x) (Set.range I) z₀ :=
    (φ.isSmoothForm.contDiffWithinAt_inChartAt_self x).differentiableWithinAt (by simp)
  let G := ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM F
    (ContinuousLinearMap.id ℝ E) (ι := Fin k)
  have heq : (fun z ↦ G (RoughForm.inChartAt φ.val x z) (J.inChart x z)) =ᶠ[𝓝[Set.range I] z₀]
      fun z ↦ (((p : ℂ) - q) * Complex.I) • RoughForm.inChartAt φ.val x z := by
    filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
    have h := (hφ.inChartAt x hz).alternatingDerivation_eq
    rw [ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap] at h
    simpa only [G, ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply] using h
  have h := (I.uniqueDiffOn.uniqueDiffWithinAt (Set.mem_range_self _)).eq
    ((G.hasFDerivWithinAt_of_bilinear hd.hasFDerivWithinAt
      (J.differentiableWithinAt_inChart x).hasFDerivWithinAt).congr_of_eventuallyEq heq.symm
        (heq.symm.eq_of_nhdsWithin (Set.mem_range_self _)))
      (hd.hasFDerivWithinAt.const_smul (((p : ℂ) - q) * Complex.I))
  have hv := congrArg (fun L ↦ L v) h
  simp only [add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, smul_apply, G,
    ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply,
    ← ContinuousLinearMap.alternatingDerivation_eq_fderivCompContinuousLinearMap] at hv
  rw [add_comm]
  exact hv

/-- At each point `x`, the exterior derivative of a smooth form of type `(p,q)` has no component
of type `(P,Q)` for `J x` unless `P - p ∈ {-1, 0, 1, 2}`. -/
private theorem IsOfType.typeProjection_mextDeriv_apply_eq_zero (hφ : φ.IsOfType J p q)
    (x : M) (hP : P + 1 < p ∨ p + 2 < P) :
    (J.toEndomorphism x).typeProjection P Q (mextDeriv φ.val x) = 0 := by
  -- The derivatives of `φ` and of `J` in the chart at `x` form a first-order variation of the
  -- pair `(φ x, J x)` preserving type. Its alternation is the exterior derivative of `φ` at `x`,
  -- so the fibrewise theorem applies.
  have hφ₀ : (RoughForm.inChartAt φ.val x (extChartAt I x x)).IsOfType
      (J.inChart x (extChartAt I x x)) p q := by
    rw [RoughForm.inChartAt_extChartAt_self, J.inChart_extChartAt_self]
    exact hφ.apply x
  rw [mextDeriv_def, extDerivWithin, ← J.inChart_extChartAt_self x]
  exact hφ₀.typeProjection_alternatizeUncurryFin_eq_zero
    (J.inChart_inChart x (mem_extChartAt_target x)) (J.fderivWithin_inChart_apply_apply x)
    (hφ.alternatingDerivation_fderivWithin_inChartAt x) hP

/-- The exterior derivative of a smooth form of type `(p,q)` has no component of type `(P,Q)`
unless `P - p ∈ {-1, 0, 1, 2}`. -/
theorem IsOfType.typeProjection_mextDerivₗ_eq_zero (hφ : φ.IsOfType J p q)
    (hP : P + 1 < p ∨ p + 2 < P) : J.typeProjection P Q (mextDerivₗ I k φ) = 0 :=
  Subtype.ext <| funext fun x ↦ by
    simpa only [SmoothAlmostComplexStructure.coe_typeProjection, mextDerivₗ_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply] using
      hφ.typeProjection_mextDeriv_apply_eq_zero x hP

/-- **The four bidegrees of `d`.** The exterior derivative of a smooth form of type `(p,q)` is
the sum of its components of types `(p+2,q-1)`, `(p+1,q)`, `(p,q+1)` and `(p-1,q+2)`. When
`q = 0` (respectively `p = 0`) the first (respectively last) of these types has the wrong degree,
and the corresponding projection vanishes. -/
theorem IsOfType.mextDerivₗ_eq_typeProjection_add (hφ : φ.IsOfType J p q) :
    mextDerivₗ I k φ =
      J.typeProjection (p + 2) (q - 1) (mextDerivₗ I k φ) +
        J.typeProjection (p + 1) q (mextDerivₗ I k φ) +
          J.typeProjection p (q + 1) (mextDerivₗ I k φ) +
            J.typeProjection (p - 1) (q + 2) (mextDerivₗ I k φ) := by
  have hk := hφ.add_eq
  set S : Finset (ℕ × ℕ) := {(p + 2, q - 1), (p + 1, q), (p, q + 1), (p - 1, q + 2)}
  have hS : ∑ x ∈ S, J.typeProjection x.1 x.2 (mextDerivₗ I k φ) =
      J.typeProjection (p + 2) (q - 1) (mextDerivₗ I k φ) +
        J.typeProjection (p + 1) q (mextDerivₗ I k φ) +
          J.typeProjection p (q + 1) (mextDerivₗ I k φ) +
            J.typeProjection (p - 1) (q + 2) (mextDerivₗ I k φ) := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    abel
  rw [← hS]
  conv_lhs => rw [← J.sum_typeProjection (mextDerivₗ I k φ)]
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := S)),
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.antidiagonal (k + 1)))]
  · rintro ⟨P, Q⟩ hx hxS
    simp only [S, Finset.mem_union, Finset.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at hx hxS
    exact hφ.typeProjection_mextDerivₗ_eq_zero (by omega)
  · rintro ⟨P, Q⟩ _ hx
    rw [Finset.mem_antidiagonal] at hx
    simp [J.typeProjection_eq_zero hx]

end SmoothForm

namespace SmoothAlmostComplexStructure

/-- **The almost complex structure on smooth real one-forms** dual to a smooth almost complex
structure `J` on `M`, given by `(J.covectorComplexStructure a)_x(v) = -a_x(J_x v)`. -/
def covectorComplexStructure (J : SmoothAlmostComplexStructure I M) :
    AlmostComplexStructure (SmoothForm I M ℝ 1) where
  toLinearMap := -J.toEndomorphism.realAlternatingDerivation
  square_neg := by
    ext a x w
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.neg_apply, Submodule.coe_neg,
      Pi.neg_apply, _root_.neg_apply,
      ContMDiffSection.realAlternatingDerivation_apply, Fin.sum_univ_one]
    have hu1 : Function.update w 0 (J.toEndomorphism x (w 0)) = ![J x (w 0)] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [hu1, Submodule.coe_neg, Pi.neg_apply, _root_.neg_apply, _root_.neg_neg,
      ContMDiffSection.realAlternatingDerivation_apply, Fin.sum_univ_one]
    have hu2 : Function.update ![J x (w 0)] 0 (J.toEndomorphism x (![J x (w 0)] 0)) =
        Function.update w 0 ((-1 : ℝ) • w 0) :=
      funext fun i ↦ by
        fin_cases i
        simp only [Fin.zero_eta, Function.update_self, Matrix.cons_val_zero, neg_one_smul]
        exact J.apply_apply x (w 0)
    rw [hu2, (a.val x).map_update_smul, Function.update_eq_self, neg_one_smul,
      LinearMap.neg_apply, LinearMap.id_apply, Submodule.coe_neg, Pi.neg_apply,
      _root_.neg_apply]

theorem covectorComplexStructure_apply (J : SmoothAlmostComplexStructure I M)
    (a : SmoothForm I M ℝ 1) :
    J.covectorComplexStructure a = -J.toEndomorphism.realAlternatingDerivation a :=
  (rfl)

@[simp]
theorem covectorComplexStructure_apply_vec (J : SmoothAlmostComplexStructure I M)
    (a : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    (J.covectorComplexStructure a).val x ![v] = -a.val x ![J x v] := by
  rw [covectorComplexStructure_apply, Submodule.coe_neg, Pi.neg_apply,
    _root_.neg_apply, ContMDiffSection.realAlternatingDerivation_apply,
    Fin.sum_univ_one]
  congr 2
  exact funext fun i ↦ by fin_cases i; rfl

end SmoothAlmostComplexStructure

end TauCeti
