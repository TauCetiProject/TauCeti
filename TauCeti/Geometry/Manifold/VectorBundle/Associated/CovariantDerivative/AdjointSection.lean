/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.InfinitesimalAction
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint

/-!
# The covariant derivative of sections of the adjoint bundle

Let `A` be a connection form on a principal `G`-bundle `P → B`. It differentiates sections of the
adjoint bundle `ad(P)` in two ways:

* as `d_A ξ = dξ + [A, ξ]` on the tensorial zero-forms `ξ` of type `Ad` on the total space
  (`TauCeti.PrincipalBundle.adCovariantDeriv`);
* as the covariant derivative `∇` which `A` induces on the vector bundle `ad(P)`
  (`TauCeti.AssociatedBundle.covariantDerivative`).

This file identifies tensorial zero-forms with smooth sections of `ad(P)`, `ξ` with the section
`x ↦ [p, ξ(p)]` for any `p` over `x`, and shows that the two derivatives agree. In degree one the
corresponding statement is
`TauCeti.AssociatedBundle.exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms`.

## Main definitions

* `TauCeti.AssociatedBundle.adTensorialZeroFormsEquivSection`: tensorial zero-forms of type `Ad` on
  the total space as smooth sections of `ad(P)`.

## Main results

* `TauCeti.AssociatedBundle.adTensorialZeroFormsEquivSection_apply_eq_mk`: the section of `ξ` in a
  principal frame.
* `TauCeti.AssociatedBundle.smoothCovariantDerivative_adTensorialZeroFormsEquivSection`: the two
  covariant derivatives agree.
* `TauCeti.AssociatedBundle.covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff`: hence
  the parallel sections of `ad(P)` are the kernel of `d_A`.
* `TauCeti.AssociatedBundle.norm_adTensorialZeroFormsEquivSection_apply`,
  `TauCeti.AssociatedBundle.norm_adTensorialOneFormsEquivSection_apply_mfderiv`: for an
  `Ad`-invariant norm on the Lie algebra, the norms of sections and one-forms of `ad(P)` are those
  of their equivariant forms.
* `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_adCovariantDeriv_add`,
  `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_adCovariantDeriv_add_apply`: the formula
  `d_{A + η} ξ = d_A ξ + [η, ξ]`, for sections and at a tangent vector.
* `TauCeti.AssociatedBundle.norm_covariantDerivative_add_apply_sub_le`: for an `Ad`-invariant norm
  on the Lie algebra, `‖∇^{A + η}_w σ - ∇^A_w σ‖ ≤ C ‖η(w)‖ ‖σ‖`, with `C` the norm of the bracket.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5, and Chapter III, §1.
-/

public section

noncomputable section

open Bundle Filter FiberBundle Manifold
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle SmoothBundleForm

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- Tensorial zero-forms of type `Ad` on the total space of `P` are linearly equivalent to smooth
sections of `ad(P)`: the degree-zero case of
`TauCeti.PrincipalBundle.adTensorialFormsEquivAdjointBundleForms`, with a zero-form on the base read
as a section. -/
def adTensorialZeroFormsEquivSection : adTensorialForms G P IB IG 0 ≃ₗ[ℝ]
    Cₛ^∞⟮IB; AdjointModule IG G, AdjointBundle IG G P⟯ :=
  (adTensorialFormsEquivAdjointBundleForms G P IB IG 0).trans degreeZeroEquiv

/-- The section of a tensorial zero-form has the values of the corresponding `ad(P)`-valued
zero-form. -/
@[simp]
theorem adTensorialZeroFormsEquivSection_apply (ξ : adTensorialForms G P IB IG 0) (x : B) :
    adTensorialZeroFormsEquivSection ξ x =
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ).val x 0 :=
  degreeZeroEquiv_apply _ x

/-- The zero-form on the base underlying the section of a tensorial zero-form `ξ` is the
`ad(P)`-valued form of `ξ`. -/
@[simp]
theorem degreeZeroEquiv_symm_adTensorialZeroFormsEquivSection (ξ : adTensorialForms G P IB IG 0) :
    degreeZeroEquiv.symm (adTensorialZeroFormsEquivSection ξ) =
      adTensorialFormsEquivAdjointBundleForms G P IB IG 0 ξ :=
  degreeZeroEquiv.symm_apply_apply _

/-- **The section of a tensorial zero-form in a principal frame**: at every point `p` of `P` over
`x`, the section of `ξ` takes the value `[p, ξ(p)]` at `x`. -/
theorem adTensorialZeroFormsEquivSection_apply_eq_mk (ξ : adTensorialForms G P IB IG 0) {x : B}
    (p : P x) :
    adTensorialZeroFormsEquivSection ξ x = mk G p (AdjointModule.of (I := IG) (G := G)
      ((ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val
        (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) 0)) := by
  rw [adTensorialZeroFormsEquivSection_apply, coe_adTensorialFormsEquivAdjointBundleForms,
    ← adjointBundleForm_apply_mfderiv (mem_adTensorialForms.1 ξ.property) p 0]
  exact congrArg _ (Subsingleton.elim _ _)

/-- **The two covariant derivatives of a section of the adjoint bundle agree.** Let `A` be a
connection form on `P`, `∇` the covariant derivative which it induces on `ad(P)`, and `ξ` a
tensorial zero-form, with section `σ` of `ad(P)`. Then `∇ σ` is the `ad(P)`-valued one-form of
`d_A ξ = dξ + [A, ξ]`. -/
theorem smoothCovariantDerivative_adTensorialZeroFormsEquivSection [FiniteDimensional ℝ EB]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).smoothCovariantDerivative
        (adTensorialZeroFormsEquivSection ξ) =
      adTensorialOneFormsEquivSection (adCovariantDeriv hβ hA ξ) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  ext x v
  set f : ManifoldTotalSpace G P → EG := fun y ↦
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val y 0
  set s : B → ManifoldTotalSpace G P := fun y ↦
    ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩
  have hf : MDifferentiable (IB.prod IG) 𝓘(ℝ, EG) f :=
    (SmoothForm.contMDiff_apply_zero _).mdifferentiable (by simp)
  have hs : MDifferentiableAt IB (IB.prod IG) s x := by
    simpa only [preferredSection_def] using
      mdifferentiableAt_preferredSection (G := G) (P := P) (IB := IB) (IG := IG) x
  -- `AdjointModule.of` is a linear equivalence out of `GroupLieAlgebra IG G`, which is `EG` by
  -- definition; the ascription reads it as a continuous linear map out of the model space `EG`.
  have hu : MDifferentiableAt IB 𝓘(ℝ, AdjointModule IG G)
      (fun y ↦ AdjointModule.of (I := IG) (G := G) (f (s y))) x :=
    (show EG →L[ℝ] AdjointModule IG G from
      (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap).mdifferentiableAt.comp x
        ((hf _).comp x hs)
  rw [CovariantDerivative.smoothCovariantDerivative_apply,
    covariantDerivative_apply_of_eventuallyEq_mk hA hs hu (.of_forall fun y ↦
      adTensorialZeroFormsEquivSection_apply_eq_mk ξ ((trivializationAt G P x).symm y 1)) v,
    AdjointModule.mvfderiv_of_apply, adTensorialOneFormsEquivSection_apply_apply,
    coe_adTensorialFormsEquivAdjointBundleForms, adjointBundleForm_apply, coe_adCovariantDeriv]
  -- `(d_A ξ)(ds v) = d(ξ ∘ s)(v) + [A(ds v), ξ(s x)]`.
  have hd : (gaugeCovariantDeriv β A
      (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0)).val (s x)
        (fun i ↦ mfderiv IB (IB.prod IG) s x (![v] i)) =
      mvfderiv IB (fun y ↦ f (s y)) x v +
        β (mpullback (F := EG) IB (IB.prod IG) s A.val x ![v]) (f (s x)) := by
    have hv : (fun i ↦ mfderiv IB (IB.prod IG) s x (![v] i)) = ![mfderiv IB (IB.prod IG) s x v] :=
      funext fun i ↦ by fin_cases i; rfl
    rw [gaugeCovariantDeriv_val, mpullback_apply, hv, ← mextDerivₗ_apply, mextDerivₗ_zero_apply]
    exact congrArg (· + _) (mvfderiv_comp_apply x (hf _) hs v).symm
  refine congrArg (mk G _) (Eq.trans ?_ (congrArg AdjointModule.of hd).symm)
  refine (congrArg (_ + ·) (AdjointModule.fundamentalLinearMap_of hβ _ _)).trans ?_
  -- The sum on the right is taken in the model space `EG`, whose addition is by definition that of
  -- the Lie algebra `GroupLieAlgebra IG G`, on which `AdjointModule.of` is additive.
  exact (map_add (AdjointModule.of (I := IG) (G := G)) _ _).symm

/-- The covariant derivative which `A` induces on `ad(P)`, applied to the section of a tensorial
zero-form `ξ`, is at every point the section of `d_A ξ`. -/
theorem covariantDerivative_adTensorialZeroFormsEquivSection_apply [FiniteDimensional ℝ EB]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) (x : B) :
    covariantDerivative (F := AdjointModule IG G) A (adTensorialZeroFormsEquivSection ξ) x =
      adTensorialOneFormsEquivSection (adCovariantDeriv hβ hA ξ) x := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  rw [← smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ hA,
    CovariantDerivative.smoothCovariantDerivative_apply]

/-- **The parallel sections of `ad(P)` are the kernel of `d_A`**: the section of a tensorial
zero-form `ξ` is parallel for the covariant derivative which `A` induces on `ad(P)` if and only if
`d_A ξ = 0`. -/
theorem covariantDerivative_adTensorialZeroFormsEquivSection_eq_zero_iff [FiniteDimensional ℝ EB]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    covariantDerivative (F := AdjointModule IG G) A (adTensorialZeroFormsEquivSection ξ) = 0 ↔
      adCovariantDeriv hβ hA ξ = 0 := by
  rw [← adTensorialOneFormsEquivSection.map_eq_zero_iff, ContMDiffSection.ext_iff, funext_iff]
  simp only [covariantDerivative_adTensorialZeroFormsEquivSection_apply hβ hA,
    ContMDiffSection.coe_zero, Pi.zero_apply]

-- Instance search does not find the operator norm on bilinear maps inside the space of trilinear
-- maps in which `oneFormAction` takes values.
attribute [local instance] instNormedAddCommGroupCLMCLM instNormedSpaceCLMCLM

/-- **The covariant derivative of a translated connection**: `d_{A + η} ξ = d_A ξ + [η, ξ]`, for the
sections of `ad(P)` and `T^*B ⊗ ad(P)` corresponding to tensorial forms. The bracket is written as
the infinitesimal action of one-forms on the adjoint bundle. -/
theorem adTensorialOneFormsEquivSection_adCovariantDeriv_add [FiniteDimensional ℝ EB]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (η : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) :
    adTensorialOneFormsEquivSection (adCovariantDeriv hβ
        (hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ) =
      adTensorialOneFormsEquivSection (adCovariantDeriv hβ hA ξ) +
        ((oneFormAction IB IG P (AdjointModule IG G)).clmApply
          (adTensorialOneFormsEquivSection η)).clmApply (adTensorialZeroFormsEquivSection ξ) := by
  have hη := hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hη ⊤
  rw [← smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ,
    ← smoothCovariantDerivative_adTensorialZeroFormsEquivSection hβ]
  ext x X
  have h := covariantDerivative_apply_eq_add_infinitesimalAction (F := AdjointModule IG G) hA hη
    ((adTensorialZeroFormsEquivSection ξ).contMDiff.mdifferentiable (by simp) x) X
  rw [add_sub_cancel_left] at h
  simpa [ContMDiffSection.clmApply_apply] using h

/-- The formula `d_{A + η} ξ = d_A ξ + [η, ξ]` at a tangent vector `w`, with the bracket of the
fibres of `ad(P)`. -/
theorem adTensorialOneFormsEquivSection_adCovariantDeriv_add_apply [FiniteDimensional ℝ EB]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (η : adTensorialForms G P IB IG 1) (ξ : adTensorialForms G P IB IG 0) (x : B)
    (w : TangentSpace IB x) :
    adTensorialOneFormsEquivSection (adCovariantDeriv hβ
        (hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) ξ) x w =
      adTensorialOneFormsEquivSection (adCovariantDeriv hβ hA ξ) x w +
        ⁅adTensorialOneFormsEquivSection η x w, adTensorialZeroFormsEquivSection ξ x⁆ := by
  rw [adTensorialOneFormsEquivSection_adCovariantDeriv_add hβ hA]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply, ContMDiffSection.clmApply_apply,
    oneFormAction_apply, infinitesimalAction_adjointModule_apply]

/-! ### Norms -/

section Norm

variable [IsIsometricSMul G (AdjointModule IG G)]

omit [FiniteDimensional ℝ EG] in
/-- The class `[p, X]` in the adjoint bundle has the norm of the Lie algebra element `X`. -/
private theorem norm_mk_of {x : B} (p : P x) (X : EG) :
    ‖mk G p (AdjointModule.of (I := IG) (G := G) X)‖ = ‖X‖ := by
  rw [norm_mk, AdjointModule.norm_of]

/-- The norm of a section of the adjoint bundle is that of its equivariant function. -/
theorem norm_adTensorialZeroFormsEquivSection_apply (ζ : adTensorialForms G P IB IG 0) {x : B}
    (p : P x) :
    ‖adTensorialZeroFormsEquivSection ζ x‖ =
      ‖ζ.val.val (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) 0‖ := by
  rw [adTensorialZeroFormsEquivSection_apply_eq_mk ζ p, norm_mk_of]

/-- The norm of a one-form with values in the adjoint bundle, at the projection of a tangent vector
of the total space, is that of its equivariant form. -/
theorem norm_adTensorialOneFormsEquivSection_apply_mfderiv (η : adTensorialForms G P IB IG 1)
    {x : B} (p : P x) (v : TangentSpace (IB.prod IG) (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩)) :
    ‖adTensorialOneFormsEquivSection η x (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P)
        (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) v)‖ =
      ‖η.val.val (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) ![v]‖ := by
  rw [adTensorialOneFormsEquivSection_apply_mfderiv η p, norm_mk_of]

/-- The norm of a one-form with values in the adjoint bundle, at the projection of a tangent vector
of the total space at `y`, is that of its equivariant form. This is
`TauCeti.AssociatedBundle.norm_adTensorialOneFormsEquivSection_apply_mfderiv` at a point `y` which
is not given as a point of a fibre. -/
theorem norm_adTensorialOneFormsEquivSection_proj_apply_mfderiv (η : adTensorialForms G P IB IG 1)
    (y : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) y) :
    ‖adTensorialOneFormsEquivSection η (ManifoldTotalSpace.proj G P y)
        (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) y v)‖ = ‖η.val.val y ![v]‖ := by
  rw [adTensorialOneFormsEquivSection_proj_apply_mfderiv, norm_mk_of]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- **The covariant derivatives of two connections differ by a bracket bounded by `η`**: the
covariant derivatives which `A` and `A + η` induce on `ad(P)` satisfy
`‖∇^{A + η}_w σ - ∇^A_w σ‖ ≤ C ‖η(w)‖ ‖σ‖`, where `C` is the norm of the bracket of `𝔤`. -/
theorem norm_covariantDerivative_add_apply_sub_le [FiniteDimensional ℝ EB] [IG.Boundaryless]
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (η : adTensorialForms G P IB IG 1) (σ : Cₛ^∞⟮IB; AdjointModule IG G, AdjointBundle IG G P⟯)
    (x : B) (w : TangentSpace IB x) :
    ‖covariantDerivative (F := AdjointModule IG G) (A + η.val) σ x w -
        covariantDerivative (F := AdjointModule IG G) A σ x w‖ ≤
      ‖GroupLieAlgebra.bracketCLM IG G‖ * ‖adTensorialOneFormsEquivSection η x w‖ * ‖σ x‖ := by
  have hβ := GroupLieAlgebra.bracketCLM_apply IG G
  obtain ⟨ξ, rfl⟩ := adTensorialZeroFormsEquivSection.surjective σ
  -- `∇^{A + η}_w σ - ∇^A_w σ = ⁅η(w), σ⁆`.
  rw [covariantDerivative_adTensorialZeroFormsEquivSection_apply hβ hA,
    covariantDerivative_adTensorialZeroFormsEquivSection_apply hβ
      (hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)),
    adTensorialOneFormsEquivSection_adCovariantDeriv_add_apply hβ hA, add_sub_cancel_left]
  exact AdjointBundle.norm_lie_le _ _

end Norm

end TauCeti.AssociatedBundle
