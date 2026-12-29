/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.OneForm
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.AdjointBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
import TauCeti.Geometry.Lie.FundamentalVectorField.Adjoint
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The exterior covariant derivative of forms with values in the adjoint bundle

Let `A` be a connection form on a principal `G`-bundle `P → B`. It acts on one-forms with values in
the adjoint bundle `ad(P)` in two ways:

* as `d_A b = db + [A ∧ b]` on the tensorial one-forms `b` on the total space
  (`TauCeti.PrincipalBundle.adCovariantExtDeriv`);
* as the exterior covariant derivative `d_∇` (`CovariantDerivative.exteriorCovDerivOne`) of the
  connection `∇` which `A` induces on the vector bundle `ad(P)`
  (`TauCeti.AssociatedBundle.covariantDerivative`).

This file shows that the two agree under the identification of tensorial forms on the total space
with `ad(P)`-valued forms on the base
(`TauCeti.AssociatedBundle.exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms`). Likewise
the bracket `[b ∧ b']` of tensorial one-forms becomes the fibrewise bracket of `ad(P)`-valued forms,
and the curvature of the connection `A + b` becomes `F_A + d_∇ α + ½ [α ∧ α]`, where `α` is the
`ad(P)`-valued one-form of `b`.

Along a local section `s` of `P`, with `a = s^* A` and `β = s^* b`, the `ad(P)`-valued form of `b`
is `Y ↦ [s, β(Y)]`, and `∇_X [s, u] = [s, X u + ⁅a(X), u⁆]` since the infinitesimal adjoint action
is the bracket. So `∇_X (β Y) - ∇_Y (β X) - β [X, Y]` is the class of
`dβ(X, Y) + ⁅a(X), β(Y)⁆ - ⁅a(Y), β(X)⁆`, which is `s^* (d_A b) (X, Y)`.

## Main definitions

* `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection`: tensorial one-forms of type `Ad` on
  the total space as smooth sections of `Hom(TB, ad(P))`.

## Main results

* `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_apply_mfderiv`: the value `[p, b(v)]` of
  the section of `b` at the projection of a tangent vector `v` at `p`, and
  `TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_proj_apply_mfderiv`: the same at a point
  of the total space.
* `TauCeti.AssociatedBundle.exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms`: the two
  exterior covariant derivatives agree.
* `TauCeti.AssociatedBundle.smoothExteriorCovDeriv_adTensorialOneFormsEquivSection`: the same for
  the smooth section of a tensorial one-form.
* `TauCeti.AssociatedBundle.smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff`:
  the section of a tensorial one-form `b` is closed exactly when `d_A b = 0`.
* `TauCeti.AssociatedBundle.adTensorialFormsEquivAdjointBundleForms_adBracket_apply`: the bracket of
  tensorial one-forms on the base.
* `TauCeti.AssociatedBundle.adTensorialFormsEquivAdjointBundleForms_adCurvature_add_apply`: the
  curvature of `A + b` on the base.
* `TauCeti.AssociatedBundle.smoothExteriorCovDeriv_add_wedgeOneSection_eq`:
  `d_A η + ½ [η ∧ η] = F_{A + η} - F_A` for smooth sections on the base.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (exterior covariant differentiation of tensorial forms).
-/

public section

noncomputable section

open Bundle Filter FiberBundle Manifold Set VectorField
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

open PrincipalBundle

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [IG.Boundaryless] in
/-- The `ad(P)`-valued form of a tensorial form `η` is `[s, s^* η]` along a preferred section. -/
private theorem adTensorialFormsEquivAdjointBundleForms_apply_of_mem_baseSet
    [∀ y, Nonempty (P y)] {k : ℕ} (η : adTensorialForms G P IB IG k) {x y : B}
    (hy : y ∈ (trivializationAt G P x).baseSet) (u : Fin k → TangentSpace IB y) :
    (adTensorialFormsEquivAdjointBundleForms G P IB IG k η).val y u =
      mk G ((trivializationAt G P x).symm y 1) (AdjointModule.of (I := IG) (G := G)
        (mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x)
          (η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG k).val y u)) := by
  rw [coe_adTensorialFormsEquivAdjointBundleForms,
    adjointBundleForm_apply_of_mem_baseSet (mem_adTensorialForms.1 η.property) hy,
    preferredSection_def, mpullback_apply]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [IG.Boundaryless] in
/-- The covariant derivative of the section `y ↦ α_y(Y y)` for the `ad(P)`-valued one-form `α` of a
tensorial one-form `b`: with `β = s^* b` and `a = s^* A` along the preferred section `s` at `x`, it
is `[s x, v (β(Y)) + ⁅a(v), β(Y)⁆]`. -/
private theorem covariantDerivative_adjointBundleForm_apply (hA : IsConnectionForm A)
    [∀ y, Nonempty (P y)] (b : adTensorialForms G P IB IG 1) {Y : Π y : B, TangentSpace IB y}
    {x : B}
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x)
    (v : TangentSpace IB x) :
    covariantDerivative (F := AdjointModule IG G) A
        (fun y ↦ (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val y ![Y y]) x v =
      mk G ((trivializationAt G P x).symm x 1)
        (AdjointModule.of (I := IG) (G := G)
            (mvfderiv IB (fun y ↦ mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x)
              (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val y ![Y y]) x v) +
          ⁅AdjointModule.of (I := IG) (G := G)
              (mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x) A.val x ![v]),
            AdjointModule.of (I := IG) (G := G)
              (mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x)
                (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x ![Y x])⁆) := by
  set a := (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
  have hs : ContMDiffAt IB (IB.prod IG) 2
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩) x := by
    simpa only [preferredSection_def] using
      contMDiffAt_preferredSection (G := G) (P := P) (IB := IB) (IG := IG) (n := 2) x
  rw [preferredSection_def]
  -- `β(Y)` is differentiable at `x`; the family `![Y]` is evaluated as the vector `![Y y]`.
  have hβ : MDifferentiableAt IB 𝓘(ℝ, EG) (fun y ↦ mpullback (F := EG) IB (IB.prod IG)
      (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩)
        a.val y ![Y y]) x :=
    (MDifferentiableAt.mpullback_form_apply ((a.contMDiff _).of_le (by simp)) hs (by norm_num)
      (X := ![Y]) fun i ↦ by fin_cases i; exact hY).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrArg _ (funext fun i ↦ by fin_cases i; rfl))
  have hu : MDifferentiableAt IB 𝓘(ℝ, AdjointModule IG G)
      (fun y ↦ AdjointModule.of (I := IG) (G := G) (mpullback (F := EG) IB (IB.prod IG)
        (fun y ↦ ManifoldTotalSpace.homeomorph G P ⟨y, (trivializationAt G P x).symm y 1⟩)
          a.val y ![Y y])) x :=
    -- `AdjointModule.of` is a linear equivalence out of `GroupLieAlgebra IG G`, which is `EG` by
    -- definition; the ascription reads it as a continuous linear map out of the model space `EG`.
    (show EG →L[ℝ] AdjointModule IG G from
      (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap).mdifferentiableAt.comp x hβ
  -- Near `x`, the section `y ↦ α_y(Y y)` is the class along `s` of `β(Y)`.
  rw [covariantDerivative_apply_of_eventuallyEq_mk hA (hs.mdifferentiableAt (by norm_num)) hu
    (by
      filter_upwards [(trivializationAt G P x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt G P x)] with y hy
      rw [adTensorialFormsEquivAdjointBundleForms_apply_of_mem_baseSet b hy,
        preferredSection_def]) v,
    AdjointModule.mvfderiv_of_apply]
  exact congrArg (mk G _) (congrArg (_ + ·) (AdjointModule.fundamentalLinearMap_eq_lie _ _))

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [IG.Boundaryless] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ G P IB IG] in
/-- The class in the adjoint module of `β p q - β p' q'`, for `β` the bracket of the Lie algebra of
`G` read on the model space `EG`, is `⁅p, q⁆ - ⁅p', q'⁆`. -/
private theorem adjointModuleOf_sub_eq {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (p q p' q' : GroupLieAlgebra IG G) :
    AdjointModule.of (I := IG) (G := G) (β p q - β p' q') =
      ⁅AdjointModule.of p, AdjointModule.of q⁆ - ⁅AdjointModule.of p', AdjointModule.of q'⁆ := by
  rw [← AdjointModule.of_lie, ← AdjointModule.of_lie, ← hβ, ← hβ]
  -- The difference on the left is taken in `EG`, that on the right in `GroupLieAlgebra IG G`.
  exact map_sub _ _ _

/-- **The two exterior covariant derivatives agree.** Let `A` be a connection form on `P`, `∇` the
covariant derivative which it induces on `ad(P)`, and `b` a tensorial one-form of type `Ad` on the
total space, with `ad(P)`-valued one-form `α` on the base. Then `d_∇ α` is the `ad(P)`-valued
two-form of `d_A b = db + [A ∧ b]`. -/
theorem exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).exteriorCovDerivOne
        (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b) =
      adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCovariantExtDeriv hβ hA b) := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  have hx := mem_baseSet_trivializationAt G P x
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq IB EB ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq IB EB ∞ v
  have hX := hX.mdifferentiableAt (x := x) (by simp)
  have hY := hY.mdifferentiableAt (x := x) (by simp)
  rw [CovariantDerivative.exteriorCovDerivOne_apply _ _ hX hY,
    covariantDerivative_adjointBundleForm_apply hA b hY,
    covariantDerivative_adjointBundleForm_apply hA b hX, SmoothBundleForm.eval₂_apply,
    adTensorialFormsEquivAdjointBundleForms_apply_of_mem_baseSet _ hx,
    adTensorialFormsEquivAdjointBundleForms_apply_of_mem_baseSet _ hx, coe_adCovariantExtDeriv]
  -- The algebra of the two sides, in the Lie algebra of `G`.
  have halg (d d' l e : GroupLieAlgebra IG G) (X X' : AdjointModule IG G)
      (he : AdjointModule.of e = X - X') :
      AdjointModule.of d + X - (AdjointModule.of d' + X') - AdjointModule.of l =
        AdjointModule.of (d - d' - l + e) := by
    simp only [map_add, map_sub, he]
    abel
  have hs : ContMDiffAt IB (IB.prod IG) 2 (preferredSection G P x) x :=
    contMDiffAt_preferredSection x
  have hb := (((b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).contMDiff _).of_le
    (m := 1) (by simp)).mpullback_form hs (by norm_num)
  rw [← mk_sub, ← mk_sub]
  refine congrArg (mk G _) ?_
  rw [mpullback_gaugeCovariantExtDeriv_apply_pair β hs,
    mextDeriv_apply_one (hb.mdifferentiableAt (by norm_num)) hX hY]
  exact halg _ _ _ _ _ _ (adjointModuleOf_sub_eq hβ _ _ _ _)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [IG.Boundaryless] in
/-- **The bracket of two tensorial one-forms on the base**: with `α` and `α'` the `ad(P)`-valued
forms of `b` and `b'`, that of `[b ∧ b']` is `(u, v) ↦ ⁅α u, α' v⁆ - ⁅α v, α' u⁆`, with the bracket
of the fibres of `ad(P)`. -/
theorem adTensorialFormsEquivAdjointBundleForms_adBracket_apply
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (b b' : adTensorialForms G P IB IG 1) (x : B) (u v : TangentSpace IB x) :
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adBracket hβ b b')).val x ![u, v] =
      ⁅(adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![u],
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b').val x ![v]⁆ -
        ⁅(adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![v],
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b').val x ![u]⁆ := by
  have := fun y ↦ nonempty_fiber_of_nonempty G P y
  have hx := mem_baseSet_trivializationAt G P x
  simp only [adTensorialFormsEquivAdjointBundleForms_apply_of_mem_baseSet _ hx,
    AdjointBundle.lie_mk]
  rw [← mk_sub]
  refine congrArg (mk G _) ?_
  set c := mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x)
    (b : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x
  set c' := mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x)
    (b' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x
  have h : mpullback (F := EG) IB (IB.prod IG) (preferredSection G P x)
      (adBracket hβ b b' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 2).val x ![u, v] =
      β (c ![u]) (c' ![v]) - β (c ![v]) (c' ![u]) := by
    rw [coe_adBracket, mpullback_apply_pair, SmoothForm.wedgeWith_apply_one_one]
    simp only [c, c', mpullback_apply_one]
  exact (congrArg AdjointModule.of h).trans (adjointModuleOf_sub_eq hβ _ _ _ _)

/-- **The curvature of a perturbed connection on the base**: with `α` the `ad(P)`-valued one-form of
`b` and `∇` the covariant derivative which `A` induces on `ad(P)`, the `ad(P)`-valued curvature of
`A + b` is `F_A + d_∇ α + ½ [α ∧ α]`. -/
theorem adTensorialFormsEquivAdjointBundleForms_adCurvature_add_apply
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) (x : B) (u v : TangentSpace IB x) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ
        (hA.add_isAdTensorialForm (mem_adTensorialForms.1 b.property)))).val x ![u, v] =
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ hA)).val x ![u, v] +
        ((covariantDerivative (F := AdjointModule IG G) A).exteriorCovDerivOne
          (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b)).val x ![u, v] +
        (2⁻¹ : ℝ) • (⁅(adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![u],
            (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![v]⁆ -
          ⁅(adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![v],
            (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![u]⁆) := by
  have h : adCurvature hβ (hA.add_isAdTensorialForm (mem_adTensorialForms.1 b.property)) =
      adCurvature hβ hA + adCovariantExtDeriv hβ hA b + (2⁻¹ : ℝ) • adBracket hβ b b := by
    simpa only [one_smul, one_pow, one_div] using adCurvature_add_smul hβ hA b 1
  rw [h, exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms hβ hA b,
    ← adTensorialFormsEquivAdjointBundleForms_adBracket_apply hβ, LinearEquiv.map_add,
    LinearEquiv.map_add, LinearEquiv.map_smul]
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    add_apply, smul_apply]

open SmoothBundleForm

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [IG.Boundaryless]

/-- Tensorial one-forms of type `Ad` on the total space of `P` are linearly equivalent to smooth
sections of `Hom(TB, ad(P))`: the degree-one case of
`TauCeti.PrincipalBundle.adTensorialFormsEquivAdjointBundleForms`, with a one-form on the base read
as a section of the bundle of homomorphisms. -/
def adTensorialOneFormsEquivSection : adTensorialForms G P IB IG 1 ≃ₗ[ℝ]
    Cₛ^∞⟮IB; EB →L[ℝ] AdjointModule IG G,
      fun x : B ↦ TangentSpace IB x →L[ℝ] AdjointBundle IG G P x⟯ :=
  (adTensorialFormsEquivAdjointBundleForms G P IB IG 1).trans degreeOneEquiv

/-- The section of a tensorial one-form evaluates a tangent vector as the corresponding
`ad(P)`-valued one-form does. -/
@[simp]
theorem adTensorialOneFormsEquivSection_apply_apply (b : adTensorialForms G P IB IG 1) (x : B)
    (v : TangentSpace IB x) :
    adTensorialOneFormsEquivSection b x v =
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b).val x ![v] :=
  (degreeOneEquiv_apply_apply _ x v).trans (congrArg _ (Matrix.vec_single_eq_const v).symm)

/-- The section of a tensorial one-form `b` evaluates the projection `dπ v` of a tangent vector
`v` of the total space at the point `p` as `[p, b(v)]`. -/
theorem adTensorialOneFormsEquivSection_apply_mfderiv (b : adTensorialForms G P IB IG 1) {x : B}
    (p : P x) (v : TangentSpace (IB.prod IG) (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩)) :
    adTensorialOneFormsEquivSection b x (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P)
      (ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) v) =
        mk G p (AdjointModule.of (I := IG) (G := G) (b.val.val _ ![v])) := by
  refine (adTensorialOneFormsEquivSection_apply_apply _ _ _).trans ?_
  rw [coe_adTensorialFormsEquivAdjointBundleForms,
    ← adjointBundleForm_apply_mfderiv (mem_adTensorialForms.1 b.property) p ![v]]
  exact congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

/-- The section of a tensorial one-form `b` evaluates the projection `dπ v` of a tangent vector `v`
of the total space at `z` as `[p, b(v)]`, for a point `z` which is only propositionally the point
`p` of the fibre over `x`. -/
theorem adTensorialOneFormsEquivSection_apply_mfderiv_of_eq (b : adTensorialForms G P IB IG 1)
    {x : B} (p : P x) {z : ManifoldTotalSpace G P}
    (hz : z = ManifoldTotalSpace.homeomorph G P ⟨x, p⟩) (v : TangentSpace (IB.prod IG) z) :
    adTensorialOneFormsEquivSection b x
        (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) z v) =
      mk G p (AdjointModule.of (I := IG) (G := G) (b.val.val z ![v])) := by
  subst hz
  exact adTensorialOneFormsEquivSection_apply_mfderiv b p v

/-- The section of a tensorial one-form `b` evaluates the projection `dπ v` of a tangent vector `v`
of the total space at `y` as `[y, b(v)]`: the form of
`TauCeti.AssociatedBundle.adTensorialOneFormsEquivSection_apply_mfderiv` at a point `y` which is not
given as a point of a fibre. -/
theorem adTensorialOneFormsEquivSection_proj_apply_mfderiv (b : adTensorialForms G P IB IG 1)
    (y : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) y) :
    adTensorialOneFormsEquivSection b (ManifoldTotalSpace.proj G P y)
        (mfderiv (IB.prod IG) IB (ManifoldTotalSpace.proj G P) y v) =
      mk G ((ManifoldTotalSpace.homeomorph G P).symm y).snd
        (AdjointModule.of (I := IG) (G := G) (b.val.val y ![v])) :=
  adTensorialOneFormsEquivSection_apply_mfderiv_of_eq b _
    ((ManifoldTotalSpace.homeomorph G P).apply_symm_apply y).symm v

/-- The one-form on the base underlying the section of a tensorial one-form `b` is the
`ad(P)`-valued form of `b`. -/
@[simp]
theorem degreeOneEquiv_symm_adTensorialOneFormsEquivSection (b : adTensorialForms G P IB IG 1) :
    degreeOneEquiv.symm (adTensorialOneFormsEquivSection b) =
      adTensorialFormsEquivAdjointBundleForms G P IB IG 1 b :=
  degreeOneEquiv.symm_apply_apply _

/-- **The two exterior covariant derivatives agree**, for smooth sections: `d_∇` of the section of a
tensorial one-form `b` is the `ad(P)`-valued two-form of `d_A b = db + [A ∧ b]`. -/
theorem smoothExteriorCovDeriv_adTensorialOneFormsEquivSection [FiniteDimensional ℝ EB]
    [IB.Boundaryless] [T2Space B] [IG.Boundaryless]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection b) =
      (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
        (adCovariantExtDeriv hβ hA b)).toContMDiffSection := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [CovariantDerivative.smoothExteriorCovDeriv_apply,
    degreeOneEquiv_symm_adTensorialOneFormsEquivSection,
    exteriorCovDerivOne_adTensorialFormsEquivAdjointBundleForms hβ hA, toContMDiffSection_apply]

/-- The section of a tensorial one-form `b` is closed for the connection which `A` induces on
`ad(P)` exactly when `d_A b = 0`. -/
theorem smoothExteriorCovDeriv_adTensorialOneFormsEquivSection_eq_zero_iff
    [FiniteDimensional ℝ EB] [IB.Boundaryless] [T2Space B] [IG.Boundaryless]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (b : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection b) = 0 ↔ adCovariantExtDeriv hβ hA b = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  rw [smoothExteriorCovDeriv_adTensorialOneFormsEquivSection hβ hA,
    ← toContMDiffSectionEquiv_apply]
  exact (LinearEquiv.map_eq_zero_iff _).trans (LinearEquiv.map_eq_zero_iff _)

section Curvature

-- The norm on the model fibre `Hom(Hom(E, F), Hom(Hom(E, F), Λ² E* ⊗ F))` of quadratic terms, and
-- the continuity of addition needed for the module structure on such fibrewise bilinear maps.
attribute [local instance] SmoothBundleForm.normedAddCommGroupOneFormToTwoForm
  SmoothBundleForm.normedSpaceOneFormToTwoForm SmoothBundleForm.continuousAddContinuousLinearMap

/-- **The curvature of `A + η` relative to that of `A`**: `d_A η + ½ [η ∧ η] = F_{A + η} - F_A`, as
smooth `ad(P)`-valued two-forms on the base. -/
theorem smoothExteriorCovDeriv_add_wedgeOneSection_eq [FiniteDimensional ℝ EB] [IB.Boundaryless]
    [T2Space B] [IG.Boundaryless]
    [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) IB]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (η : adTensorialForms G P IB IG 1) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
    (covariantDerivative (F := AdjointModule IG G) A).smoothExteriorCovDeriv
        (adTensorialOneFormsEquivSection η) +
      ((wedgeOneSection ((2⁻¹ : ℝ) • AdjointBundle.lieSection IG G P IB)).clmApply
        (adTensorialOneFormsEquivSection η)).clmApply (adTensorialOneFormsEquivSection η) =
    (adTensorialFormsEquivAdjointBundleForms G P IB IG 2 (adCurvature hβ
      (hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)))).toContMDiffSection -
        (adTensorialFormsEquivAdjointBundleForms G P IB IG 2
          (adCurvature hβ hA)).toContMDiffSection := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hA ⊤
  refine eq_sub_of_add_eq' (ContMDiffSection.ext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = ![u, v] :=
    ⟨w 0, w 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply,
    toContMDiffSection_apply, CovariantDerivative.smoothExteriorCovDeriv_apply,
    degreeOneEquiv_symm_adTensorialOneFormsEquivSection]
  refine .trans ?_
    (adTensorialFormsEquivAdjointBundleForms_adCurvature_add_apply hβ hA η x u v).symm
  rw [add_assoc]
  simp [smul_sub, adTensorialOneFormsEquivSection_apply_apply]

end Curvature

end TauCeti.AssociatedBundle
