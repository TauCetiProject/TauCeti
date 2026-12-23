/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Sections of the Atiyah bundle and invariant vector fields

Let `π : P → B` be a smooth principal bundle with structure group `G`. A smooth vector field `X` on
the total space of `P` is **invariant** if `d(R_g) (X x) = X (x · g)` for all `g` and `x`. This file
identifies the invariant vector fields with the smooth sections of the Atiyah bundle `TP ⧸ G`: the
section `s` of `X` is determined by `s (π x) = [X x]`.

## Main definitions

* `TauCeti.AtiyahBundle.invariantVectorFields`: the real vector space of smooth invariant vector
  fields on the total space of `P`.
* `TauCeti.AtiyahBundle.invariantVectorFieldsEquiv`: its linear isomorphism with the space of smooth
  sections of the Atiyah bundle.

## Main results

* `TauCeti.AtiyahBundle.invariantVectorFieldsEquiv_apply_proj` and
  `TauCeti.AtiyahBundle.invariantVectorFieldsEquiv_symm_apply`: the values of the section of a field
  and of the field of a section.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18(1)–(2), pp. 98–99 (the tangent and vertical bundles of a principal bundle, from
  which the Atiyah sequence is obtained by passing to the quotient by `G`).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj fiberCoord)
open TauCeti.PrincipalBundle

namespace TauCeti.AtiyahBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]

/-! ### Invariant vector fields -/

variable (IB IG G P) in
/-- The space of smooth vector fields on the total space of `P` which are **invariant** under the
right action, `d(R_g) (X x) = X (x · g)`. -/
def invariantVectorFields :
    Submodule ℝ Cₛ^∞⟮IB.prod IG; EB × EG,
      (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _)⟯ where
  carrier := {X | ∀ (g : G) (x : ManifoldTotalSpace G P),
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (X x) = X (op g • x)}
  zero_mem' g x := map_zero _
  add_mem' {X Y} hX hY g x := by
    rw [ContMDiffSection.coe_add, Pi.add_apply, map_add, hX, hY, Pi.add_apply]
  smul_mem' c X hX g x := by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, hX, Pi.smul_apply]

omit [PrincipalBundle G P] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] in
/-- A vector field is invariant when the derivative of the action of every `g` carries its value at
`x` to its value at `x · g`. -/
theorem mem_invariantVectorFields
    {X : Cₛ^∞⟮IB.prod IG; EB × EG,
      (TangentSpace (IB.prod IG) : ManifoldTotalSpace G P → Type _)⟯} :
    X ∈ invariantVectorFields IB IG G P ↔ ∀ (g : G) (x : ManifoldTotalSpace G P),
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (X x) = X (op g • x) :=
  Iff.rfl

/-! ### From sections to invariant vector fields -/

/-- The field `x ↦ [·]⁻¹ (s (π x))` of a section `s` is invariant. -/
theorem mfderiv_op_smul_mk_symm (s : ∀ b, AtiyahBundle IB IG G P b) (g : G)
    (x : ManifoldTotalSpace G P) :
    mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x ((mk IB IG x).symm (s (proj G P x))) =
      (mk IB IG (op g • x)).symm (s (proj G P (op g • x))) := by
  have h := quotientMk_smul (IB := IB) (IG := IG) (G := G) (P := P) (op g)
    ⟨x, (mk IB IG x).symm (s (proj G P x))⟩
  rw [TangentBundle.smul_mk, quotientMk_mk, quotientMk_mk,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact (ContinuousLinearEquiv.eq_symm_apply _).2 (TotalSpace.mk_inj.1 (h.trans
    (congrArg (fun b ↦ TotalSpace.mk' (EB × AdjointModule IG G) b (s b))
      (ManifoldTotalSpace.proj_smul (op g) x).symm)))

/-- The field `x ↦ [·]⁻¹ (s (π x))` of a smooth section `s` is smooth. -/
theorem contMDiff_mk_symm {s : ∀ b, AtiyahBundle IB IG G P b}
    (hs : ContMDiff IB (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      fun b ↦ TotalSpace.mk' (EB × AdjointModule IG G) b (s b)) :
    ContMDiff (IB.prod IG) (IB.prod IG).tangent ∞
      (fun x : ManifoldTotalSpace G P ↦
        (⟨x, (mk IB IG x).symm (s (proj G P x))⟩ :
          TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) := by
  intro x₀
  set b := proj G P x₀
  set e := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  have hbP : b ∈ (trivializationAt G P b).baseSet := mem_baseSet_trivializationAt G P b
  have hπ := ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG
  -- Near `x₀` the field is the lift of the coordinates of `s` along the preferred section `σ` at
  -- `b`, translated by the fibre coordinate.
  have hact : ContMDiff (IG.prod (IB.prod IG).tangent) (IB.prod IG).tangent ∞
      (fun q : G × TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) ↦
        tangentMap (IB.prod IG) (IB.prod IG) (fun y ↦ op q.1 • y) q.2) :=
    ContMDiff.contMDiff_tangentMap_family (f := fun (g : G) (y : ManifoldTotalSpace G P) ↦ op g • y)
      (m := ∞) ((contMDiff_op_smul (n := ∞)).comp (contMDiff_snd.prodMk contMDiff_fst)) (by simp)
  have hc : ContMDiffAt (IB.prod IG) 𝓘(ℝ, EB × AdjointModule IG G) ∞
      (fun x : ManifoldTotalSpace G P ↦ (e ⟨proj G P x, s (proj G P x)⟩).2) x₀ :=
    ContMDiffAt.comp (g := fun y ↦ (e ⟨y, s y⟩).2) x₀
      ((Bundle.contMDiffAt_section_iff b).1 (hs b)) (hπ x₀)
  have hlift : ContMDiffAt (IB.prod IG) (IB.prod IG).tangent ∞
      (fun x : ManifoldTotalSpace G P ↦
        (⟨preferredSection G P b (proj G P x), invariantLift IB IG G P b (proj G P x)
          (e ⟨proj G P x, s (proj G P x)⟩).2⟩ :
            TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) x₀ :=
    (contMDiffAt_invariantLift hbP (mem_chart_source HB b) _).comp x₀ ((hπ x₀).prodMk hc)
  refine (hact.contMDiffAt.comp x₀ ((ManifoldTotalSpace.contMDiffAt_fiberCoord
    (b₀ := b) hbP).prodMk hlift)).congr_of_eventuallyEq ?_
  filter_upwards [(hπ.continuous.continuousAt (x := x₀)).preimage_mem_nhds
    (((trivializationAt G P b).open_baseSet.inter (chartAt HB b).open_source).mem_nhds
      ⟨hbP, mem_chart_source HB b⟩)] with x hx
  refine eq_of_quotientMk_eq (op_fiberCoord_smul_preferredSection hx.1).symm ?_
  rw [quotientMk_mk, ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply,
    ← TangentBundle.smul_eq_tangentMap, quotientMk_smul, quotientMk_invariantLift hx.1 hx.2]
  exact (e.symm_apply_mk_proj (x := ⟨proj G P x, s (proj G P x)⟩) (e.mem_source.2 (by
    rw [baseSet_trivializationAt]
    exact hx))).symm

/-! ### From invariant vector fields to sections -/

/-- The section of the Atiyah bundle induced by a vector field on the total space of `P`: its value
at `b` is the class of the value of the field at the point of the preferred section over `b`. For
an invariant field `X` it satisfies `[X x] = s (π x)` at every point `x`
(`TauCeti.AtiyahBundle.sectionOfField_proj`). -/
private def sectionOfField (X : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x) (b : B) :
    AtiyahBundle IB IG G P b :=
  -- The fibre is a type synonym of the model fibre of the preferred chart at `b`.
  invariantCoord IB IG b (preferredSection G P b b) (X (preferredSection G P b b))

/-- The section of an invariant vector field `X` takes the value `[X x]` at `π x`. -/
private theorem sectionOfField_proj
    {X : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x}
    (hX : ∀ (g : G) (x : ManifoldTotalSpace G P),
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (X x) = X (op g • x))
    (x : ManifoldTotalSpace G P) :
    sectionOfField X (proj G P x) = mk IB IG x (X x) := by
  set b := proj G P x
  have hbP : b ∈ (trivializationAt G P b).baseSet := mem_baseSet_trivializationAt G P b
  have hs : proj G P (preferredSection G P b b) ∈ (trivializationAt G P b).baseSet := by
    rwa [proj_preferredSection hbP]
  suffices key : ∀ z, op (fiberCoord G P b x) • preferredSection G P b b = z →
      sectionOfField X b = invariantCoord IB IG b z (X z) from
    (key x (op_fiberCoord_smul_preferredSection hbP)).trans (mk_def x (X x)).symm
  rintro _ rfl
  rw [← hX, invariantCoord_mfderiv_op_smul hs, sectionOfField]

/-- The section of a smooth invariant vector field is smooth. -/
private theorem contMDiff_sectionOfField
    {X : ∀ x : ManifoldTotalSpace G P, TangentSpace (IB.prod IG) x}
    (hX : ∀ (g : G) (x : ManifoldTotalSpace G P),
      mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x (X x) = X (op g • x))
    (hXs : ContMDiff (IB.prod IG) (IB.prod IG).tangent ∞
      (fun x ↦ (⟨x, X x⟩ : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (fun b ↦ TotalSpace.mk' (EB × AdjointModule IG G) b (sectionOfField X b)) := by
  refine (ManifoldTotalSpace.contMDiff_comp_proj_iff (F := G) (E := P) (IF := IG)).1
    (((contMDiff_quotientMk IB IG G P).comp hXs).congr fun x ↦ ?_)
  rw [Function.comp_apply, quotientMk_mk, ← sectionOfField_proj hX]

/-! ### The equivalence -/

variable (IB IG G P) in
/-- **Smooth sections of the Atiyah bundle are the invariant vector fields** on the total space of
the principal bundle. The section `s` of an invariant field `X` is characterized by
`s (π x) = [X x]` (`TauCeti.AtiyahBundle.invariantVectorFieldsEquiv_apply_proj`). -/
def invariantVectorFieldsEquiv :
    invariantVectorFields IB IG G P ≃ₗ[ℝ]
      Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ where
  toFun X := ⟨sectionOfField X.val, contMDiff_sectionOfField X.property X.val.contMDiff⟩
  invFun s := ⟨⟨fun x ↦ (mk IB IG x).symm (s (proj G P x)), contMDiff_mk_symm s.contMDiff⟩,
    mfderiv_op_smul_mk_symm s⟩
  map_add' X Y := ContMDiffSection.ext fun b ↦ by
    obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    refine (sectionOfField_proj (X + Y).property x).trans ?_
    simp only [Submodule.coe_add, ContMDiffSection.coe_add, ContMDiffSection.coeFn_mk,
      Pi.add_apply, map_add, sectionOfField_proj X.property, sectionOfField_proj Y.property]
  map_smul' c X := ContMDiffSection.ext fun b ↦ by
    obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    refine (sectionOfField_proj (c • X).property x).trans ?_
    simp only [Submodule.coe_smul, ContMDiffSection.coe_smul, ContMDiffSection.coeFn_mk,
      Pi.smul_apply, map_smul, sectionOfField_proj X.property, RingHom.id_apply]
  left_inv X := Subtype.ext (ContMDiffSection.ext fun x ↦
    (mk IB IG x).symm_apply_eq.2 (sectionOfField_proj X.property x))
  right_inv s := ContMDiffSection.ext fun b ↦ by
    obtain ⟨x, rfl⟩ := ManifoldTotalSpace.proj_surjective G P b
    exact (sectionOfField_proj (mfderiv_op_smul_mk_symm s) x).trans
      ((mk IB IG x).apply_symm_apply _)

/-- The section of an invariant vector field `X` takes the value `[X x]` at `π x`. -/
@[simp]
theorem invariantVectorFieldsEquiv_apply_proj (X : invariantVectorFields IB IG G P)
    (x : ManifoldTotalSpace G P) :
    invariantVectorFieldsEquiv IB IG G P X (proj G P x) = mk IB IG x (X.val x) :=
  sectionOfField_proj X.property x

/-- The invariant vector field of a section `s` takes at `x` the value whose class is `s (π x)`. -/
@[simp]
theorem invariantVectorFieldsEquiv_symm_apply
    (s : Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯)
    (x : ManifoldTotalSpace G P) :
    ((invariantVectorFieldsEquiv IB IG G P).symm s).val x = (mk IB IG x).symm (s (proj G P x)) :=
  (rfl)

end TauCeti.AtiyahBundle
