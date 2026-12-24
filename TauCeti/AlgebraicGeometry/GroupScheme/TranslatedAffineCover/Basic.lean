/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Separated
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.Pullback.Over
public import TauCeti.AlgebraicGeometry.RationalPoint.Finite.Fiber
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.Topology.JacobsonSpace

/-!
# Affine covers from finite families of translates

A chart `i : C ⟶ G` and a universally closed parameter map `p : C ⟶ T` define an open
in `G × T`. At a point of `G × T`, this open requires the entire fibre of
`id_G × p : G × C ⟶ G × T` to map into `U` under multiplication induced by `i`.
For a group scheme `G` and a flat chart `C` over the base, this multiplication map is flat.

Over an algebraically closed field, the restriction at a rational parameter is the infimum
of the translates when the group and the rational fibre are locally of finite type.
If the parameter map is universally closed, locally quasi-finite and surjective and
`U` is affine, each restriction is affine when `G` is locally of finite type over the field.
If both `G` and `T` are locally of finite type over the field and the parameter morphism is
universally closed and locally quasi-finite, the restrictions cover `G` when the chart has
irreducible source and dense image and `U` is nonempty.

## References

* J. S. Milne, *Abelian Varieties*, Chapter I, §6, Theorem 6.4, for affine translates in
  the projectivity argument.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open AlgebraicGeometry
open scoped Topology

universe u

namespace TauCeti.GroupScheme

/-- Multiplication by the points of a flat parameter scheme in a group scheme is flat. -/
instance flat_whiskerLeft_comp_mul {S : Scheme.{u}} (G : Over S) {C : Over S}
    [GrpObj G] (i : C ⟶ G) [Flat C.hom] : Flat ((G ◁ i) ≫ μ[G]).left := by
  rw [← rightTranslationProd_hom_fst_eq_whiskerLeft_mul, Over.comp_left, Over.fst_left]
  have : IsIso (rightTranslationProd i).hom.left := (Over.forget _).map_isIso _
  infer_instance

variable {S : Scheme.{u}} (G : Over S) {C T : Over S}

/-- The open of points of `G × T` whose entire fibre under `id_G × p` maps into `U`
under the multiplication map induced by `i`. -/
def translatedFiberSubsetOpen [MonObj G] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] (U : G.left.Opens) : (G ⊗ T).left.Opens :=
  (G ◁ p).left.fiberSubsetOpen (((G ◁ i) ≫ μ[G]).left ⁻¹ᵁ U)

/-- The translated open is the fibre-containment locus for the preimage under multiplication. -/
theorem translatedFiberSubsetOpen_def [MonObj G] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] (U : G.left.Opens) :
    translatedFiberSubsetOpen G i p U =
      (G ◁ p).left.fiberSubsetOpen (((G ◁ i) ≫ μ[G]).left ⁻¹ᵁ U) :=
  (rfl)

/-- The translated open excludes the image under `id_G × p` of the points where multiplication
induced by `i` lands outside `U`. -/
@[simp]
theorem coe_translatedFiberSubsetOpen [MonObj G] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] (U : G.left.Opens) :
    (translatedFiberSubsetOpen G i p U : Set (G ⊗ T).left) =
      ((G ◁ p).left '' (((G ◁ i) ≫ μ[G]).left ⁻¹' (U : Set G.left))ᶜ)ᶜ := by
  rw [translatedFiberSubsetOpen_def, Scheme.Hom.coe_fiberSubsetOpen, Scheme.Hom.coe_preimage]

/-- Membership means that the entire fibre of `id_G × p` over the given point maps into
`U` under multiplication induced by `i`. -/
@[simp]
theorem mem_translatedFiberSubsetOpen_iff [MonObj G] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] (U : G.left.Opens) (x : (G ⊗ T).left) :
    x ∈ translatedFiberSubsetOpen G i p U ↔
      ∀ y : (G ⊗ C).left, (G ◁ p).left y = x → ((G ◁ i) ≫ μ[G]).left y ∈ U := by
  simp only [translatedFiberSubsetOpen_def, Scheme.Hom.mem_fiberSubsetOpen, Scheme.Hom.mem_preimage]

/-- Restriction along the section `a` is the fibre-containment open of `p` for the preimage of
`U` under `i` followed by left translation by `a`. -/
theorem preimage_translatedFiberSubsetOpen_along_section [GrpObj G] (i : C ⟶ G)
    (p : C ⟶ T) [UniversallyClosed p.left] (U : G.left.Opens) (a : 𝟙_ (Over S) ⟶ G) :
    (lift (toUnit T ≫ a) (𝟙 T)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U =
      p.left.fiberSubsetOpen ((i ≫ (TauCeti.leftTranslation a).hom).left ⁻¹ᵁ U) := by
  let bC : C ⟶ G ⊗ C := lift (toUnit C ≫ a) (𝟙 C)
  let bT : T ⟶ G ⊗ T := lift (toUnit T ≫ a) (𝟙 T)
  have hbC : bC.left ≫ pullback.snd G.hom C.hom = 𝟙 C.left := by
    rw [← Over.snd_left, ← Over.comp_left]
    simp [bC]
  have hbT : bT.left ≫ pullback.snd G.hom T.hom = 𝟙 T.left := by
    rw [← Over.snd_left, ← Over.comp_left]
    simp [bT]
  have hp : bC ≫ (G ◁ p) = p ≫ bT := by
    dsimp only [bC, bT]
    rw [lift_whiskerLeft, comp_lift]
    simp
  have h : IsPullback bC.left p.left (G ◁ p).left bT.left := by
    apply IsPullback.of_right _ (congrArg CommaMorphism.left hp)
      (Over.isPullback_whiskerLeft G p)
    rw [hbC, hbT]
    exact IsPullback.of_id_fst
  have hm : bC ≫ ((G ◁ i) ≫ μ[G]) = i ≫ (TauCeti.leftTranslation a).hom := by
    dsimp only [bC]
    rw [lift_whiskerLeft_assoc, TauCeti.comp_leftTranslation_hom, Hom.mul_def]
    simp
  rw [translatedFiberSubsetOpen_def,
    Scheme.Hom.preimage_fiberSubsetOpen _ _ h, ← Scheme.Hom.comp_preimage, ← Over.comp_left, hm]

section AlgClosed

variable {k : Type u} [Field k] {G C T : Over (Spec (.of k))}

local notation "pt" => IsLocalRing.closedPoint k

variable [GrpObj G]

private theorem mem_preimage_translatedFiberSubsetOpen_iff_mem_fiberSubsetOpen
    (i : C ⟶ G) (p : C ⟶ T) [UniversallyClosed p.left] (U : G.left.Opens)
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) :
    a.left pt ∈ (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U ↔
      q.left pt ∈ p.left.fiberSubsetOpen ((i ≫ (TauCeti.leftTranslation a).hom).left ⁻¹ᵁ U) := by
  rw [Scheme.Hom.mem_preimage, a.point_lift_const_right_apply q,
    ← a.point_lift_const_left_apply q, ← Scheme.Hom.mem_preimage,
    preimage_translatedFiberSubsetOpen_along_section]

variable [IsAlgClosed k]

/-- At a pair of rational points `(a, q)`, membership tests the translates of `a` by every
rational lift of `q`. -/
theorem mem_translatedFiberSubsetOpen_iff_forall_rationalPoint
    (i : C ⟶ G) (p : C ⟶ T) [UniversallyClosed p.left] (U : G.left.Opens)
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ G) (q : 𝟙_ (Over (Spec (.of k))) ⟶ T)
    [LocallyOfFiniteType (pullback.snd p.left q.left)] :
    (lift a q).left pt ∈ translatedFiberSubsetOpen G i p U ↔
      ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ C, c ≫ p = q →
        (mulRight (c ≫ i)).hom.left (a.left pt) ∈ U := by
  have heval (c : 𝟙_ (Over (Spec (.of k))) ⟶ C) :
      (i ≫ (TauCeti.leftTranslation a).hom).left (c.left pt) =
        (mulRight (c ≫ i)).hom.left (a.left pt) := by
    rw [← Over.Hom.point_comp_apply, ← Category.assoc, Over.Hom.point_comp_apply]
    exact Over.Hom.leftTranslation_apply_point a (c ≫ i)
  rw [← a.point_lift_const_right_apply q, ← Scheme.Hom.mem_preimage,
    mem_preimage_translatedFiberSubsetOpen_iff_mem_fiberSubsetOpen,
    p.mem_fiberSubsetOpen_iff_forall_rationalPoint]
  simp only [Scheme.Hom.mem_preimage, heval]

/-- At a closed group point, the translated open over a rational parameter tests every rational
lift of that parameter. -/
theorem mem_preimage_translatedFiberSubsetOpen_iff
    [LocallyOfFiniteType G.hom] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] (U : G.left.Opens)
    (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) [LocallyOfFiniteType (pullback.snd p.left q.left)]
    {x : G.left} (hx : IsClosed {x}) :
    x ∈ (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U ↔
      ∀ c : 𝟙_ (Over (Spec (.of k))) ⟶ C, c ≫ p = q → (mulRight (c ≫ i)).hom.left x ∈ U := by
  let a := RationalPoint.pointOfClosedPoint x hx
  have hpoint : a.left pt = x := RationalPoint.pointOfClosedPoint_apply x hx _
  simpa only [Scheme.Hom.mem_preimage, ← a.point_lift_const_right_apply q, hpoint] using
    mem_translatedFiberSubsetOpen_iff_forall_rationalPoint i p U a q

/-- Over an algebraically closed field, restriction at a rational parameter is the infimum
of the translates of `U` indexed by its rational lifts when the group and the rational
fibre are locally of finite type. -/
theorem preimage_translatedFiberSubsetOpen_eq_iInf
    [LocallyOfFiniteType G.hom] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] (U : G.left.Opens)
    (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) [LocallyOfFiniteType (pullback.snd p.left q.left)] :
    (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U =
      ⨅ c : {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q},
        (mulRight (c.val ≫ i)).hom.left ⁻¹ᵁ U := by
  let : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  let W := (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U
  let V (c : {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q}) :=
    (mulRight (c.val ≫ i)).hom.left ⁻¹ᵁ U
  have hmem (x : G.left) (hx : IsClosed {x}) : x ∈ W ↔ ∀ c, x ∈ V c := by
    simpa only [W, V, Subtype.forall, Scheme.Hom.mem_preimage] using
      mem_preimage_translatedFiberSubsetOpen_iff i p U q hx
  exact le_antisymm
    (le_iInf fun c ↦ TopologicalSpace.Opens.le_of_forall_closedPoints
      fun x hx hxW ↦ (hmem x hx).mp hxW c)
    (TopologicalSpace.Opens.le_of_forall_closedPoints
      fun x hx hxInf ↦ (hmem x hx).mpr fun c ↦ iInf_le V c hxInf)

/-- For a universally closed, locally quasi-finite and surjective parameter morphism over
an algebraically closed field, the translated open at a rational parameter is affine
whenever the original open is affine and the group is locally of finite type. -/
theorem isAffineOpen_preimage_translatedFiberSubsetOpen
    [LocallyOfFiniteType G.hom] (i : C ⟶ G) (p : C ⟶ T)
    [UniversallyClosed p.left] [LocallyQuasiFinite p.left] [Surjective p.left]
    {U : G.left.Opens} (hU : IsAffineOpen U) (q : 𝟙_ (Over (Spec (.of k))) ⟶ T) :
    IsAffineOpen ((lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U) := by
  have := p.left.isFinite_pullback_snd_of_field q.left
  have hq : q.left pt ∈ p.left '' (Set.univ : Set C.left) := by
    rw [Set.image_univ, Set.range_eq_univ.mpr p.left.surjective]
    trivial
  obtain ⟨c, hc, -⟩ := p.exists_point_comp_eq_of_mem_image isClosed_univ.isLocallyClosed q hq
  let : Nonempty {c : 𝟙_ (Over (Spec (.of k))) ⟶ C // c ≫ p = q} := ⟨⟨c, hc⟩⟩
  have := Scheme.IsSeparated.of_isSeparated G.hom
  rw [preimage_translatedFiberSubsetOpen_eq_iInf]
  apply IsAffineOpen.iInf
  intro c
  have : IsIso (mulRight (c.val ≫ i)).hom.left :=
    (Over.forget (Spec (.of k))).map_isIso (mulRight (c.val ≫ i)).hom
  exact hU.preimage _

/-- For group and parameter schemes locally of finite type over an algebraically closed field
and a universally closed locally quasi-finite parameter morphism, the rational
restrictions cover the group if the chart has irreducible source and dense image and the
original open is nonempty. -/
theorem iSup_preimage_translatedFiberSubsetOpen_eq_top
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType T.hom]
    [IrreducibleSpace C.left] (i : C ⟶ G) [IsDominant i.left] (p : C ⟶ T)
    [UniversallyClosed p.left] [LocallyQuasiFinite p.left]
    (U : G.left.Opens) (hU : (U : Set G.left).Nonempty) :
    (⨆ q : 𝟙_ (Over (Spec (.of k))) ⟶ T,
      (lift (𝟙 G) (toUnit G ≫ q)).left ⁻¹ᵁ translatedFiberSubsetOpen G i p U) = ⊤ := by
  let : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  let : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  refine TopologicalSpace.Opens.ext_of_forall_closedPoints fun x hx ↦ ?_
  simp only [TopologicalSpace.Opens.mem_top, iff_true, TopologicalSpace.Opens.mem_iSup]
  let a := RationalPoint.pointOfClosedPoint x hx
  let V := (i ≫ (TauCeti.leftTranslation a).hom).left ⁻¹ᵁ U
  have : IsIso (TauCeti.leftTranslation a).hom.left := (Over.forget _).map_isIso _
  have : IsDominant (i ≫ (TauCeti.leftTranslation a).hom).left := by
    rw [Over.comp_left]
    infer_instance
  have hV : (V : Set C.left).Nonempty := by
    obtain ⟨z, hz⟩ :=
      (isDominant_iff _).mp (inferInstance : IsDominant (i ≫ (TauCeti.leftTranslation a).hom).left)
        |>.exists_mem_open U.isOpen hU
    refine ⟨z, ?_⟩
    simpa only [V, SetLike.mem_coe, Scheme.Hom.mem_preimage] using hz
  obtain ⟨t, ht, htc⟩ := nonempty_inter_closedPoints
    (Z := (p.left.fiberSubsetOpen V : Set T.left))
    ⟨_, p.left.apply_genericPoint_mem_fiberSubsetOpen V hV⟩
    (p.left.fiberSubsetOpen V).isOpen.isLocallyClosed
  rw [mem_closedPoints_iff] at htc
  let q := RationalPoint.pointOfClosedPoint t htc
  have hpoint : q.left pt = t := RationalPoint.pointOfClosedPoint_apply t htc pt
  have hq : q.left pt ∈ p.left.fiberSubsetOpen V := by
    simpa only [hpoint, SetLike.mem_coe] using ht
  have ha : a.left pt = x := RationalPoint.pointOfClosedPoint_apply x hx pt
  exact ⟨q, ha ▸ (mem_preimage_translatedFiberSubsetOpen_iff_mem_fiberSubsetOpen i p U a q).2 hq⟩

end AlgClosed

end TauCeti.GroupScheme
