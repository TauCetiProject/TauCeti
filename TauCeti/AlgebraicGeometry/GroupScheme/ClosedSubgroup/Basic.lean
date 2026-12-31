/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import TauCeti.CategoryTheory.Monoidal.Grp.Over
import TauCeti.CategoryTheory.Monoidal.Mon
import TauCeti.CategoryTheory.Subobject.FactorThru

/-!
# Closed subgroup schemes

This file defines closed subgroup schemes of a group scheme over an arbitrary base scheme. A
closed subgroup scheme is a categorical subobject whose representative arrow is a closed
immersion on underlying schemes. Pulling the closed-immersion property back through the two
forgetful functors makes the condition independent of the chosen representative. A closed subgroup
scheme of a commutative group scheme is commutative, and one of a proper group scheme is proper.

Neither the base nor the group scheme is required to be affine. Affineness enters only in
specialized constructions that import this generic API.

## Main declarations

* `TauCeti.closedSubgroupMorphismProperty`: the closed-immersion property for morphisms of group
  schemes.
* `TauCeti.ClosedSubgroupScheme`: closed subgroup subobjects of a group scheme.
* `TauCeti.ClosedSubgroupScheme.mk`: the closed subgroup represented by a closed immersion.
* `TauCeti.ClosedSubgroupScheme.mkIso`: the canonical isomorphism of that closed subgroup with the
  source of the immersion.
* `TauCeti.ClosedSubgroupScheme.mapIso`: transport of closed subgroups along an isomorphism of
  ambient group schemes, compatible with composition of isomorphisms
  (`TauCeti.ClosedSubgroupScheme.mapIso_trans`).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open AlgebraicGeometry

/-- The property of a morphism of group schemes that its underlying scheme morphism is a closed
immersion. Pulling the property back along the two forgetful functors makes its invariance under
isomorphisms available from the generic morphism-property API. -/
def closedSubgroupMorphismProperty (X : Scheme.{u}) :
    MorphismProperty (Grp (Over X)) :=
  MorphismProperty.inverseImage (@IsClosedImmersion) (Grp.forget _ ⋙ Over.forget _)

/-- The underlying closed-immersion property is invariant under isomorphisms of group schemes. -/
instance closedSubgroupMorphismProperty_respectsIso (X : Scheme.{u}) :
    (closedSubgroupMorphismProperty X).RespectsIso := by
  unfold closedSubgroupMorphismProperty
  exact MorphismProperty.RespectsIso.inverseImage (@IsClosedImmersion)
    (Grp.forget _ ⋙ Over.forget _)

/-- A morphism has `closedSubgroupMorphismProperty` exactly when its underlying scheme morphism is
a closed immersion. -/
@[simp]
lemma closedSubgroupMorphismProperty_iff (X : Scheme.{u})
    {G K : Grp (Over X)} (f : G ⟶ K) :
    closedSubgroupMorphismProperty X f ↔ IsClosedImmersion f.hom.hom.left := by
  rfl

/-- A closed subgroup scheme of `G` is a categorical subobject represented by a closed immersion
on underlying schemes. The use of `Subobject` identifies presentations isomorphic over `G`. -/
abbrev ClosedSubgroupScheme {X : Scheme.{u}} (G : Grp (Over X)) : Type _ :=
  {P : Subobject G // closedSubgroupMorphismProperty X P.arrow}

namespace ClosedSubgroupScheme

variable {X : Scheme.{u}} {G : Grp (Over X)}

/-- The representative arrow of a closed subgroup scheme is a closed immersion on underlying
schemes. -/
instance isClosedImmersion_arrow (P : ClosedSubgroupScheme G) :
    IsClosedImmersion P.val.arrow.hom.hom.left :=
  (closedSubgroupMorphismProperty_iff X P.val.arrow).1 P.property

/-- A closed subgroup scheme of a commutative group scheme is commutative. -/
instance isCommMonObj (P : ClosedSubgroupScheme G) [IsCommMonObj G.X] :
    IsCommMonObj (P.val : Grp (Over X)).X :=
  have : Mono P.val.arrow.hom.hom := Over.mono_of_mono_left _
  isCommMonObj_of_mono P.val.arrow.hom.hom

/-- A closed subgroup scheme of a proper group scheme is proper over the base. -/
instance isProper_hom (P : ClosedSubgroupScheme G) [IsProper G.X.hom] :
    IsProper (P.val : Grp (Over X)).X.hom := by
  rw [← Over.w P.val.arrow.hom.hom]
  infer_instance

/-- Construct a closed subgroup scheme from a morphism whose underlying scheme morphism is a
closed immersion. -/
noncomputable def mk {K : Grp (Over X)} (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] : ClosedSubgroupScheme G :=
  ⟨Subobject.mk i, by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk i,
      (closedSubgroupMorphismProperty X).cancel_left_of_respectsIso]
    exact (closedSubgroupMorphismProperty_iff X i).2 inferInstance⟩

/-- The subobject underlying a closed subgroup scheme constructed from an explicit arrow is the
subobject represented by that arrow. -/
@[simp]
lemma coe_mk {K : Grp (Over X)} (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] :
    (mk i).val = Subobject.mk i := (rfl)

/-- The closed subgroup represented by a closed immersion is canonically isomorphic to the source
of that immersion. -/
noncomputable def mkIso {K : Grp (Over X)} (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] :
    ((mk i).val : Grp (Over X)) ≅ K :=
  eqToIso (congrArg (fun P : Subobject G => (P : Grp (Over X))) (coe_mk i)) ≪≫
    Subobject.underlyingIso i

/-- The canonical parametrization of a closed subgroup followed by its inclusion is the closed
immersion representing it. -/
@[simp]
lemma mkIso_inv_comp_arrow {K : Grp (Over X)} (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] :
    (mkIso i).inv ≫ (mk i).val.arrow = i := by
  have harrow :
      (eqToIso (congrArg (fun P : Subobject G => (P : Grp (Over X))) (coe_mk i))).inv ≫
          (mk i).val.arrow =
        (Subobject.mk i).arrow :=
    Subobject.arrow_congr (Subobject.mk i) (mk i).val (coe_mk i).symm
  rw [mkIso, Iso.trans_inv, Category.assoc, harrow, Subobject.underlyingIso_arrow]

/-- Transporting a subobject along an isomorphism of ambient group schemes preserves the
closed-immersion property of its representing arrow. -/
private lemma closedSubgroupMorphismProperty_map_arrow {H : Grp (Over X)} (e : G ≅ H)
    {P : Subobject G} (hP : closedSubgroupMorphismProperty X P.arrow) :
    closedSubgroupMorphismProperty X ((Subobject.map e.hom).obj P).arrow := by
  induction P using Subobject.ind with
  | _ f =>
    rw [← Subobject.underlyingIso_hom_comp_eq_mk f,
      (closedSubgroupMorphismProperty X).cancel_left_of_respectsIso] at hP
    rw [Subobject.map_mk, ← Subobject.underlyingIso_hom_comp_eq_mk (f ≫ e.hom),
      (closedSubgroupMorphismProperty X).cancel_left_of_respectsIso,
      (closedSubgroupMorphismProperty X).cancel_right_of_respectsIso]
    exact hP

/-- Closed subgroups are transported along an isomorphism of ambient group schemes by
postcomposing their representing arrows with the isomorphism. -/
noncomputable def mapIso {H : Grp (Over X)} (e : G ≅ H) :
    ClosedSubgroupScheme G ≃o ClosedSubgroupScheme H where
  toFun P := ⟨(Subobject.map e.hom).obj P.val,
    closedSubgroupMorphismProperty_map_arrow e P.property⟩
  invFun P := ⟨(Subobject.map e.inv).obj P.val,
    closedSubgroupMorphismProperty_map_arrow e.symm P.property⟩
  left_inv P := Subtype.ext ((Subobject.mapIsoToOrderIso e).symm_apply_apply P.val)
  right_inv P := Subtype.ext ((Subobject.mapIsoToOrderIso e).apply_symm_apply P.val)
  map_rel_iff' := (Subobject.mapIsoToOrderIso e).map_rel_iff

/-- The subobject underlying a transported closed subgroup is the transported subobject. -/
@[simp]
lemma coe_mapIso {H : Grp (Over X)} (e : G ≅ H) (P : ClosedSubgroupScheme G) :
    (mapIso e P).val = (Subobject.map e.hom).obj P.val := (rfl)

/-- Transporting closed subgroups along a composite of isomorphisms transports along each in
turn. -/
@[simp]
lemma mapIso_trans {H K : Grp (Over X)} (e : G ≅ H) (e' : H ≅ K) (P : ClosedSubgroupScheme G) :
    mapIso (e ≪≫ e') P = mapIso e' (mapIso e P) :=
  Subtype.ext (Subobject.map_comp e.hom e'.hom P.val)

/-- A map `g` factors uniquely through a closed subgroup transported along an isomorphism `e`
exactly when `g ≫ e.inv` factors uniquely through the original closed subgroup. -/
lemma existsUnique_comp_arrow_mapIso_iff {H Y : Grp (Over X)} (e : G ≅ H)
    (P : ClosedSubgroupScheme G) (g : Y ⟶ H) :
    (∃! f : Y ⟶ ((mapIso e P).val : Grp (Over X)), f ≫ (mapIso e P).val.arrow = g) ↔
      ∃! f : Y ⟶ (P.val : Grp (Over X)), f ≫ P.val.arrow = g ≫ e.inv := by
  rw [← Subobject.factors_iff_existsUnique, ← Subobject.factors_iff_existsUnique,
    coe_mapIso, ← Subobject.mapIsoToOrderIso_apply, Subobject.factors_mapIsoToOrderIso_iff]

/-- Postcomposing a closed immersion with an isomorphism of group schemes gives a closed
immersion. -/
instance isClosedImmersion_comp_iso_hom {H K : Grp (Over X)} (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] (e : G ≅ H) :
    IsClosedImmersion (i ≫ e.hom).hom.hom.left := by
  rw [← closedSubgroupMorphismProperty_iff,
    (closedSubgroupMorphismProperty X).cancel_right_of_respectsIso,
    closedSubgroupMorphismProperty_iff]
  infer_instance

/-- Transporting the closed subgroup represented by a closed immersion along an isomorphism gives
the closed subgroup represented by the composite. -/
@[simp]
lemma mapIso_mk {H K : Grp (Over X)} (e : G ≅ H) (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] :
    mapIso e (mk i) = mk (i ≫ e.hom) :=
  Subtype.ext (by
    rw [coe_mapIso, coe_mk, coe_mk, Subobject.map_mk])

/-- The subobject underlying a closed subgroup transported back along an isomorphism is the
subobject transported back along it. -/
@[simp]
lemma coe_mapIso_symm {H : Grp (Over X)} (e : G ≅ H) (P : ClosedSubgroupScheme H) :
    ((mapIso e).symm P).val = (Subobject.map e.inv).obj P.val := (rfl)

/-- Postcomposing a closed immersion with the inverse of an isomorphism of group schemes gives a
closed immersion. -/
instance isClosedImmersion_comp_iso_inv {H K : Grp (Over X)} (i : K ⟶ H)
    [IsClosedImmersion i.hom.hom.left] (e : G ≅ H) :
    IsClosedImmersion (i ≫ e.inv).hom.hom.left :=
  isClosedImmersion_comp_iso_hom i e.symm

/-- Transporting the closed subgroup represented by a closed immersion back along an isomorphism
gives the closed subgroup represented by the composite with the inverse. -/
@[simp]
lemma mapIso_symm_mk {H K : Grp (Over X)} (e : G ≅ H) (i : K ⟶ H)
    [IsClosedImmersion i.hom.hom.left] :
    (mapIso e).symm (mk i) = mk (i ≫ e.inv) :=
  Subtype.ext (by
    rw [coe_mapIso_symm, coe_mk, coe_mk, Subobject.map_mk])

end ClosedSubgroupScheme

end TauCeti
