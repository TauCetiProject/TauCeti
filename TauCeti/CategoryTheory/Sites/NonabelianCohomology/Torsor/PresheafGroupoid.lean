/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence

/-!
# Torsors of isomorphisms

Let `C` be a category. Families of structures `P` over the objects of `C`, for instance modules over
a ring `R`, regarded over all commutative `R`-algebras, come with presheaves of isomorphisms
`X ↦ Isom(P|_X, Q|_X)`, which can be composed and inverted. This file records such data as a
`TauCeti.CategoryTheory.PresheafGroupoid C ι`: a groupoid with a fixed type of objects `ι`, whose
morphisms form presheaves of sets on `C`.

Suppose that the presheaves of isomorphisms are sheaves for a topology `J`. If `Q` is `J`-locally
isomorphic to `P`, the sheaf `Isom(P, Q)` is a torsor under the sheaf of groups `Aut(P)`, where `g`
acts by `g • e = e ∘ g⁻¹`. In applications `Aut(P)` is given as the sheaf of points `G` of a group
scheme, so the torsor is constructed under any sheaf of groups `G` with an isomorphism
`α : G ≅ Aut(P)`.

The torsor determines `Q`: the morphisms from the torsor of `Q` to that of `Q'` are the global
sections of `Isom(Q, Q')`. For a morphism `f` of torsors, the isomorphisms `f(φ) ∘ φ⁻¹` from `Q` to
`Q'`, for the local isomorphisms `φ` from `P` to `Q`, do not depend on `φ` because `f` is
equivariant, so they glue to a global section which induces `f`.

## Main definitions

* `TauCeti.CategoryTheory.PresheafGroupoid C ι`: a groupoid with objects `ι` enriched in presheaves
  of sets on `C`. Its presheaves of isomorphisms are `𝓘.iso P Q`.
* `TauCeti.CategoryTheory.PresheafGroupoid.IsSheaf 𝓘 J`: the presheaves of isomorphisms are sheaves.
  The sheaves are then `isoSheaf P Q h𝓘` and, as a sheaf of groups, `autSheaf P h𝓘`.
* `TauCeti.CategoryTheory.PresheafGroupoid.IsLocallyIso 𝓘 J P Q`: the objects `P` and `Q` are
  locally isomorphic for `J`.
* `TauCeti.CategoryTheory.PresheafGroupoid.isoAutSheaf`: the isomorphism of a sheaf of groups with
  `Aut(P)` given by identifications of its sections with automorphisms of `P`.
* `TauCeti.CategoryTheory.PresheafGroupoid.isoTorsor α h`: the torsor of isomorphisms.

## Main results

* `TauCeti.CategoryTheory.PresheafGroupoid.IsLocallyIso.refl`, `.symm`, `.trans`: being locally
  isomorphic is an equivalence relation.
* `TauCeti.CategoryTheory.PresheafGroupoid.isoTorsorHomEquiv`: the morphisms between the torsors of
  `Q` and `Q'` are the global sections of `Isom(Q, Q')`.
* `TauCeti.CategoryTheory.PresheafGroupoid.mk_isoTorsor_eq_mk_isoTorsor_iff` and
  `TauCeti.CategoryTheory.PresheafGroupoid.mk_isoTorsor_eq_one_iff`: the class of the torsor
  determines `Q` up to isomorphism, and it is trivial exactly when `P` and `Q` are isomorphic.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, for the torsor of
  isomorphisms with a fixed object.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe w v u t

namespace TauCeti.CategoryTheory

/-- A groupoid with type of objects `ι` enriched in presheaves of sets on `C`. For two objects `P`
and `Q`, the sections of the presheaf `iso P Q` over `X` are the isomorphisms from `P` to `Q` over
`X`, and restriction is compatible with composition. -/
structure PresheafGroupoid (C : Type u) [Category.{v} C] (ι : Type t) where
  /-- The presheaf of isomorphisms from `P` to `Q`. -/
  iso (P Q : ι) : Cᵒᵖ ⥤ Type w
  /-- The identity of `P` over `X`. -/
  refl (P : ι) (X : Cᵒᵖ) : (iso P P).obj X
  /-- The inverse of an isomorphism over `X`. -/
  symm {P Q : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) : (iso Q P).obj X
  /-- The composite of two isomorphisms over `X`, the first one written first. -/
  trans {P Q T : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) (e' : (iso Q T).obj X) : (iso P T).obj X
  refl_trans {P Q : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) : trans (refl P X) e = e
  trans_refl {P Q : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) : trans e (refl Q X) = e
  trans_assoc {P Q T U : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) (e' : (iso Q T).obj X)
    (e'' : (iso T U).obj X) : trans (trans e e') e'' = trans e (trans e' e'')
  self_trans_symm {P Q : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) : trans e (symm e) = refl P X
  symm_trans_self {P Q : ι} {X : Cᵒᵖ} (e : (iso P Q).obj X) : trans (symm e) e = refl Q X
  /-- Restriction is compatible with composition. -/
  map_trans {P Q T : ι} {X Y : Cᵒᵖ} (f : X ⟶ Y) (e : (iso P Q).obj X) (e' : (iso Q T).obj X) :
    (iso P T).map f (trans e e') = trans ((iso P Q).map f e) ((iso Q T).map f e')

namespace PresheafGroupoid

attribute [simp] refl_trans trans_refl self_trans_symm symm_trans_self map_trans

variable {C : Type u} [Category.{v} C] {ι : Type t} (𝓘 : PresheafGroupoid.{w} C ι)
  {P Q Q' T : ι} {X Y : Cᵒᵖ}

@[simp]
theorem self_trans_symm_assoc (e : (𝓘.iso P Q).obj X) (e' : (𝓘.iso P T).obj X) :
    𝓘.trans e (𝓘.trans (𝓘.symm e) e') = e' := by
  rw [← 𝓘.trans_assoc, 𝓘.self_trans_symm, 𝓘.refl_trans]

@[simp]
theorem symm_trans_self_assoc (e : (𝓘.iso P Q).obj X) (e' : (𝓘.iso Q T).obj X) :
    𝓘.trans (𝓘.symm e) (𝓘.trans e e') = e' := by
  rw [← 𝓘.trans_assoc, 𝓘.symm_trans_self, 𝓘.refl_trans]

/-- An isomorphism whose composite with `e` is the identity is the inverse of `e`. -/
theorem eq_symm_of_trans_eq_refl {e : (𝓘.iso P Q).obj X} {e' : (𝓘.iso Q P).obj X}
    (h : 𝓘.trans e e' = 𝓘.refl P X) : e' = 𝓘.symm e := by
  rw [← 𝓘.symm_trans_self_assoc e e', h, 𝓘.trans_refl]

@[simp]
theorem symm_symm (e : (𝓘.iso P Q).obj X) : 𝓘.symm (𝓘.symm e) = e :=
  (𝓘.eq_symm_of_trans_eq_refl (𝓘.symm_trans_self e)).symm

@[simp]
theorem symm_refl (P : ι) (X : Cᵒᵖ) : 𝓘.symm (𝓘.refl P X) = 𝓘.refl P X :=
  (𝓘.eq_symm_of_trans_eq_refl (𝓘.refl_trans _)).symm

@[simp]
theorem symm_trans (e : (𝓘.iso P Q).obj X) (e' : (𝓘.iso Q T).obj X) :
    𝓘.symm (𝓘.trans e e') = 𝓘.trans (𝓘.symm e') (𝓘.symm e) :=
  (𝓘.eq_symm_of_trans_eq_refl (by simp [𝓘.trans_assoc])).symm

@[simp]
theorem map_refl (f : X ⟶ Y) (P : ι) : (𝓘.iso P P).map f (𝓘.refl P X) = 𝓘.refl P Y := by
  rw [← 𝓘.symm_trans_self_assoc ((𝓘.iso P P).map f (𝓘.refl P X))
    ((𝓘.iso P P).map f (𝓘.refl P X)), ← 𝓘.map_trans, 𝓘.refl_trans, 𝓘.symm_trans_self]

@[simp]
theorem map_symm (f : X ⟶ Y) (e : (𝓘.iso P Q).obj X) :
    (𝓘.iso Q P).map f (𝓘.symm e) = 𝓘.symm ((𝓘.iso P Q).map f e) :=
  𝓘.eq_symm_of_trans_eq_refl (by rw [← 𝓘.map_trans, 𝓘.self_trans_symm, 𝓘.map_refl])

/-- The automorphisms of `P` over `X` form a group, where `g * g'` is the composite `g ∘ g'`. -/
@[expose, implicit_reducible]
def autGroup (P : ι) (X : Cᵒᵖ) : Group ((𝓘.iso P P).obj X) where
  mul g g' := 𝓘.trans g' g
  one := 𝓘.refl P X
  inv := 𝓘.symm
  mul_assoc g g' g'' := (𝓘.trans_assoc g'' g' g).symm
  one_mul := 𝓘.trans_refl
  mul_one := 𝓘.refl_trans
  inv_mul_cancel := 𝓘.self_trans_symm

-- The body is exposed, and implicitly reducible, so that the sections of the presheaf, and those of
-- the sheaves below, are isomorphisms.
/-- The presheaf of groups of automorphisms of `P`. -/
@[expose, implicit_reducible]
def autPresheaf (P : ι) : Cᵒᵖ ⥤ GrpCat.{w} where
  obj X := letI := 𝓘.autGroup P X; .of ((𝓘.iso P P).obj X)
  map {X Y} f := letI := 𝓘.autGroup P X; letI := 𝓘.autGroup P Y
    GrpCat.ofHom <| .mk' ((𝓘.iso P P).map f) fun g g' ↦ 𝓘.map_trans f g' g
  map_id X := ConcreteCategory.hom_ext _ _ fun g ↦ (𝓘.iso P P).map_id_apply X g
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun g ↦ (𝓘.iso P P).map_comp_apply f f' g

/-- The restriction maps of `𝓘.autPresheaf P` are those of the presheaf of isomorphisms. -/
@[simp]
theorem autPresheaf_map_apply (f : X ⟶ Y) (g : (𝓘.iso P P).obj X) :
    (𝓘.autPresheaf P).map f g = (𝓘.iso P P).map f g :=
  (rfl)

/-- The product of two automorphisms is their composite. -/
theorem autPresheaf_mul (g g' : (𝓘.autPresheaf P).obj X) : g * g' = 𝓘.trans g' g :=
  (rfl)

theorem autPresheaf_one : (1 : (𝓘.autPresheaf P).obj X) = 𝓘.refl P X :=
  (rfl)

theorem autPresheaf_inv (g : (𝓘.autPresheaf P).obj X) : g⁻¹ = 𝓘.symm g :=
  (rfl)

/-! ### Locally isomorphic objects -/

section IsLocallyIso

variable {J J' : GrothendieckTopology C}

/-- Two objects `P` and `Q` are locally isomorphic for a topology `J` on `C` if the objects of `C`
over which they become isomorphic cover the site. -/
def IsLocallyIso (J : GrothendieckTopology C) (P Q : ι) : Prop :=
  J.CoversTop fun X : {X : C // Nonempty ((𝓘.iso P Q).obj (op X))} ↦ X.val

/-- The definition of `IsLocallyIso`. -/
theorem isLocallyIso_iff : 𝓘.IsLocallyIso J P Q ↔
    J.CoversTop fun X : {X : C // Nonempty ((𝓘.iso P Q).obj (op X))} ↦ X.val :=
  Iff.rfl

namespace IsLocallyIso

variable {𝓘}

/-- Objects with a global isomorphism between them are locally isomorphic. -/
theorem of_sections (s : (𝓘.iso P Q).sections) : 𝓘.IsLocallyIso J P Q :=
  𝓘.isLocallyIso_iff.2 fun X ↦ J.superset_covering
    (fun Y _ _ ↦ ⟨⟨Y, ⟨s.val (op Y)⟩⟩, ⟨𝟙 Y⟩⟩) (J.top_mem X)

variable (𝓘 J P) in
/-- Every object is locally isomorphic to itself. -/
@[refl]
protected theorem refl : 𝓘.IsLocallyIso J P P :=
  of_sections ⟨𝓘.refl P, fun f ↦ 𝓘.map_refl f P⟩

/-- Being locally isomorphic is symmetric. -/
@[symm]
protected theorem symm (h : 𝓘.IsLocallyIso J P Q) : 𝓘.IsLocallyIso J Q P := by
  refine 𝓘.isLocallyIso_iff.2 fun X ↦ J.superset_covering ?_ (𝓘.isLocallyIso_iff.1 h X)
  rintro _ _ ⟨⟨A, ⟨e⟩⟩, a⟩
  exact ⟨⟨A, ⟨𝓘.symm e⟩⟩, a⟩

/-- Being locally isomorphic is transitive. -/
@[trans]
protected theorem trans (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J Q T) :
    𝓘.IsLocallyIso J P T := by
  refine 𝓘.isLocallyIso_iff.2 fun X ↦ J.superset_covering ?_
    (J.intersection_covering (𝓘.isLocallyIso_iff.1 h X) (𝓘.isLocallyIso_iff.1 h' X))
  -- Over an object `Y` which maps to an object of each covering family, both isomorphisms exist.
  rintro Y _ ⟨⟨⟨_, ⟨e⟩⟩, ⟨a⟩⟩, ⟨⟨_, ⟨e'⟩⟩, ⟨a'⟩⟩⟩
  exact ⟨⟨Y, ⟨𝓘.trans ((𝓘.iso P Q).map a.op e) ((𝓘.iso Q T).map a'.op e')⟩⟩, ⟨𝟙 Y⟩⟩

/-- Objects which are locally isomorphic for a topology are so for every finer one. -/
theorem mono (hJJ' : J ≤ J') (h : 𝓘.IsLocallyIso J P Q) : 𝓘.IsLocallyIso J' P Q :=
  𝓘.isLocallyIso_iff.2 fun X ↦ hJJ' X (𝓘.isLocallyIso_iff.1 h X)

end IsLocallyIso

end IsLocallyIso

/-! ### The sheaves of isomorphisms and their torsors -/

variable {𝓘} {J : GrothendieckTopology C}

variable (𝓘 J) in
/-- The presheaves of isomorphisms of `𝓘` are sheaves for the topology `J`. -/
def IsSheaf : Prop :=
  ∀ P Q, Presieve.IsSheaf J (𝓘.iso P Q)

variable (𝓘) in
/-- The definition of `IsSheaf`. -/
theorem isSheaf_iff : 𝓘.IsSheaf J ↔ ∀ P Q, Presieve.IsSheaf J (𝓘.iso P Q) :=
  Iff.rfl

/-- The presheaf of isomorphisms from `P` to `Q` is a sheaf. -/
theorem IsSheaf.isSheaf_iso (h𝓘 : 𝓘.IsSheaf J) (P Q : ι) : Presheaf.IsSheaf J (𝓘.iso P Q) :=
  (isSheaf_iff_isSheaf_of_type _ _).2 (𝓘.isSheaf_iff.1 h𝓘 P Q)

/-- If isomorphisms glue for a topology, they glue for every coarser one. -/
theorem IsSheaf.anti {J' : GrothendieckTopology C} (hJJ' : J ≤ J') (h𝓘 : 𝓘.IsSheaf J') :
    𝓘.IsSheaf J :=
  𝓘.isSheaf_iff.2 fun P Q ↦ Presieve.isSheaf_of_le _ hJJ' (𝓘.isSheaf_iff.1 h𝓘 P Q)

/-- The automorphisms of `P` form a sheaf of groups if isomorphisms glue. -/
theorem IsSheaf.isSheaf_autPresheaf (h𝓘 : 𝓘.IsSheaf J) (P : ι) :
    Presheaf.IsSheaf J (𝓘.autPresheaf P) := by
  -- The underlying presheaf of sets is `𝓘.iso P P`, with the same restriction maps.
  let i : 𝓘.autPresheaf P ⋙ forget GrpCat.{w} ≅ 𝓘.iso P P :=
    NatIso.ofComponents (fun X ↦ Iso.refl ((𝓘.iso P P).obj X)) fun f ↦
      ConcreteCategory.hom_ext _ _ (𝓘.autPresheaf_map_apply f)
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (forget GrpCat.{w}) <|
    (Presheaf.isSheaf_of_iso_iff i).2 (h𝓘.isSheaf_iso P P)

variable (h𝓘 : 𝓘.IsSheaf J)

-- The equations for the underlying presheaves, here and for `autSheaf`, are not simp lemmas: `simp`
-- would apply them inside the types of sections, and then the lemmas on the action of the
-- automorphisms do not apply.
variable (P Q) in
/-- The sheaf of isomorphisms from `P` to `Q`. -/
@[expose, implicit_reducible, simps -isSimp]
def isoSheaf : Sheaf J (Type w) :=
  ⟨𝓘.iso P Q, h𝓘.isSheaf_iso P Q⟩

/-- The restriction maps of `isoSheaf P Q h𝓘` are those of the presheaf of isomorphisms. -/
@[simp]
theorem isoSheaf_obj_map_apply (f : X ⟶ Y) (e : (𝓘.iso P Q).obj X) :
    (isoSheaf P Q h𝓘).obj.map f e = (𝓘.iso P Q).map f e :=
  (rfl)

variable (P) in
/-- The sheaf of groups of automorphisms of `P`. -/
@[expose, implicit_reducible, simps -isSimp]
def autSheaf : Sheaf J GrpCat.{w} :=
  ⟨𝓘.autPresheaf P, h𝓘.isSheaf_autPresheaf P⟩

/-- The restriction maps of `autSheaf P h𝓘` are those of the presheaf of isomorphisms. -/
@[simp]
theorem autSheaf_obj_map_apply (f : X ⟶ Y) (g : (𝓘.iso P P).obj X) :
    (autSheaf P h𝓘).obj.map f g = (𝓘.iso P P).map f g :=
  (rfl)

variable {G : Sheaf J GrpCat.{w}}

/-- A sheaf of groups whose sections are identified with the automorphisms of `P`, compatibly with
composition and restriction, is isomorphic to the sheaf of automorphisms of `P`. -/
def isoAutSheaf (e : ∀ X, G.obj.obj X ≃ (𝓘.iso P P).obj X)
    (hmul : ∀ X (g g' : G.obj.obj X), e X (g * g') = 𝓘.trans (e X g') (e X g))
    (hmap : ∀ ⦃X Y⦄ (f : X ⟶ Y) g, e Y (G.obj.map f g) = (𝓘.iso P P).map f (e X g)) :
    G ≅ autSheaf P h𝓘 :=
  (fullyFaithfulSheafToPresheaf J _).preimageIso <| NatIso.ofComponents
    (fun X ↦ MulEquiv.toGrpIso (Y := (𝓘.autPresheaf P).obj X)
      { e X with map_mul' g g' := (hmul X g g').trans (𝓘.autPresheaf_mul _ _).symm })
    fun f ↦ ConcreteCategory.hom_ext _ _ fun g ↦
      (hmap f g).trans (𝓘.autPresheaf_map_apply f _).symm

@[simp]
theorem isoAutSheaf_hom_hom_app (e : ∀ X, G.obj.obj X ≃ (𝓘.iso P P).obj X)
    (hmul : ∀ X (g g' : G.obj.obj X), e X (g * g') = 𝓘.trans (e X g') (e X g))
    (hmap : ∀ ⦃X Y⦄ (f : X ⟶ Y) g, e Y (G.obj.map f g) = (𝓘.iso P P).map f (e X g))
    (X : Cᵒᵖ) (g : G.obj.obj X) : (isoAutSheaf h𝓘 e hmul hmap).hom.hom.app X g = e X g :=
  (rfl)

@[simp]
theorem isoAutSheaf_inv_hom_app (e : ∀ X, G.obj.obj X ≃ (𝓘.iso P P).obj X)
    (hmul : ∀ X (g g' : G.obj.obj X), e X (g * g') = 𝓘.trans (e X g') (e X g))
    (hmap : ∀ ⦃X Y⦄ (f : X ⟶ Y) g, e Y (G.obj.map f g) = (𝓘.iso P P).map f (e X g))
    (X : Cᵒᵖ) (g : (𝓘.iso P P).obj X) :
    (isoAutSheaf h𝓘 e hmul hmap).inv.hom.app X g = (e X).symm g :=
  (rfl)

variable {h𝓘} (α : G ≅ autSheaf P h𝓘)

/-- **The torsor of isomorphisms** from `P` to an object `Q` which is locally isomorphic to `P`.
It is the sheaf of isomorphisms from `P` to `Q`, on which the automorphisms `g` of `P` act by
`g • e = e ∘ g⁻¹`. The structure group is any sheaf of groups `G` which is identified with that of
automorphisms of `P` by `α`. The body is exposed, and implicitly reducible, because its sheaf is, by
definition, the sheaf of isomorphisms. -/
@[expose, implicit_reducible]
def isoTorsor (h : 𝓘.IsLocallyIso J P Q) : Sheaf.Torsor G where
  sheaf := isoSheaf P Q h𝓘
  mulAction X :=
    { smul g e := 𝓘.trans (𝓘.symm (α.hom.hom.app X g)) e
      -- the group operations of `𝓘.autPresheaf P` are `refl` and `trans` by definition, here and
      -- in `map_smul`, where the action is the one defined by `smul`
      one_smul e := (congrArg (𝓘.trans · e) <|
        (congrArg 𝓘.symm (map_one (α.hom.hom.app X).hom)).trans (𝓘.symm_refl P X)).trans
          (𝓘.refl_trans e)
      mul_smul g g' e := (congrArg (𝓘.trans · e) <|
        (congrArg 𝓘.symm (map_mul (α.hom.hom.app X).hom g g')).trans (𝓘.symm_trans _ _)).trans
          (𝓘.trans_assoc _ _ e) }
  map_smul X Y f g e := (𝓘.map_trans f _ e).trans <| congrArg (𝓘.trans · ((𝓘.iso P Q).map f e)) <|
    (𝓘.map_symm f _).trans (congrArg 𝓘.symm (NatTrans.naturality_apply α.hom.hom f g).symm)
  coversTop := 𝓘.isLocallyIso_iff.1 h
  bijective X := by
    have hinv (g : G.obj.obj X) : α.inv.hom.app X (α.hom.hom.app X g) = g := by
      simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom]
    have hhom (g : (autSheaf P h𝓘).obj.obj X) : α.hom.hom.app X (α.inv.hom.app X g) = g := by
      simp [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom]
    -- the action is defined above by `g • e = 𝓘.trans (𝓘.symm g) e`, where `g` is regarded as an
    -- automorphism through `α`; the lemma `isoTorsor_smul` is not yet available
    change Function.Bijective fun x : G.obj.obj X × (𝓘.iso P Q).obj X ↦
      (𝓘.trans (𝓘.symm (α.hom.hom.app X x.1)) x.2, x.2)
    exact Function.bijective_iff_has_inverse.2
      ⟨fun x ↦ (α.inv.hom.app X (𝓘.trans x.2 (𝓘.symm x.1)), x.2),
        fun x ↦ by simp [hinv], fun x ↦ by simp [hhom, 𝓘.trans_assoc]⟩

@[simp]
theorem isoTorsor_sheaf (h : 𝓘.IsLocallyIso J P Q) : (isoTorsor α h).sheaf = isoSheaf P Q h𝓘 :=
  (rfl)

/-- The restriction maps of the torsor of isomorphisms are those of the presheaf of
isomorphisms. -/
@[simp]
theorem isoTorsor_sheaf_obj_map_apply (h : 𝓘.IsLocallyIso J P Q) (f : X ⟶ Y)
    (e : (𝓘.iso P Q).obj X) : (isoTorsor α h).sheaf.obj.map f e = (𝓘.iso P Q).map f e :=
  (rfl)

/-- A section `g` of the structure group acts on an isomorphism `e` from `P` to `Q` by
`g • e = e ∘ g⁻¹`, where `g` is regarded as an automorphism of `P` through `α`. -/
@[simp]
theorem isoTorsor_smul (h : 𝓘.IsLocallyIso J P Q) (g : G.obj.obj X)
    (e : (isoTorsor α h).sheaf.obj.obj X) :
    g • e = 𝓘.trans (𝓘.symm (α.hom.hom.app X g)) e :=
  (rfl)

/-- A global section `s` of the sheaf of isomorphisms from `Q` to `Q'` gives the morphism
`φ ↦ s ∘ φ` between the torsors of isomorphisms from `P`. -/
private def isoTorsorMap (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J P Q')
    (s : (𝓘.iso Q Q').sections) : isoTorsor α h ⟶ isoTorsor α h' where
  hom := ⟨{
    app X := ↾fun φ : (𝓘.iso P Q).obj X ↦ 𝓘.trans φ (s.val X)
    naturality X Y f := ConcreteCategory.hom_ext _ _ fun φ ↦ by
      simp }⟩
  map_smul X g φ := by simp [𝓘.trans_assoc]

private theorem isoTorsorMap_bijective (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J P Q') :
    Function.Bijective (isoTorsorMap α h h') := by
  have happ (s : (𝓘.iso Q Q').sections) (X : Cᵒᵖ) (φ : (𝓘.iso P Q).obj X) :
      (isoTorsorMap α h h' s).hom.hom.app X φ = 𝓘.trans φ (s.val X) := rfl
  refine ⟨fun s s' hs ↦ ?_, fun f ↦ ?_⟩
  · refine (𝓘.isLocallyIso_iff.1 h).sections_ext (isoSheaf Q Q' h𝓘) fun ⟨A, ⟨φ⟩⟩ ↦ ?_
    have hφ := congrArg (fun f ↦ 𝓘.trans (𝓘.symm φ) (f.hom.hom.app (op A) φ)) hs
    simpa [happ] using hφ
  · -- The family `φ ↦ φ⁻¹ ≫ f φ` is invariant, so it descends to a global isomorphism.
    let k : (isoTorsor α h).sheaf ⟶ isoSheaf Q Q' h𝓘 := ⟨{
      app X := ↾fun φ : (𝓘.iso P Q).obj X ↦ 𝓘.trans (𝓘.symm φ) (f.hom.hom.app X φ)
      naturality X Y a := ConcreteCategory.hom_ext _ _ fun φ ↦ by
        have hf := ConcreteCategory.congr_hom (f.hom.hom.naturality a) φ
        simp only [types_comp_apply, isoTorsor_sheaf_obj_map_apply] at hf
        simp [hf] }⟩
    obtain ⟨s, hs⟩ := (isoTorsor α h).exists_sections_eq_of_smul_invariant k fun X g φ ↦ by
      have hf := f.map_smul X g φ
      simp only [isoTorsor_smul] at hf
      simp [k, hf, 𝓘.trans_assoc]
    refine ⟨s, ?_⟩
    ext X φ
    simp [happ, ← hs X φ, k]

/-- **The torsor of isomorphisms from `P` determines the object**: the morphisms from the torsor of
`Q` to the torsor of `Q'` are the global sections of the sheaf of isomorphisms from `Q` to `Q'`. -/
def isoTorsorHomEquiv (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J P Q') :
    (𝓘.iso Q Q').sections ≃ (isoTorsor α h ⟶ isoTorsor α h') :=
  .ofBijective _ (isoTorsorMap_bijective α h h')

/-- The morphism of torsors given by a global section `s` is the composition `φ ↦ s ∘ φ`. -/
@[simp]
theorem isoTorsorHomEquiv_hom_hom_app (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J P Q')
    (s : (𝓘.iso Q Q').sections) (X : Cᵒᵖ) (φ : (𝓘.iso P Q).obj X) :
    (isoTorsorHomEquiv α h h' s).hom.hom.app X φ = 𝓘.trans φ (s.val X) :=
  (rfl)

/-- The global section `s` given by a morphism `f` of torsors is determined by `s ∘ φ = f(φ)` for
the sections `φ` of the torsor of `Q`. -/
@[simp]
theorem trans_isoTorsorHomEquiv_symm_val (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J P Q')
    (f : isoTorsor α h ⟶ isoTorsor α h') (X : Cᵒᵖ) (φ : (𝓘.iso P Q).obj X) :
    𝓘.trans φ (((isoTorsorHomEquiv α h h').symm f).val X) = f.hom.hom.app X φ := by
  rw [← isoTorsorHomEquiv_hom_hom_app α h h', Equiv.apply_symm_apply]

/-- The identity of `Q` corresponds to the identity of its torsor. -/
@[simp]
theorem isoTorsorHomEquiv_refl (h : 𝓘.IsLocallyIso J P Q) :
    isoTorsorHomEquiv α h h ⟨𝓘.refl Q, fun f ↦ 𝓘.map_refl f Q⟩ = 𝟙 _ := by
  ext X φ
  simp

/-- The composite of two global isomorphisms corresponds to the composite of the morphisms of
torsors. -/
theorem isoTorsorHomEquiv_trans (h : 𝓘.IsLocallyIso J P Q) (h' : 𝓘.IsLocallyIso J P Q')
    (h'' : 𝓘.IsLocallyIso J P T) (s : (𝓘.iso Q Q').sections) (s' : (𝓘.iso Q' T).sections) :
    isoTorsorHomEquiv α h h'' ⟨fun X ↦ 𝓘.trans (s.val X) (s'.val X), fun f ↦ by simp⟩ =
      isoTorsorHomEquiv α h h' s ≫ isoTorsorHomEquiv α h' h'' s' := by
  ext X φ
  simp [𝓘.trans_assoc]

/-- Two objects which are locally isomorphic to `P` are isomorphic if and only if their torsors of
isomorphisms from `P` have the same class. -/
theorem mk_isoTorsor_eq_mk_isoTorsor_iff (h : 𝓘.IsLocallyIso J P Q)
    (h' : 𝓘.IsLocallyIso J P Q') :
    Sheaf.NonabelianH1.mk (isoTorsor α h) = .mk (isoTorsor α h') ↔
      (𝓘.iso Q Q').sections.Nonempty :=
  Sheaf.NonabelianH1.mk_eq_mk_iff.trans
    ⟨fun ⟨i⟩ ↦ ⟨_, ((isoTorsorHomEquiv α h h').symm i.hom).property⟩,
      fun ⟨s, hs⟩ ↦ ⟨asIso (isoTorsorHomEquiv α h h' ⟨s, hs⟩)⟩⟩

/-- The torsor of isomorphisms from `P` to `Q` is trivial if and only if `P` and `Q` are
isomorphic. -/
theorem mk_isoTorsor_eq_one_iff (h : 𝓘.IsLocallyIso J P Q) :
    Sheaf.NonabelianH1.mk (isoTorsor α h) = 1 ↔ (𝓘.iso P Q).sections.Nonempty :=
  -- the presheaf underlying the torsor is `𝓘.iso P Q` by definition (`isoTorsor_sheaf`)
  Sheaf.NonabelianH1.mk_eq_one_iff _

end PresheafGroupoid

end TauCeti.CategoryTheory
