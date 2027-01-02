/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Finite flat commutative group schemes

This file defines finite locally free commutative group schemes over a base scheme `S`: schemes
finite, flat and locally of finite presentation over `S`, with a commutative group-object
structure in `Over S`, together with their homomorphisms, isomorphisms and base change, and the
kernels of finite locally free homomorphisms of commutative group schemes. Over an
affine base, see `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat`.

## Main definitions

* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme S`: finite locally free commutative group
  schemes over `S`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.toOver`: the underlying object of
  `Over S`, with its commutative group-object instances `grpObj` and `isCommMonObj`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.Section`: sections of the structure
  morphism.
* Group-scheme homomorphisms give the category structure. The functor `toGrp` to `Grp (Over S)`
  is fully faithful.
* The comparison with the affine category is in `GroupScheme/FiniteFlat/Affine.lean`.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.baseChange`: base change along a morphism
  of schemes, with `grpMk_baseChange` identifying its group object with the image of that of `G`
  under `(Over.pullback f).mapGrp`. The functor `baseChangeFunctor` bundles base change on
  objects and homomorphisms.
  `baseChangeIdIso` identifies base change along the identity with the original group.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.ofGrp`: a commutative group object of
  `Over S` with finite locally free structure morphism, as a finite flat group scheme.
* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.ofKernel`: the scheme-theoretic kernel of a
  finite locally free homomorphism out of a commutative group scheme, with `grpMk_ofKernel`
  identifying its group object with the categorical kernel, and its inclusion `ofKernelι`, a kernel
  of the homomorphism (`isLimitOfKernelι`).

## Main results

* `TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.kernel_ι_pow_eq_one_of_ofGrp`: if the kernel
  of a homomorphism is finite locally free and killed by `n`, then so is its inclusion, as a point
  of the source.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12.
* The Stacks Project, [Tag 02KB](https://stacks.math.columbia.edu/tag/02KB), for finite locally
  free morphisms as the finite, flat morphisms locally of finite presentation.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry

/-- A finite locally free commutative group scheme over `S`: a scheme over `S` whose structure
morphism is finite, flat, and locally of finite presentation, with a commutative group-object
structure in `Over S`. -/
structure FiniteFlatCommGroupScheme (S : Scheme.{u}) where
  /-- The underlying scheme. -/
  carrier : Scheme.{u}
  /-- The structure morphism to the base. -/
  structureMap : carrier ⟶ S
  /-- The group law, as a group object in the category of schemes over `S`. -/
  grp : GrpObj (Over.mk structureMap)
  /-- The group law is commutative. -/
  comm : IsCommMonObj (Over.mk structureMap)
  /-- The structure morphism is finite. -/
  finite : IsFinite structureMap
  /-- The structure morphism is flat. -/
  flat : Flat structureMap
  /-- The structure morphism is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation structureMap

attribute [instance] FiniteFlatCommGroupScheme.finite FiniteFlatCommGroupScheme.flat
  FiniteFlatCommGroupScheme.locallyOfFinitePresentation

namespace FiniteFlatCommGroupScheme

/-- The underlying object of `Over S`. -/
noncomputable abbrev toOver {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) : Over S :=
  Over.mk G.structureMap

/-- The group law of a finite flat commutative group scheme, as a group object over `S`. -/
noncomputable instance grpObj {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    GrpObj G.toOver :=
  G.grp

/-- The group law of a finite flat commutative group scheme is commutative. -/
instance isCommMonObj {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) : IsCommMonObj G.toOver :=
  G.comm

/-- Sections of the structure morphism of a finite flat group scheme: morphisms `s : S ⟶ G.carrier`
with `s ≫ G.structureMap = 𝟙 S`. -/
@[expose]
def Section {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :=
  {s : S ⟶ G.carrier // s ≫ G.structureMap = 𝟙 S}

/-- Finite locally free commutative group schemes form the category induced from their
underlying group objects. -/
noncomputable instance {S : Scheme.{u}} : Category (FiniteFlatCommGroupScheme S) :=
  inferInstanceAs <| Category (InducedCategory (Grp (Over S))
    fun G : FiniteFlatCommGroupScheme S => Grp.mk G.toOver)

/-- Bundle a group-object homomorphism as a homomorphism of finite locally free group schemes.
Exposed so rebundling functors can compute their round trips on morphisms. -/
@[expose, simps!]
noncomputable def homMk {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (f : Grp.mk G.toOver ⟶ Grp.mk H.toOver) : G ⟶ H :=
  InducedCategory.homMk f

/-- Rebundling the underlying group-object homomorphism recovers the original homomorphism. -/
@[simp]
theorem homMk_eta {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (f : G ⟶ H) :
    homMk f.hom = f :=
  (rfl)

/-- Bundling the identity group-object homomorphism gives the identity homomorphism. -/
@[simp]
theorem homMk_id {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    homMk (𝟙 (Grp.mk G.toOver)) = 𝟙 G :=
  (rfl)

/-- Composition of bundled homomorphisms bundles their composite. -/
@[reassoc (attr := simp)]
theorem homMk_comp_homMk {S : Scheme.{u}} {G H K : FiniteFlatCommGroupScheme S}
    (f : Grp.mk G.toOver ⟶ Grp.mk H.toOver) (g : Grp.mk H.toOver ⟶ Grp.mk K.toOver) :
    homMk f ≫ homMk g = homMk (f ≫ g) :=
  (rfl)

/-- Homomorphisms are determined by their underlying group-object homomorphisms. -/
@[ext]
theorem hom_ext {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (f g : G ⟶ H)
    (h : f.hom = g.hom) : f = g :=
  InducedCategory.hom_ext h

/-- A homomorphism of finite flat group schemes is finite. -/
instance isFinite_hom_hom_hom_left {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (f : G ⟶ H) : IsFinite f.hom.hom.hom.left :=
  have : IsFinite (f.hom.hom.hom.left ≫ H.structureMap) := by
    rw [show f.hom.hom.hom.left ≫ H.structureMap = G.structureMap from Over.w f.hom.hom.hom]
    infer_instance
  .of_comp _ H.structureMap

/-- A homomorphism of finite flat group schemes is locally of finite presentation. -/
instance locallyOfFinitePresentation_hom_hom_hom_left {S : Scheme.{u}}
    {G H : FiniteFlatCommGroupScheme S} (f : G ⟶ H) :
    LocallyOfFinitePresentation f.hom.hom.hom.left :=
  have : LocallyOfFinitePresentation (f.hom.hom.hom.left ≫ H.structureMap) := by
    rw [show f.hom.hom.hom.left ≫ H.structureMap = G.structureMap from Over.w f.hom.hom.hom]
    infer_instance
  locallyOfFinitePresentation_of_comp _ H.structureMap

/-- The identity homomorphism has the identity as its underlying group-object map. -/
@[simp]
theorem id_hom {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    (𝟙 G : G ⟶ G).hom = 𝟙 (Grp.mk G.toOver) :=
  (rfl)

/-- Composition of homomorphisms composes the underlying group-object maps. -/
@[simp, reassoc]
theorem comp_hom {S : Scheme.{u}} {G H K : FiniteFlatCommGroupScheme S}
    (f : G ⟶ H) (g : H ⟶ K) : (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- Bundle an isomorphism of the underlying group objects. -/
noncomputable def isoMk {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (e : Grp.mk G.toOver ≅ Grp.mk H.toOver) : G ≅ H :=
  InducedCategory.isoMk e

/-- The forward map of a bundled isomorphism is its bundled forward map. -/
@[simp]
theorem isoMk_hom {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (e : Grp.mk G.toOver ≅ Grp.mk H.toOver) : (isoMk e).hom = homMk e.hom :=
  (rfl)

/-- The inverse map of a bundled isomorphism is its bundled inverse map. -/
@[simp]
theorem isoMk_inv {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (e : Grp.mk G.toOver ≅ Grp.mk H.toOver) : (isoMk e).inv = homMk e.inv :=
  (rfl)

/-- The fully faithful functor forgetting finite local freeness and commutativity of a finite
locally free commutative group scheme. The object map is exposed so that its morphisms are the
underlying group-object homomorphisms without transports. -/
@[expose, implicit_reducible]
noncomputable def toGrp (S : Scheme.{u}) : FiniteFlatCommGroupScheme S ⥤ Grp (Over S) :=
  inducedFunctor fun G : FiniteFlatCommGroupScheme S => Grp.mk G.toOver

/-- The forgetful functor retains the underlying group object. -/
@[simp]
theorem toGrp_obj {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    (toGrp S).obj G = Grp.mk G.toOver :=
  (rfl)

/-- The forgetful functor retains the underlying homomorphism. -/
@[simp]
theorem toGrp_map {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (f : G ⟶ H) :
    (toGrp S).map f = f.hom :=
  (rfl)

/-- Forgetting finite local freeness and commutativity does not change group-scheme
homomorphisms. -/
noncomputable def fullyFaithfulToGrp (S : Scheme.{u}) : (toGrp S).FullyFaithful :=
  fullyFaithfulInducedFunctor _

instance {S : Scheme.{u}} : (toGrp S).Full := (fullyFaithfulToGrp S).full

instance {S : Scheme.{u}} : (toGrp S).Faithful := (fullyFaithfulToGrp S).faithful

/-- The explicit fully faithful structure lifts a group-object homomorphism by bundling it
with `homMk`. -/
@[simp]
theorem fullyFaithfulToGrp_preimage {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (f : (toGrp S).obj G ⟶ (toGrp S).obj H) :
    (fullyFaithfulToGrp S).preimage f = homMk f :=
  (rfl)

/-- The forgetful functor lifts a group-object homomorphism by bundling it with `homMk`. -/
@[simp]
theorem toGrp_preimage {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (f : (toGrp S).obj G ⟶ (toGrp S).obj H) : (toGrp S).preimage f = homMk f :=
  hom_ext _ _ ((toGrp S).map_preimage f)

instance {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (f : G ⟶ H) [IsIso f] :
    IsIso f.hom :=
  (toGrp S).map_isIso f

/-- A homomorphism is an isomorphism exactly when its underlying group-object map is. -/
theorem isIso_hom_iff {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (f : G ⟶ H) :
    IsIso f.hom ↔ IsIso f :=
  ⟨fun _ => (isoMk (asIso f.hom)).isIso_hom, fun _ => inferInstance⟩

instance {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S}
    (g : Grp.mk G.toOver ⟶ Grp.mk H.toOver) [IsIso g] : IsIso (homMk g) :=
  (isoMk (asIso g)).isIso_hom

/-- The underlying map of an inverse is the inverse of the underlying map. -/
@[simp]
theorem inv_hom {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (f : G ⟶ H) [IsIso f] :
    (inv f).hom = inv f.hom :=
  IsIso.eq_inv_of_hom_inv_id ((toGrp S).congr_map (asIso f).hom_inv_id)

/-- Equality transport of group schemes induces equality transport of their group objects. -/
@[simp]
theorem eqToHom_hom {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (h : G = H) :
    (eqToHom h).hom = eqToHom (by subst h; rfl) :=
  InducedCategory.eqToHom_hom h

/-- The underlying maps of an isomorphism cancel in the forward direction. -/
@[reassoc (attr := simp)]
theorem isoHom_inv_id_hom {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (e : G ≅ H) :
    e.hom.hom ≫ e.inv.hom = 𝟙 (Grp.mk G.toOver) := by
  rw [← comp_hom, e.hom_inv_id, id_hom]

/-- The underlying maps of an isomorphism cancel in the inverse direction. -/
@[reassoc (attr := simp)]
theorem isoInv_hom_id_hom {S : Scheme.{u}} {G H : FiniteFlatCommGroupScheme S} (e : G ≅ H) :
    e.inv.hom ≫ e.hom.hom = 𝟙 (Grp.mk H.toOver) := by
  rw [← comp_hom, e.inv_hom_id, id_hom]

/-- The base change of a finite flat commutative group scheme `G` over `S` along `f : T ⟶ S`: the
fibre product of `G.structureMap` and `f`, with the second projection as structure morphism and
the group law obtained by applying the pullback functor `Over.pullback f`. -/
noncomputable def baseChange {S T : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) (f : T ⟶ S) :
    FiniteFlatCommGroupScheme T where
  carrier := pullback G.structureMap f
  structureMap := pullback.snd G.structureMap f
  grp := Functor.grpObjObj (F := Over.pullback f) (G := G.toOver)
  comm := Functor.isCommMonObj_obj (F := Over.pullback f) (M := G.toOver)
  finite := inferInstance
  flat := inferInstance
  locallyOfFinitePresentation := inferInstance

/-- The underlying scheme of the base change of `G` along `f` is the fibre product of
`G.structureMap` and `f`. -/
theorem baseChange_carrier {S T : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) (f : T ⟶ S) :
    (G.baseChange f).carrier = pullback G.structureMap f :=
  (rfl)

/-- The rank of the base change of `G` along `f` at a point `t` is the rank of `G` at `f t`. -/
@[simp]
theorem finrank_structureMap_baseChange {S T : Scheme.{u}} (G : FiniteFlatCommGroupScheme S)
    (f : T ⟶ S) (t : T) : (G.baseChange f).structureMap.finrank t = G.structureMap.finrank (f t) :=
  Scheme.Hom.finrank_pullback_snd G.structureMap f t

/-- The group object underlying the base change of `G` along `f` is the image of the group object
underlying `G` under the pullback functor `Over.pullback f`. -/
theorem grpMk_baseChange {S T : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) (f : T ⟶ S) :
    Grp.mk (G.baseChange f).toOver = (Over.pullback f).mapGrp.obj (Grp.mk G.toOver) :=
  (rfl)

/-- Base change of finite locally free commutative group schemes and their homomorphisms.
The object map is exposed so its morphisms can be read through `grpMk_baseChange` without
additional dependent transports. -/
@[expose, implicit_reducible]
noncomputable def baseChangeFunctor {S T : Scheme.{u}} (f : T ⟶ S) :
    FiniteFlatCommGroupScheme S ⥤ FiniteFlatCommGroupScheme T where
  obj G := G.baseChange f
  map {G H} φ := homMk (eqToHom (G.grpMk_baseChange f) ≫
    (Over.pullback f).mapGrp.map φ.hom ≫ eqToHom (H.grpMk_baseChange f).symm)
  map_id G := by
    apply hom_ext
    simp
  map_comp φ ψ := by
    apply hom_ext
    simp

/-- The object map of the base-change functor is scheme-theoretic base change. -/
@[simp]
theorem baseChangeFunctor_obj {S T : Scheme.{u}} (f : T ⟶ S)
    (G : FiniteFlatCommGroupScheme S) : (baseChangeFunctor f).obj G = G.baseChange f :=
  (rfl)

/-- The base-change functor acts on homomorphisms by the pullback functor on group objects. -/
@[simp]
theorem baseChangeFunctor_map_hom {S T : Scheme.{u}} (f : T ⟶ S)
    {G H : FiniteFlatCommGroupScheme S} (φ : G ⟶ H) :
    ((baseChangeFunctor f).map φ).hom =
      eqToHom (G.grpMk_baseChange f) ≫ (Over.pullback f).mapGrp.map φ.hom ≫
        eqToHom (H.grpMk_baseChange f).symm :=
  (rfl)

-- On the chosen pullbacks both endpoint identifications are reflexive.
private theorem map_grp {S T : Scheme.{u}} (f : T ⟶ S)
    {G H : FiniteFlatCommGroupScheme S} (a : G ⟶ H) :
    ((baseChangeFunctor f).map a).hom = (Over.pullback f).mapGrp.map a.hom :=
  (baseChangeFunctor_map_hom f a).trans (eq_conj_eqToHom _).symm

/-- Base change commutes with forgetting to group objects over the base. -/
noncomputable def baseChangeFunctorCompToGrpIso {S T : Scheme.{u}} (f : T ⟶ S) :
    baseChangeFunctor f ⋙ toGrp T ≅ toGrp S ⋙ (Over.pullback f).mapGrp :=
  NatIso.ofComponents (fun G => eqToIso (G.grpMk_baseChange f)) (fun φ => by
    simp)

/-- The forward base-change comparison is the canonical identification of group objects. -/
@[simp]
theorem baseChangeFunctorCompToGrpIso_hom_app {S T : Scheme.{u}} (f : T ⟶ S)
    (G : FiniteFlatCommGroupScheme S) :
    (baseChangeFunctorCompToGrpIso f).hom.app G = eqToHom (G.grpMk_baseChange f) :=
  (rfl)

/-- The inverse base-change comparison is the inverse identification of group objects. -/
@[simp]
theorem baseChangeFunctorCompToGrpIso_inv_app {S T : Scheme.{u}} (f : T ⟶ S)
    (G : FiniteFlatCommGroupScheme S) :
    (baseChangeFunctorCompToGrpIso f).inv.app G = eqToHom (G.grpMk_baseChange f).symm :=
  (rfl)

/-- Base change along the identity of the base recovers the original group scheme. -/
noncomputable def baseChangeIdIso {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    G.baseChange (𝟙 S) ≅ G :=
  isoMk ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).app (Grp.mk G.toOver))

/-- The forward group map of the identity base change comes from the pullback comparison. -/
@[simp]
theorem baseChangeIdIso_hom_hom {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    G.baseChangeIdIso.hom.hom = eqToHom (G.grpMk_baseChange (𝟙 S)) ≫
      (Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).hom.app (Grp.mk G.toOver) :=
  -- The chosen pullback makes grpMk_baseChange reflexive, so its transport is the identity.
  (congrArg (fun p ↦ p.hom)
    (isoMk_hom (G := G.baseChange (𝟙 _)) (H := G)
      ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).app (Grp.mk G.toOver)))).trans
    (Category.id_comp _).symm

/-- The inverse group map of the identity base change comes from the pullback comparison. -/
@[simp]
theorem baseChangeIdIso_inv_hom {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) :
    G.baseChangeIdIso.inv.hom =
      (Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).inv.app (Grp.mk G.toOver) ≫
        eqToHom (G.grpMk_baseChange (𝟙 S)).symm :=
  -- The chosen pullback makes grpMk_baseChange reflexive, so its transport is the identity.
  (congrArg (fun p ↦ p.hom)
    (isoMk_inv (G := G.baseChange (𝟙 _)) (H := G)
      ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).app (Grp.mk G.toOver)))).trans
    (Category.comp_id _).symm

/-- A commutative group object of `Over S` whose structure morphism is finite, flat, and locally
of finite presentation, as a finite locally free commutative group scheme over `S`. Its group
object is `G` itself (`grpMk_ofGrp`). -/
@[expose]
noncomputable def ofGrp {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] [IsFinite G.X.hom]
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] : FiniteFlatCommGroupScheme S where
  carrier := G.X.left
  structureMap := G.X.hom
  grp := inferInstanceAs (GrpObj G.X)
  comm := inferInstanceAs (IsCommMonObj G.X)
  finite := inferInstanceAs (IsFinite G.X.hom)
  flat := inferInstanceAs (Flat G.X.hom)
  locallyOfFinitePresentation := inferInstanceAs (LocallyOfFinitePresentation G.X.hom)

/-- The scheme over `S` underlying `ofGrp G` is that of `G`. -/
@[simp]
theorem ofGrp_toOver {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] [IsFinite G.X.hom]
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] : (ofGrp G).toOver = G.X :=
  (rfl)

/-- The group object underlying `ofGrp G` is `G`. -/
@[simp]
theorem grpMk_ofGrp {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] [IsFinite G.X.hom]
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] : Grp.mk (ofGrp G).toOver = G :=
  (rfl)

section Kernel

variable {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H) [IsCommMonObj G.X]
  [IsFinite f.hom.hom.left] [Flat f.hom.hom.left] [LocallyOfFinitePresentation f.hom.hom.left]

/-- **The kernel of a finite locally free homomorphism of group schemes** out of a commutative group
scheme, as a finite locally free commutative group scheme over the base. Its group object is the
categorical kernel `Limits.kernel f` (`grpMk_ofKernel`). -/
noncomputable def ofKernel : FiniteFlatCommGroupScheme S :=
  ofGrp (kernel f)

/-- The underlying scheme of `ofKernel f` is that of the categorical kernel of `f`. -/
theorem ofKernel_carrier : (ofKernel f).carrier = (kernel f).X.left :=
  (rfl)

/-- The scheme over `S` underlying `ofKernel f` is that of the categorical kernel of `f`. -/
theorem ofKernel_toOver : (ofKernel f).toOver = (kernel f).X :=
  (rfl)

/-- The group object underlying `ofKernel f` is the categorical kernel of `f` in `Grp (Over S)`. -/
theorem grpMk_ofKernel : Grp.mk (ofKernel f).toOver = kernel f :=
  (rfl)

/-- The inclusion of `ofKernel f` into the source of `f`, the inclusion `Limits.kernel.ι f` of the
categorical kernel. -/
noncomputable def ofKernelι : Grp.mk (ofKernel f).toOver ⟶ G :=
  kernel.ι f

/-- The inclusion of `ofKernel f` is killed by `f`. -/
@[reassoc (attr := simp)]
theorem ofKernelι_comp : ofKernelι f ≫ f = 0 :=
  kernel.condition f

/-- `ofKernelι f` is a kernel of `f` in `Grp (Over S)`. -/
noncomputable def isLimitOfKernelι :
    IsLimit (KernelFork.ofι (ofKernelι f) (ofKernelι_comp f)) :=
  kernelIsKernel f

end Kernel

/-- Let `f : G ⟶ H` be a homomorphism of group schemes over `S`, with `G` commutative, whose kernel
is finite locally free. If the kernel, as a finite locally free commutative group scheme, is killed
by `n`, then so is the kernel inclusion, as a point of `G` with values in the kernel. -/
theorem kernel_ι_pow_eq_one_of_ofGrp {S : Scheme.{u}} {G H : Grp (Over S)} (f : G ⟶ H)
    [IsCommMonObj G.X] [IsFinite (kernel f).X.hom] [Flat (kernel f).X.hom]
    [LocallyOfFinitePresentation (kernel f).X.hom] {n : ℕ}
    (h : (𝟙 (ofGrp (kernel f)).toOver) ^ n = 1) : (kernel.ι f).hom.hom ^ n = 1 := by
  -- transport the hypothesis from `ofGrp (kernel f)` to `kernel f` along `grpMk_ofGrp`
  have key : ∀ K : Grp (Over S), Grp.mk (ofGrp (kernel f)).toOver = K → (𝟙 K.X) ^ n = 1 := by
    rintro _ rfl
    exact h
  rw [← Category.id_comp (kernel.ι f).hom.hom, ← MonObj.pow_comp, key _ (grpMk_ofGrp _),
    MonObj.one_comp]

end FiniteFlatCommGroupScheme

end TauCeti.AlgebraicGeometry
