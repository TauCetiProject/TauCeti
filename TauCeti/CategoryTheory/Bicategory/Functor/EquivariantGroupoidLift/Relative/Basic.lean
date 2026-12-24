/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Linear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Index
public import TauCeti.CategoryTheory.Bicategory.Functor.Grothendieck
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Transport
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Functor.Whiskering

/-!
# Relative equivariant lifts over a category of coefficients

Let `Γ : A ⥤ Cat` and `H : A ⥤ MonCat` be families of parameter categories and of monoids over a
category `A`, for instance the groupoids of local parameters and the loop groups over a category of
Artinian coefficient algebras. Suppose given categories `C_R(p)` for `p : Γ R`, with an action of
`H R` on `C_R(p)` and base change functors `B_u(p) : C_R(p) ⥤ C_S(u p)` for `u : R ⟶ S`, equivariant
and coherent. This is a pseudofunctor `P` on the category `PrescribedParameters Γ H`.

A *relative equivariant lift* of `P` adds functors `C_R(p) ⥤ C_R(q)` for the arrows `p ⟶ q` of
`Γ R`, coherently with one another, with the actions of `H R` and with base change. Following
`TauCeti.EquivariantGroupoidLift`, the analogous structure over one coefficient object, it is not
given by these functors and a list of coherence laws, but by one pseudofunctor on the total index
category `RelativeParameters Γ H`, together with a comparison of its restriction to
`PrescribedParameters Γ H` with `P` by equivalences of categories.

The rest of the structure is derived.

* For each `R`, restriction to the fibre over `R` is an `EquivariantGroupoidLift` of the categories
  `C_R(p)` with their actions of `H R`: `RelativeEquivariantLift.lift`.
* For each `u : R ⟶ S` there is a strong transformation `RelativeEquivariantLift.baseChange` from
  the joint pseudofunctor of the lift over `R` to the pullback of that over `S`. It is
  `L.joint.fiberBaseChange u G` for `G = (equivariantParameters Γ H).map u`; in general `G` is any
  functor with a proof that it equals `(equivariantParameters Γ H).map u`. The unit isomorphism
  `Pseudofunctor.fiberBaseChangeId` is stated for `u = 𝟙 R` and `G = 𝟭`, and the composition
  isomorphism `Pseudofunctor.fiberBaseChangeComp` for a composite arrow and a composite `G ⋙ G'`;
  they satisfy the associativity and unit laws.
* The fibre comparisons identify the images under the joint pseudofunctor of the transport arrows
  over `u`, which are the components of `RelativeEquivariantLift.baseChange`, with the prescribed
  `B_u(p)`, compatibly with the actions of `H R` and `H S`:
  `RelativeEquivariantLift.comparisonBaseChange`.
* The transport functors on the prescribed categories commute with `B_u`, compatibly with
  identities and composition in `Γ R`: `RelativeEquivariantLift.transportBaseChangeIso`,
  `RelativeEquivariantLift.transportBaseChangeIso_id` and
  `RelativeEquivariantLift.transportBaseChangeIso_comp`. They are also compatible with identities
  and composition in `A`, by `RelativeEquivariantLift.transportBaseChangeIso_id_base` and
  `RelativeEquivariantLift.transportBaseChangeIso_comp_base`.

The base change functors `B_u(p)` are not assumed to be equivalences.

## Main declarations

* `TauCeti.RelativeEquivariantLift`: relative equivariant lifts of `P`;
* `TauCeti.RelativeEquivariantLift.lift`: the equivariant lift over one coefficient object;
* `TauCeti.RelativeEquivariantLift.total`: the total pseudofunctor with fibres those of `P`;
* `TauCeti.RelativeEquivariantLift.IsLinear`: linearity of the transport functors over
  coefficient rings depending on `R`;
* `TauCeti.RelativeEquivariantLift.ofJoint`: a pseudofunctor on the total index category, as a
  relative lift of its own restriction.

## References

* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007), §1.3 and §10: categories attached to
  local parameters, with loop group actions and gauge equivalences.
* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055): pseudofunctors and strong transformations.
-/

public section

universe v₂ w₂ u₂ v₁ u₁ v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace TauCeti

variable {A : Type u} [Category.{v} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}

/-- The category prescribed by `P` at `p : Γ R`, with its action of the monoid `H R`. -/
abbrev prescribedAction (P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂})
    (R : A) (p : Γ.obj R) : LocallyDiscrete (SingleObj (H.obj R)) ⥤ᵖ Cat.{v₂, w₂} :=
  (loopInclusion R p).toPseudofunctor.comp P

/-- The base change functor prescribed by `P` along `u : R ⟶ S`, from the category at `p : Γ R` to
that at `q : Γ S`, for `u p = q`. Its equivariance is the naturality of the strong transformation
`P.mapNatTrans (loopInclusionBaseChange u p q h)`, of which it is the component. -/
abbrev prescribedBaseChange (P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂})
    {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S} (h : (Γ.map u).toFunctor.obj p = q) :
    EquivariantGroupoidLift.fiber (prescribedAction P R) p ⥤
      EquivariantGroupoidLift.fiber (prescribedAction P S) q :=
  (P.map (prescribedTransport u h).toLoc).toFunctor

/-- A **relative equivariant lift** of a family `P` of categories with actions of the monoids `H R`
and base change along the arrows of `A`: a pseudofunctor on the total index category
`RelativeParameters Γ H`, and a comparison of its restriction to the arrows with trivial component
in `Γ` with `P`, by equivalences of categories. -/
structure RelativeEquivariantLift
    (P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}) where
  /-- The joint pseudofunctor on the total index category. -/
  joint : LocallyDiscrete (RelativeParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}
  /-- The comparison of the joint pseudofunctor with the prescribed family. Its naturality
  isomorphisms are the compatibilities with the actions and with base change. -/
  comparison : (wideSubcategoryInclusion (gaugeTrivial Γ H)).toPseudofunctor.comp joint ⟶ P
  /-- The comparison is an equivalence of categories at every object. -/
  isEquivalence_comparison (X : LocallyDiscrete (PrescribedParameters Γ H)) :
    (comparison.app X).toFunctor.IsEquivalence

namespace RelativeEquivariantLift

open EquivariantGroupoidLift

variable {P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}}
  (L : RelativeEquivariantLift P)

/-- The equivalence of the joint category at `X` with the prescribed category. -/
-- The body is exposed so that `lift_fiberEquivalence` and, for restricted lifts,
-- `pullback_fiberEquivalence` hold by definition.
@[expose] noncomputable def fiberEquivalence (X : RelativeParameters Γ H) :
    CategoryTheory.Equivalence (L.joint.obj ⟨X⟩) (P.obj ⟨⟨X⟩⟩) :=
  letI := L.isEquivalence_comparison ⟨⟨X⟩⟩
  (L.comparison.app ⟨⟨X⟩⟩).toFunctor.asEquivalence

@[simp]
theorem fiberEquivalence_functor (X : RelativeParameters Γ H) :
    (L.fiberEquivalence X).functor = (L.comparison.app ⟨⟨X⟩⟩).toFunctor :=
  rfl

/-- The total pseudofunctor of a relative lift: the joint pseudofunctor, transported along the fibre
comparisons so that its categories are the prescribed ones. -/
-- The body is exposed so that its categories and functors unfold in the statements below.
@[expose] noncomputable def total : LocallyDiscrete (RelativeParameters Γ H) ⥤ᵖ Cat.{v₂, w₂} :=
  L.joint.transport (P := fun X ↦ P.obj ⟨⟨X⟩⟩) L.fiberEquivalence

@[simp]
theorem total_obj (X : LocallyDiscrete (RelativeParameters Γ H)) :
    L.total.obj X = P.obj ⟨⟨X.as⟩⟩ :=
  rfl

/-- The functors of the total pseudofunctor are those of the joint pseudofunctor, conjugated by the
fibre comparisons. -/
@[simp]
theorem total_map_toFunctor {X Y : RelativeParameters Γ H} (φ : X ⟶ Y) :
    (L.total.map φ.toLoc).toFunctor = (L.fiberEquivalence X).inverse ⋙
      (L.joint.map φ.toLoc).toFunctor ⋙ (L.fiberEquivalence Y).functor :=
  Pseudofunctor.transport_map_toFunctor _

/-- The unit isomorphisms of the total pseudofunctor are the images of those of the joint
pseudofunctor, followed by the counit of the fibre comparison. -/
@[simp]
theorem total_mapId'_hom_toNatTrans_app {X : RelativeParameters Γ H} (φ : X ⟶ X)
    (hφ : φ.toLoc = 𝟙 _) (M : P.obj ⟨⟨X⟩⟩) :
    (L.total.mapId' φ.toLoc hφ).hom.toNatTrans.app M =
      (L.fiberEquivalence X).functor.map ((L.joint.mapId' φ.toLoc hφ).hom.toNatTrans.app
        ((L.fiberEquivalence X).inverse.obj M)) ≫ (L.fiberEquivalence X).counit.app M :=
  Pseudofunctor.transport_mapId'_hom_toNatTrans_app _ _ _

/-- The composition isomorphisms of the total pseudofunctor are the images of those of the joint
pseudofunctor, followed by the unit of the middle fibre comparison. -/
@[simp]
theorem total_mapComp'_hom_toNatTrans_app {X Y Z : RelativeParameters Γ H} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (χ : X ⟶ Z) (h : φ.toLoc ≫ ψ.toLoc = χ.toLoc) (M : P.obj ⟨⟨X⟩⟩) :
    (L.total.mapComp' φ.toLoc ψ.toLoc χ.toLoc h).hom.toNatTrans.app M =
      (L.fiberEquivalence Z).functor.map
        ((L.joint.mapComp' φ.toLoc ψ.toLoc χ.toLoc h).hom.toNatTrans.app
            ((L.fiberEquivalence X).inverse.obj M) ≫
          (L.joint.map ψ.toLoc).toFunctor.map ((L.fiberEquivalence Y).unit.app _)) :=
  Pseudofunctor.transport_mapComp'_hom_toNatTrans_app _ _ _ _ _

/-- **The equivariant lift over a coefficient object `R`**: the restriction of the joint
pseudofunctor to `Γ R × SingleObj (H R)`, compared with the prescribed categories and their
actions of `H R`. -/
-- The body is exposed so that `lift_joint`, `lift_fiberEquivalence` and `lift_transport` hold by
-- definition.
@[expose] noncomputable def lift (R : A) :
    EquivariantGroupoidLift (Γ.obj R) (prescribedAction P R) where
  joint := (Grothendieck.ι (equivariantParameters Γ H) R).toPseudofunctor.comp L.joint
  -- The two iterated pullbacks to `SingleObj (H R)` are pullbacks along the same functor, by
  -- `loopInclusion_comp_wideSubcategoryInclusion`.
  comparison p :=
    Pseudofunctor.pullbackCompInv _ _ L.joint ≫
      Pseudofunctor.pullbackCompHom (loopInclusion R p) (wideSubcategoryInclusion _) L.joint ≫
        (loopInclusion R p).toPseudofunctor.whiskerLeft L.comparison
  isEquivalence_comparison p := L.isEquivalence_comparison ⟨(loopInclusion R p).obj _⟩

@[simp]
theorem lift_joint (R : A) :
    (L.lift R).joint =
      (Grothendieck.ι (equivariantParameters Γ H) R).toPseudofunctor.comp L.joint :=
  rfl

@[simp]
theorem lift_fiberEquivalence (R : A) (p : Γ.obj R) :
    (L.lift R).fiberEquivalence p = L.fiberEquivalence ⟨R, (p, SingleObj.star _)⟩ :=
  rfl

/-- The compatibility of the fibre comparison over `R` with the action of `a : H R` is the
naturality isomorphism of `L.comparison` at `a`. -/
@[simp]
theorem lift_comparison_naturality (R : A) (p : Γ.obj R) {x y : SingleObj (H.obj R)} (a : x ⟶ y) :
    ((L.lift R).comparison p).naturality a.toLoc =
      L.comparison.naturality ((loopInclusion R p).map a).toLoc :=
  -- Both transformations in front of the restriction of `L.comparison` have identity components.
  -- The arguments are given because finding them by unification is slow.
  (Pseudofunctor.pullbackCompInv_comp_naturality (Prod.sectR p (SingleObj (H.obj R)))
    (Grothendieck.ι (equivariantParameters Γ H) R) L.joint
    (Pseudofunctor.pullbackCompHom (loopInclusion R p) (wideSubcategoryInclusion _) L.joint ≫
      (loopInclusion R p).toPseudofunctor.whiskerLeft L.comparison) a.toLoc).trans
    (Pseudofunctor.pullbackCompHom_comp_naturality (loopInclusion R p)
      (wideSubcategoryInclusion _) L.joint
      ((loopInclusion R p).toPseudofunctor.whiskerLeft L.comparison) a.toLoc)

/-- The transport functors of the lift over `R` are the values of the total pseudofunctor. -/
theorem lift_transport (R : A) {p q : Γ.obj R} (g : p ⟶ q) :
    (L.lift R).transport g = (L.total.map ((gaugeInclusion R).map g).toLoc).toFunctor :=
  rfl

/-- The unit isomorphisms of transport over `R` are those of the total pseudofunctor. -/
theorem lift_transportId_hom_app (R : A) (p : Γ.obj R) (M : fiber (prescribedAction P R) p) :
    ((L.lift R).transportId p).hom.app M =
      (L.total.mapId' ((gaugeInclusion R).map (𝟙 p)).toLoc
        (congrArg Quiver.Hom.toLoc ((gaugeInclusion R).map_id p))).hom.toNatTrans.app M := by
  rw [transportId_hom_app, jointMapId_hom_app]
  refine Eq.trans ?_ (L.total_mapId'_hom_toNatTrans_app _ _ _).symm
  -- Both sides are images under the fibre comparison of a unit isomorphism of the joint
  -- pseudofunctor, restricted to the fibre over `R` on the left.
  let i := Grothendieck.ι (equivariantParameters Γ H) R
  have key := i.toPseudofunctor.comp_mapId'_eq_mapId' L.joint
    (𝟙 p ×ₘ 𝟙 (SingleObj.star (H.obj R))).toLoc rfl
  exact congrArg (fun t ↦ (L.fiberEquivalence ((gaugeInclusion R).obj p)).functor.map t ≫ _)
    (congrArg (fun t ↦ t.hom.toNatTrans.app
      ((L.fiberEquivalence ((gaugeInclusion R).obj p)).inverse.obj M)) key)

/-- The composition isomorphisms of transport over `R` are those of the total pseudofunctor. -/
theorem lift_transportComp_inv_app (R : A) {p q r : Γ.obj R} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) (M : fiber (prescribedAction P R) p) :
    ((L.lift R).transportComp g h gh hgh).inv.app M =
      (L.total.mapComp' ((gaugeInclusion R).map g).toLoc ((gaugeInclusion R).map h).toLoc
        ((gaugeInclusion R).map gh).toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← Functor.map_comp, hgh])).hom.toNatTrans.app M := by
  rw [transportComp_inv_app, jointMapComp_hom_app]
  refine Eq.trans ?_ (Pseudofunctor.transport_mapComp'_hom_toNatTrans_app _ _ _ _ _).symm
  -- Both sides are images under the fibre comparison of a composition isomorphism of the joint
  -- pseudofunctor, restricted to the fibre over `R` on the left.
  let i := Grothendieck.ι (equivariantParameters Γ H) R
  let e := 𝟙 (SingleObj.star (H.obj R))
  have key := i.toPseudofunctor.comp_mapComp'_eq_mapComp' L.joint (g ×ₘ e).toLoc (h ×ₘ e).toLoc
    (gh ×ₘ e).toLoc (congrArg Quiver.Hom.toLoc (Prod.hom_ext hgh (Category.comp_id e)))
  exact congrArg (fun t ↦ (L.fiberEquivalence ((gaugeInclusion R).obj r)).functor.map (t ≫ _))
    (congrArg (fun t ↦ t.hom.toNatTrans.app
      ((L.fiberEquivalence ((gaugeInclusion R).obj p)).inverse.obj M)) key)

/-! ### Base change -/

/-- Base change of the joint pseudofunctors of a relative lift along `u : R ⟶ S`, from the lift over
`R` to the pullback of the lift over `S` along `(g, a) ↦ (u g, u a)`. -/
noncomputable abbrev baseChange {R S : A} (u : R ⟶ S) :
    (L.lift R).joint ⟶
      ((equivariantParameters Γ H).map u).toFunctor.toPseudofunctor.comp (L.lift S).joint :=
  L.joint.fiberBaseChange u _ rfl

/-- At `p : Γ R`, base change is the joint pseudofunctor at the transport arrow over `u`. -/
theorem baseChange_app {R S : A} (u : R ⟶ S) (p : Γ.obj R) :
    (L.baseChange u).app ⟨(p, SingleObj.star (H.obj R))⟩ =
      L.joint.map (prescribedTransport u rfl).hom.toLoc :=
  rfl

/-- **Comparison of base change.** For `u : R ⟶ S` and `u p = q`, base change of the joint
pseudofunctor followed by the fibre comparison at `q` is isomorphic to the fibre comparison at `p`
followed by the prescribed base change. This is an isomorphism of strong transformations over
`SingleObj (H R)`, so it is compatible with the actions of `H R` and `H S`. The base change on
the left has the components `L.joint.map (prescribedTransport u h).hom.toLoc`; for `q = u p` and
`h = rfl` this is the component of `L.baseChange u` at `p`, by `baseChange_app`. -/
noncomputable def comparisonBaseChange {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S}
    (h : (Γ.map u).toFunctor.obj p = q) :
    ((wideSubcategoryInclusion (gaugeTrivial Γ H)).toPseudofunctor.comp L.joint).mapNatTrans
        (loopInclusionBaseChange u p q h) ≫
        ((H.map u).hom.toFunctor ⋙ loopInclusion S q).toPseudofunctor.whiskerLeft L.comparison ≅
      (loopInclusion R p).toPseudofunctor.whiskerLeft L.comparison ≫
        P.mapNatTrans (loopInclusionBaseChange u p q h) :=
  ((Pseudofunctor.precompNatTrans Cat (loopInclusionBaseChange u p q h)).naturality
    L.comparison).symm

@[simp]
theorem comparisonBaseChange_hom_as_app {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S}
    (h : (Γ.map u).toFunctor.obj p = q) (x : LocallyDiscrete (SingleObj (H.obj R))) :
    (L.comparisonBaseChange u h).hom.as.app x =
      (L.comparison.naturality (prescribedTransport u h).toLoc).hom :=
  (rfl)

@[simp]
theorem comparisonBaseChange_inv_as_app {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S}
    (h : (Γ.map u).toFunctor.obj p = q) (x : LocallyDiscrete (SingleObj (H.obj R))) :
    (L.comparisonBaseChange u h).inv.as.app x =
      (L.comparison.naturality (prescribedTransport u h).toLoc).inv :=
  (rfl)

/-- On an arrow with trivial component in `Γ`, the functor of the total pseudofunctor is isomorphic
to the prescribed one. -/
noncomputable def totalMapIso {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y) :
    (L.total.map φ.hom.toLoc).toFunctor ≅ (P.map φ.toLoc).toFunctor :=
  Functor.isoWhiskerLeft (L.fiberEquivalence X.obj).inverse
      (Cat.Hom.toNatIso (L.comparison.naturality φ.toLoc)) ≪≫
    (L.fiberEquivalence X.obj).invFunIdAssoc (P.map φ.toLoc).toFunctor

@[simp]
theorem totalMapIso_hom_app {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).hom.app M =
      (L.comparison.naturality φ.toLoc).hom.toNatTrans.app
          ((L.fiberEquivalence X.obj).inverse.obj M) ≫
        (P.map φ.toLoc).toFunctor.map ((L.fiberEquivalence X.obj).counit.app M) := by
  rw [totalMapIso]
  -- The first factor is a whiskering of the naturality isomorphism, with these components by
  -- definition.
  exact congrArg (_ ≫ ·) (Equivalence.invFunIdAssoc_hom_app ..)

@[simp]
theorem totalMapIso_inv_app {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).inv.app M =
      (P.map φ.toLoc).toFunctor.map ((L.fiberEquivalence X.obj).counitInv.app M) ≫
        (L.comparison.naturality φ.toLoc).inv.toNatTrans.app
          ((L.fiberEquivalence X.obj).inverse.obj M) := by
  rw [totalMapIso]
  -- The last factor is a whiskering of the naturality isomorphism, with these components by
  -- definition.
  exact congrArg (· ≫ _) (Equivalence.invFunIdAssoc_inv_app ..)

/-- The isomorphisms `totalMapIso` are compatible with the unit isomorphisms of the total
pseudofunctor and of `P`. -/
@[reassoc]
theorem totalMapIso_hom_app_comp_mapId'_hom_app {X : PrescribedParameters Γ H} (φ : X ⟶ X)
    (hφ : φ = 𝟙 X) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).hom.app M ≫
        (P.mapId' φ.toLoc (congrArg Quiver.Hom.toLoc hφ)).hom.toNatTrans.app M =
      (L.total.mapId' φ.hom.toLoc
        (congrArg (fun f ↦ f.hom.toLoc) hφ)).hom.toNatTrans.app M := by
  have hn := Pseudofunctor.StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app L.comparison
    φ.toLoc (congrArg Quiver.Hom.toLoc hφ) ((L.fiberEquivalence X.obj).inverse.obj M)
  have hε := (P.mapId' φ.toLoc (congrArg Quiver.Hom.toLoc hφ)).hom.toNatTrans.naturality
    ((L.fiberEquivalence X.obj).counit.app M)
  -- The equations are composed as terms, because the objects in them are written through `L.total`,
  -- through the restriction of `L.joint` and through `P`, and agree only after unfolding.
  refine (congrArg (· ≫ _) (L.totalMapIso_hom_app φ M)).trans (Eq.trans ?_
    (L.total_mapId'_hom_toNatTrans_app φ.hom (congrArg (fun f ↦ f.hom.toLoc) hφ) M).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hε).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hn.trans ?_))
  exact congrArg (fun t ↦ (L.fiberEquivalence X.obj).functor.map (t.hom.toNatTrans.app
      ((L.fiberEquivalence X.obj).inverse.obj M)))
    ((wideSubcategoryInclusion (gaugeTrivial Γ H)).toPseudofunctor.comp_mapId'_eq_mapId' L.joint
      φ.toLoc (congrArg Quiver.Hom.toLoc hφ))

/-- The isomorphisms `totalMapIso` are compatible with the composition isomorphisms of the total
pseudofunctor and of `P`. -/
@[reassoc]
theorem totalMapIso_hom_app_comp_mapComp'_hom_app {X Y Z : PrescribedParameters Γ H} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) (χ : X ⟶ Z) (h : φ ≫ ψ = χ) (M : P.obj ⟨X⟩) :
    (L.totalMapIso χ).hom.app M ≫
        (P.mapComp' φ.toLoc ψ.toLoc χ.toLoc (congrArg Quiver.Hom.toLoc h)).hom.toNatTrans.app M =
      (L.total.mapComp' φ.hom.toLoc ψ.hom.toLoc χ.hom.toLoc
          (congrArg (fun f ↦ f.hom.toLoc) h)).hom.toNatTrans.app M ≫
        (L.totalMapIso ψ).hom.app ((L.total.map φ.hom.toLoc).toFunctor.obj M) ≫
          (P.map ψ.toLoc).toFunctor.map ((L.totalMapIso φ).hom.app M) := by
  -- The cancellation of the unit and the counit of the fibre comparison at `Y`.
  have cancel {𝒞 𝒟 : Type w₂} [Category.{v₂} 𝒞] [Category.{v₂} 𝒟] (G : 𝒞 ⥤ 𝒟) {c₀ c₁ c₂ c₃ : 𝒞}
      {d₀ d₁ d₂ d₃ : 𝒟} {n : d₀ ⟶ d₁} {e : d₁ ⟶ d₂} {k : d₂ ⟶ G.obj c₃} {k' : d₁ ⟶ G.obj c₂}
      {a : d₀ ⟶ d₃} {m' : d₃ ⟶ G.obj c₁} {r : c₁ ⟶ c₂} {s : c₂ ⟶ c₃} {d₄ : 𝒟} {b : d₃ ⟶ d₄}
      {m : d₄ ⟶ G.obj c₀} {w : c₁ ⟶ c₀} {t : c₀ ⟶ c₁} (hk : e ≫ k = k' ≫ G.map s)
      (hn : n ≫ k' = a ≫ m' ≫ G.map r) (hm : b ≫ m = m' ≫ G.map w) (hw : w ≫ t = 𝟙 c₁) :
      (n ≫ e) ≫ k = (a ≫ b) ≫ (m ≫ G.map t) ≫ G.map (r ≫ s) := by
    simp only [Category.assoc, hk, reassoc_of% hn, reassoc_of% hm, G.map_comp]
    rw [← G.map_comp_assoc w t, hw, G.map_id, Category.id_comp]
  let M' := (L.fiberEquivalence X.obj).inverse.obj M
  let N := (L.joint.map φ.hom.toLoc).toFunctor.obj M'
  have hn := Pseudofunctor.StrongTrans.naturality_comp'_hom_app_comp_mapComp'_hom_app L.comparison
    φ.toLoc ψ.toLoc χ.toLoc (congrArg Quiver.Hom.toLoc h) M'
  have hJ := (wideSubcategoryInclusion (gaugeTrivial Γ H)).toPseudofunctor.comp_mapComp'_eq_mapComp'
    L.joint φ.toLoc ψ.toLoc χ.toLoc (congrArg Quiver.Hom.toLoc h)
  -- As above, the equations are composed as terms.
  refine (congrArg (· ≫ _) (L.totalMapIso_hom_app χ M)).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) ((L.total_mapComp'_hom_toNatTrans_app φ.hom ψ.hom χ.hom
        (congrArg (fun f ↦ f.hom.toLoc) h) M).trans (Functor.map_comp _ _ _))
      (congrArg₂ (· ≫ ·) (L.totalMapIso_hom_app ψ _)
        (congrArg (P.map ψ.toLoc).toFunctor.map (L.totalMapIso_hom_app φ M)))).symm)
  refine cancel (P.map ψ.toLoc).toFunctor
    ((P.mapComp' φ.toLoc ψ.toLoc χ.toLoc (congrArg Quiver.Hom.toLoc h)).hom.toNatTrans.naturality
      ((L.fiberEquivalence X.obj).counit.app M))
    (hn.trans (congrArg (fun t ↦ (L.fiberEquivalence Z.obj).functor.map
      (t.hom.toNatTrans.app M') ≫ _) hJ))
    ((L.comparison.naturality ψ.toLoc).hom.toNatTrans.naturality
      ((L.fiberEquivalence Y.obj).unit.app N))
    ((L.fiberEquivalence Y.obj).functor_unit_comp N)

section TransportBaseChange

variable {R S : A} (u : R ⟶ S) {p p' p'' : Γ.obj R} {q q' q'' : Γ.obj S}

/-- **Transport commutes with base change**: for `u : R ⟶ S` and an arrow `g : p ⟶ p'` of `Γ R`,
transport along `g` followed by the prescribed base change along `u` is isomorphic to base change
followed by transport along `u g`. The image `u g` is given as an arrow `g'` which agrees with it up
to equalities `h` and `h'` of the endpoints. -/
noncomputable def transportBaseChangeIso (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g') :
    (L.lift R).transport g ⋙ prescribedBaseChange P u h' ≅
      prescribedBaseChange P u h ⋙ (L.lift S).transport g' :=
  Functor.isoWhiskerLeft _ (L.totalMapIso (prescribedTransport u h')).symm ≪≫
    Cat.Hom.toNatIso (L.total.isoMapOfCommSq
      (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom u h h' g g' hg)).toLoc) ≪≫
    Functor.isoWhiskerRight (L.totalMapIso (prescribedTransport u h)) _

@[simp]
theorem transportBaseChangeIso_hom_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h' g g' hg).hom.app M =
      (L.totalMapIso (prescribedTransport u h')).inv.app (((L.lift R).transport g).obj M) ≫
        (L.total.isoMapOfCommSq (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom u h h'
          g g' hg)).toLoc).hom.toNatTrans.app M ≫
          ((L.lift S).transport g').map ((L.totalMapIso (prescribedTransport u h)).hom.app M) :=
  (rfl)

@[simp]
theorem transportBaseChangeIso_inv_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h' g g' hg).inv.app M =
      (((L.lift S).transport g').map ((L.totalMapIso (prescribedTransport u h)).inv.app M) ≫
        (L.total.isoMapOfCommSq (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom u h h'
          g g' hg)).toLoc).inv.toNatTrans.app M) ≫
          (L.totalMapIso (prescribedTransport u h')).hom.app (((L.lift R).transport g).obj M) :=
  (rfl)

/-- The isomorphism of transport with base change is compatible with identities of `Γ R`: at `𝟙 p`
it is the comparison of the unit isomorphisms of transport over `R` and over `S`. -/
@[reassoc]
theorem transportBaseChangeIso_id (h : (Γ.map u).toFunctor.obj p = q)
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h (𝟙 p) (𝟙 q) (by simp)).hom.app M ≫
        ((L.lift S).transportId q).hom.app ((prescribedBaseChange P u h).obj M) =
      (prescribedBaseChange P u h).map (((L.lift R).transportId p).hom.app M) := by
  have hsq := L.total.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom (H := H) u h h (𝟙 p) (𝟙 q)
      (by simp))).toLoc (congrArg Quiver.Hom.toLoc ((gaugeInclusion R).map_id p))
    (congrArg Quiver.Hom.toLoc ((gaugeInclusion S).map_id q)) M
  rw [transportBaseChangeIso_hom_app, lift_transportId_hom_app, lift_transportId_hom_app]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hsq` is the
  -- unit equation of the square, written with the 2-cells of `Cat`.
  exact Iso.conj_square_app_comp_eq_map_app _ _ _ _ _ hsq

/-- The isomorphism of transport with base change is compatible with composition in `Γ R`: at a
composite `f ≫ g = fg`, it is the pasting of those at `f` and `g`, along the composition
isomorphisms of transport over `R` and over `S`. -/
@[reassoc]
theorem transportBaseChangeIso_comp (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (h'' : (Γ.map u).toFunctor.obj p'' = q'')
    (f : p ⟶ p') (g : p' ⟶ p'') (fg : p ⟶ p'') (hfg : f ≫ g = fg)
    (f' : q ⟶ q') (g' : q' ⟶ q'') (fg' : q ⟶ q'') (hfg' : f' ≫ g' = fg')
    (hf : (Γ.map u).toFunctor.map f ≫ eqToHom h' = eqToHom h ≫ f')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h'' = eqToHom h' ≫ g')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h'' fg fg' (by
        rw [← hfg, ← hfg', Functor.map_comp, Category.assoc, hg, reassoc_of% hf])).hom.app M ≫
        ((L.lift S).transportComp f' g' fg' hfg').inv.app ((prescribedBaseChange P u h).obj M) =
      (prescribedBaseChange P u h'').map (((L.lift R).transportComp f g fg hfg).inv.app M) ≫
        (L.transportBaseChangeIso u h' h'' g g' hg).hom.app (((L.lift R).transport f).obj M) ≫
          ((L.lift S).transport g').map
            ((L.transportBaseChangeIso u h h' f f' hf).hom.app M) := by
  have hpaste := L.total.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom (H := H) u h h' f f' hf)).toLoc
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom u h' h'' g g' hg)).toLoc
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom u h h'' fg fg' (by
      rw [← hfg, ← hfg', Functor.map_comp, Category.assoc, hg, reassoc_of% hf]))).toLoc
    (congrArg Quiver.Hom.toLoc (((gaugeInclusion R).map_comp f g).symm.trans (by rw [hfg])))
    (congrArg Quiver.Hom.toLoc (((gaugeInclusion S).map_comp f' g').symm.trans (by rw [hfg']))) M
  rw [transportBaseChangeIso_hom_app, transportBaseChangeIso_hom_app,
    transportBaseChangeIso_hom_app, lift_transportComp_inv_app, lift_transportComp_inv_app]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hpaste` is the
  -- pasting equation of their squares, written with the 2-cells of `Cat`.
  exact Iso.conj_square_pasting_app _ _ _ _ _ _ _ _ _ hpaste

/-- The isomorphism of transport with base change is compatible with identities of `A`: over `𝟙 R`,
it is the comparison of the unit isomorphisms of the prescribed base change at the two
endpoints. -/
@[reassoc]
theorem transportBaseChangeIso_id_base (h : (Γ.map (𝟙 R)).toFunctor.obj p = p)
    (h' : (Γ.map (𝟙 R)).toFunctor.obj p' = p') (g : p ⟶ p')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso (𝟙 R) h h' g g
        (Cat.map_id_map_comp_eqToHom Γ h h' g)).hom.app M ≫
        ((L.lift R).transport g).map ((P.mapId' (prescribedTransport (𝟙 R) h).toLoc
          (congrArg Quiver.Hom.toLoc (prescribedTransport_id h))).hom.toNatTrans.app M) =
      (P.mapId' (prescribedTransport (𝟙 R) h').toLoc
        (congrArg Quiver.Hom.toLoc (prescribedTransport_id h'))).hom.toNatTrans.app
          (((L.lift R).transport g).obj M) := by
  have hsq := L.total.isoMapOfCommSq_hom_whiskerRight_mapId'_app
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom (H := H) (𝟙 R) h h' g g
      (Cat.map_id_map_comp_eqToHom Γ h h' g))).toLoc
    (congrArg (fun f ↦ f.hom.toLoc) (prescribedTransport_id (H := H) h))
    (congrArg (fun f ↦ f.hom.toLoc) (prescribedTransport_id (H := H) h')) M
  rw [transportBaseChangeIso_hom_app]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hsq` is the
  -- unit equation of the square, written with the 2-cells of `Cat`.
  exact Iso.conj_square_app_comp_map_app_eq _ _ _ _ _ _ _ _
    (L.totalMapIso_hom_app_comp_mapId'_hom_app _ (prescribedTransport_id h) M)
    (L.totalMapIso_hom_app_comp_mapId'_hom_app _ (prescribedTransport_id h') _) hsq

/-- The isomorphism of transport with base change is compatible with composition in `A`: over a
composite `u ≫ v`, it is the pasting of those over `u` and `v`, along the composition isomorphisms
of the prescribed base change at the two endpoints. -/
@[reassoc]
theorem transportBaseChangeIso_comp_base {T : A} (v : S ⟶ T) {r r' : Γ.obj T}
    (h : (Γ.map u).toFunctor.obj p = q) (h' : (Γ.map u).toFunctor.obj p' = q')
    (k : (Γ.map v).toFunctor.obj q = r) (k' : (Γ.map v).toFunctor.obj q' = r')
    (g : p ⟶ p') (g' : q ⟶ q') (g'' : r ⟶ r')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (hg' : (Γ.map v).toFunctor.map g' ≫ eqToHom k' = eqToHom k ≫ g'')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso (u ≫ v) (by simp [h, k]) (by simp [h', k']) g g''
        (Cat.map_comp_map_comp_eqToHom Γ u v hg hg')).hom.app M ≫
        ((L.lift T).transport g'').map ((P.mapComp' (prescribedTransport u h).toLoc
          (prescribedTransport v k).toLoc (prescribedTransport (u ≫ v) _).toLoc
          (congrArg Quiver.Hom.toLoc
            (prescribedTransport_comp_prescribedTransport u v h k))).hom.toNatTrans.app M) =
      (P.mapComp' (prescribedTransport u h').toLoc (prescribedTransport v k').toLoc
        (prescribedTransport (u ≫ v) _).toLoc (congrArg Quiver.Hom.toLoc
          (prescribedTransport_comp_prescribedTransport u v h' k'))).hom.toNatTrans.app
            (((L.lift R).transport g).obj M) ≫
        (prescribedBaseChange P v k').map ((L.transportBaseChangeIso u h h' g g' hg).hom.app M) ≫
          (L.transportBaseChangeIso v k k' g' g'' hg').hom.app
            ((prescribedBaseChange P u h).obj M) := by
  have hw := prescribedTransport_comp_prescribedTransport (H := H) u v h k
  have hw' := prescribedTransport_comp_prescribedTransport (H := H) u v h' k'
  have hpaste := L.total.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom (H := H) u h h' g g' hg)).toLoc
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom v k k' g' g'' hg')).toLoc
    (CommSq.mk (gaugeInclusion_map_comp_prescribedTransport_hom (u ≫ v) (by simp [h, k])
      (by simp [h', k']) g g'' (Cat.map_comp_map_comp_eqToHom Γ u v hg hg'))).toLoc
    (congrArg (fun f ↦ f.hom.toLoc) hw) (congrArg (fun f ↦ f.hom.toLoc) hw') M
  rw [transportBaseChangeIso_hom_app, transportBaseChangeIso_hom_app,
    transportBaseChangeIso_hom_app]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hpaste` is the
  -- pasting equation of their squares, written with the 2-cells of `Cat`.
  exact Iso.conj_square_vertical_pasting_app _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (L.totalMapIso_hom_app_comp_mapComp'_hom_app _ _ _ hw M)
    (L.totalMapIso_hom_app_comp_mapComp'_hom_app _ _ _ hw' _) hpaste

end TransportBaseChange

/-! ### Linearity -/

section Linear

variable (k : A → Type*) [∀ R, Semiring (k R)]
  [∀ R p, Preadditive (fiber (prescribedAction P R) p)]
  [∀ R p, CategoryTheory.Linear (k R) (fiber (prescribedAction P R) p)]

/-- A relative lift is linear if the transport functors over each `R`, on the prescribed categories,
are linear over the coefficient ring `k R`. -/
class IsLinear (L : RelativeEquivariantLift P) : Prop where
  /-- The equivariant lift over every coefficient object is linear. -/
  isLinear_lift (R : A) : (L.lift R).IsLinear (k R)

attribute [instance] IsLinear.isLinear_lift

/-- A relative lift is linear over `k` if and only if every transport functor over every `R` is
`k R`-linear. -/
theorem isLinear_iff : L.IsLinear k ↔
    ∀ (R : A) (p q : Γ.obj R) (g : p ⟶ q), ((L.lift R).transport g).Linear (k R) := by
  simp only [← EquivariantGroupoidLift.isLinear_iff]
  exact ⟨fun h ↦ h.isLinear_lift, fun h ↦ ⟨h⟩⟩

end Linear

/-! ### Lifts from pseudofunctors on the total index category -/

/-- A pseudofunctor on the total index category is a relative lift of its own restriction to the
arrows with trivial component in `Γ`, with the identity comparison. -/
-- The body is exposed because the type of `ofJoint_comparison` needs `(ofJoint F).joint` to unfold
-- to `F`.
@[expose, simps]
def ofJoint (F : LocallyDiscrete (RelativeParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}) :
    RelativeEquivariantLift
      ((wideSubcategoryInclusion (gaugeTrivial Γ H)).toPseudofunctor.comp F) where
  joint := F
  comparison := 𝟙 _
  isEquivalence_comparison X := inferInstanceAs (𝟭 (F.obj ⟨X.as.obj⟩)).IsEquivalence

end RelativeEquivariantLift

end TauCeti
