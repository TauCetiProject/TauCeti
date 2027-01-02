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
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
public import TauCeti.CategoryTheory.Functor.TwoSquare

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
  the joint pseudofunctor of the lift over `R` to the pullback of that over `S` along
  `(equivariantParameters Γ H).map u`, or along any functor `G` equal to it. It is
  `L.joint.fiberBaseChange u G`, so it has the unit isomorphism `Pseudofunctor.fiberBaseChangeId`
  for `u = 𝟙 R` and `G = 𝟭`, and the composition isomorphism `Pseudofunctor.fiberBaseChangeComp` for
  a composite arrow and a composite `G ⋙ G'`; they satisfy the associativity and unit laws.
* The fibre comparisons identify the images under the joint pseudofunctor of the transport arrows
  over `u`, which are the components of `RelativeEquivariantLift.baseChange`, with the prescribed
  `B_u(p)`, compatibly with the actions of `H R` and `H S`:
  `RelativeEquivariantLift.comparisonBaseChange`.
* The transport functors on the prescribed categories commute with `B_u`, compatibly with
  identities and composition in `Γ R`: `RelativeEquivariantLift.transportBaseChangeIso`,
  `RelativeEquivariantLift.transportBaseChangeIso_id` and
  `RelativeEquivariantLift.transportBaseChangeIso_comp`. They are also compatible with identities
  and composition in `A`, by `RelativeEquivariantLift.transportBaseChangeIso_id_base` and
  `RelativeEquivariantLift.transportBaseChangeIso_comp_base`. For an arrow of `Γ R` which `u` sends
  to an identity, base change does not see the transport functor:
  `RelativeEquivariantLift.transportBaseChangeIsoOfMapEqId`.

The base change functors `B_u(p)` are not assumed to be equivalences.

## Main declarations

* `TauCeti.prescribedActionBaseChangeIso`: the equivariance of the prescribed base change functors,
  with its unit and product diagrams `TauCeti.prescribedActionBaseChangeIso_one` and
  `TauCeti.prescribedActionBaseChangeIso_mul`;
* `TauCeti.RelativeEquivariantLift`: relative equivariant lifts of `P`;
* `TauCeti.RelativeEquivariantLift.lift`: the equivariant lift over one coefficient object;
* `TauCeti.RelativeEquivariantLift.total`: the total pseudofunctor with fibres those of `P`;
* `TauCeti.RelativeEquivariantLift.IsLinear`: linearity of the transport functors over
  coefficient rings depending on `R`;
* `TauCeti.RelativeEquivariantLift.copy`: a lift of `P` as a lift of a copy of `P`;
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
  (monoidInclusion R p).toPseudofunctor.comp P

/-- The base change functor prescribed by `P` along `u : R ⟶ S`, from the category at `p : Γ R` to
that at `q : Γ S`, for `u p = q`. Its equivariance is the naturality of the strong transformation
`P.mapNatTrans (monoidInclusionBaseChange u p q h)`, of which it is the component. -/
abbrev prescribedBaseChange (P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂})
    {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S} (h : (Γ.map u).toFunctor.obj p = q) :
    EquivariantGroupoidLift.fiber (prescribedAction P R) p ⥤
      EquivariantGroupoidLift.fiber (prescribedAction P S) q :=
  (P.map (prescribedTransport u h).toLoc).toFunctor

section ActionBaseChange

variable (P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}) {R S : A} (u : R ⟶ S)
  {p : Γ.obj R} {q : Γ.obj S} (h : (Γ.map u).toFunctor.obj p = q) (g : H.obj R)

/-- **Equivariance of the prescribed base change**: for `u : R ⟶ S` with `u p = q` and `g : H R`,
the action of `g` followed by base change is isomorphic to base change followed by the action of
`u g`. This is the naturality isomorphism at `g` of the strong transformation
`P.mapNatTrans (monoidInclusionBaseChange u p q h)`, by
`TauCeti.prescribedActionBaseChangeIso_def`. Its unit and product diagrams are
`TauCeti.prescribedActionBaseChangeIso_one` and `TauCeti.prescribedActionBaseChangeIso_mul`. -/
def prescribedActionBaseChangeIso :
    ((prescribedAction P R p).map (X := ⟨SingleObj.star _⟩) (Y := ⟨SingleObj.star _⟩)
        ⟨g⟩).toFunctor ⋙ prescribedBaseChange P u h ≅
      prescribedBaseChange P u h ⋙ ((prescribedAction P S q).map (X := ⟨SingleObj.star _⟩)
        (Y := ⟨SingleObj.star _⟩) ⟨(H.map u).hom g⟩).toFunctor :=
  Cat.Hom.toNatIso ((P.mapNatTrans (monoidInclusionBaseChange u p q h)).naturality
    (a := ⟨SingleObj.star _⟩) (b := ⟨SingleObj.star _⟩) ⟨g⟩)

/-- The equivariance isomorphism is the composite of two composition isomorphisms of `P`, for the
two paths of the square `TauCeti.monoidInclusion_map_comp_prescribedTransport`. -/
@[simp]
theorem prescribedActionBaseChangeIso_hom_app
    (M : EquivariantGroupoidLift.fiber (prescribedAction P R) p) :
    (prescribedActionBaseChangeIso P u h g).hom.app M =
      (P.mapComp ((monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _)
          g).toLoc (prescribedTransport u h).toLoc).inv.toNatTrans.app M ≫
        (P.mapComp' (prescribedTransport u h).toLoc ((monoidInclusion S q).map
          (X := SingleObj.star _) (Y := SingleObj.star _) ((H.map u).hom g)).toLoc _
          (congrArg Quiver.Hom.toLoc
            (monoidInclusion_map_comp_prescribedTransport u h g).symm)).hom.toNatTrans.app M :=
  -- By `Pseudofunctor.mapNatTrans_naturality` and the definition of `Pseudofunctor.isoMapOfCommSq`.
  (rfl)

@[simp]
theorem prescribedActionBaseChangeIso_inv_app
    (M : EquivariantGroupoidLift.fiber (prescribedAction P R) p) :
    (prescribedActionBaseChangeIso P u h g).inv.app M =
      (P.mapComp' (prescribedTransport u h).toLoc ((monoidInclusion S q).map
          (X := SingleObj.star _) (Y := SingleObj.star _) ((H.map u).hom g)).toLoc _
          (congrArg Quiver.Hom.toLoc
            (monoidInclusion_map_comp_prescribedTransport u h g).symm)).inv.toNatTrans.app M ≫
        (P.mapComp ((monoidInclusion R p).map (X := SingleObj.star _) (Y := SingleObj.star _)
          g).toLoc (prescribedTransport u h).toLoc).hom.toNatTrans.app M :=
  -- As above.
  (rfl)

/-- The equivariance isomorphism at `g` is the naturality isomorphism at `g` of the strong
transformation induced by the transport arrows over `u`. -/
theorem prescribedActionBaseChangeIso_def :
    prescribedActionBaseChangeIso P u h g =
      Cat.Hom.toNatIso ((P.mapNatTrans (monoidInclusionBaseChange u p q h)).naturality
        (a := ⟨SingleObj.star _⟩) (b := ⟨SingleObj.star _⟩) ⟨g⟩) :=
  (rfl)

/-- **Unit diagram** of the equivariance of base change: at `1 : H R`, the equivariance isomorphism
is the comparison of the unit isomorphisms of the actions of `H R` and of `H S`. -/
@[reassoc]
theorem prescribedActionBaseChangeIso_one
    (M : EquivariantGroupoidLift.fiber (prescribedAction P R) p) :
    (prescribedActionBaseChangeIso P u h 1).hom.app M ≫
        ((prescribedAction P S q).mapId' (b := ⟨SingleObj.star _⟩) ⟨(H.map u).hom 1⟩
          (Discrete.ext (by
            rw [LocallyDiscrete.id_as, SingleObj.id_as_one, map_one]))).hom.toNatTrans.app
              ((prescribedBaseChange P u h).obj M) =
      (prescribedBaseChange P u h).map
        ((EquivariantGroupoidLift.actId (prescribedAction P R) p).hom.app M) := by
  rw [prescribedActionBaseChangeIso_def, Pseudofunctor.mapNatTrans_naturality,
    EquivariantGroupoidLift.actId_hom_app, Pseudofunctor.comp_mapId'_eq_mapId',
    Pseudofunctor.comp_mapId'_eq_mapId']
  -- The goal is this unit equation of the naturality square, with the values of `P` written through
  -- `prescribedAction` and `monoidInclusionBaseChange`, so the lemma is applied as a term.
  exact P.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (CommSq.mk (monoidInclusion_map_comp_prescribedTransport u h 1)).toLoc _ _ M

/-- **Product diagram** of the equivariance of base change: at a product `g' * g`, the equivariance
isomorphism is the pasting of those at `g` and at `g'`, along the composition isomorphisms of the
actions of `H R` and of `H S`. -/
@[reassoc]
theorem prescribedActionBaseChangeIso_mul (g' : H.obj R)
    (M : EquivariantGroupoidLift.fiber (prescribedAction P R) p) :
    (prescribedActionBaseChangeIso P u h (g' * g)).hom.app M ≫
        (EquivariantGroupoidLift.actComp (prescribedAction P S) q ((H.map u).hom g)
          ((H.map u).hom g') ((H.map u).hom (g' * g))
          (by rw [SingleObj.comp_as_mul, map_mul])).hom.app ((prescribedBaseChange P u h).obj M) =
      (prescribedBaseChange P u h).map ((EquivariantGroupoidLift.actComp (prescribedAction P R) p
          g g' (g' * g) (SingleObj.comp_as_mul _ _ _)).hom.app M) ≫
        (prescribedActionBaseChangeIso P u h g').hom.app
            ((EquivariantGroupoidLift.act (prescribedAction P R) p g).obj M) ≫
          (EquivariantGroupoidLift.act (prescribedAction P S) q ((H.map u).hom g')).map
            ((prescribedActionBaseChangeIso P u h g).hom.app M) := by
  simp only [prescribedActionBaseChangeIso_def, Pseudofunctor.mapNatTrans_naturality]
  rw [EquivariantGroupoidLift.actComp_hom_app, EquivariantGroupoidLift.actComp_hom_app,
    Pseudofunctor.comp_mapComp'_eq_mapComp', Pseudofunctor.comp_mapComp'_eq_mapComp']
  -- As above, for the pasting equation of the naturality squares at `g` and at `g'`.
  exact P.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app
    (CommSq.mk (monoidInclusion_map_comp_prescribedTransport u h g)).toLoc
    (CommSq.mk (monoidInclusion_map_comp_prescribedTransport u h g')).toLoc
    (CommSq.mk (monoidInclusion_map_comp_prescribedTransport u h (g' * g))).toLoc _ _ M

end ActionBaseChange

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
  comparison : (wideSubcategoryInclusion (parameterTrivial Γ H)).toPseudofunctor.comp joint ⟶ P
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
  -- `monoidInclusion_comp_wideSubcategoryInclusion`.
  comparison p :=
    Pseudofunctor.pullbackCompInv _ _ L.joint ≫
      Pseudofunctor.pullbackCompHom (monoidInclusion R p) (wideSubcategoryInclusion _) L.joint ≫
        (monoidInclusion R p).toPseudofunctor.whiskerLeft L.comparison
  -- The first two transformations have identity components, so the components of the composite are
  -- those of `L.comparison`, by definition of the composition in `Cat`.
  isEquivalence_comparison p := L.isEquivalence_comparison ⟨(monoidInclusion R p).obj _⟩

@[simp]
theorem lift_joint (R : A) :
    (L.lift R).joint =
      (Grothendieck.ι (equivariantParameters Γ H) R).toPseudofunctor.comp L.joint :=
  rfl

@[simp]
theorem lift_fiberEquivalence (R : A) (p : Γ.obj R) :
    (L.lift R).fiberEquivalence p = L.fiberEquivalence ⟨R, (p, SingleObj.star _)⟩ :=
  rfl

/-- The components of the fibre comparison over `R` are those of `L.comparison`. -/
@[simp]
theorem lift_comparison_app (R : A) (p : Γ.obj R) (x : LocallyDiscrete (SingleObj (H.obj R))) :
    ((L.lift R).comparison p).app x = L.comparison.app ⟨(monoidInclusion R p).obj x.as⟩ :=
  -- Both transformations in front of the restriction of `L.comparison` have identity components.
  rfl

/-- The compatibility of the fibre comparison over `R` with the action of `a : H R` is the
naturality isomorphism of `L.comparison` at `a`. -/
@[simp]
theorem lift_comparison_naturality (R : A) (p : Γ.obj R) {x y : SingleObj (H.obj R)} (a : x ⟶ y) :
    ((L.lift R).comparison p).naturality a.toLoc =
      L.comparison.naturality ((monoidInclusion R p).map a).toLoc :=
  -- Both transformations in front of the restriction of `L.comparison` have identity components.
  -- The arguments are given because finding them by unification is slow.
  (Pseudofunctor.pullbackCompInv_comp_naturality (Prod.sectR p (SingleObj (H.obj R)))
    (Grothendieck.ι (equivariantParameters Γ H) R) L.joint
    (Pseudofunctor.pullbackCompHom (monoidInclusion R p) (wideSubcategoryInclusion _) L.joint ≫
      (monoidInclusion R p).toPseudofunctor.whiskerLeft L.comparison) a.toLoc).trans
    (Pseudofunctor.pullbackCompHom_comp_naturality (monoidInclusion R p)
      (wideSubcategoryInclusion _) L.joint
      ((monoidInclusion R p).toPseudofunctor.whiskerLeft L.comparison) a.toLoc)

/-- The transport functors of the lift over `R` are the values of the total pseudofunctor. -/
theorem lift_transport (R : A) {p q : Γ.obj R} (g : p ⟶ q) :
    (L.lift R).transport g = (L.total.map ((parameterInclusion R).map g).toLoc).toFunctor :=
  rfl

/-- The unit isomorphisms of transport over `R` are those of the total pseudofunctor. -/
theorem lift_transportId_hom_app (R : A) (p : Γ.obj R) (M : fiber (prescribedAction P R) p) :
    ((L.lift R).transportId p).hom.app M =
      (L.total.mapId' ((parameterInclusion R).map (𝟙 p)).toLoc
        (congrArg Quiver.Hom.toLoc ((parameterInclusion R).map_id p))).hom.toNatTrans.app M := by
  rw [transportId_hom_app, jointMapId_hom_app]
  -- The left side is the component formula of the transport of the restriction of `L.joint` to the
  -- fibre over `R`, by `lift_joint` and `lift_fiberEquivalence`.
  let i := Grothendieck.ι (equivariantParameters Γ H) R
  exact (Pseudofunctor.transport_mapId'_hom_toNatTrans_app (F := i.toPseudofunctor.comp L.joint)
      (e := fun x ↦ L.fiberEquivalence (i.obj x)) _ _ M).symm.trans
    (congrArg (fun t ↦ t.hom.toNatTrans.app M)
      (Pseudofunctor.toPseudofunctor_comp_transport_mapId' L.joint L.fiberEquivalence i
        (𝟙 p ×ₘ 𝟙 (SingleObj.star (H.obj R))) rfl))

/-- The composition isomorphisms of transport over `R` are those of the total pseudofunctor. -/
theorem lift_transportComp_inv_app (R : A) {p q r : Γ.obj R} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) (M : fiber (prescribedAction P R) p) :
    ((L.lift R).transportComp g h gh hgh).inv.app M =
      (L.total.mapComp' ((parameterInclusion R).map g).toLoc ((parameterInclusion R).map h).toLoc
        ((parameterInclusion R).map gh).toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← Functor.map_comp, hgh])).hom.toNatTrans.app M := by
  rw [transportComp_inv_app, jointMapComp_hom_app]
  -- As above, for the component formula of the composition isomorphisms.
  let i := Grothendieck.ι (equivariantParameters Γ H) R
  let e := 𝟙 (SingleObj.star (H.obj R))
  exact (Pseudofunctor.transport_mapComp'_hom_toNatTrans_app (F := i.toPseudofunctor.comp L.joint)
      (e := fun x ↦ L.fiberEquivalence (i.obj x)) _ _ _ _ M).symm.trans
    (congrArg (fun t ↦ t.hom.toNatTrans.app M)
      (Pseudofunctor.toPseudofunctor_comp_transport_mapComp' L.joint L.fiberEquivalence i
        (g ×ₘ e) (h ×ₘ e) (gh ×ₘ e) (Prod.hom_ext hgh (Category.comp_id e))))

/-! ### Base change -/

/-- Base change of the joint pseudofunctors of a relative lift along `u : R ⟶ S`, from the lift over
`R` to the pullback of the lift over `S` along `(g, a) ↦ (u g, u a)`. As in
`Pseudofunctor.fiberBaseChange`, this functor is a variable `G` with a proof that it is
`(equivariantParameters Γ H).map u`, so that the unit isomorphism `Pseudofunctor.fiberBaseChangeId`
and the composition isomorphism `Pseudofunctor.fiberBaseChangeComp` of `L.joint` apply, with
`G = 𝟭` and with a composite `G ⋙ G'`. -/
noncomputable abbrev baseChange {R S : A} (u : R ⟶ S)
    (G : (equivariantParameters Γ H).obj R ⥤ (equivariantParameters Γ H).obj S)
    (h : ((equivariantParameters Γ H).map u).toFunctor = G) :
    (L.lift R).joint ⟶ G.toPseudofunctor.comp (L.lift S).joint :=
  L.joint.fiberBaseChange u G h

/-- At `p : Γ R`, base change is the joint pseudofunctor at the transport arrow over `u`. -/
theorem baseChange_app {R S : A} (u : R ⟶ S) (p : Γ.obj R) :
    (L.baseChange u _ rfl).app ⟨(p, SingleObj.star (H.obj R))⟩ =
      L.joint.map (prescribedTransport u rfl).hom.toLoc :=
  -- The objects are written through `equivariantParameters`, so the lemmas are applied as terms.
  (L.joint.fiberBaseChange_app u _ rfl _).trans
    (congrArg (fun φ : (Grothendieck.ι (equivariantParameters Γ H) R).obj (p, SingleObj.star _) ⟶
        (Grothendieck.ι (equivariantParameters Γ H) S).obj (_, SingleObj.star _) ↦
          L.joint.map φ.toLoc)
      ((Grothendieck.ιNatTransOfEq_app u _ rfl _).trans (prescribedTransport_hom u rfl).symm))

/-- **Comparison of base change.** For `u : R ⟶ S` and `u p = q`, base change of the joint
pseudofunctor followed by the fibre comparison at `q` is isomorphic to the fibre comparison at `p`
followed by the prescribed base change. This is an isomorphism of strong transformations over
`SingleObj (H R)`, so it is compatible with the actions of `H R` and `H S`. The base change on
the left has the components `L.joint.map (prescribedTransport u h).hom.toLoc`; for `q = u p` and
`h = rfl` this is the component of `L.baseChange u _ rfl` at `p`, by `baseChange_app`. -/
noncomputable def comparisonBaseChange {R S : A} (u : R ⟶ S) {p : Γ.obj R} {q : Γ.obj S}
    (h : (Γ.map u).toFunctor.obj p = q) :
    ((wideSubcategoryInclusion (parameterTrivial Γ H)).toPseudofunctor.comp L.joint).mapNatTrans
        (monoidInclusionBaseChange u p q h) ≫
        ((H.map u).hom.toFunctor ⋙ monoidInclusion S q).toPseudofunctor.whiskerLeft L.comparison ≅
      (monoidInclusion R p).toPseudofunctor.whiskerLeft L.comparison ≫
        P.mapNatTrans (monoidInclusionBaseChange u p q h) :=
  -- By definition, the components of `precompNatTrans` are the transformations `mapNatTrans`, and
  -- `precomp` acts on `1`-morphisms by `whiskerLeft`.
  ((Pseudofunctor.precompNatTrans Cat (monoidInclusionBaseChange u p q h)).naturality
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
  letI := L.isEquivalence_comparison
  -- On the prescribed arrows, `L.total` is the transport of the restriction of `L.joint`, by
  -- definition.
  Pseudofunctor.StrongTrans.transportMapIso L.comparison φ.toLoc

@[simp]
theorem totalMapIso_hom_app {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).hom.app M =
      (L.comparison.naturality φ.toLoc).hom.toNatTrans.app
          ((L.fiberEquivalence X.obj).inverse.obj M) ≫
        (P.map φ.toLoc).toFunctor.map ((L.fiberEquivalence X.obj).counit.app M) :=
  have := L.isEquivalence_comparison
  -- `L.fiberEquivalence` is given by the components of `L.comparison`, by definition.
  Pseudofunctor.StrongTrans.transportMapIso_hom_app L.comparison φ.toLoc M

@[simp]
theorem totalMapIso_inv_app {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).inv.app M =
      (P.map φ.toLoc).toFunctor.map ((L.fiberEquivalence X.obj).counitInv.app M) ≫
        (L.comparison.naturality φ.toLoc).inv.toNatTrans.app
          ((L.fiberEquivalence X.obj).inverse.obj M) :=
  have := L.isEquivalence_comparison
  -- As above.
  Pseudofunctor.StrongTrans.transportMapIso_inv_app L.comparison φ.toLoc M

/-- The isomorphisms `totalMapIso` are compatible with the unit isomorphisms of the total
pseudofunctor and of `P`. -/
@[reassoc]
theorem totalMapIso_hom_app_comp_mapId'_hom_app {X : PrescribedParameters Γ H} (φ : X ⟶ X)
    (hφ : φ = 𝟙 X) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).hom.app M ≫
        (P.mapId' φ.toLoc (congrArg Quiver.Hom.toLoc hφ)).hom.toNatTrans.app M =
      (L.total.mapId' φ.hom.toLoc
        (congrArg (fun f ↦ f.hom.toLoc) hφ)).hom.toNatTrans.app M := by
  have := L.isEquivalence_comparison
  -- `L.fiberEquivalence` is given by the components of `L.comparison`, by definition.
  exact (Pseudofunctor.StrongTrans.transportMapIso_hom_app_comp_mapId'_hom_app L.comparison φ.toLoc
    (congrArg Quiver.Hom.toLoc hφ) M).trans (congrArg (fun t ↦ t.hom.toNatTrans.app M)
      (Pseudofunctor.toPseudofunctor_comp_transport_mapId' L.joint L.fiberEquivalence
        (wideSubcategoryInclusion (parameterTrivial Γ H)) φ hφ))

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
  have := L.isEquivalence_comparison
  -- As above.
  exact (Pseudofunctor.StrongTrans.transportMapIso_hom_app_comp_mapComp'_hom_app L.comparison
    φ.toLoc ψ.toLoc χ.toLoc (congrArg Quiver.Hom.toLoc h) M).trans
    (congrArg (fun t ↦ t.hom.toNatTrans.app M ≫ _)
      (Pseudofunctor.toPseudofunctor_comp_transport_mapComp' L.joint L.fiberEquivalence
        (wideSubcategoryInclusion (parameterTrivial Γ H)) φ ψ χ h))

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
      (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom u h h' g g' hg)).toLoc) ≪≫
    Functor.isoWhiskerRight (L.totalMapIso (prescribedTransport u h)) _

@[simp]
theorem transportBaseChangeIso_hom_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h' g g' hg).hom.app M =
      (L.totalMapIso (prescribedTransport u h')).inv.app (((L.lift R).transport g).obj M) ≫
        (L.total.isoMapOfCommSq (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom u h
          h' g g' hg)).toLoc).hom.toNatTrans.app M ≫
          ((L.lift S).transport g').map ((L.totalMapIso (prescribedTransport u h)).hom.app M) :=
  (rfl)

@[simp]
theorem transportBaseChangeIso_inv_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h' g g' hg).inv.app M =
      (((L.lift S).transport g').map ((L.totalMapIso (prescribedTransport u h)).inv.app M) ≫
        (L.total.isoMapOfCommSq (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom u h
          h' g g' hg)).toLoc).inv.toNatTrans.app M) ≫
          (L.totalMapIso (prescribedTransport u h')).hom.app (((L.lift R).transport g).obj M) :=
  (rfl)

/-- As a two-square with vertical functors the prescribed base change functors, the isomorphism of
transport with base change is the square of the total pseudofunctor, with its vertical functors
replaced by the prescribed ones along `totalMapIso`. -/
theorem transportBaseChangeIso_hom (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g') :
    (L.transportBaseChangeIso u h h' g g' hg).hom =
      TwoSquare.whiskerVertical (T := (L.lift R).transport g) (B := (L.lift S).transport g')
        (L.total.isoMapOfCommSq (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom u h
          h' g g' hg)).toLoc).hom.toNatTrans
        (L.totalMapIso (prescribedTransport u h)).hom
        (L.totalMapIso (prescribedTransport u h')).inv :=
  NatTrans.ext (funext fun M ↦ (L.transportBaseChangeIso_hom_app u h h' g g' hg M).trans
    (TwoSquare.whiskerVertical_app _ _ _ M).symm)

/-- The isomorphism of transport with base change is compatible with identities of `Γ R`: at `𝟙 p`
it is the comparison of the unit isomorphisms of transport over `R` and over `S`. -/
@[reassoc]
theorem transportBaseChangeIso_id (h : (Γ.map u).toFunctor.obj p = q)
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u h h (𝟙 p) (𝟙 q) (by simp)).hom.app M ≫
        ((L.lift S).transportId q).hom.app ((prescribedBaseChange P u h).obj M) =
      (prescribedBaseChange P u h).map (((L.lift R).transportId p).hom.app M) := by
  have hsq := L.total.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom (H := H) u h h (𝟙 p) (𝟙 q)
      (by simp))).toLoc (congrArg Quiver.Hom.toLoc ((parameterInclusion R).map_id p))
    (congrArg Quiver.Hom.toLoc ((parameterInclusion S).map_id q)) M
  rw [transportBaseChangeIso_hom, lift_transportId_hom_app, lift_transportId_hom_app]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hsq` is the
  -- unit equation of the square, written with the 2-cells of `Cat`.
  exact TwoSquare.whiskerVertical_app_comp_app_eq_map_app _ _ _ _ _ hsq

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
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom (H := H) u h h' f f' hf)).toLoc
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom u h' h'' g g' hg)).toLoc
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom u h h'' fg fg' (by
      rw [← hfg, ← hfg', Functor.map_comp, Category.assoc, hg, reassoc_of% hf]))).toLoc
    (congrArg Quiver.Hom.toLoc (((parameterInclusion R).map_comp f g).symm.trans (by rw [hfg])))
    (congrArg Quiver.Hom.toLoc
      (((parameterInclusion S).map_comp f' g').symm.trans (by rw [hfg']))) M
  rw [transportBaseChangeIso_hom, transportBaseChangeIso_hom, transportBaseChangeIso_hom,
    lift_transportComp_inv_app, lift_transportComp_inv_app]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hpaste` is the
  -- pasting equation of their squares, written with the 2-cells of `Cat`.
  exact TwoSquare.whiskerVertical_app_comp_app_eq_map_app_comp _ _ _ _ _ _ _ _ _ hpaste

/-- **Transport along an arrow with trivial image does not change the base change**: for
`u : R ⟶ S` and an arrow `g : p ⟶ p'` of `Γ R` whose image under `u` is the identity of `q`, up to
equalities `h` and `h'` of the endpoints, transport along `g` followed by the prescribed base change
along `u` is isomorphic to base change. -/
noncomputable def transportBaseChangeIsoOfMapEqId (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h) :
    (L.lift R).transport g ⋙ prescribedBaseChange P u h' ≅ prescribedBaseChange P u h :=
  L.transportBaseChangeIso u h h' g (𝟙 q) (hg.trans (Category.comp_id _).symm) ≪≫
    Functor.isoWhiskerLeft _ ((L.lift S).transportId q) ≪≫ Functor.rightUnitor _

@[simp]
theorem transportBaseChangeIsoOfMapEqId_hom_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIsoOfMapEqId u h h' g hg).hom.app M =
      (L.transportBaseChangeIso u h h' g (𝟙 q) (hg.trans (Category.comp_id _).symm)).hom.app M ≫
        ((L.lift S).transportId q).hom.app ((prescribedBaseChange P u h).obj M) := by
  simp [transportBaseChangeIsoOfMapEqId]

@[simp]
theorem transportBaseChangeIsoOfMapEqId_inv_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIsoOfMapEqId u h h' g hg).inv.app M =
      ((L.lift S).transportId q).inv.app ((prescribedBaseChange P u h).obj M) ≫
        (L.transportBaseChangeIso u h h' g (𝟙 q) (hg.trans (Category.comp_id _).symm)).inv.app
          M := by
  simp [transportBaseChangeIsoOfMapEqId]

/-- At the identity of `p`, the isomorphism `transportBaseChangeIsoOfMapEqId` is the base change of
the unit isomorphism of transport. -/
theorem transportBaseChangeIsoOfMapEqId_id (h : (Γ.map u).toFunctor.obj p = q)
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIsoOfMapEqId u h h (𝟙 p) (by simp)).hom.app M =
      (prescribedBaseChange P u h).map (((L.lift R).transportId p).hom.app M) := by
  rw [transportBaseChangeIsoOfMapEqId_hom_app, transportBaseChangeIso_id]

/-- The isomorphisms `transportBaseChangeIsoOfMapEqId` are compatible with composition in `Γ R`,
along the composition isomorphisms of transport. -/
theorem transportBaseChangeIsoOfMapEqId_comp (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q) (h'' : (Γ.map u).toFunctor.obj p'' = q)
    (f : p ⟶ p') (g : p' ⟶ p'') (fg : p ⟶ p'') (hfg : f ≫ g = fg)
    (hf : (Γ.map u).toFunctor.map f ≫ eqToHom h' = eqToHom h)
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h'' = eqToHom h')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIsoOfMapEqId u h h'' fg
        (by rw [← hfg, Functor.map_comp, Category.assoc, hg, hf])).hom.app M =
      (prescribedBaseChange P u h'').map (((L.lift R).transportComp f g fg hfg).inv.app M) ≫
        (L.transportBaseChangeIsoOfMapEqId u h' h'' g hg).hom.app (((L.lift R).transport f).obj M) ≫
          (L.transportBaseChangeIsoOfMapEqId u h h' f hf).hom.app M := by
  have hf' := hf.trans (Category.comp_id _).symm
  have hg' := hg.trans (Category.comp_id _).symm
  let T := (L.lift S).transportId q
  have hcomp := L.transportBaseChangeIso_comp_assoc u h h' h'' f g fg hfg (𝟙 q) (𝟙 q) (𝟙 q)
    (Category.comp_id _) hf' hg' M (T.hom.app _ ≫ T.hom.app _)
  have hT : ((L.lift S).transportComp (𝟙 q) (𝟙 q) (𝟙 q) (Category.comp_id _)).inv.app
      ((prescribedBaseChange P u h).obj M) ≫ T.hom.app _ = 𝟙 _ := by
    rw [← (L.lift S).transportComp_right_unitality, Iso.inv_hom_id_app]
  have hnat := T.hom.naturality_assoc ((L.transportBaseChangeIso u h h' f (𝟙 q) hf').hom.app M)
    (T.hom.app _)
  rw [reassoc_of% hT] at hcomp
  simp only [transportBaseChangeIsoOfMapEqId_hom_app, Category.assoc]
  exact hcomp.trans (congrArg _ (congrArg _ hnat))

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
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom (H := H) (𝟙 R) h h' g g
      (Cat.map_id_map_comp_eqToHom Γ h h' g))).toLoc
    (congrArg (fun f ↦ f.hom.toLoc) (prescribedTransport_id (H := H) h))
    (congrArg (fun f ↦ f.hom.toLoc) (prescribedTransport_id (H := H) h')) M
  rw [transportBaseChangeIso_hom]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hsq` is the
  -- unit equation of the square, written with the 2-cells of `Cat`.
  exact TwoSquare.whiskerVertical_app_comp_map_app_eq_app _ _ _ _ _ _ _ _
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
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom (H := H) u h h' g g' hg)).toLoc
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom v k k' g' g'' hg')).toLoc
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom (u ≫ v) (by simp [h, k])
      (by simp [h', k']) g g'' (Cat.map_comp_map_comp_eqToHom Γ u v hg hg'))).toLoc
    (congrArg (fun f ↦ f.hom.toLoc) hw) (congrArg (fun f ↦ f.hom.toLoc) hw') M
  rw [transportBaseChangeIso_hom, transportBaseChangeIso_hom, transportBaseChangeIso_hom]
  -- The transport functors are the functors of `L.total`, by `lift_transport`, and `hpaste` is the
  -- pasting equation of their squares, written with the 2-cells of `Cat`.
  exact TwoSquare.whiskerVertical_app_comp_map_app_eq_app_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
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

/-! ### Copies of the prescribed family -/

section Copy

variable (map₂ : ∀ {X Y} {f g : X ⟶ Y}, (f ⟶ g) → (P.map f ⟶ P.map g))
  (mapId : ∀ X, P.map (𝟙 X) ≅ 𝟙 (P.obj X))
  (mapComp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), P.map (f ≫ g) ≅ P.map f ≫ P.map g)
  (h₂ : ∀ {X Y} {f g : X ⟶ Y} (η : f ⟶ g), map₂ η = P.map₂ η)
  (hId : ∀ X, mapId X = P.mapId X)
  (hComp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), mapComp f g = P.mapComp f g)

/-- A relative lift of `P` as a relative lift of a copy `CategoryTheory.Pseudofunctor.copy` of `P`,
whose action on 2-morphisms and comparison isomorphisms are replaced by equal ones. The data of the
lift are unchanged. -/
-- The body is exposed so that the transport functors of the two lifts agree by definition.
@[expose, simps! joint]
noncomputable def copy : RelativeEquivariantLift (P.copy map₂ mapId mapComp h₂ hId hComp) where
  joint := L.joint
  comparison :=
    { app X := L.comparison.app X
      naturality f := L.comparison.naturality f
      naturality_naturality η := by
        simp only [Pseudofunctor.copy, h₂]
        exact L.comparison.naturality_naturality η
      naturality_id X := by
        simp only [Pseudofunctor.copy, hId]
        exact L.comparison.naturality_id X
      naturality_comp f g := by
        simp only [Pseudofunctor.copy, hComp]
        exact L.comparison.naturality_comp f g }
  isEquivalence_comparison X := L.isEquivalence_comparison X

variable {R S : A} (u : R ⟶ S) {p p' : Γ.obj R} {q : Γ.obj S}

/-- The transport functors of a copy are those of `L`. -/
@[simp]
theorem copy_lift_transport (g : p ⟶ p') :
    ((L.copy map₂ mapId mapComp h₂ hId hComp).lift R).transport g = (L.lift R).transport g :=
  rfl

/-- The fiber comparisons of a copy have the naturality isomorphisms of those of `L`. -/
theorem copy_lift_comparison_naturality {x y : SingleObj (H.obj R)} (g : x ⟶ y) :
    (((L.copy map₂ mapId mapComp h₂ hId hComp).lift R).comparison p).naturality g.toLoc =
      ((L.lift R).comparison p).naturality g.toLoc := by
  obtain rfl : @map₂ = @P.map₂ := by funext X Y f g η; exact h₂ η
  obtain rfl : mapId = P.mapId := funext hId
  obtain rfl : @mapComp = @P.mapComp := by funext a b c f g; exact hComp f g
  rfl

/-- The isomorphisms of transport with base change of a copy, along arrows with trivial image, are
those of `L`. -/
@[simp]
theorem copy_transportBaseChangeIsoOfMapEqId_hom_app (h : (Γ.map u).toFunctor.obj p = q)
    (h' : (Γ.map u).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map u).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (M : P.obj ⟨(monoidInclusion R p).obj (SingleObj.star _)⟩) :
    ((L.copy map₂ mapId mapComp h₂ hId hComp).transportBaseChangeIsoOfMapEqId u h h' g
        hg).hom.app M =
      (L.transportBaseChangeIsoOfMapEqId u h h' g hg).hom.app M := by
  obtain rfl : @map₂ = @P.map₂ := by funext X Y f g η; exact h₂ η
  obtain rfl : mapId = P.mapId := funext hId
  obtain rfl : @mapComp = @P.mapComp := by funext a b c f g; exact hComp f g
  rfl

end Copy

/-! ### Lifts from pseudofunctors on the total index category -/

/-- A pseudofunctor on the total index category is a relative lift of its own restriction to the
arrows with trivial component in `Γ`, with the identity comparison. -/
-- The body is exposed because the type of `ofJoint_comparison` needs `(ofJoint F).joint` to unfold
-- to `F`.
@[expose, simps]
def ofJoint (F : LocallyDiscrete (RelativeParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}) :
    RelativeEquivariantLift
      ((wideSubcategoryInclusion (parameterTrivial Γ H)).toPseudofunctor.comp F) where
  joint := F
  comparison := 𝟙 _
  -- The components of `𝟙 _` are identity functors, by definition.
  isEquivalence_comparison X := inferInstanceAs (𝟭 (F.obj ⟨X.as.obj⟩)).IsEquivalence

end RelativeEquivariantLift

end TauCeti
