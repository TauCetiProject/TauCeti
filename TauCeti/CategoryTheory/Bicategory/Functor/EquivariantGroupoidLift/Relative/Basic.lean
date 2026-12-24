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
* The fibre comparisons identify it with the prescribed `B_u(p)`, compatibly with the actions of
  `H R` and `H S`: `RelativeEquivariantLift.comparisonBaseChange`.
* The transport functors on the prescribed categories commute with `B_u`, compatibly with
  composition in `Γ R`: `RelativeEquivariantLift.transportBaseChangeIso` and
  `RelativeEquivariantLift.transportBaseChangeIso_comp`.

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
-- The body is exposed so that `lift_fiberEquivalence` holds by definition.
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
    (Pseudofunctor.pullbackCompInv _ _ L.joint).vcomp
      ((Pseudofunctor.pullbackCompHom (loopInclusion R p) (wideSubcategoryInclusion _)
        L.joint).vcomp ((loopInclusion R p).toPseudofunctor.whiskerLeft L.comparison))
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

/-- The transport functors of the lift over `R` are the values of the total pseudofunctor. -/
theorem lift_transport (R : A) {p q : Γ.obj R} (g : p ⟶ q) :
    (L.lift R).transport g = (L.total.map ((gaugeInclusion R).map g).toLoc).toFunctor :=
  rfl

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
`SingleObj (H R)`, so it is compatible with the actions of `H R` and `H S`. The components of the
base change on the left are those of `L.baseChange u`, by `baseChange_app`. -/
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
  exact congrArg (_ ≫ ·) (Equivalence.invFunIdAssoc_hom_app ..)

@[simp]
theorem totalMapIso_inv_app {X Y : PrescribedParameters Γ H} (φ : X ⟶ Y) (M : P.obj ⟨X⟩) :
    (L.totalMapIso φ).inv.app M =
      (P.map φ.toLoc).toFunctor.map ((L.fiberEquivalence X.obj).counitInv.app M) ≫
        (L.comparison.naturality φ.toLoc).inv.toNatTrans.app
          ((L.fiberEquivalence X.obj).inverse.obj M) := by
  rw [totalMapIso]
  exact congrArg (· ≫ _) (Equivalence.invFunIdAssoc_inv_app ..)

/-- **Transport commutes with base change**: for `g : p ⟶ p'` in `Γ R` and `u : R ⟶ S`, transport
along `g` followed by the prescribed base change along `u` is isomorphic to base change followed by
transport along `u g`. -/
noncomputable def transportBaseChangeIso {R S : A} (u : R ⟶ S) {p p' : Γ.obj R} (g : p ⟶ p') :
    (L.lift R).transport g ⋙ prescribedBaseChange P u rfl ≅
      prescribedBaseChange P u rfl ⋙ (L.lift S).transport ((Γ.map u).toFunctor.map g) :=
  Functor.isoWhiskerLeft _ (L.totalMapIso (prescribedTransport u rfl)).symm ≪≫
    Cat.Hom.toNatIso
      (L.total.isoMapOfCommSq (CommSq.mk ((gaugeInclusionBaseChange u).naturality g)).toLoc) ≪≫
    Functor.isoWhiskerRight (L.totalMapIso (prescribedTransport u rfl)) _

@[simp]
theorem transportBaseChangeIso_hom_app {R S : A} (u : R ⟶ S) {p p' : Γ.obj R} (g : p ⟶ p')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u g).hom.app M =
      (L.totalMapIso (prescribedTransport u rfl)).inv.app (((L.lift R).transport g).obj M) ≫
        (L.total.isoMapOfCommSq
          (CommSq.mk ((gaugeInclusionBaseChange u).naturality g)).toLoc).hom.toNatTrans.app M ≫
          ((L.lift S).transport ((Γ.map u).toFunctor.map g)).map
            ((L.totalMapIso (prescribedTransport u rfl)).hom.app M) :=
  (rfl)

@[simp]
theorem transportBaseChangeIso_inv_app {R S : A} (u : R ⟶ S) {p p' : Γ.obj R} (g : p ⟶ p')
    (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u g).inv.app M =
      (((L.lift S).transport ((Γ.map u).toFunctor.map g)).map
          ((L.totalMapIso (prescribedTransport u rfl)).inv.app M) ≫
        (L.total.isoMapOfCommSq
          (CommSq.mk ((gaugeInclusionBaseChange u).naturality g)).toLoc).inv.toNatTrans.app M) ≫
          (L.totalMapIso (prescribedTransport u rfl)).hom.app (((L.lift R).transport g).obj M) :=
  (rfl)

/-- Conjugating a horizontal pasting of squares of functors. If `σ`, `σ'` are squares over the
vertical functors `t`, `t'`, `t''` which paste to `σ''` along the comparisons `c` and `d`, then so
do the squares obtained by replacing the vertical functors by isomorphic ones. -/
private lemma paste_conj {X X' X'' Y Y' Y'' : Type*} [Category* X] [Category* X'] [Category* X'']
    [Category* Y] [Category* Y'] [Category* Y''] {T : X ⥤ X'} {T' : X' ⥤ X''} {T'' : X ⥤ X''}
    {S : Y ⥤ Y'} {S' : Y' ⥤ Y''} {S'' : Y ⥤ Y''} {t B : X ⥤ Y} {t' B' : X' ⥤ Y'}
    {t'' B'' : X'' ⥤ Y''} (I : t ≅ B) (I' : t' ≅ B') (I'' : t'' ≅ B'') (σ : T ⋙ t' ⟶ t ⋙ S)
    (σ' : T' ⋙ t'' ⟶ t' ⋙ S') (σ'' : T'' ⋙ t'' ⟶ t ⋙ S'') (c : T'' ⟶ T ⋙ T')
    (d : S'' ⟶ S ⋙ S') (M : X)
    (h : σ''.app M ≫ d.app (t.obj M) =
      t''.map (c.app M) ≫ σ'.app (T.obj M) ≫ S'.map (σ.app M)) :
    (I''.inv.app (T''.obj M) ≫ σ''.app M ≫ S''.map (I.hom.app M)) ≫ d.app (B.obj M) =
      B''.map (c.app M) ≫
        (I''.inv.app (T'.obj (T.obj M)) ≫ σ'.app (T.obj M) ≫ S'.map (I'.hom.app (T.obj M))) ≫
          S'.map (I'.inv.app (T.obj M) ≫ σ.app M ≫ S.map (I.hom.app M)) := by
  have hd := d.naturality (I.hom.app M)
  have hI := I''.inv.naturality (c.app M)
  simp only [Functor.comp_map] at hd hI
  simp only [Functor.map_comp, Category.assoc, hd, reassoc_of% h, reassoc_of% hI]
  rw [← S'.map_comp_assoc (I'.hom.app _), Iso.hom_inv_id_app, S'.map_id, Category.id_comp]

/-- The isomorphism of transport with base change is compatible with composition in `Γ R`: at a
composite `g ≫ h = gh`, it is the pasting of those at `g` and `h`, along the composition
isomorphisms of transport over `R` and over `S`. -/
theorem transportBaseChangeIso_comp {R S : A} (u : R ⟶ S) {p p' p'' : Γ.obj R} (g : p ⟶ p')
    (h : p' ⟶ p'') (gh : p ⟶ p'') (hgh : g ≫ h = gh) (M : fiber (prescribedAction P R) p) :
    (L.transportBaseChangeIso u gh).hom.app M ≫
        ((L.lift S).transportComp ((Γ.map u).toFunctor.map g) ((Γ.map u).toFunctor.map h)
          ((Γ.map u).toFunctor.map gh) (by rw [← hgh, Functor.map_comp])).inv.app
          ((prescribedBaseChange P u rfl).obj M) =
      (prescribedBaseChange P u rfl).map (((L.lift R).transportComp g h gh hgh).inv.app M) ≫
        (L.transportBaseChangeIso u h).hom.app (((L.lift R).transport g).obj M) ≫
          ((L.lift S).transport ((Γ.map u).toFunctor.map h)).map
            ((L.transportBaseChangeIso u g).hom.app M) := by
  have hpaste := L.total.isoMapOfCommSq_hom_whiskerLeft_mapComp'_app
    (CommSq.mk ((gaugeInclusionBaseChange (H := H) u).naturality g)).toLoc
    (CommSq.mk ((gaugeInclusionBaseChange u).naturality h)).toLoc
    (CommSq.mk ((gaugeInclusionBaseChange u).naturality gh)).toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← Functor.map_comp, hgh])
    (by simp only [Functor.comp_map, ← Quiver.Hom.comp_toLoc, ← Functor.map_comp, hgh]) M
  rw [transportBaseChangeIso_hom_app, transportBaseChangeIso_hom_app,
    transportBaseChangeIso_hom_app, lift_transportComp_inv_app, lift_transportComp_inv_app]
  exact paste_conj _ _ _ _ _ _ _ _ _ hpaste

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

theorem isLinear_iff : L.IsLinear k ↔
    ∀ (R : A) (p q : Γ.obj R) (g : p ⟶ q), ((L.lift R).transport g).Linear (k R) := by
  simp only [← EquivariantGroupoidLift.isLinear_iff]
  exact ⟨fun h ↦ h.isLinear_lift, fun h ↦ ⟨h⟩⟩

end Linear

/-! ### Lifts from pseudofunctors on the total index category -/

/-- A pseudofunctor on the total index category is a relative lift of its own restriction to the
arrows with trivial component in `Γ`, with the identity comparison. -/
-- The body is exposed so that the lemmas generated by `simps` hold by definition.
@[expose, simps]
def ofJoint (F : LocallyDiscrete (RelativeParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}) :
    RelativeEquivariantLift
      ((wideSubcategoryInclusion (gaugeTrivial Γ H)).toPseudofunctor.comp F) where
  joint := F
  comparison := 𝟙 _
  isEquivalence_comparison X := inferInstanceAs (𝟭 (F.obj ⟨X.as.obj⟩)).IsEquivalence

end RelativeEquivariantLift

end TauCeti
