/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Basic

/-!
# Restricting relative equivariant lifts to fewer coefficients

Let `K : A' ⥤ A` be a functor, for instance the inclusion of a full subcategory of coefficient
algebras such as those whose maximal ideal has a given power equal to zero. A relative equivariant
lift over `A` restricts along `K` to one over `A'`: its joint pseudofunctor is pulled back along the
induced functor of total index categories. The restricted lift has the same transport functors,
over `K R` for `R : A'`, so restriction preserves linearity.

## Main declarations

* `TauCeti.RelativeEquivariantLift.pullback`: the restriction of a relative lift along `K`;
* `TauCeti.RelativeEquivariantLift.pullback_lift_transport`: its transport functors;
* `TauCeti.RelativeEquivariantLift.pullback_total_mapId'`,
  `TauCeti.RelativeEquivariantLift.pullback_total_mapComp'`: the unit and composition isomorphisms
  of its total pseudofunctor;
* `TauCeti.prescribedBaseChange_prescribedParametersPre_comp`,
  `TauCeti.RelativeEquivariantLift.pullback_totalMapIso`: its base change functors, and their
  comparison with the total pseudofunctor;
* `TauCeti.RelativeEquivariantLift.pullback_ι_lift_comparison_naturality`,
  `TauCeti.RelativeEquivariantLift.pullback_ι_lift_transportId_hom_app`,
  `TauCeti.RelativeEquivariantLift.pullback_ι_transportBaseChangeIso_hom_app`,
  `TauCeti.RelativeEquivariantLift.pullback_ι_transportBaseChangeIsoOfMapEqId_hom_app`: for the
  restriction to a full subcategory, the naturality isomorphisms of the fiber comparisons, the unit
  isomorphisms of transport and the isomorphisms of transport with base change.

## References

* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007), §1.3 and §10.
-/

public section

universe v₂ w₂ u₂ v₁ u₁ v' u' v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti

variable {A : Type u} [Category.{v} A] {A' : Type u'} [Category.{v'} A']
  {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}} (K : A' ⥤ A)

/-- The base change functors prescribed by the restriction of `P` along `u` are those prescribed by
`P` along `K u`. -/
theorem prescribedBaseChange_prescribedParametersPre_comp
    (P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}) {R S : A'} (u : R ⟶ S)
    {p : Γ.obj (K.obj R)} {q : Γ.obj (K.obj S)}
    (h : (Γ.map (K.map u)).toFunctor.obj p = q) :
    prescribedBaseChange (Γ := K ⋙ Γ) (H := K ⋙ H)
        ((prescribedParametersPre K).toPseudofunctor.comp P) u h =
      prescribedBaseChange P (K.map u) h :=
  congrArg (fun φ : (monoidInclusion (K.obj R) p).obj (SingleObj.star _) ⟶
      (monoidInclusion (K.obj S) q).obj (SingleObj.star _) ↦ (P.map φ.toLoc).toFunctor)
    (prescribedParametersPre_map_prescribedTransport K u h)

namespace RelativeEquivariantLift

variable {P : LocallyDiscrete (PrescribedParameters Γ H) ⥤ᵖ Cat.{v₂, w₂}}
  (L : RelativeEquivariantLift P)

/-- The restriction of a relative lift along a functor `K` of coefficient categories. -/
-- The body is exposed because the types of `pullback_comparison_naturality` and
-- `pullback_fiberEquivalence` need `(L.pullback K).joint` and its comparison to unfold.
@[expose] noncomputable def pullback :
    RelativeEquivariantLift ((prescribedParametersPre K).toPseudofunctor.comp P) where
  joint := (relativeParametersPre K).toPseudofunctor.comp L.joint
  -- The two iterated pullbacks are pullbacks along the same functor, by
  -- `prescribedParametersPre_comp_wideSubcategoryInclusion`.
  comparison :=
    Pseudofunctor.pullbackCompInv (wideSubcategoryInclusion _) (relativeParametersPre K) L.joint ≫
      Pseudofunctor.pullbackCompHom (prescribedParametersPre K) (wideSubcategoryInclusion _)
          L.joint ≫
        (prescribedParametersPre K).toPseudofunctor.whiskerLeft L.comparison
  -- The first two transformations have identity components, so the components of the composite are
  -- those of `L.comparison`, by definition of the composition in `Cat`.
  isEquivalence_comparison X :=
    L.isEquivalence_comparison ⟨(prescribedParametersPre K).obj X.as⟩

@[simp]
theorem pullback_joint :
    (L.pullback K).joint = (relativeParametersPre K).toPseudofunctor.comp L.joint :=
  rfl

/-- The components of the comparison of the restriction are those of `L`. -/
@[simp]
theorem pullback_comparison_app (X : LocallyDiscrete (PrescribedParameters (K ⋙ Γ) (K ⋙ H))) :
    (L.pullback K).comparison.app X = L.comparison.app ⟨(prescribedParametersPre K).obj X.as⟩ :=
  -- Both transformations in front of the restriction of `L.comparison` have identity components.
  rfl

/-- The naturality isomorphisms of the comparison of the restriction are those of `L`. -/
@[simp]
theorem pullback_comparison_naturality {X Y : PrescribedParameters (K ⋙ Γ) (K ⋙ H)}
    (φ : X ⟶ Y) :
    (L.pullback K).comparison.naturality φ.toLoc =
      L.comparison.naturality ((prescribedParametersPre K).map φ).toLoc :=
  -- Both transformations in front of the restriction of `L.comparison` have identity components.
  -- The arguments are given because finding them by unification is slow.
  (Pseudofunctor.pullbackCompInv_comp_naturality (wideSubcategoryInclusion _)
    (relativeParametersPre K) L.joint
    (Pseudofunctor.pullbackCompHom (prescribedParametersPre K) (wideSubcategoryInclusion _)
      L.joint ≫ (prescribedParametersPre K).toPseudofunctor.whiskerLeft L.comparison)
    φ.toLoc).trans
    (Pseudofunctor.pullbackCompHom_comp_naturality (prescribedParametersPre K)
      (wideSubcategoryInclusion _) L.joint
      ((prescribedParametersPre K).toPseudofunctor.whiskerLeft L.comparison) φ.toLoc)

@[simp]
theorem pullback_fiberEquivalence (X : RelativeParameters (K ⋙ Γ) (K ⋙ H)) :
    (L.pullback K).fiberEquivalence X = L.fiberEquivalence ((relativeParametersPre K).obj X) :=
  rfl

/-- The total pseudofunctor of the restriction has the functors of that of `L`. -/
@[simp]
theorem pullback_total_map {X Y : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) :
    (L.pullback K).total.map φ.toLoc = L.total.map ((relativeParametersPre K).map φ).toLoc :=
  rfl

/-- The unit isomorphisms of the total pseudofunctor of the restriction are those of `L`. -/
@[simp]
theorem pullback_total_mapId' {X : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ X)
    (hφ : φ = 𝟙 X) :
    (L.pullback K).total.mapId' φ.toLoc (congrArg Quiver.Hom.toLoc hφ) =
      L.total.mapId' ((relativeParametersPre K).map φ).toLoc
        (congrArg Quiver.Hom.toLoc ((congrArg (relativeParametersPre K).map hφ).trans
          ((relativeParametersPre K).map_id X))) :=
  -- `(L.pullback K).total` is the transport of the pullback of `L.joint`, by
  -- `pullback_fiberEquivalence`.
  Pseudofunctor.toPseudofunctor_comp_transport_mapId' L.joint L.fiberEquivalence
    (relativeParametersPre K) φ hφ

/-- The composition isomorphisms of the total pseudofunctor of the restriction are those of `L`. -/
@[simp]
theorem pullback_total_mapComp' {X Y Z : RelativeParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y)
    (ψ : Y ⟶ Z) (χ : X ⟶ Z) (h : φ ≫ ψ = χ) :
    (L.pullback K).total.mapComp' φ.toLoc ψ.toLoc χ.toLoc (congrArg Quiver.Hom.toLoc h) =
      L.total.mapComp' ((relativeParametersPre K).map φ).toLoc
        ((relativeParametersPre K).map ψ).toLoc ((relativeParametersPre K).map χ).toLoc
        (congrArg Quiver.Hom.toLoc (((relativeParametersPre K).map_comp φ ψ).symm.trans
          (congrArg (relativeParametersPre K).map h))) :=
  -- As above.
  Pseudofunctor.toPseudofunctor_comp_transport_mapComp' L.joint L.fiberEquivalence
    (relativeParametersPre K) φ ψ χ h

/-- The isomorphisms which the total pseudofunctor of the restriction attaches to commutative
squares are those of `L`. -/
@[simp]
theorem pullback_total_isoMapOfCommSq {X₁ X₂ Y₁ Y₂ : RelativeParameters (K ⋙ Γ) (K ⋙ H)}
    {t : X₁ ⟶ Y₁} {l : X₁ ⟶ X₂} {r : Y₁ ⟶ Y₂} {b : X₂ ⟶ Y₂} (sq : CommSq t l r b) :
    (L.pullback K).total.isoMapOfCommSq sq.toLoc =
      L.total.isoMapOfCommSq (sq.map (relativeParametersPre K)).toLoc :=
  -- As above.
  Pseudofunctor.toPseudofunctor_comp_transport_isoMapOfCommSq L.joint L.fiberEquivalence
    (relativeParametersPre K) sq

/-- Over `R : A'`, the transport functors of the restriction are those of `L` over `K R`. -/
@[simp]
theorem pullback_lift_transport (R : A') {p q : Γ.obj (K.obj R)} (g : p ⟶ q) :
    ((L.pullback K).lift R).transport g = (L.lift (K.obj R)).transport g :=
  -- Both sides are values of `L.total`, by `lift_transport` and `pullback_total_map`, so it is
  -- enough to compare the index arrows.
  congrArg (fun φ : (parameterInclusion (Γ := Γ) (H := H) (K.obj R)).obj p ⟶
      (parameterInclusion (K.obj R)).obj q ↦ (L.total.map φ.toLoc).toFunctor)
    (relativeParametersPre_map_parameterInclusion_map K R g)

/-- The comparison of the total pseudofunctor of the restriction with the prescribed functors is
that of `L`. -/
@[simp]
theorem pullback_totalMapIso {X Y : PrescribedParameters (K ⋙ Γ) (K ⋙ H)} (φ : X ⟶ Y) :
    (L.pullback K).totalMapIso φ = L.totalMapIso ((prescribedParametersPre K).map φ) := by
  ext M
  refine ((L.pullback K).totalMapIso_hom_app φ M).trans (Eq.trans ?_
    (L.totalMapIso_hom_app ((prescribedParametersPre K).map φ) M).symm)
  rw [pullback_comparison_naturality]
  -- The fibre comparisons on the two sides are the same, by `pullback_fiberEquivalence`.
  rfl

section ObjectProperty

/-! For the inclusion `K.ι` of a full subcategory, transport and base change in the restriction
agree with those in `L` by definition, so their isomorphisms can be compared on objects. -/

variable (K : ObjectProperty A) {R S : K.FullSubcategory} (u : R ⟶ S)
  {p p' : Γ.obj R.obj} {q q' : Γ.obj S.obj}

/-- The fiber comparisons of the restriction to a full subcategory have the naturality isomorphisms
of those of `L`. -/
theorem pullback_ι_lift_comparison_naturality {x y : SingleObj (H.obj R.obj)} (g : x ⟶ y) :
    (((L.pullback K.ι).lift R).comparison p).naturality g.toLoc =
      ((L.lift R.obj).comparison p).naturality g.toLoc :=
  ((L.pullback K.ι).lift_comparison_naturality R p g).trans <|
    (L.pullback_comparison_naturality K.ι
      ((monoidInclusion (Γ := K.ι ⋙ Γ) (H := K.ι ⋙ H) R p).map g)).trans
        (L.lift_comparison_naturality R.obj p g).symm

/-- The unit isomorphisms of transport in the restriction to a full subcategory are those of
`L`. -/
theorem pullback_ι_lift_transportId_hom_app
    (M : P.obj ⟨(monoidInclusion S.obj q).obj (SingleObj.star _)⟩) :
    (((L.pullback K.ι).lift S).transportId q).hom.app M =
      ((L.lift S.obj).transportId q).hom.app M :=
  ((L.pullback K.ι).lift_transportId_hom_app S q M).trans <|
    (congrArg (fun t ↦ t.hom.toNatTrans.app M) (L.pullback_total_mapId' K.ι _
      ((parameterInclusion (Γ := K.ι ⋙ Γ) (H := K.ι ⋙ H) S).map_id q))).trans
        (L.lift_transportId_hom_app S.obj q M).symm

/-- The isomorphisms of transport with base change in the restriction to a full subcategory are
those of `L`. -/
theorem pullback_ι_transportBaseChangeIso_hom_app (h : (Γ.map u.hom).toFunctor.obj p = q)
    (h' : (Γ.map u.hom).toFunctor.obj p' = q') (g : p ⟶ p') (g' : q ⟶ q')
    (hg : (Γ.map u.hom).toFunctor.map g ≫ eqToHom h' = eqToHom h ≫ g')
    (M : P.obj ⟨(monoidInclusion R.obj p).obj (SingleObj.star _)⟩) :
    ((L.pullback K.ι).transportBaseChangeIso u h h' g g' hg).hom.app M =
      (L.transportBaseChangeIso u.hom h h' g g' hg).hom.app M := by
  have h₁ := (L.pullback K.ι).transportBaseChangeIso_hom_app u h h' g g' hg M
  have h₂ := L.transportBaseChangeIso_hom_app u.hom h h' g g' hg M
  have hsq := congrArg (fun t ↦ t.hom.toNatTrans.app M) (L.pullback_total_isoMapOfCommSq K.ι
    (CommSq.mk (parameterInclusion_map_comp_prescribedTransport_hom (Γ := K.ι ⋙ Γ) (H := K.ι ⋙ H)
      u h h' g g' hg)))
  have hp := congrArg (fun t ↦ ((L.lift S.obj).transport g').map (t.hom.app M))
    (L.pullback_totalMapIso K.ι (prescribedTransport (Γ := K.ι ⋙ Γ) (H := K.ι ⋙ H) u h))
  have hp' := congrArg (fun t ↦ t.inv.app (((L.lift R.obj).transport g).obj M))
    (L.pullback_totalMapIso K.ι (prescribedTransport (Γ := K.ι ⋙ Γ) (H := K.ι ⋙ H) u h'))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  -- The three factors are composed as terms, as their endpoints agree by definition only.
  exact congrArg₂ (· ≫ ·) hp' (congrArg₂ (· ≫ ·) hsq hp)

/-- For an arrow `g` with trivial image, the isomorphisms of transport with base change in the
restriction to a full subcategory are those of `L`. -/
theorem pullback_ι_transportBaseChangeIsoOfMapEqId_hom_app
    (h : (Γ.map u.hom).toFunctor.obj p = q) (h' : (Γ.map u.hom).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map u.hom).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (M : P.obj ⟨(monoidInclusion R.obj p).obj (SingleObj.star _)⟩) :
    ((L.pullback K.ι).transportBaseChangeIsoOfMapEqId u h h' g hg).hom.app M =
      (L.transportBaseChangeIsoOfMapEqId u.hom h h' g hg).hom.app M :=
  ((L.pullback K.ι).transportBaseChangeIsoOfMapEqId_hom_app u h h' g hg M).trans <|
    (congrArg₂ (· ≫ ·)
      (L.pullback_ι_transportBaseChangeIso_hom_app K u h h' g (𝟙 q)
        (hg.trans (Category.comp_id _).symm) M)
      (L.pullback_ι_lift_transportId_hom_app K
        ((prescribedBaseChange P u.hom h).obj M))).trans
          (L.transportBaseChangeIsoOfMapEqId_hom_app u.hom h h' g hg M).symm

end ObjectProperty

variable (k : A → Type*) [∀ R, Semiring (k R)]
  [∀ R p, Preadditive (EquivariantGroupoidLift.fiber (prescribedAction P R) p)]
  [∀ R p, CategoryTheory.Linear (k R) (EquivariantGroupoidLift.fiber (prescribedAction P R) p)]

/-- The categories prescribed by the restriction of `P` along `K` are categories prescribed by `P`,
with the same preadditive structure. -/
instance preadditiveFiberPullback (R : A') (p : (K ⋙ Γ).obj R) :
    Preadditive (EquivariantGroupoidLift.fiber
      (prescribedAction ((prescribedParametersPre K).toPseudofunctor.comp P) R) p) :=
  inferInstanceAs (Preadditive (EquivariantGroupoidLift.fiber (prescribedAction P (K.obj R)) p))

/-- The categories prescribed by the restriction of `P` along `K` are categories prescribed by `P`,
with the same linear structure. -/
instance linearFiberPullback (R : A') (p : (K ⋙ Γ).obj R) :
    CategoryTheory.Linear (k (K.obj R)) (EquivariantGroupoidLift.fiber
      (prescribedAction ((prescribedParametersPre K).toPseudofunctor.comp P) R) p) :=
  inferInstanceAs (CategoryTheory.Linear (k (K.obj R))
    (EquivariantGroupoidLift.fiber (prescribedAction P (K.obj R)) p))

/-- Restriction along a functor of coefficient categories preserves linearity. -/
instance isLinear_pullback [L.IsLinear k] : (L.pullback K).IsLinear (fun R ↦ k (K.obj R)) where
  isLinear_lift R := ⟨fun g ↦ by
    rw [pullback_lift_transport]
    exact (IsLinear.isLinear_lift (k := k) (L := L) (K.obj R)).linear_transport g⟩

end RelativeEquivariantLift

end TauCeti
