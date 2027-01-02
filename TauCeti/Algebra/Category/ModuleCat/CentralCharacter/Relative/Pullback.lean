/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Action
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Relative.Pullback

/-!
# Restricting lifts of character fibers to fewer coefficients

Let `(R, p) ↦ C_R(p)` be the family of categories of discrete modules with prescribed central
character (`TauCeti.prescribedCharacterFamily`), for coefficients `R` in a category `A`, and let
`K : A' ⥤ A` be a functor, for instance the inclusion of a full subcategory of coefficient
algebras. The family can be restricted along `K` in two ways. As a pseudofunctor, it can be pulled
back along `K`. On the other hand, the characters, the groups and the actions can be restricted, and
these data over `A'` have a family of character fibers of their own,
`TauCeti.prescribedCharacterFamilyPre`. The two have the same categories, functors, and unit and
composition isomorphisms, but they are not the same by definition.

This file passes from relative equivariant lifts of the first to those of the second. So the theory
of lifts of character fibers applies to every lift `M` of the restricted pseudofunctor, such as a
lift over the coefficients of jets, whether or not `M` is the restriction of a lift over `A`. In
particular `M` has a value over each `D` in `A'` for the twisting action
(`TauCeti.RelativeEquivariantLift.twistLiftPre`).

If `M` is the restriction of a lift `L` along the inclusion of a full subcategory, its value over
`D` is canonically isomorphic to that of `L`, by a morphism of equivariant lifts
(`TauCeti.RelativeEquivariantLift.twistLiftPreHom`) which is the identity on the transport functors.

## Main definitions

* `TauCeti.prescribedCharacterFamilyPre`: the family of character fibers of the restricted data.
* `TauCeti.RelativeEquivariantLift.toCharacterFamilyPre`: a lift of the restricted pseudofunctor as
  a lift of this family.
* `TauCeti.RelativeEquivariantLift.twistLiftPre`: its value over a coefficient object, for the
  twisting action.
* `TauCeti.RelativeEquivariantLift.twistLiftPreHom`: the comparison with the value of `L`, for the
  restriction of a lift `L` to a full subcategory.

## Main results

* `TauCeti.prescribedCharacterFamilyPre_mapId`,
  `TauCeti.prescribedCharacterFamilyPre_mapComp`: the two restrictions
  have the same unit and composition isomorphisms.
* `TauCeti.RelativeEquivariantLift.twistLiftPreHom_fiberFunctorIso_hom_app`,
  `TauCeti.RelativeEquivariantLift.twistLiftPreHom_inverseFiberIso_hom_app` and
  `TauCeti.RelativeEquivariantLift.twistLiftPreHom_transportIso_hom_app`: the comparison induces
  identities on the fibers and between the transport functors.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3 and §10: categories
  attached to local parameters, in families.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Bicategory CommAlgCat
open scoped TensorProduct ModuleCat.Algebra Pseudofunctor.StrongTrans

universe w v u v₀ u₀ v₁ u₁ u₂ v₃ u₃

namespace TauCeti

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {H : A ⥤ MonCat.{u₂}}
  {F : A ⥤ CommAlgCat.{u} k}
  (χ : ∀ R, Γ.obj R → (Subalgebra.center k Λ →ₐ[k] F.obj R))
  (a : ∀ R, H.obj R →* RingAut (F.obj R ⊗[k] Λ))
  (hR : ∀ R h r, a R h (algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r) =
    algebraMap (F.obj R) (F.obj R ⊗[k] Λ) r)
  (ha : ∀ {R S : A} (f : R ⟶ S) (h : H.obj R) (x : F.obj R ⊗[k] Λ),
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) (a R h x) =
      a S ((H.map f).hom h) (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Λ) x))
  (hc : ∀ R h, IsCoefficientwiseContinuous fun l ↦ (a R h).symm ((1 : F.obj R) ⊗ₜ[k] l))
  (hz : ∀ R h (z : Subalgebra.center k Λ), a R h ((1 : F.obj R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
    (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p))
  {A' : Type u₃} [Category.{v₃} A'] (K : A' ⥤ A)

/-- **The family of character fibers of the restricted data**: for `R` in `A'`, the category
`C_{K R}(p)` of discrete modules with central character `χ (K R) p`, with the twists by the monoid
`H (K R)`, and with base change along the morphisms `K f`. -/
-- An abbreviation, so that the lemmas on `prescribedCharacterFamily` apply to it.
noncomputable abbrev prescribedCharacterFamilyPre :
    LocallyDiscrete (PrescribedParameters (K ⋙ Γ) (K ⋙ H)) ⥤ᵖ Cat.{u, max (u + 1) v} :=
  prescribedCharacterFamily (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (fun R ↦ χ (K.obj R)) (fun R ↦ a (K.obj R)) (fun R ↦ hR (K.obj R)) (fun f ↦ ha (K.map f))
    (fun R ↦ hc (K.obj R)) (fun R ↦ hz (K.obj R)) (fun f ↦ hχ (K.map f))

variable {χ a hR ha hc hz hχ K}

/-- The two restrictions of the family of character fibers along `K` have the same action on
2-morphisms, which are identities. -/
theorem prescribedCharacterFamilyPre_map₂
    {X Y : LocallyDiscrete (PrescribedParameters (K ⋙ Γ) (K ⋙ H))} {f g : X ⟶ Y} (η : f ⟶ g) :
    (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K).map₂ η =
      ((prescribedParametersPre K).toPseudofunctor.comp
        (prescribedCharacterFamily χ a hR ha hc hz hχ)).map₂ η := by
  obtain rfl := LocallyDiscrete.eq_of_hom η
  rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
  -- The functors agree by definition.
  rfl

/-- The restriction of the family of character fibers along `K` has the same unit isomorphisms as
the family of character fibers of the restricted data. -/
theorem prescribedCharacterFamilyPre_mapId
    (X : LocallyDiscrete (PrescribedParameters (K ⋙ Γ) (K ⋙ H))) :
    (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K).mapId X =
      ((prescribedParametersPre K).toPseudofunctor.comp
        (prescribedCharacterFamily χ a hR ha hc hz hχ)).mapId X := by
  symm
  rw [Pseudofunctor.comp_mapId_eq_mapId']
  ext M
  -- The categories and functors of the two pseudofunctors agree by definition, and the unit
  -- isomorphisms are those of twisted base change, for the two sets of data.
  exact ObjectProperty.hom_ext _
    ((prescribedCharacterFamily_mapId'_hom_toNatTrans_app_hom ..).trans
      (twistedBaseChangeId_pre_hom_app a K (𝟙 X.as.obj) rfl _).symm)

/-- The restriction of the family of character fibers along `K` has the same composition
isomorphisms as the family of character fibers of the restricted data. -/
theorem prescribedCharacterFamilyPre_mapComp
    {X Y Z : LocallyDiscrete (PrescribedParameters (K ⋙ Γ) (K ⋙ H))} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K).mapComp f g =
      ((prescribedParametersPre K).toPseudofunctor.comp
        (prescribedCharacterFamily χ a hR ha hc hz hχ)).mapComp f g := by
  symm
  rw [Pseudofunctor.comp_mapComp_eq_mapComp']
  ext M
  -- As above.
  exact ObjectProperty.hom_ext _
    ((prescribedCharacterFamily_mapComp'_hom_toNatTrans_app_hom ..).trans
      (twistedBaseChangeComp_pre_hom_app a K hR ha f.as.hom g.as.hom (f ≫ g).as.hom rfl _).symm)

/-- The categories prescribed by the family of the restricted data have the preadditive structure of
the character fibers. -/
noncomputable instance preadditiveFiberPrescribedCharacterFamilyPre (R : A') (p : (K ⋙ Γ).obj R) :
    Preadditive (EquivariantGroupoidLift.fiber
      (prescribedAction (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K) R) p) :=
  inferInstanceAs (Preadditive (relativeDiscreteCentralCharacterModules.{u}
    (χ (K.obj R) p)).FullSubcategory)

/-- The categories prescribed by the family of the restricted data have the linear structure of the
character fibers. -/
noncomputable instance linearFiberPrescribedCharacterFamilyPre (R : A') (p : (K ⋙ Γ).obj R) :
    CategoryTheory.Linear (F.obj (K.obj R)) (EquivariantGroupoidLift.fiber
      (prescribedAction (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K) R) p) :=
  inferInstanceAs (CategoryTheory.Linear (F.obj (K.obj R))
    (relativeDiscreteCentralCharacterModules.{u} (χ (K.obj R) p)).FullSubcategory)

namespace RelativeEquivariantLift

section Lift

variable (M : RelativeEquivariantLift ((prescribedParametersPre K).toPseudofunctor.comp
  (prescribedCharacterFamily χ a hR ha hc hz hχ)))

/-- **A lift of the restricted family, as a lift of the character fibers of the restricted data.**
The joint pseudofunctor and the components and naturality isomorphisms of the comparison are
unchanged. -/
-- The body is exposed so that the transport functors of the two lifts agree by definition.
@[expose] noncomputable def toCharacterFamilyPre :
    RelativeEquivariantLift (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K) :=
  -- The two families have the same categories and functors, by definition.
  M.copy (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K).map₂
    (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K).mapId
    (prescribedCharacterFamilyPre χ a hR ha hc hz hχ K).mapComp
    prescribedCharacterFamilyPre_map₂ prescribedCharacterFamilyPre_mapId
    prescribedCharacterFamilyPre_mapComp

/-- The transport functors are unchanged. -/
@[simp]
theorem toCharacterFamilyPre_lift_transport (R : A') {p q : Γ.obj (K.obj R)} (g : p ⟶ q) :
    (M.toCharacterFamilyPre.lift R).transport g = (M.lift R).transport g :=
  M.copy_lift_transport _ _ _ _ _ _ g

/-- The naturality isomorphisms of the fiber comparisons are unchanged. -/
theorem toCharacterFamilyPre_lift_comparison_naturality (R : A') {p : Γ.obj (K.obj R)}
    {x y : SingleObj (H.obj (K.obj R))} (g : x ⟶ y) :
    ((M.toCharacterFamilyPre.lift R).comparison p).naturality g.toLoc =
      ((M.lift R).comparison p).naturality g.toLoc :=
  M.copy_lift_comparison_naturality _ _ _ _ _ _ g

/-- The isomorphisms of transport with base change, along arrows with trivial image, are
unchanged. -/
@[simp]
theorem toCharacterFamilyPre_transportBaseChangeIsoOfMapEqId_hom_app {R S : A'} (u : R ⟶ S)
    {p p' : Γ.obj (K.obj R)} {q : Γ.obj (K.obj S)} (h : (Γ.map (K.map u)).toFunctor.obj p = q)
    (h' : (Γ.map (K.map u)).toFunctor.obj p' = q) (g : p ⟶ p')
    (hg : (Γ.map (K.map u)).toFunctor.map g ≫ eqToHom h' = eqToHom h)
    (N : (relativeDiscreteCentralCharacterModules.{u} (χ (K.obj R) p)).FullSubcategory) :
    (M.toCharacterFamilyPre.transportBaseChangeIsoOfMapEqId u h h' g hg).hom.app N =
      (M.transportBaseChangeIsoOfMapEqId u h h' g hg).hom.app N :=
  M.copy_transportBaseChangeIsoOfMapEqId_hom_app _ _ _ _ _ _ u h h' g hg N

/-- The categories prescribed by the restricted family over `R` are linear over the coefficient
algebra at `K R`. -/
noncomputable instance linearFiberPre (R : A') (p : (K ⋙ Γ).obj R) :
    CategoryTheory.Linear (F.obj (K.obj R)) (EquivariantGroupoidLift.fiber (prescribedAction
      ((prescribedParametersPre K).toPseudofunctor.comp
        (prescribedCharacterFamily χ a hR ha hc hz hχ)) R) p) :=
  linearFiberPullback K (fun R ↦ F.obj R) R p

/-- **The value over `D` of a lift `M` of the restricted family, for the twisting action**: an
equivariant lift, over the category `Γ (K D)`, of the actions of `H (K D)` by twists on the
categories `C_{K D}(p)`. It is the value `TauCeti.RelativeEquivariantLift.twistLift` of
`M.toCharacterFamilyPre`. -/
-- An abbreviation, so that the lemmas on `twistLift` apply to it.
noncomputable abbrev twistLiftPre (D : A') :
    EquivariantGroupoidLift (Γ.obj (K.obj D)) fun p ↦
      letI := (a (K.obj D)).relativeDiscreteCentralCharacterMonoidalLeftAction.{u}
        (χ (K.obj D) p) (hc (K.obj D)) (hR (K.obj D)) (hz (K.obj D))
      pseudofunctor (H.obj (K.obj D))
        (relativeDiscreteCentralCharacterModules.{u} (χ (K.obj D) p)).FullSubcategory :=
  twistLift (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
    (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
    (hχ := fun f ↦ hχ (K.map f))
    D M.toCharacterFamilyPre

/-- If a lift of the restricted family is linear over the coefficient algebras, so is the
corresponding lift of the character fibers of the restricted data. -/
instance isLinear_toCharacterFamilyPre [hM : M.IsLinear fun R ↦ F.obj (K.obj R)] :
    IsLinear (fun R ↦ F.obj (K.obj R)) M.toCharacterFamilyPre where
  isLinear_lift R := ⟨fun g ↦ by
    rw [toCharacterFamilyPre_lift_transport]
    exact (hM.isLinear_lift R).linear_transport g⟩

/-- If a lift of the restricted family is linear over the coefficient algebras, so are its values
for the twisting action. -/
instance isLinear_twistLiftPre [hM : M.IsLinear fun R ↦ F.obj (K.obj R)] (D : A') :
    (M.twistLiftPre D).IsLinear (F.obj (K.obj D)) :=
  -- The restricted data are given, because unification does not find them.
  (isLinear_twistLift_iff (Γ := K ⋙ Γ) (H := K ⋙ H) (F := K ⋙ F)
    (χ := fun R ↦ χ (K.obj R)) (a := fun R ↦ a (K.obj R)) (hR := fun R ↦ hR (K.obj R))
    (ha := fun f ↦ ha (K.map f)) (hc := fun R ↦ hc (K.obj R)) (hz := fun R ↦ hz (K.obj R))
    (hχ := fun f ↦ hχ (K.map f))
    (R := D) M.toCharacterFamilyPre ((K ⋙ F).obj D)).2
      ((M.isLinear_toCharacterFamilyPre (hM := hM)).isLinear_lift D)

end Lift

/-! ### Restriction to a full subcategory -/

section ObjectProperty

variable (P : ObjectProperty A)
  (L : RelativeEquivariantLift (prescribedCharacterFamily χ a hR ha hc hz hχ))
  (D : P.FullSubcategory) {p p' : Γ.obj D.obj}

/-- The comparisons of the actions in `twistLift` agree for the original and the restricted
data. -/
private theorem prescribedActionCharacterFamilyIso_ι_hom_app (g : H.obj D.obj)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    (prescribedActionCharacterFamilyIso (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
      (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
      (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
      (fun f ↦ hχ (P.ι.map f))
      D p g).hom.app M =
      (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ D.obj p g).hom.app M := by
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
  have h₁ := prescribedActionCharacterFamilyIso_hom_app_hom_hom_twistElem
    (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
    (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
    (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
    (fun f ↦ hχ (P.ι.map f)) D p g M m
  have h₂ := twistedBaseChangeTmul_pre a P.ι
    ((monoidInclusion (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) D p).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g).hom (1 : F.obj D.obj) (M := M.obj) m
  exact h₁.trans (h₂.trans
    (prescribedActionCharacterFamilyIso_hom_app_hom_hom_twistElem χ a hR ha hc hz hχ D.obj p g M
      m).symm)

private theorem prescribedActionCharacterFamilyIso_ι_inv_app (g : H.obj D.obj)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    (prescribedActionCharacterFamilyIso (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
      (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
      (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
      (fun f ↦ hχ (P.ι.map f))
      D p g).inv.app M =
      (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ D.obj p g).inv.app M := by
  have h := prescribedActionCharacterFamilyIso_ι_hom_app (hR := hR) (ha := ha) (hc := hc) (hz := hz)
    (hχ := hχ) P D (p := p) g M
  exact congrArg Iso.inv (Iso.ext h : Iso.app _ M =
    (prescribedActionCharacterFamilyIso χ a hR ha hc hz hχ D.obj p g).app M)

/-- The fiber comparisons of the values over `D` of `L` and of its restriction have the same
naturality isomorphisms. -/
private theorem twistLiftPre_pullback_ι_comparison_naturality_hom_app
    {x y : LocallyDiscrete (SingleObj (H.obj D.obj))} (g : x ⟶ y)
    (Y : L.joint.obj ⟨(Grothendieck.ι (equivariantParameters Γ H) D.obj).obj (p, x.as)⟩) :
    ((((L.pullback P.ι).twistLiftPre D).comparison p).naturality g).hom.toNatTrans.app Y =
      (((L.twistLift D.obj).comparison p).naturality g).hom.toNatTrans.app Y := by
  have h₁ := (L.pullback P.ι).toCharacterFamilyPre_lift_comparison_naturality D (p := p) g.as
  have h₂ := L.pullback_ι_lift_comparison_naturality P (R := D) (p := p) g.as
  have h := congrArg (fun t ↦ t.hom.toNatTrans.app Y) (h₁.trans h₂)
  refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app
    (((L.pullback P.ι).toCharacterFamilyPre.lift D).comparison p)
    (prescribedActionCharacterFamilyTrans (Γ := P.ι ⋙ Γ) (H := P.ι ⋙ H) (F := P.ι ⋙ F)
      (fun R ↦ χ (P.ι.obj R)) (fun R ↦ a (P.ι.obj R)) (fun R ↦ hR (P.ι.obj R))
      (fun f ↦ ha (P.ι.map f)) (fun R ↦ hc (P.ι.obj R)) (fun R ↦ hz (P.ι.obj R))
      (fun f ↦ hχ (P.ι.map f)) D p) g Y).trans
        (Eq.trans ?_ (Pseudofunctor.StrongTrans.comp_naturality_hom_app
          ((L.lift D.obj).comparison p)
          (prescribedActionCharacterFamilyTrans χ a hR ha hc hz hχ D.obj p) g Y).symm)
  refine congrArg₂ (· ≫ ·) h ?_
  exact prescribedActionCharacterFamilyIso_ι_inv_app P D g.as _

/-- **The value of the restriction of `L` over `D` is that of `L`**: the morphism of equivariant
lifts whose joint transformation compares the two iterated pullbacks of the joint pseudofunctor
of `L`, and has identity components. -/
-- Exposed because the joint functors of the comparison are identities by unfolding only, which the
-- statements of `twistLiftPreHom_fiberFunctorIso_hom_app` and
-- `twistLiftPreHom_inverseFiberIso_hom_app` need in order to typecheck.
@[expose] noncomputable def twistLiftPreHom :
    ((L.pullback P.ι).twistLiftPre D).Hom (L.twistLift D.obj) where
  joint := Pseudofunctor.pullbackCompInv
    (Grothendieck.ι (equivariantParameters (P.ι ⋙ Γ) (P.ι ⋙ H)) D) (relativeParametersPre P.ι)
    L.joint
  fiberIso p := Pseudofunctor.StrongTrans.isoMk (fun _ ↦ leftUnitor _) fun g ↦ by
    ext Y
    refine (Category.id_comp _).trans
      ((twistLiftPre_pullback_ι_comparison_naturality_hom_app P L D g Y).trans ?_)
    exact ((Category.comp_id _).trans
      (Pseudofunctor.whiskerLeft_pullbackCompInv_comp_naturality_hom_app
        (Grothendieck.ι (equivariantParameters (P.ι ⋙ Γ) (P.ι ⋙ H)) D) (relativeParametersPre P.ι)
        L.joint (Prod.sectR p (SingleObj (H.obj D.obj))) ((L.twistLift D.obj).comparison p)
        g Y)).symm

/-- The comparison is the identity on the fibers, for the equivalences of the joint fibers with the
prescribed ones.

Not a simp lemma: `simp` first rewrites the left-hand side by `Hom.fiberFunctorIso_hom_app`. -/
theorem twistLiftPreHom_fiberFunctorIso_hom_app
    (Y : ((L.pullback P.ι).twistLiftPre D).jointFiber p) :
    ((twistLiftPreHom P L D).fiberFunctorIso p).hom.app Y = 𝟙 _ :=
  (twistLiftPreHom P L D).fiberFunctorIso_hom_app p Y

/-- The comparison is the identity on the fibers, for the inverses of the equivalences of the joint
fibers with the prescribed ones. -/
@[simp]
theorem twistLiftPreHom_inverseFiberIso_hom_app
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    ((twistLiftPreHom P L D).inverseFiberIso p).hom.app M = 𝟙 _ := by
  let e := (L.twistLift D.obj).fiberEquivalence p
  have h := (twistLiftPreHom P L D).functor_map_inverseFiberIso_hom_app_comp_counit p M
  have h' := twistLiftPreHom_fiberFunctorIso_hom_app P L D (p := p)
    ((((L.pullback P.ι).twistLiftPre D).fiberEquivalence p).inverse.obj M)
  refine e.functor.map_injective ((cancel_mono (e.counitIso.app M).hom).1 (h.trans ?_))
  exact congrArg (· ≫ _) (h'.trans (CategoryTheory.Functor.map_id _ _).symm)

/-- The comparison of the values over `D` of the restriction of `L` and of `L` is the identity on
the transport functors, which agree by definition. -/
@[simp]
theorem twistLiftPreHom_transportIso_hom_app (g : p ⟶ p')
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ D.obj p)).FullSubcategory) :
    ((twistLiftPreHom P L D).transportIso g).hom.app M = 𝟙 _ := by
  let φ := twistLiftPreHom P L D
  let Y := (((L.pullback P.ι).twistLiftPre D).fiberEquivalence p).inverse.obj M
  let E := ((L.twistLift D.obj).fiberEquivalence p').functor
  let T := (L.twistLift D.obj).jointMap g
  have h₁ : (φ.fiberFunctorIso p').inv.app (T.obj Y) = 𝟙 _ := φ.fiberFunctorIso_inv_app p' _
  have h₂ : (φ.jointMapIso g).hom.app Y = 𝟙 _ :=
    (φ.jointMapIso_hom_app g Y).trans (Pseudofunctor.pullbackCompInv_naturality_hom_app
      (Grothendieck.ι (equivariantParameters (P.ι ⋙ Γ) (P.ι ⋙ H)) D) (relativeParametersPre P.ι)
      L.joint _ Y)
  -- The three factors of the transport isomorphism are identities of the same object by definition,
  -- so the equations are composed as terms.
  refine (φ.transportIso_hom_app g M).trans ((congrArg₂ (· ≫ ·) h₁ (congrArg₂ (· ≫ ·)
    (congrArg E.map h₂) (congrArg (fun t ↦ E.map (T.map t))
      (twistLiftPreHom_inverseFiberIso_hom_app P L D M)))).trans ?_)
  exact (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (E.map_id _)
    ((congrArg E.map (T.map_id _)).trans (E.map_id _))).trans (Category.id_comp _))

end ObjectProperty

end RelativeEquivariantLift

end TauCeti
