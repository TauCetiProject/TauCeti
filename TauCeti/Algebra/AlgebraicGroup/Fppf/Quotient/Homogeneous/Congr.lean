/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Homogeneous quotients along morphisms of affine groups

Let `f : H' ⟶ H` be the coordinate map of a morphism `φ : G ⟶ G'` of affine groups over a
commutative ring `R`, `G = Spec H` and `G' = Spec H'`, sending an `A`-point `g : H →ₐ[R] A` to
`g ∘ f`. If `f` maps the Hopf ideal `I'` into `I`, then `φ` carries the closed subgroup `N ⊆ G` cut
out by `I` into the closed subgroup `N' ⊆ G'` cut out by `I'`, and descends to a morphism of fppf
homogeneous quotients `G/N ⟶ G'/N'`, `gN ↦ φ(g)N'`. These morphisms are functorial in `f`.

Now let `e : H' ≅ H` be an isomorphism of commutative Hopf algebras, the coordinate map of an
isomorphism `φ : G ≅ G'` of affine groups. If `φ` carries `N` onto `N'`, that is, if `I'` is the
inverse image of `I` under `e`, then `φ` descends to an isomorphism of fppf homogeneous quotients

```text
G/N ≅ G'/N',    gN ↦ φ(g)N'.
```

This is the analogue of `QuotientGroup.congr` for fppf homogeneous quotients. It intertwines
left translation by `g` with left translation by `φ(g)`. For `G' = G` the two quotients therefore
need not be isomorphic as homogeneous spaces of `G`: inverse transpose on `GL₃` identifies the
quotients by the stabilizers of a line and of a plane, which are not `GL₃`-equivariantly
isomorphic.

No finiteness, smoothness, reducedness or normality hypothesis is needed, and `R` is arbitrary.

## Main declarations

* `CommHopfAlgCat.fppfHomogeneousQuotientMapOfHom`: the morphism `G/N ⟶ G'/N'` induced by a
  morphism of groups, with its value on classes, uniqueness, identity and composition laws.
* `BialgHom.mapDomain_extendPoint`: a morphism of groups commutes with extending ground-ring-valued
  points.
* `CommHopfAlgCat.fppfHomogeneousQuotientTranslation_hom_comp_mapOfHom`: it turns translation by
  `g` into translation by `φ(g)`.
* `CommHopfAlgCat.fppfHomogeneousQuotientCongr`: the isomorphism `G/N ≅ G'/N'`.
* `CommHopfAlgCat.fppfHomogeneousQuotientCongr_hom_app_projection`: it sends the class of `g` to
  the class of `φ(g)`.
* `CommHopfAlgCat.fppfHomogeneousQuotientCongr_hom_eq_iff`: it is the unique morphism with this
  property.
* `CommHopfAlgCat.fppfHomogeneousQuotientCongr_refl`,
  `CommHopfAlgCat.fppfHomogeneousQuotientCongr_symm` and
  `CommHopfAlgCat.fppfHomogeneousQuotientCongr_trans`: identity, inverse and composition laws.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
-/

public section

open CategoryTheory Opposite

/-- A morphism `φ : G ⟶ G'` of affine groups with coordinate map `φ` commutes with extending
ground-ring-valued points: `φ(g_A) = φ(g)_A` for an `R`-point `g` of `G`. -/
-- Not `@[simp]`: `simp` never matches its left-hand side (the carrier `points A` is reduced first);
-- use it by name.
theorem BialgHom.mapDomain_extendPoint {R : Type*} [CommRing R] {H H' : Type*} [Semiring H]
    [Semiring H'] [_root_.HopfAlgebra R H] [_root_.HopfAlgebra R H'] (φ : H' →ₐc[R] H)
    (A : CommAlgCat R) (g : TauCeti.HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    φ.mapDomain (TauCeti.HopfAlgebra.extendPoint H A g) =
      TauCeti.HopfAlgebra.extendPoint H' A (φ.mapDomain g) := by
  -- Both sides are post- and precomposition, which commute.
  rw [TauCeti.HopfAlgebra.extendPoint_apply, TauCeti.HopfAlgebra.extendPoint_apply,
    ← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply]
  exact DFunLike.congr_fun (φ.mapValue_mapDomain (Algebra.ofId R A)) g

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat TauCeti.CategoryTheory

universe u

noncomputable section

variable {R : Type u} [CommRing R] {H H' H'' : _root_.CommHopfAlgCat.{u} R}

section MapOfHom

variable {I : HopfIdeal R H} {I' : HopfIdeal R H'} {I'' : HopfIdeal R H''}

/-- **Homogeneous quotients along a morphism of groups.** Let `f : H' ⟶ H` be the coordinate
map of a morphism `φ : G ⟶ G'` of affine groups, `G = Spec H` and `G' = Spec H'`, mapping `I'`
into `I`, so that `φ` carries the closed subgroup `N` cut out by `I` into the closed subgroup `N'`
cut out by `I'`. This is the induced morphism `G/N ⟶ G'/N'` of fppf homogeneous quotients,
`gN ↦ φ(g)N'`, where `φ(g) = g ∘ f`. -/
def fppfHomogeneousQuotientMapOfHom (f : H' ⟶ H) (hf : ∀ x ∈ I', f.hom x ∈ I) :
    fppfHomogeneousQuotient H I ⟶ fppfHomogeneousQuotient H' I' :=
  cosetSheaf.map.{u + 1} (CommAlgCat.fppfTopology R)
    (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R)) (CommHopfAlgCat.Hom.mapPointsFunctor f))
    fun A g hg ↦ (mem_quotientPointsSubgroup_iff H' I' A.unop.unop _).mpr fun x hx ↦
      (Hom.mapPointsFunctor_app_apply_apply f A.unop.unop g x).trans
        ((mem_quotientPointsSubgroup_iff H I A.unop.unop g).mp hg _ (hf x hx))

/-- **The induced morphism on classes.** It sends the class of an `A`-point `g` of `G` to the
class of its image `φ(g) = g ∘ f`. -/
@[simp]
theorem fppfHomogeneousQuotientMapOfHom_app_projection (f : H' ⟶ H)
    (hf : ∀ x ∈ I', f.hom x ∈ I) (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientMapOfHom f hf).hom.app A
        ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H' I').app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (f.hom : H' →ₐ[R] H)))) :=
  (cosetSheaf.map_app_π_app.{u + 1} (CommAlgCat.fppfTopology R)
    (i := quotientPointsGroupPresheafHom H I) (i' := quotientPointsGroupPresheafHom H' I') _ _ A
      g).trans (congrArg (fun y ↦ (fppfHomogeneousQuotientProjection H' I').app A (ULift.up y))
        (Hom.mapPointsFunctor_app_apply f A.unop.unop g))

/-- **Uniqueness.** A morphism `G/N ⟶ G'/N'` is the morphism induced by `φ` exactly when it sends
the class of every point `g` of `G` to the class of `φ(g)`. -/
theorem fppfHomogeneousQuotientMapOfHom_eq_iff (f : H' ⟶ H) (hf : ∀ x ∈ I', f.hom x ∈ I)
    (F : fppfHomogeneousQuotient H I ⟶ fppfHomogeneousQuotient H' I') :
    F = fppfHomogeneousQuotientMapOfHom f hf ↔
      ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop),
        F.hom.app A ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
          (fppfHomogeneousQuotientProjection H' I').app A
            (ULift.up (WithConv.toConv (g.ofConv.comp (f.hom : H' →ₐ[R] H)))) := by
  refine ⟨fun hF A g ↦ by rw [hF]; exact fppfHomogeneousQuotientMapOfHom_app_projection .., ?_⟩
  intro hF
  apply fppfHomogeneousQuotient_hom_ext
  ext A ⟨(g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)⟩
  exact (hF A g).trans (fppfHomogeneousQuotientMapOfHom_app_projection f hf A g).symm

/-- The identity of the coordinate algebra induces the identity of the homogeneous quotient. -/
@[simp]
theorem fppfHomogeneousQuotientMapOfHom_id (hf : ∀ x ∈ I, (𝟙 H : H ⟶ H).hom x ∈ I) :
    fppfHomogeneousQuotientMapOfHom (𝟙 H) hf = 𝟙 (fppfHomogeneousQuotient H I) := by
  refine ((fppfHomogeneousQuotientMapOfHom_eq_iff _ hf _).mpr fun A g ↦ ?_).symm
  simp

/-- Induced morphisms of homogeneous quotients compose along composites of coordinate
morphisms. -/
@[reassoc (attr := simp)]
theorem fppfHomogeneousQuotientMapOfHom_comp (f : H' ⟶ H) (hf : ∀ x ∈ I', f.hom x ∈ I)
    (f' : H'' ⟶ H') (hf' : ∀ x ∈ I'', f'.hom x ∈ I') :
    fppfHomogeneousQuotientMapOfHom f hf ≫ fppfHomogeneousQuotientMapOfHom f' hf' =
      fppfHomogeneousQuotientMapOfHom (f' ≫ f) fun x hx ↦ hf _ (hf' x hx) := by
  refine (fppfHomogeneousQuotientMapOfHom_eq_iff _ _ _).mpr fun A g ↦ ?_
  simp [AlgHom.comp_assoc]

/-- **Translation along a morphism of groups.** The morphism `G/N ⟶ G'/N'` induced by `φ` turns
left translation by an `R`-point `g` of `G` into left translation by `φ(g) = g ∘ f`. -/
@[reassoc]
theorem fppfHomogeneousQuotientTranslation_hom_comp_mapOfHom (f : H' ⟶ H)
    (hf : ∀ x ∈ I', f.hom x ∈ I)
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (fppfHomogeneousQuotientTranslation H I g).hom ≫ fppfHomogeneousQuotientMapOfHom f hf =
      fppfHomogeneousQuotientMapOfHom f hf ≫
        (fppfHomogeneousQuotientTranslation H' I'
          (WithConv.toConv (g.ofConv.comp (f.hom : H' →ₐ[R] H)))).hom := by
  apply fppfHomogeneousQuotient_hom_ext
  ext A ⟨(x : HopfAlgebra.points (R := R) (H := H) A.unop.unop)⟩
  simp only [Functor.comp_obj, unopUnop_obj, uliftFunctor_obj,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, TypeCat.Fun.toFun_apply,
    CategoryTheory.comp_apply, fppfHomogeneousQuotientTranslation_hom_app_projection,
    fppfHomogeneousQuotientMapOfHom_app_projection]
  -- Precomposition with `f` is a group homomorphism on points commuting with extension.
  congr 2
  simp only [← BialgHom.mapDomain_apply, map_mul]
  rw [BialgHom.mapDomain_extendPoint]

end MapOfHom

variable (e : H' ≅ H) (I : HopfIdeal R H) (I' : HopfIdeal R H')
  (h : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I')

/-- **Homogeneous quotients along an isomorphism of groups.** Let `e : H' ≅ H` be the coordinate
map of an isomorphism `φ : G ≅ G'` of affine groups, and let `I'` be the inverse image of `I`
under `e`, so that `φ` carries the closed subgroup `N` cut out by `I` onto the closed subgroup
`N'` cut out by `I'`. This is the isomorphism `G/N ≅ G'/N'` of fppf homogeneous quotients
sending `gN` to `φ(g)N'`. -/
def fppfHomogeneousQuotientCongr : fppfHomogeneousQuotient H I ≅ fppfHomogeneousQuotient H' I' where
  hom := fppfHomogeneousQuotientMapOfHom e.hom fun _ hx ↦
    HopfIdeal.mem_comapOfSurjective.mp (h.ge hx)
  inv := fppfHomogeneousQuotientMapOfHom e.inv fun _ hx ↦
    h.le ((HopfIdeal.inv_mem_comapOfSurjective_iff e).mpr hx)
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- **The isomorphism on classes.** It sends the class of an `A`-point `g` of `G` to the class
of its image `φ(g) = g ∘ e`. -/
@[simp]
theorem fppfHomogeneousQuotientCongr_hom_app_projection (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientCongr e I I' h).hom.hom.app A
        ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H' I').app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))) :=
  fppfHomogeneousQuotientMapOfHom_app_projection _
    (fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp (h.ge hx)) A g

/-- The inverse isomorphism sends the class of an `A`-point `g'` of `G'` to the class of
`φ⁻¹(g') = g' ∘ e⁻¹`. -/
@[simp]
theorem fppfHomogeneousQuotientCongr_inv_app_projection (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H') A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientCongr e I I' h).inv.hom.app A
        ((fppfHomogeneousQuotientProjection H' I').app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.inv.hom : H →ₐ[R] H')))) :=
  fppfHomogeneousQuotientMapOfHom_app_projection _
    (fun _ hx ↦ h.le ((HopfIdeal.inv_mem_comapOfSurjective_iff e).mpr hx)) A g

/-- **Uniqueness.** A morphism `G/N ⟶ G'/N'` is the isomorphism induced by `φ` exactly when it
sends the class of every point `g` of `G` to the class of `φ(g)`. -/
theorem fppfHomogeneousQuotientCongr_hom_eq_iff
    (f : fppfHomogeneousQuotient H I ⟶ fppfHomogeneousQuotient H' I') :
    f = (fppfHomogeneousQuotientCongr e I I' h).hom ↔
      ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop),
        f.hom.app A ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
          (fppfHomogeneousQuotientProjection H' I').app A
            (ULift.up (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))) :=
  fppfHomogeneousQuotientMapOfHom_eq_iff _
    (fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp (h.ge hx)) f

/-- **Translation along an isomorphism of groups.** The isomorphism `G/N ≅ G'/N'` turns left
translation by an `R`-point `g` of `G` into left translation by `φ(g) = g ∘ e`. -/
@[reassoc]
theorem fppfHomogeneousQuotientTranslation_hom_comp_congr_hom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (fppfHomogeneousQuotientTranslation H I g).hom ≫ (fppfHomogeneousQuotientCongr e I I' h).hom =
      (fppfHomogeneousQuotientCongr e I I' h).hom ≫
        (fppfHomogeneousQuotientTranslation H' I'
          (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))).hom :=
  fppfHomogeneousQuotientTranslation_hom_comp_mapOfHom _
    (fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp (h.ge hx)) g

/-- The identity of the coordinate algebra induces the identity isomorphism of the homogeneous
quotient. -/
@[simp]
theorem fppfHomogeneousQuotientCongr_refl
    (h : I.comapOfSurjective (Iso.refl H).hom.hom
      (ConcreteCategory.bijective_of_isIso (Iso.refl H).hom).2 = I) :
    fppfHomogeneousQuotientCongr (Iso.refl H) I I h = Iso.refl _ :=
  Iso.ext <| fppfHomogeneousQuotientMapOfHom_id
    (fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp (h.ge hx))

/-- The inverse of the isomorphism induced by `e` is the isomorphism induced by `e⁻¹`. -/
theorem fppfHomogeneousQuotientCongr_symm
    (h' : I'.comapOfSurjective e.symm.hom.hom
      (ConcreteCategory.bijective_of_isIso e.symm.hom).2 = I) :
    (fppfHomogeneousQuotientCongr e I I' h).symm = fppfHomogeneousQuotientCongr e.symm I' I h' := by
  unfold fppfHomogeneousQuotientCongr
  rfl

/-- Isomorphisms of homogeneous quotients compose along composites of coordinate isomorphisms. -/
theorem fppfHomogeneousQuotientCongr_trans {H'' : _root_.CommHopfAlgCat.{u} R} (e' : H'' ≅ H')
    (I'' : HopfIdeal R H'')
    (h' : I'.comapOfSurjective e'.hom.hom (ConcreteCategory.bijective_of_isIso e'.hom).2 = I'')
    (h'' : I.comapOfSurjective (e' ≪≫ e).hom.hom
      (ConcreteCategory.bijective_of_isIso (e' ≪≫ e).hom).2 = I'') :
    fppfHomogeneousQuotientCongr e I I' h ≪≫ fppfHomogeneousQuotientCongr e' I' I'' h' =
      fppfHomogeneousQuotientCongr (e' ≪≫ e) I I'' h'' :=
  Iso.ext <| fppfHomogeneousQuotientMapOfHom_comp _
    (fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp (h.ge hx)) _
    fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp (h'.ge hx)

end

end CommHopfAlgCat
