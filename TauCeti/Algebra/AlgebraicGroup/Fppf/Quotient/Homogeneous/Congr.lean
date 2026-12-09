/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Homogeneous quotients along an isomorphism of affine groups

Let `e : H' ≅ H` be an isomorphism of commutative Hopf algebras over a commutative ring `R`. It
is the coordinate map of an isomorphism `φ : G ≅ G'` of affine groups, `G = Spec H` and
`G' = Spec H'`, sending an `A`-point `g : H →ₐ[R] A` to `g ∘ e`. If `φ` carries the closed
subgroup `N ⊆ G` cut out by `I` onto the closed subgroup `N' ⊆ G'` cut out by `I'`, that is,
if `I'` is the inverse image of `I` under `e`, then `φ` descends to an isomorphism of fppf
homogeneous quotients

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

* `CommHopfAlgCat.fppfHomogeneousQuotientCongr`: the isomorphism `G/N ≅ G'/N'`.
* `CommHopfAlgCat.fppfHomogeneousQuotientCongr_hom_app_projection`: it sends the class of `g` to
  the class of `φ(g)`.
* `CommHopfAlgCat.fppfHomogeneousQuotientCongr_hom_eq_iff`: it is the unique morphism with this
  property.
* `TauCeti.HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup`: the hypothesis
  that `e` carries `N` onto `N'`, tested on points.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c, homogeneous spaces and quotient sheaves.
-/

public section

open CategoryTheory Opposite

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat TauCeti.CategoryTheory

universe u v

noncomputable section

section Points

variable {R : Type u} [CommRing R] {H H' : _root_.CommHopfAlgCat.{v} R}

/-- **Inverse images along an isomorphism, on points.** For an isomorphism `e : H' ≅ H` of
commutative Hopf algebras, `I'` is the inverse image of `I` under `e` exactly when, over every
value algebra, a point `g` of `G = Spec H` lies in the closed subgroup cut out by `I` if and only
if its image `g ∘ e` lies in the closed subgroup cut out by `I'`. This is the form in which the
hypothesis of `CommHopfAlgCat.fppfHomogeneousQuotientCongr` is checked on matrices. -/
theorem _root_.TauCeti.HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup
    (e : H' ≅ H) (I : HopfIdeal R H) (I' : HopfIdeal R H') :
    I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I' ↔
      ∀ (A : CommAlgCat.{v} R) (g : HopfAlgebra.points (R := R) (H := H) A),
        WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)) ∈
            quotientPointsSubgroup H' I' A ↔
          g ∈ quotientPointsSubgroup H I A := by
  have key (A : CommAlgCat.{v} R) (g : HopfAlgebra.points (R := R) (H := H) A) :
      WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)) ∈
          quotientPointsSubgroup H'
            (I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2) A ↔
        g ∈ quotientPointsSubgroup H I A := by
    rw [mem_quotientPointsSubgroup_iff, mem_quotientPointsSubgroup_iff]
    refine ⟨fun hg y hy ↦ ?_, fun hg x hx ↦ hg _ (HopfIdeal.mem_comapOfSurjective.mp hx)⟩
    have hy' : e.inv.hom y ∈
        I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 := by
      rwa [HopfIdeal.mem_comapOfSurjective, ← ConcreteCategory.comp_apply, e.inv_hom_id,
        ConcreteCategory.id_apply]
    simpa using hg _ hy'
  refine ⟨fun h ↦ h ▸ key, fun h ↦ HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_⟩
  ext x
  -- Write `x` as the image `(x ∘ e⁻¹) ∘ e` of a point of `G`.
  have hx : x = WithConv.toConv
      ((x.ofConv.comp (e.inv.hom : H →ₐ[R] H')).comp (e.hom.hom : H' →ₐ[R] H)) := by
    ext y
    simp
  rw [hx, key, ← h]

end Points

variable {R : Type u} [CommRing R] {H H' : _root_.CommHopfAlgCat.{u} R}

/-- The morphism `G/N ⟶ G'/N'`, `gN ↦ (g ∘ f)N'`, induced by a coordinate morphism `f : H' ⟶ H`
mapping `I'` into `I`. -/
private def congrHom (f : H' ⟶ H) {I : HopfIdeal R H} {I' : HopfIdeal R H'}
    (hf : ∀ x ∈ I', f.hom x ∈ I) :
    fppfHomogeneousQuotient H I ⟶ fppfHomogeneousQuotient H' I' :=
  cosetSheaf.map.{u + 1} (CommAlgCat.fppfTopology R)
    (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} R)) (CommHopfAlgCat.Hom.mapPointsFunctor f))
    fun A g hg ↦ (mem_quotientPointsSubgroup_iff H' I' A.unop.unop _).mpr fun x hx ↦
      (Hom.mapPointsFunctor_app_apply_apply f A.unop.unop g x).trans
        ((mem_quotientPointsSubgroup_iff H I A.unop.unop g).mp hg _ (hf x hx))

private theorem congrHom_app_projection (f : H' ⟶ H) {I : HopfIdeal R H}
    {I' : HopfIdeal R H'} (hf : ∀ x ∈ I', f.hom x ∈ I) (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    (congrHom f hf).hom.app A ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H' I').app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (f.hom : H' →ₐ[R] H)))) :=
  (cosetSheaf.map_app_π_app.{u + 1} (CommAlgCat.fppfTopology R)
    (i := quotientPointsGroupPresheafHom H I) (i' := quotientPointsGroupPresheafHom H' I') _ _ A
      g).trans (congrArg (fun y ↦ (fppfHomogeneousQuotientProjection H' I').app A (ULift.up y))
        (Hom.mapPointsFunctor_app_apply f A.unop.unop g))

/-- Two coordinate morphisms that compose to the identity induce mutually inverse morphisms of
homogeneous quotients. -/
private theorem congrHom_comp_congrHom {f : H' ⟶ H} {f' : H ⟶ H'} (hff' : f' ≫ f = 𝟙 H)
    {I : HopfIdeal R H} {I' : HopfIdeal R H'} (hf : ∀ x ∈ I', f.hom x ∈ I)
    (hf' : ∀ x ∈ I, f'.hom x ∈ I') :
    congrHom f hf ≫ congrHom f' hf' = 𝟙 (fppfHomogeneousQuotient H I) := by
  apply fppfHomogeneousQuotient_hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
    Category.comp_id]
  ext A ⟨(g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)⟩
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, TypeCat.Fun.toFun_apply]
  rw [congrHom_app_projection, congrHom_app_projection, WithConv.ofConv_toConv,
    AlgHom.comp_assoc]
  have hcomp : ((f.hom : H' →ₐ[R] H).comp (f'.hom : H →ₐ[R] H')) = AlgHom.id R H :=
    AlgHom.ext fun x ↦ by simpa using ConcreteCategory.congr_hom hff' x
  rw [hcomp, AlgHom.comp_id, WithConv.toConv_ofConv]

variable (e : H' ≅ H) (I : HopfIdeal R H) (I' : HopfIdeal R H')
  (h : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I')

include h in
/-- The forward compatibility: `e` maps `I'` into `I`. -/
private theorem hom_mem_of_mem : ∀ x ∈ I', e.hom.hom x ∈ I := by
  subst h
  exact fun _ hx ↦ HopfIdeal.mem_comapOfSurjective.mp hx

include h in
/-- The backward compatibility: the inverse of `e` maps `I` into `I'`. -/
private theorem inv_mem_of_mem : ∀ x ∈ I, e.inv.hom x ∈ I' := by
  subst h
  intro x hx
  rw [HopfIdeal.mem_comapOfSurjective, ← ConcreteCategory.comp_apply, e.inv_hom_id,
    ConcreteCategory.id_apply]
  exact hx

/-- **Homogeneous quotients along an isomorphism of groups.** Let `e : H' ≅ H` be the coordinate
map of an isomorphism `φ : G ≅ G'` of affine groups, and let `I'` be the inverse image of `I`
under `e`, so that `φ` carries the closed subgroup `N` cut out by `I` onto the closed subgroup
`N'` cut out by `I'`. This is the isomorphism `G/N ≅ G'/N'` of fppf homogeneous quotients
sending `gN` to `φ(g)N'`. -/
def fppfHomogeneousQuotientCongr : fppfHomogeneousQuotient H I ≅ fppfHomogeneousQuotient H' I' where
  hom := congrHom e.hom (hom_mem_of_mem e I I' h)
  inv := congrHom e.inv (inv_mem_of_mem e I I' h)
  hom_inv_id := congrHom_comp_congrHom e.inv_hom_id _ _
  inv_hom_id := congrHom_comp_congrHom e.hom_inv_id _ _

/-- **The isomorphism on classes.** It sends the class of an `A`-point `g` of `G` to the class
of its image `φ(g) = g ∘ e`. -/
@[simp]
theorem fppfHomogeneousQuotientCongr_hom_app_projection (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientCongr e I I' h).hom.hom.app A
        ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H' I').app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))) :=
  congrHom_app_projection _ (hom_mem_of_mem e I I' h) A g

/-- The inverse isomorphism sends the class of an `A`-point `g'` of `G'` to the class of
`φ⁻¹(g') = g' ∘ e⁻¹`. -/
@[simp]
theorem fppfHomogeneousQuotientCongr_inv_app_projection (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H') A.unop.unop) :
    dsimp% (fppfHomogeneousQuotientCongr e I I' h).inv.hom.app A
        ((fppfHomogeneousQuotientProjection H' I').app A (ULift.up g)) =
      (fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.inv.hom : H →ₐ[R] H')))) :=
  congrHom_app_projection _ (inv_mem_of_mem e I I' h) A g

/-- **Uniqueness.** A morphism `G/N ⟶ G'/N'` is the isomorphism induced by `φ` exactly when it
sends the class of every point `g` of `G` to the class of `φ(g)`. -/
theorem fppfHomogeneousQuotientCongr_hom_eq_iff
    (f : fppfHomogeneousQuotient H I ⟶ fppfHomogeneousQuotient H' I') :
    f = (fppfHomogeneousQuotientCongr e I I' h).hom ↔
      ∀ (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop),
        f.hom.app A ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)) =
          (fppfHomogeneousQuotientProjection H' I').app A
            (ULift.up (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))) := by
  refine ⟨fun hf A g ↦ by rw [hf]; exact fppfHomogeneousQuotientCongr_hom_app_projection .., ?_⟩
  intro hf
  apply fppfHomogeneousQuotient_hom_ext
  ext A ⟨(g : HopfAlgebra.points (R := R) (H := H) A.unop.unop)⟩
  exact (hf A g).trans (fppfHomogeneousQuotientCongr_hom_app_projection e I I' h A g).symm

end

end CommHopfAlgCat
