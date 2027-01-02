/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor

/-!
# Monoid actions on commutative Hopf algebras from categorical endomorphisms

For `H : CommHopfAlgCat R` and `ρ : Θ →* CategoryTheory.End H`, multiplication in
`CategoryTheory.End H` agrees with function composition (`(f * g) h = f (g h)` rather than diagram
order `f ≫ g`), so `θ • h = (ρ θ).asHom.hom h` defines a left `MulSemiringAction Θ H` commuting
with the base `R`-action. These declarations live in the root namespace `CommHopfAlgCat`.

For an action by automorphisms, `TauCeti.CommHopfAlgCat` also defines the induced action on
`A`-points. A point is an algebra map from `H` to `A`. Precomposition with the inverse
automorphism gives a left action that commutes with changes of the coefficient algebra.

## Main declarations

* `CommHopfAlgCat.mulSemiringActionOfEnd`: the left `MulSemiringAction Θ H` from `ρ`.
* `CommHopfAlgCat.smul_mulSemiringActionOfEnd` and
  `CommHopfAlgCat.smulCommClass_mulSemiringActionOfEnd`: evaluation and `R`-linearity.
* `TauCeti.CommHopfAlgCat.pointsAction`: the induced action on `A`-points.
* `TauCeti.CommHopfAlgCat.ker_le_ker_pointsAction`: an element acting trivially on `H` acts
  trivially on points.
* `TauCeti.CommHopfAlgCat.pointsAction_comp`: restriction of the action along a homomorphism.
* `TauCeti.CommHopfAlgCat.pointsAction_congr`: elements that act in the same way on `H` act in the
  same way on points.
* `TauCeti.CommHopfAlgCat.pointsAction_quotientLift_mk`: the action on points of a quotient group.
* `TauCeti.CommHopfAlgCat.mapDomain_pointsAction`: naturality in the affine group.
* `TauCeti.CommHopfAlgCat.map_eq_one_of_epi`: an element that acts trivially on an affine group acts
  trivially on its stable closed subgroups.
* `TauCeti.CommHopfAlgCat.mapValue_pointsAction`: naturality in the coefficient algebra.
* `TauCeti.CommHopfAlgCat.pointsFunctorAction` and
  `TauCeti.CommHopfAlgCat.map_pointsFunctorAction`: the action on the functor of points, and its
  naturality.
* `TauCeti.CommHopfAlgCat.finite_range_pointsAction`: the action on points factors through finitely
  many automorphisms if `ρ` does.
-/

public section

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{v} R)

/-- A monoid homomorphism `ρ : Θ →* CategoryTheory.End H` induces a left action of `Θ` on `H` by
ring endomorphisms (`θ • h = (ρ θ).asHom.hom h`), since multiplication in `CategoryTheory.End H`
agrees with function composition rather than categorical diagram order. -/
@[instance_reducible]
def mulSemiringActionOfEnd {Θ : Type w} [Monoid Θ] (ρ : Θ →* CategoryTheory.End H) :
    MulSemiringAction Θ H where
  smul θ h := (ρ θ).asHom.hom h
  one_smul h := congrArg (fun e : CategoryTheory.End H ↦ e.asHom.hom h) (map_one ρ)
  mul_smul θ₁ θ₂ h := congrArg (fun e : CategoryTheory.End H ↦ e.asHom.hom h) (map_mul ρ θ₁ θ₂)
  smul_zero θ := map_zero (ρ θ).asHom.hom
  smul_add θ := map_add (ρ θ).asHom.hom
  smul_one θ := map_one (ρ θ).asHom.hom
  smul_mul θ := map_mul (ρ θ).asHom.hom

/-- Under `H.mulSemiringActionOfEnd ρ`, `θ • h` is `(ρ θ).asHom.hom h`. -/
@[simp]
theorem smul_mulSemiringActionOfEnd {Θ : Type w} [Monoid Θ] (ρ : Θ →* CategoryTheory.End H)
    (θ : Θ) (h : H) : letI := H.mulSemiringActionOfEnd ρ; θ • h = (ρ θ).asHom.hom h :=
  (rfl)

/-- The `Θ`-action `H.mulSemiringActionOfEnd ρ` commutes with the base `R`-action on `H`. -/
theorem smulCommClass_mulSemiringActionOfEnd {Θ : Type w} [Monoid Θ]
    (ρ : Θ →* CategoryTheory.End H) :
    letI := H.mulSemiringActionOfEnd ρ; SMulCommClass Θ R H := by
  let _ := H.mulSemiringActionOfEnd ρ
  exact ⟨fun θ r h ↦ (ρ θ).asHom.hom.toAlgHom.map_smul_of_tower r h⟩

end CommHopfAlgCat

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe w' w''

variable {R : Type u} [CommRing R]

section PointsAction

variable {H : _root_.CommHopfAlgCat.{v} R} {Θ : Type w} [Monoid Θ]

/-- An action of `Θ` on the coordinate ring `H` gives an action of `Θ` on the group of `A`-points:
`θ` sends a point `x` to `x` pre-composed with the inverse of `ρ θ`. -/
noncomputable def pointsAction (ρ : Θ →* Aut H) (A : Type w') [CommRing A] [Algebra R A] :
    Θ →* MulAut (WithConv (H →ₐ[R] A)) where
  toFun θ := BialgEquiv.mapDomainMulEquiv (ofIso ((ρ θ)⁻¹).asIso)
  map_one' := by
    ext x h
    simp [ofIso_apply]
  map_mul' s t := by
    ext x h
    simp [ofIso_apply]

/-- The action on points is the composition with the inverse on the coordinate ring. -/
@[simp]
theorem pointsAction_apply_apply (ρ : Θ →* Aut H) {A : Type w'} [CommRing A] [Algebra R A] (θ : Θ)
    (x : WithConv (H →ₐ[R] A)) (h : H) :
    (pointsAction ρ A θ x).ofConv h = x.ofConv (((ρ θ)⁻¹).asIso.hom.hom h) := by
  simp [pointsAction, ofIso_apply]

/-- The inverse point action is pre-composition with the coordinate automorphism. -/
@[simp]
theorem pointsAction_symm_apply_apply (ρ : Θ →* Aut H) {A : Type w'} [CommRing A] [Algebra R A]
    (θ : Θ) (x : WithConv (H →ₐ[R] A)) (h : H) :
    ((pointsAction ρ A θ).symm x).ofConv h = x.ofConv ((ρ θ).asIso.hom.hom h) := by
  have hpt := congrArg (fun y : WithConv (H →ₐ[R] A) ↦
    y.ofConv ((ρ θ).asIso.hom.hom h)) ((pointsAction ρ A θ).apply_symm_apply x)
  simpa only [pointsAction_apply_apply, Aut.inv_asIso, Iso.symm_hom,
    _root_.CommHopfAlgCat.inv_hom_apply] using hpt

/-- The action on points is the map induced by the inverse coordinate automorphism. -/
theorem pointsAction_apply (ρ : Θ →* Aut H) {A : Type w'} [CommRing A] [Algebra R A]
    (θ : Θ) (x : WithConv (H →ₐ[R] A)) :
    pointsAction ρ A θ x = BialgHom.mapDomain ((ρ θ)⁻¹).asIso.hom.hom x := by
  ext h
  rw [pointsAction_apply_apply, BialgHom.mapDomain_apply_apply]

/-- The inverse action on points is the map induced by the coordinate automorphism. -/
theorem pointsAction_symm_apply (ρ : Θ →* Aut H) {A : Type w'} [CommRing A] [Algebra R A]
    (θ : Θ) (x : WithConv (H →ₐ[R] A)) :
    (pointsAction ρ A θ).symm x = BialgHom.mapDomain (ρ θ).asIso.hom.hom x := by
  ext h
  rw [pointsAction_symm_apply_apply, BialgHom.mapDomain_apply_apply]

/-- An element that acts trivially on the coordinate ring acts trivially on points. -/
theorem ker_le_ker_pointsAction {Γ : Type w} [Group Γ] (ρ : Γ →* Aut H) (A : Type w') [CommRing A]
    [Algebra R A] : ρ.ker ≤ (pointsAction ρ A).ker := fun γ hγ ↦ by
  ext x h
  simp [pointsAction_apply_apply, MonoidHom.mem_ker.1 hγ]

/-- The trivial action on the coordinate ring gives the trivial action on points. -/
@[simp]
theorem pointsAction_one (A : Type w') [CommRing A] [Algebra R A] :
    pointsAction (1 : Θ →* Aut H) A = 1 := by
  ext θ x h
  simp

/-- Restricting the action along a homomorphism `f` restricts the action on points along `f`. -/
theorem pointsAction_comp {Θ' : Type*} [Monoid Θ'] (ρ : Θ →* Aut H) (f : Θ' →* Θ) (A : Type w')
    [CommRing A] [Algebra R A] : pointsAction (ρ.comp f) A = (pointsAction ρ A).comp f := by
  ext θ x h
  simp

/-- If `θ'` acts on the coordinate ring as `θ` does, then it acts on points as `θ` does. The two
elements can belong to different monoids, for example to a group and to a quotient of it. -/
theorem pointsAction_congr {Θ' : Type*} [Monoid Θ'] {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut H} {θ : Θ}
    {θ' : Θ'} (h : ρ' θ' = ρ θ) (A : Type w') [CommRing A] [Algebra R A] :
    pointsAction ρ' A θ' = pointsAction ρ A θ := by
  ext x a
  simp [h]

/-- If a normal subgroup `N` acts trivially on `H`, then the class of `γ` in the quotient by `N`
acts on points as `γ` does. -/
@[simp]
theorem pointsAction_quotientLift_mk {Γ : Type w} [Group Γ] {ρ : Γ →* Aut H} (N : Subgroup Γ)
    [N.Normal] (hN : N ≤ ρ.ker) (A : Type w') [CommRing A] [Algebra R A] (γ : Γ) :
    pointsAction (QuotientGroup.lift N ρ hN) A γ = pointsAction ρ A γ := by
  ext x h
  simp

/-- **Naturality in the group.** If a homomorphism of affine groups, given by `φ` on coordinate
rings, intertwines the actions of `θ` and `θ'`, then so does its map on points. -/
theorem mapDomain_pointsAction {H' : _root_.CommHopfAlgCat.{v} R} {Θ' : Type*} [Monoid Θ']
    {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut H'} (φ : H' ⟶ H) {θ : Θ} {θ' : Θ'}
    (h : (ρ' θ').asIso.hom ≫ φ = φ ≫ (ρ θ).asIso.hom) {A : Type w'} [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] A)) :
    BialgHom.mapDomain φ.hom (pointsAction ρ A θ x) =
      pointsAction ρ' A θ' (BialgHom.mapDomain φ.hom x) := by
  have hinv : ((ρ' θ')⁻¹).asIso.hom ≫ φ = φ ≫ ((ρ θ)⁻¹).asIso.hom := by
    simp [Iso.inv_comp_eq, reassoc_of% h]
  ext a
  simpa only [BialgHom.mapDomain_apply_apply, pointsAction_apply_apply,
    _root_.CommHopfAlgCat.comp_apply] using congr(x.ofConv ($hinv a)).symm

/-- If an epimorphism `φ` of coordinate rings intertwines the actions of `θ` and `θ'`, and `θ'` acts
trivially, then `θ` acts trivially. For example, `φ` can be the restriction of functions to a closed
subgroup. -/
theorem map_eq_one_of_epi {H' : _root_.CommHopfAlgCat.{v} R} {Θ' : Type*} [Monoid Θ']
    {ρ : Θ →* Aut H} {ρ' : Θ' →* Aut H'} (φ : H' ⟶ H) [Epi φ] {θ : Θ} {θ' : Θ'}
    (h : (ρ' θ').asIso.hom ≫ φ = φ ≫ (ρ θ).asIso.hom) (hθ' : ρ' θ' = 1) : ρ θ = 1 :=
  Aut.ext <| Iso.ext <| (cancel_epi_id φ).mp <| by simpa [hθ'] using h.symm

/-- The action on points is natural in the algebra of values. -/
theorem mapValue_pointsAction (ρ : Θ →* Aut H) {A : Type w'} [CommRing A] [Algebra R A]
    {B : Type w''} [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (θ : Θ) (x : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue f (pointsAction ρ A θ x) = pointsAction ρ B θ (AlgHom.mapValue f x) := by
  ext h
  simp

/-- The action of `Θ` on the functor of points. It is `pointsAction` for each algebra of values, as
an action on the objects of the functor. For the function `fun A ↦ pointsAction ρ A` the two types
agree only after unfolding the functor, so rewriting and instance search fail. The definition is
exposed, so that the automorphisms agree by definition with those of `pointsAction`. -/
@[expose] noncomputable def pointsFunctorAction (ρ : Θ →* Aut H) (A : CommAlgCat.{w'} R) :
    Θ →* MulAut ((HopfAlgebra.pointsFunctor (R := R) (H := H)).obj A) :=
  pointsAction ρ A

/-- The automorphisms of the action on the functor of points are those of `pointsAction`. -/
theorem pointsFunctorAction_apply (ρ : Θ →* Aut H) (A : CommAlgCat.{w'} R) (θ : Θ)
    (x : WithConv (H →ₐ[R] A)) : pointsFunctorAction ρ A θ x = pointsAction ρ A θ x :=
  (rfl)

/-- The action on the functor of points is natural in the algebra of values. -/
theorem map_pointsFunctorAction (ρ : Θ →* Aut H) ⦃A B : CommAlgCat.{w'} R⦄ (f : A ⟶ B) (θ : Θ)
    (x : (HopfAlgebra.pointsFunctor (R := R) (H := H)).obj A) :
    (HopfAlgebra.pointsFunctor (R := R) (H := H)).map f (pointsFunctorAction ρ A θ x) =
      pointsFunctorAction ρ B θ ((HopfAlgebra.pointsFunctor (R := R) (H := H)).map f x) :=
  (HopfAlgebra.pointsFunctor_map_eq_mapValue f _).trans <|
    (mapValue_pointsAction ρ f.hom θ x).trans <|
      congrArg (pointsFunctorAction ρ B θ) (HopfAlgebra.pointsFunctor_map_eq_mapValue f x).symm

/-- If `Θ` acts on the coordinate ring through finitely many automorphisms, then it acts on the
group of points through finitely many automorphisms. -/
theorem finite_range_pointsAction {ρ : Θ →* Aut H} (hρ : (Set.range ρ).Finite) (A : Type w')
    [CommRing A] [Algebra R A] : (Set.range (pointsAction ρ A)).Finite := by
  refine (hρ.image fun θ ↦ BialgEquiv.mapDomainMulEquiv (A := A) (ofIso (θ⁻¹).asIso)).subset ?_
  rintro _ ⟨θ, rfl⟩
  refine ⟨ρ θ, Set.mem_range_self θ, ?_⟩
  ext x h
  simp [ofIso_apply]

end PointsAction

end TauCeti.CommHopfAlgCat
