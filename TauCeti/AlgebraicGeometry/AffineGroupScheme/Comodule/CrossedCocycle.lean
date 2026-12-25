/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Coaction
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.CategoryTheory.Yoneda
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing

/-!
# Closed gauge orbits of crossed cocycles and of tuples

Let a monoid `Q` act on an affine group `Spec K` over a commutative ring `k`, and let `Spec H` be an
affine group with a homomorphism `ν` to `Spec K`. The main case is `H = K` and `ν` the identity. For
a homomorphism `θ : Δ →* Q`, the group `Spec H` acts by gauge transformations on the scheme of the
crossed cocycles of `Δ` with values in `Spec K`.

Let `f : Δ →* Δ'` be a surjective homomorphism over `Q`. The restriction along `f` is an equivariant
closed immersion of the scheme for `Δ'` into the scheme for `Δ`. So the orbit of a crossed cocycle
of `Δ'` is closed exactly when the orbit of its restriction is closed.

If `Δ'` is a group with generators `s i`, then we take for `Δ` the free group on the index type.
Its crossed cocycles are the tuples of points of `Spec K`. The action of the scheme `Spec H` moves a
tuple `x` by `g` to the tuple `ν g * x i * (θ (s i) • ν g)⁻¹`, where `•` is the action `φ`. It comes
from the right action `x i ↦ (ν g)⁻¹ * x i * (θ (s i) • ν g)` of the coaction, composed with
`g ↦ g⁻¹`.
So the orbit of a crossed cocycle `c` is closed exactly when the orbit of
the tuple of the values `c (s i)` is closed. The orbits are the geometric orbits
`TauCeti.SchemeAction.orbit`. No finiteness condition is necessary.

## Main results

* `TauCeti.crossedCocycleFunctor.isClosed_orbit_iff_of_surjective`: restriction along a surjective
  homomorphism preserves and reflects closed orbits.
* `TauCeti.crossedCocycleFunctor.isClosed_orbit_tuple_iff`: the comparison with the tuple of the
  values at generators.
* `TauCeti.crossedCocycleFunctor.homEquiv_gaugeAction_act_apply`: the gauge action on tuples, in
  coordinates.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.Obj

universe u v w w' a

namespace TauCeti.crossedCocycleFunctor

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] ComoduleAlgebra.specModObj

section Tuple

variable {k : Type u} [CommRing k] {H : Type a} [CommRing H] [_root_.HopfAlgebra k H]
  {Q : Type v} [Monoid Q] (N : CommAlgCat.{a} k ⥤ GrpCat.{a})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ⟶ N)
  {I : Type w} (η : FreeGroup I →* Q) {T : CommAlgCat.{a} k}
  (E : (FunctorToTypes.pi fun _ : I ↦ N ⋙ forget _root_.GrpCat).CorepresentableBy T)

/-- **The gauge action on tuples.** Let `Spec T` represent the `I`-tuples of points of `N`, and
hence the crossed cocycles of the free group on `I`. The coaction of the gauge action sends the
tuple `x` of a point `p` and a point `g` of `Spec H` to the tuple with `i`-th entry
`(ν g)⁻¹ * x i * φ (η (of i)) (ν g)`. -/
@[simp]
theorem homEquiv_gaugeAction_act_apply {S : CommAlgCat.{a} k} (p : T ⟶ S)
    (g : WithConv (H →ₐ[k] S)) (i : I) :
    E.homEquiv (CommAlgCat.ofHom ((gaugeAction N φ hφ ν η (E.ofIso (freeGroupIso N
        (fun R ↦ (φ R).comp η)
          fun _ _ f δ n ↦ hφ f (η δ) n).symm)).act p.hom g)) i =
      letI x : N.obj S := E.homEquiv p i
      ((ν.app S).hom g)⁻¹ * x * φ S (η (FreeGroup.of i)) ((ν.app S).hom g) := by
  let e := E.ofIso (freeGroupIso N (fun R ↦ (φ R).comp η) fun _ _ f δ n ↦ hφ f (η δ) n).symm
  -- The entries of a tuple are the values of its crossed cocycle on the generators.
  have key (q : T ⟶ S) :
      DFunLike.coe (F := CrossedCocycle ((φ S).comp η)) (e.homEquiv q) (FreeGroup.of i) =
        E.homEquiv q i :=
    (CrossedCocycle.freeGroupEquiv_apply (α := (φ S).comp η) _ i).symm.trans
      (congrFun (freeGroupEquiv_ofIso_freeGroupIso_symm_homEquiv N
        (fun R ↦ (φ R).comp η) (fun _ _ f δ n ↦ hφ f (η δ) n) E q) i)
  refine (key _).symm.trans ?_
  refine (congrArg (fun c : CrossedCocycle ((φ S).comp η) ↦ c (FreeGroup.of i))
    (homEquiv_gaugeAction_act N φ hφ ν η e p g)).trans ?_
  refine (CrossedCocycle.smul_apply _ _ _).trans ?_
  rw [MonoidHom.comp_apply, map_inv, inv_inv]
  exact congrArg (fun x : N.obj S ↦
    ((ν.app S).hom g)⁻¹ * x * φ S (η (FreeGroup.of i)) ((ν.app S).hom g)) (key p)

end Tuple

variable {k H K : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing K]
  [_root_.HopfAlgebra k K] {Q : Type v} [Monoid Q]
  (φ : ∀ R, Q →* MulAut ((HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K)).obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q)
    (n : (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K)).obj R),
    (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K)).map f (φ R q n) =
      φ T q ((HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K)).map f n))
  (ν : HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := H) ⟶
    HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K))

/-- **Closed orbits and restriction.** Let `f : Δ →* Δ'` be a surjective homomorphism over `Q`, and
let `c` be the restriction along `f` of a crossed cocycle `c'` of `Δ'`. Let `x` and `x'` be the
rational points of the schemes of crossed cocycles that correspond to `c` and `c'`. The gauge orbit
of `x` is closed if and only if the gauge orbit of `x'` is closed. -/
theorem isClosed_orbit_iff_of_surjective {Δ : Type w} [Monoid Δ] {Δ' : Type w'} [Monoid Δ']
    {θ : Δ →* Q} {θ' : Δ' →* Q} {A A' : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K))
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K))
      (fun R ↦ (φ R).comp θ') fun _ _ f δ n ↦ hφ f (θ' δ) n).CorepresentableBy A')
    {f : Δ →* Δ'} (hf : Function.Surjective f) (h : ∀ δ, θ' (f δ) = θ δ)
    {c : CrossedCocycle ((φ (.of k k)).comp θ)} {c' : CrossedCocycle ((φ (.of k k)).comp θ')}
    (hc : ∀ δ, c δ = c' (f δ))
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    {x' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A']}
    (hx : toUnit 𝐗[k, k] ≫ x =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op)
    (hx' : toUnit 𝐗[k, k] ≫ x' =
      (algSpec (CommRingCat.of k)).map ((e'.homEquiv (Y := .of k k)).symm c').op) :
    letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
    letI := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
    IsClosed (SchemeAction.orbit 𝐆[k, H] x) ↔ IsClosed (SchemeAction.orbit 𝐆[k, H] x') := by
  let := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
  let := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
  -- `t` classifies the restriction of the universal crossed cocycle `d` of `Δ'`.
  let d : CrossedCocycle ((φ A').comp θ') := e'.homEquiv (𝟙 A')
  let d₀ : CrossedCocycle ((φ A').comp θ) :=
    { toFun δ := d (f δ)
      map_mul' a b := by
        rw [map_mul, d.apply_mul, MonoidHom.comp_apply, MonoidHom.comp_apply, h] }
  let t : A ⟶ A' := (e.homEquiv (Y := A')).symm d₀
  have ht (δ : Δ) : DFunLike.coe (F := CrossedCocycle ((φ A').comp θ)) (e.homEquiv t) δ =
      DFunLike.coe (F := CrossedCocycle ((φ A').comp θ')) (e'.homEquiv (𝟙 A')) (f δ) :=
    congrArg (fun c : CrossedCocycle ((φ A').comp θ) ↦ c δ)
      ((e.homEquiv (Y := A')).apply_symm_apply d₀)
  have ht' := surjective_of_homEquiv_apply_eq _ φ hφ e e' ht
    HopfAlgebra.pointsFunctor_map_injective hf
  -- The point of the restriction is the composite with `t`.
  have hct : t ≫ (e'.homEquiv (Y := .of k k)).symm c' = (e.homEquiv (Y := .of k k)).symm c := by
    refine (Equiv.eq_symm_apply _).2 (CrossedCocycle.ext fun δ ↦ ?_)
    refine (homEquiv_comp_apply_of_homEquiv_apply_eq _ _ _ _ _ e e' ht _ δ).trans ?_
    refine Eq.trans ?_ (hc δ).symm
    exact congrArg (fun c : CrossedCocycle ((φ (.of k k)).comp θ') ↦ c (f δ))
      ((e'.homEquiv (Y := .of k k)).apply_symm_apply c')
  let m : 𝐗[k, A'] ⟶ 𝐗[k, A] := (algSpec (CommRingCat.of k)).map t.op
  have hxm : x' ≫ m = x := comp_algSpec_map_eq_of_comp_eq k hct hx hx'
  have : IsModHom 𝐆[k, H] m := ComoduleAlgebra.specModObj_isModHom t.hom <|
    (congrArg (fun q ↦ q.comp t.hom) (ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra
      (gaugeAction _ φ hφ ν θ' e'))).trans <|
      (gaugeAction_coactAlgHom_comp _ φ hφ e e' ht ν h).trans <|
        (congrArg (fun q ↦ (Algebra.TensorProduct.map t.hom (AlgHom.id k H)).comp q)
          (ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra
            (gaugeAction _ φ hφ ν θ e))).symm
  have : IsClosedImmersion m.left := by
    -- `t` is `CommAlgCat.ofHom t.hom` up to eta.
    rw [show m.left = Spec.map (CommRingCat.ofHom (t.hom : A →+* A')) from
      algSpec_map_left_ofAlgHom k t.hom]
    exact IsClosedImmersion.spec_of_surjective _ ht'
  rw [← hxm]
  exact SchemeAction.isClosed_orbit_comp_iff 𝐆[k, H] x' m m.left.isClosedEmbedding

/-- **Closed orbits of crossed cocycles and of tuples.** Let `s i` be generators of a group `Γ`, and
let `c` be a crossed cocycle of `Γ` with values in the rational points of `Spec K`. Let `Spec T`
represent the tuples of points of `Spec K`, with the gauge action of the crossed cocycles of the
free group. The gauge orbit of `c` is closed if and only if the orbit of the tuple of the values
`c (s i)` is closed. The action on tuples is given in coordinates by
`homEquiv_gaugeAction_act_apply`. -/
theorem isClosed_orbit_tuple_iff {I : Type w} {Γ : Type w'} [Group Γ] {θ : Γ →* Q} {s : I → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) {A T : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K))
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    (E : (FunctorToTypes.pi fun _ : I ↦
      HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K) ⋙
        forget _root_.GrpCat).CorepresentableBy T)
    (c : CrossedCocycle ((φ (.of k k)).comp θ))
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, T]}
    {y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map
      ((E.homEquiv (Y := .of k k)).symm fun i ↦ c (s i)).op)
    (hy : toUnit 𝐗[k, k] ≫ y =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op) :
    letI := (gaugeAction _ φ hφ ν (θ.comp (FreeGroup.lift s)) (E.ofIso (freeGroupIso _
      (fun R ↦ (φ R).comp (θ.comp (FreeGroup.lift s))) fun _ _ f δ n ↦
        hφ f (θ.comp (FreeGroup.lift s) δ) n).symm)).toComoduleAlgebra
    letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
    IsClosed (SchemeAction.orbit 𝐆[k, H] x) ↔ IsClosed (SchemeAction.orbit 𝐆[k, H] y) := by
  let c₀ : CrossedCocycle ((φ (.of k k)).comp (θ.comp (FreeGroup.lift s))) :=
    c.comap (FreeGroup.lift s)
  let F := freeGroupIso (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K))
    (fun R ↦ (φ R).comp (θ.comp (FreeGroup.lift s))) fun _ _ f δ n ↦
      hφ f (θ.comp (FreeGroup.lift s) δ) n
  have hc₀ : ((E.ofIso F.symm).homEquiv (Y := .of k k)).symm c₀ =
      (E.homEquiv (Y := .of k k)).symm fun i ↦ c (s i) := by
    exact (ofIso_freeGroupIso_symm_homEquiv_symm
      (HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := K))
      (fun R ↦ (φ R).comp (θ.comp (FreeGroup.lift s)))
      (fun _ _ f δ n ↦ hφ f (θ.comp (FreeGroup.lift s) δ) n) E c₀).trans
        (congrArg (E.homEquiv (Y := .of k k)).symm (funext fun i ↦
          (c.comap_apply (FreeGroup.lift s) _).trans
            (congrArg (fun δ ↦ c δ) FreeGroup.lift_apply_of)))
  have hx₀ := hx.trans
    (congrArg (fun p : T ⟶ .of k k ↦ (algSpec (CommRingCat.of k)).map p.op) hc₀.symm)
  exact isClosed_orbit_iff_of_surjective φ hφ ν (E.ofIso F.symm) e
    (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs) (fun _ ↦ rfl)
    (fun δ ↦ c.comap_apply (FreeGroup.lift s) δ) hx₀ hy

end TauCeti.crossedCocycleFunctor
