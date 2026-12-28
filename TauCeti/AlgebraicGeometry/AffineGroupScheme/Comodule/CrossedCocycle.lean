/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Coaction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Extremal
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.CategoryTheory.Yoneda.Cofan
import TauCeti.GroupTheory.CrossedCocycle.FinitePresentation
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Closed gauge orbits of crossed cocycles and of tuples

Let a monoid `Q` act on a group functor `N` on commutative algebras over a commutative ring `k`
that preserves injective maps, for example the points of an affine group `Spec K`.
Let `Spec H` be an affine group with a homomorphism `ν` to `N`. The main case is `H = K` and `ν`
the identity. For a homomorphism `θ : Δ →* Q`, the group `Spec H` acts by gauge
transformations on the scheme of the crossed cocycles of `Δ` with values in `N`.

Let `f : Δ →* Δ'` be a surjective homomorphism over `Q`. The restriction along `f` is an equivariant
closed immersion of the scheme for `Δ'` into the scheme for `Δ`. So the orbit of a crossed cocycle
of `Δ'` is closed exactly when the orbit of its restriction is closed.

If `Δ'` is a group with generators `s i`, then we take for `Δ` the free group on the index type.
Its crossed cocycles are the tuples of points of `N`. The action of the scheme `Spec H` moves a
tuple `x` by `g` to the tuple `ν g * x i * (θ (s i) • ν g)⁻¹`, where `•` is the action `φ`. It comes
from the right action `x i ↦ (ν g)⁻¹ * x i * (θ (s i) • ν g)` of the coaction, composed with
`g ↦ g⁻¹`.
So the orbit of a crossed cocycle `c` is closed exactly when the orbit of
the tuple of the values `c (s i)` is closed. The orbits are the geometric orbits
`TauCeti.SchemeAction.orbit`. No finiteness condition is necessary. The comparison with tuples
does not ask that `N` preserves injective maps: if there is a generator, the representability of the
tuples gives this property.

The property `HasClosedGaugeOrbit` says that the orbit of a crossed cocycle is closed, without the
choice of a representing scheme. The rational points of the scheme are the crossed cocycles with
values in `N(k)`, and the action of a rational point of `Spec H` is the gauge transformation by its
image in `N(k)`. Over an algebraically closed field this gives a criterion, if `Spec H` and both
representing schemes are of finite type: if the restriction of `c'` along `f` has a closed orbit,
and if each gauge transformation that fixes the restriction also fixes `c'`, then `c'` has a closed
orbit.

Let `N` be the functor of points of `Spec H`, with `H` of finite type over a Noetherian ring. Then
for each crossed cocycle `c` of a monoid `Γ` there is a tuple `δ` of elements of `Γ` such that a
gauge transformation that fixes the values of `c` at `δ` fixes `c`. The condition remains true if
the tuple becomes longer.

## Main definitions

* `TauCeti.crossedCocycleFunctor.HasClosedGaugeOrbit`: the gauge orbit of a crossed cocycle is
  closed.

## Main results

* `TauCeti.crossedCocycleFunctor.toUnit_comp_smul` and
  `TauCeti.crossedCocycleFunctor.smul_eq_iff_smul_eq`: the action on rational points is the gauge
  action on crossed cocycles.
* `TauCeti.crossedCocycleFunctor.isModHom_algSpec_map_comapHom`: restriction of crossed cocycles is
  equivariant.
* `TauCeti.crossedCocycleFunctor.isClosed_orbit_iff_of_surjective`: restriction along a surjective
  homomorphism preserves and reflects closed orbits.
* `TauCeti.crossedCocycleFunctor.isClosed_orbit_tuple_iff`: the comparison with the tuple of the
  values at generators.
* `TauCeti.crossedCocycleFunctor.hasClosedGaugeOrbit_iff`: `HasClosedGaugeOrbit` does not depend on
  the representing scheme.
* `TauCeti.crossedCocycleFunctor.HasClosedGaugeOrbit.of_forall_smul_eq`: the criterion with the
  stabilizer.
* `TauCeti.crossedCocycleFunctor.exists_fin_forall_smul_eq`: finitely many values of a crossed
  cocycle have the same stabilizer as the crossed cocycle.
* `TauCeti.crossedCocycleFunctor.exists_hasClosedGaugeOrbit_and_forall_smul_eq`: the existence of a
  tuple with the same stabilizer as the crossed cocycle and with a closed orbit.
* `TauCeti.crossedCocycleFunctor.HasClosedGaugeOrbit.comapOfEq_lift`: the extensions of such a tuple
  have closed orbits.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry WithConv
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

section CommRing

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] {Q : Type v} [Monoid Q]
  (N : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (hN : ∀ ⦃S T : CommAlgCat.{u} k⦄ (g : S ⟶ T),
    Function.Injective g.hom → Function.Injective (N.map g))
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := H) ⟶ N)

section Points

variable {Δ : Type w} [Monoid Δ] {θ : Δ →* Q} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor N
    (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)

/-- **The action on rational points is the gauge action.** Let the rational point `x` correspond to
the crossed cocycle `c`, and let the rational point `g` of `Spec H` correspond to `u : H →ₐ[k] k`.
Then the translate `g • x` corresponds to the gauge transform of `c` by `ν u`. -/
theorem toUnit_comp_smul {c : CrossedCocycle ((φ (.of k k)).comp θ)}
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : toUnit 𝐗[k, k] ≫ x =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op)
    {g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐆[k, H]} {u : H →ₐ[k] k}
    (hg : toUnit 𝐗[k, k] ≫ g = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom u).op) :
    letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
    toUnit 𝐗[k, k] ≫ (g • x) = (algSpec (CommRingCat.of k)).map
      ((e.homEquiv (Y := .of k k)).symm ((ν.app (.of k k)).hom (toConv u) • c)).op := by
  let := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
  have hi : toConv (u.comp (HopfAlgebra.antipodeAlgHom k H)) = (toConv u)⁻¹ :=
    WithConv.ext <| AlgHom.ext fun h ↦ (WithConv.algHom_inv_apply (toConv u) h).symm
  have hν : ((ν.app (.of k k)).hom (toConv u)⁻¹)⁻¹ = (ν.app (.of k k)).hom (toConv u) :=
    inv_eq_iff_eq_inv.2 (map_inv (ν.app (.of k k)).hom (toConv u))
  -- The left action evaluates the coaction at the inverse of `u`.
  have h : ((e.homEquiv (Y := .of k k)).symm c).hom.pointAct
      (toConv (u.comp (HopfAlgebra.antipodeAlgHom k H))) =
        ((e.homEquiv (Y := .of k k)).symm ((ν.app (.of k k)).hom (toConv u) • c)).hom := by
    rw [ComoduleAlgebra.NaturalAction.pointAct_toComoduleAlgebra, hi]
    exact (gaugeAction_act_homEquiv_symm N φ hφ ν θ e c (toConv u)⁻¹).trans
      (congrArg (fun n : N.obj (.of k k) ↦ ((e.homEquiv (Y := .of k k)).symm (n • c)).hom) hν)
  rw [AlgHom.pointAct_def] at h
  refine (ModObj.comp_smul _ _ _).trans ?_
  rw [hg, hx]
  exact (ComoduleAlgebra.specModObj_smul_map k H A k u
    ((e.homEquiv (Y := .of k k)).symm c).hom).trans
      (congrArg (fun p : A →ₐ[k] k ↦ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom p).op) h)

/-- Let the rational points `x`, `x'` and `g` correspond to the crossed cocycles `c`, `c'` and to
`u : H →ₐ[k] k`. Then `g` moves `x` to `x'` if and only if `ν u` moves `c` to `c'`. -/
theorem smul_eq_iff_smul_eq {c c' : CrossedCocycle ((φ (.of k k)).comp θ)}
    {x x' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : toUnit 𝐗[k, k] ≫ x =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op)
    (hx' : toUnit 𝐗[k, k] ≫ x' =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c').op)
    {g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐆[k, H]} {u : H →ₐ[k] k}
    (hg : toUnit 𝐗[k, k] ≫ g = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom u).op) :
    letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
    g • x = x' ↔ (ν.app (.of k k)).hom (toConv u) • c = c' := by
  let := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
  have h := toUnit_comp_smul N φ hφ ν e hx hg
  constructor
  · rintro rfl
    refine (e.homEquiv (Y := .of k k)).symm.injective (Quiver.Hom.op_inj ?_)
    exact (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective (h.symm.trans hx')
  · rintro rfl
    exact (existsUnique_toUnit_comp_eq_algSpec_map k _).unique h hx'

end Points

section Restriction

variable {Δ : Type w} [Monoid Δ] {Δ' : Type w'} [Monoid Δ'] {θ' : Δ' →* Q} (f : Δ →* Δ')
  {A A' : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor N
    (fun R ↦ (φ R).comp (θ'.comp f))
      fun _ _ g δ n ↦ hφ g (θ'.comp f δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor N
    (fun R ↦ (φ R).comp θ') fun _ _ g δ n ↦ hφ g (θ' δ) n).CorepresentableBy A')

/-- The restriction of crossed cocycles along `f`, as a morphism of schemes, is equivariant for the
gauge actions. -/
theorem isModHom_algSpec_map_comapHom :
    letI := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
    letI := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
    IsModHom 𝐆[k, H] ((algSpec (CommRingCat.of k)).map (comapHom e e' f fun _ ↦ rfl).op :
      𝐗[k, A'] ⟶ 𝐗[k, A]) := by
  let := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
  let := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
  let t : A ⟶ A' := comapHom e e' f fun _ ↦ rfl
  exact (AlgHom.specModObj_isModHom_iff t.hom).mpr <|
    (congrArg (fun q ↦ q.comp t.hom) (ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra
      (gaugeAction _ φ hφ ν θ' e'))).trans <|
      (gaugeAction_coactAlgHom_comp _ φ hφ e e' (homEquiv_comapHom_apply e e' f _) ν
        fun _ ↦ rfl).trans <|
        (congrArg (fun q ↦ (Algebra.TensorProduct.map t.hom (AlgHom.id k H)).comp q)
          (ComoduleAlgebra.NaturalAction.coactAlgHom_toComoduleAlgebra
            (gaugeAction _ φ hφ ν (θ'.comp f) e))).symm

variable {f} {c : CrossedCocycle ((φ (.of k k)).comp (θ'.comp f))}
  {c' : CrossedCocycle ((φ (.of k k)).comp θ')} (hc : ∀ δ, c δ = c' (f δ))
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
  {x' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A']}
  (hx : toUnit 𝐗[k, k] ≫ x =
    (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op)
  (hx' : toUnit 𝐗[k, k] ≫ x' =
    (algSpec (CommRingCat.of k)).map ((e'.homEquiv (Y := .of k k)).symm c').op)

include hc hx hx'

/-- The restriction along `f`, as a morphism of schemes, sends the rational point of a crossed
cocycle to the rational point of its restriction. -/
theorem comp_algSpec_map_comapHom :
    x' ≫ (algSpec (CommRingCat.of k)).map (comapHom e e' f fun _ ↦ rfl).op = x :=
  comp_algSpec_map_eq_of_comp_eq k ((comapHom_comp_homEquiv_symm e e' f _ c').trans <|
    congrArg (e.homEquiv (Y := .of k k)).symm <| CrossedCocycle.ext fun δ ↦
      (c'.comapOfEq_apply f _ δ).trans (hc δ).symm) hx hx'

/-- The comparison of closed orbits, if the restriction along `f` is surjective as a homomorphism of
coordinate rings. -/
private theorem isClosed_orbit_iff_of_surjective_comapHom
    (hf : Function.Surjective (comapHom e e' f fun _ ↦ rfl).hom) :
    letI := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
    letI := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
    IsClosed (SchemeAction.orbit 𝐆[k, H] x) ↔ IsClosed (SchemeAction.orbit 𝐆[k, H] x') := by
  let := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
  let := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
  let t : A ⟶ A' := comapHom e e' f fun _ ↦ rfl
  let m : 𝐗[k, A'] ⟶ 𝐗[k, A] := (algSpec (CommRingCat.of k)).map t.op
  have : IsModHom 𝐆[k, H] m := isModHom_algSpec_map_comapHom N φ hφ ν f e e'
  have : IsClosedImmersion m.left := by
    -- `t` is `CommAlgCat.ofHom t.hom` up to eta.
    rw [show m.left = Spec.map (CommRingCat.ofHom (t.hom : A →+* A')) from
      algSpec_map_left_ofAlgHom k t.hom]
    exact IsClosedImmersion.spec_of_surjective _ hf
  rw [← comp_algSpec_map_comapHom N φ hφ e e' hc hx hx']
  exact SchemeAction.isClosed_orbit_comp_iff 𝐆[k, H] x' m m.left.isClosedEmbedding

end Restriction

include hN in
/-- **Closed orbits and restriction.** Let `f : Δ →* Δ'` be a surjective homomorphism over `Q`, and
let `c` be the restriction along `f` of a crossed cocycle `c'` of `Δ'`. Let `x` and `x'` be the
rational points of the schemes of crossed cocycles that correspond to `c` and `c'`. The gauge orbit
of `x` is closed if and only if the gauge orbit of `x'` is closed. -/
theorem isClosed_orbit_iff_of_surjective {Δ : Type w} [Monoid Δ] {Δ' : Type w'} [Monoid Δ']
    {θ : Δ →* Q} {θ' : Δ' →* Q} {A A' : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor N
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
  obtain rfl : θ'.comp f = θ := MonoidHom.ext h
  exact isClosed_orbit_iff_of_surjective_comapHom N φ hφ ν e e' hc hx hx'
    (surjective_of_homEquiv_apply_eq _ _ _ _ _ e e' (homEquiv_comapHom_apply e e' f _) hN hf)

/-- **Closed orbits of crossed cocycles and of tuples.** Let `s i` be generators of a group `Γ`, and
let `c` be a crossed cocycle of `Γ` with values in the rational points of `N`. Let `Spec T`
represent the tuples of points of `N`, with the gauge action of the crossed cocycles of the
free group. The gauge orbit of `c` is closed if and only if the orbit of the tuple of the values
`c (s i)` is closed. The action on tuples is given in coordinates by
`homEquiv_gaugeAction_act_apply`. -/
theorem isClosed_orbit_tuple_iff {I : Type w} {Γ : Type w'} [Group Γ] {θ : Γ →* Q} {s : I → Γ}
    (hs : Subgroup.closure (Set.range s) = ⊤) {A T : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    (E : (FunctorToTypes.pi fun _ : I ↦
      N ⋙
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
  let F := freeGroupIso N
    (fun R ↦ (φ R).comp (θ.comp (FreeGroup.lift s))) fun _ _ f δ n ↦
      hφ f (θ.comp (FreeGroup.lift s) δ) n
  have hc₀ : ((E.ofIso F.symm).homEquiv (Y := .of k k)).symm c₀ =
      (E.homEquiv (Y := .of k k)).symm fun i ↦ c (s i) := by
    exact (ofIso_freeGroupIso_symm_homEquiv_symm
      N
      (fun R ↦ (φ R).comp (θ.comp (FreeGroup.lift s)))
      (fun _ _ f δ n ↦ hφ f (θ.comp (FreeGroup.lift s) δ) n) E c₀).trans
        (congrArg (E.homEquiv (Y := .of k k)).symm (funext fun i ↦
          (c.comap_apply (FreeGroup.lift s) _).trans
            (congrArg (fun δ ↦ c δ) FreeGroup.lift_apply_of)))
  have hx₀ := hx.trans
    (congrArg (fun p : T ⟶ .of k k ↦ (algSpec (CommRingCat.of k)).map p.op) hc₀.symm)
  let t : T ⟶ A := comapHom (E.ofIso F.symm) e (FreeGroup.lift s) fun _ ↦ rfl
  have ht : Function.Surjective t.hom := by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · -- `Γ` is trivial, so the structure map of `A` is surjective.
      have : Subsingleton Γ := subsingleton_of_forall_eq 1 fun γ ↦ by
        have hγ : γ ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top γ
        rwa [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hγ
      intro a
      obtain ⟨r, hr⟩ := surjective_algebraMap_of_subsingleton N _ _ e a
      exact ⟨algebraMap k T r, (t.hom.commutes r).trans hr⟩
    · -- The constant tuples show that `N` preserves injective maps.
      exact surjective_of_homEquiv_apply_eq _ _ _ _ _ (E.ofIso F.symm) e
        (homEquiv_comapHom_apply (E.ofIso F.symm) e (FreeGroup.lift s) _)
        (fun _ _ g hg ↦
          have : Mono g := ConcreteCategory.mono_of_injective g hg
          E.map_injective_of_pi i g)
        (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs)
  exact isClosed_orbit_iff_of_surjective_comapHom N φ hφ ν (E.ofIso F.symm) e
    (fun δ ↦ c.comap_apply (FreeGroup.lift s) δ) hx₀ hy ht

/-! ### Closed gauge orbits -/

section HasClosedGaugeOrbit

variable {Δ : Type w} [Monoid Δ] {θ : Δ →* Q}

/-- **Closed gauge orbits.** A crossed cocycle `c` of `Δ` with values in the rational points of `N`
has a closed gauge orbit if the crossed cocycles of `Δ` are represented by an affine scheme, and the
orbit under `Spec H` of the rational point of `c` is closed in this scheme. This does not depend on
the representing scheme, by `hasClosedGaugeOrbit_iff`. -/
def HasClosedGaugeOrbit (c : CrossedCocycle ((φ (.of k k)).comp θ)) : Prop :=
  ∃ (A : CommAlgCat.{u} k) (e : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]),
    toUnit 𝐗[k, k] ≫ x =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op ∧
    letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
    IsClosed (SchemeAction.orbit 𝐆[k, H] x)

/-- A crossed cocycle of `Δ` has a closed gauge orbit if and only if there are an affine scheme that
represents the crossed cocycles of `Δ` and a rational point of the crossed cocycle in this scheme
whose orbit is closed. -/
theorem hasClosedGaugeOrbit_def {c : CrossedCocycle ((φ (.of k k)).comp θ)} :
    HasClosedGaugeOrbit N φ hφ ν c ↔
      ∃ (A : CommAlgCat.{u} k) (e : (crossedCocycleFunctor N
          (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
        (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]),
        toUnit 𝐗[k, k] ≫ x =
          (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op ∧
        letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
        IsClosed (SchemeAction.orbit 𝐆[k, H] x) :=
  Iff.rfl

/-- A crossed cocycle has a closed gauge orbit if and only if the orbit of its rational point is
closed, in any affine scheme that represents the crossed cocycles. -/
theorem hasClosedGaugeOrbit_iff {A : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    {c : CrossedCocycle ((φ (.of k k)).comp θ)}
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : toUnit 𝐗[k, k] ≫ x =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op) :
    HasClosedGaugeOrbit N φ hφ ν c ↔
      letI := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
      IsClosed (SchemeAction.orbit 𝐆[k, H] x) := by
  refine ⟨?_, fun h ↦ ⟨A, e, x, hx, h⟩⟩
  rintro ⟨A₀, e₀, x₀, hx₀, h⟩
  -- The restriction along the identity is an isomorphism of the two representing algebras.
  have hid : comapHom e e₀ (MonoidHom.id Δ) (fun _ ↦ rfl) ≫
      comapHom e₀ e (MonoidHom.id Δ) (fun _ ↦ rfl) = 𝟙 A :=
    (comapHom_comp_comapHom e e₀ (MonoidHom.id Δ) (fun _ ↦ rfl) e _ fun _ ↦ rfl).trans
      (comapHom_id e)
  have hsurj : Function.Surjective (comapHom e₀ e (MonoidHom.id Δ) fun _ ↦ rfl).hom := fun a ↦
    ⟨_, congrArg (fun p : A ⟶ A ↦ p.hom a) hid⟩
  exact (isClosed_orbit_iff_of_surjective_comapHom N φ hφ ν (f := MonoidHom.id Δ) e₀ e
    (fun _ ↦ rfl) hx₀ hx hsurj).1 h

/-- A gauge transformation that comes from a point of `Spec H` preserves and reflects closed gauge
orbits. -/
@[simp]
theorem hasClosedGaugeOrbit_smul_iff (u : WithConv (H →ₐ[k] k))
    {c : CrossedCocycle ((φ (.of k k)).comp θ)} :
    HasClosedGaugeOrbit N φ hφ ν ((ν.app (.of k k)).hom u • c) ↔
      HasClosedGaugeOrbit N φ hφ ν c := by
  have key (u : WithConv (H →ₐ[k] k)) {c : CrossedCocycle ((φ (.of k k)).comp θ)}
      (h : HasClosedGaugeOrbit N φ hφ ν c) :
      HasClosedGaugeOrbit N φ hφ ν ((ν.app (.of k k)).hom u • c) := by
    obtain ⟨(g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐆[k, H]), hg, -⟩ :=
      existsUnique_toUnit_comp_eq_algSpec_map k (CommAlgCat.ofHom u.ofConv)
    obtain ⟨A, e, x, hx, h⟩ := h
    let := (gaugeAction _ φ hφ ν θ e).toComoduleAlgebra
    refine (hasClosedGaugeOrbit_iff N φ hφ ν e (toUnit_comp_smul N φ hφ ν e hx hg)).2 ?_
    rwa [SchemeAction.orbit_smul]
  refine ⟨fun h ↦ ?_, key u⟩
  have hu : (ν.app (.of k k)).hom u⁻¹ • (ν.app (.of k k)).hom u • c = c :=
    (congrArg (fun n : N.obj (.of k k) ↦ n • (ν.app (.of k k)).hom u • c)
      (map_inv (ν.app (.of k k)).hom u)).trans (inv_smul_smul _ c)
  exact hu ▸ key u⁻¹ h

end HasClosedGaugeOrbit

end CommRing

section Field

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  (N : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := H) ⟶ N)

/-- **Closed gauge orbits and stabilizers.** Let `Spec H` be of finite type over an algebraically
closed field, and let the crossed cocycles of `Δ` and of `Δ'` be represented by affine schemes of
finite type. Let `c` be the restriction along `f : Δ →* Δ'` of a crossed cocycle `c'` of `Δ'`, and
let `c` have a closed gauge orbit. If each gauge transformation that fixes `c` also fixes `c'`, then
`c'` has a closed gauge orbit. -/
theorem HasClosedGaugeOrbit.of_forall_smul_eq {Δ : Type w} [Monoid Δ] {Δ' : Type w'} [Monoid Δ']
    {θ : Δ →* Q} {θ' : Δ' →* Q} {A A' : CommAlgCat.{u} k} [Algebra.FiniteType k A]
    [Algebra.FiniteType k A']
    (e : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ) fun _ _ f δ n ↦ hφ f (θ δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ') fun _ _ f δ n ↦ hφ f (θ' δ) n).CorepresentableBy A')
    {f : Δ →* Δ'} (hf : ∀ δ, θ' (f δ) = θ δ)
    {c : CrossedCocycle ((φ (.of k k)).comp θ)} {c' : CrossedCocycle ((φ (.of k k)).comp θ')}
    (hc : ∀ δ, c δ = c' (f δ)) (h : HasClosedGaugeOrbit N φ hφ ν c)
    (hstab : ∀ u : WithConv (H →ₐ[k] k), (ν.app (.of k k)).hom u • c = c →
      (ν.app (.of k k)).hom u • c' = c') :
    HasClosedGaugeOrbit N φ hφ ν c' := by
  obtain rfl : θ'.comp f = θ := MonoidHom.ext hf
  let := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
  let := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
  obtain ⟨x, hx, -⟩ :=
    existsUnique_toUnit_comp_eq_algSpec_map k ((e.homEquiv (Y := .of k k)).symm c)
  obtain ⟨x', hx', -⟩ :=
    existsUnique_toUnit_comp_eq_algSpec_map k ((e'.homEquiv (Y := .of k k)).symm c')
  let m : 𝐗[k, A'] ⟶ 𝐗[k, A] :=
    (algSpec (CommRingCat.of k)).map (comapHom e e' f fun _ ↦ rfl).op
  have : IsModHom 𝐆[k, H] m := isModHom_algSpec_map_comapHom N φ hφ ν f e e'
  have hm : x' ≫ m = x := comp_algSpec_map_comapHom N φ hφ e e' hc hx hx'
  rw [hasClosedGaugeOrbit_iff N φ hφ ν e' hx']
  refine SchemeAction.isClosed_orbit_of_forall_smul_eq 𝐆[k, H] m x' ?_ fun g hg ↦ ?_
  · rw [hm]
    exact (hasClosedGaugeOrbit_iff N φ hφ ν e hx).1 h
  · obtain ⟨u, hu⟩ := exists_toUnit_comp_eq_algSpec_map k g
    rw [hm, smul_eq_iff_smul_eq N φ hφ ν e hx hx hu] at hg
    exact (smul_eq_iff_smul_eq N φ hφ ν e' hx' hx' hu).2 (hstab _ hg)

end Field

section Tuples

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

section Noetherian

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}

include hφ in
/-- **Finitely many values have the stabilizer of the crossed cocycle.** Let `H` be of finite type
over a Noetherian ring `k`. There is a tuple `δ` of elements of `Γ` such that each gauge
transformation that fixes the values of `c` at `δ` fixes `c`. Here `Γ` can be any monoid. -/
theorem exists_fin_forall_smul_eq {Γ : Type w} [Monoid Γ] {q : Γ →* Q}
    (c : CrossedCocycle ((φ (.of k k)).comp q)) :
    ∃ (n : ℕ) (δ : Fin n → Γ), ∀ g : 𝐏[k, H].obj (.of k k),
      (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c := by
  classical
  -- The coordinates of a crossed cocycle `d` with values in the `R`-points.
  let F {R : CommAlgCat.{u} k} (d : CrossedCocycle ((φ R).comp q)) (x : Γ × H) : R :=
    WithConv.ofConv (A := H →ₐ[k] R) (d x.1) x.2
  -- The gauge transform `u • c'` of `c` by the universal point of `Spec H`.
  let j : CommAlgCat.of k k ⟶ .of k H := CommAlgCat.ofHom (Algebra.ofId k H)
  let u : 𝐏[k, H].obj (.of k H) := toConv (AlgHom.id k H)
  let c' : CrossedCocycle ((φ (.of k H)).comp q) :=
    c.map (𝐏[k, H].map j).hom fun γ n ↦ hφ j (q γ) n
  -- The values of its coordinates at a point `g` are the coordinates of `g • c`.
  have key (g : 𝐏[k, H].obj (.of k k)) (x : Γ × H) :
      WithConv.ofConv (A := H →ₐ[k] k) g (F (u • c') x) = F (g • c) x := by
    let p : CommAlgCat.of k H ⟶ .of k k := CommAlgCat.ofHom (WithConv.ofConv (A := H →ₐ[k] k) g)
    have hu : 𝐏[k, H].map p u = g :=
      (HopfAlgebra.mapPoints_toConv p (AlgHom.id k H)).trans (WithConv.ext (AlgHom.comp_id _))
    have hc : c'.map (𝐏[k, H].map p).hom (fun γ n ↦ hφ p (q γ) n) = c := by
      have hjp : j ≫ p = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
      refine CrossedCocycle.ext fun γ ↦ ?_
      simpa [c'] using congrArg (fun f ↦ (𝐏[k, H].map f).hom (c γ)) hjp
    have hp : (u • c').map (𝐏[k, H].map p).hom (fun γ n ↦ hφ p (q γ) n) = g • c :=
      (CrossedCocycle.map_smul _ _ u c').trans (congrArg₂ (· • ·) hu hc)
    refine .trans ?_ (congrArg (F · x) hp)
    exact congrArg (fun y ↦ WithConv.ofConv (A := H →ₐ[k] k) y x.2) <|
      (HopfAlgebra.mapPoints_apply p ((u • c') x.1)).symm.trans
        (CrossedCocycle.map_apply _ _ (u • c') x.1).symm
  obtain ⟨s, hs, h⟩ := Set.exists_finset_subset_forall_eqOn (R := k) (Set.range (F (u • c')))
  obtain ⟨t, rfl⟩ := Finset.subset_range_iff.1 hs
  refine ⟨t.card, fun i ↦ (t.equivFin.symm i).val.1, fun g hg ↦ CrossedCocycle.ext fun γ ↦ ?_⟩
  -- The points `g` and `1` agree on the coordinates in `t`, so they agree on all coordinates.
  have key₁ (x : Γ × H) :
      WithConv.ofConv (A := H →ₐ[k] k) (1 : 𝐏[k, H].obj (.of k k)) (F (u • c') x) = F c x :=
    (key 1 x).trans (congrArg (F · x) (one_smul _ c))
  refine WithConv.ext (AlgHom.ext fun a ↦ ?_)
  refine (key g (γ, a)).symm.trans <| (h _ _ (fun y hy ↦ ?_) ⟨(γ, a), rfl⟩).trans (key₁ (γ, a))
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  have hgx : (g • c) x.1 = c x.1 := by simpa using hg (t.equivFin ⟨x, hx⟩)
  exact (key g x).trans <|
    (congrArg (fun y ↦ WithConv.ofConv (A := H →ₐ[k] k) y x.2) hgx).trans (key₁ x).symm

/-- Let each tuple of elements of `Γ` be a part of a tuple `ε` such that `c ∘ ε` has a closed orbit.
Then there is a tuple `δ` such that `c ∘ δ` has a closed orbit and each gauge transformation that
fixes the values of `c` at `δ` fixes `c`. -/
theorem exists_hasClosedGaugeOrbit_and_forall_smul_eq {Γ : Type w} [Group Γ] {q : Γ →* Q}
    (c : CrossedCocycle ((φ (.of k k)).comp q))
    (hc : ∀ (n : ℕ) (δ : Fin n → Γ), ∃ (m : ℕ) (ε : Fin m → Γ) (t : Fin n → Fin m), ε ∘ t = δ ∧
      HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift ε))
        (c.comap (FreeGroup.lift ε))) :
    ∃ (n : ℕ) (δ : Fin n → Γ),
      HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
        (c.comap (FreeGroup.lift δ)) ∧
      ∀ g : 𝐏[k, H].obj (.of k k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c := by
  obtain ⟨n, δ, hδ⟩ := exists_fin_forall_smul_eq (hφ := hφ) c
  obtain ⟨m, ε, t, rfl, hε⟩ := hc n δ
  exact ⟨m, ε, hε, fun g hg ↦ hδ g fun i ↦ hg (t i)⟩

end Noetherian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Monoid Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}
  {Γ : Type w} [Group Γ] {q : Γ →* Q} {c : CrossedCocycle ((φ (.of k k)).comp q)}

/-- Let `δ` be a tuple of elements of `Γ` such that the tuple `c ∘ δ` has a closed orbit, and such
that each gauge transformation that fixes this tuple fixes `c`. If `δ` is a part of the tuple `ε`,
then `c ∘ ε` has a closed orbit. The homomorphism `θ` with the values `q (ε i)` is a variable, so
that two tuples `ε` with the same image in `Q` can be compared. -/
theorem HasClosedGaugeOrbit.comapOfEq_lift {m n : ℕ} {δ : Fin n → Γ}
    (hδ : HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
      (c.comap (FreeGroup.lift δ)))
    (hstab : ∀ g : 𝐏[k, H].obj (.of k k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c)
    {ε : Fin m → Γ} {t : Fin n → Fin m} (ht : ε ∘ t = δ) {θ : FreeGroup (Fin m) →* Q}
    (hθ : q.comp (FreeGroup.lift ε) = θ) :
    HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := θ)
      (c.comapOfEq (FreeGroup.lift ε) (by rw [MonoidHom.comp_assoc, hθ])) := by
  subst hθ ht
  obtain ⟨A, hA, ⟨e⟩⟩ := exists_finiteType_corepresentableBy
    (fun R ↦ (φ R).comp (q.comp (FreeGroup.lift (ε ∘ t)))) (fun _ _ f δ n ↦ hφ f _ n)
    (HopfAlgebra.pointsCorepresentableBy H)
  obtain ⟨A', hA', ⟨e'⟩⟩ := exists_finiteType_corepresentableBy
    (fun R ↦ (φ R).comp (q.comp (FreeGroup.lift ε))) (fun _ _ f δ n ↦ hφ f _ n)
    (HopfAlgebra.pointsCorepresentableBy H)
  refine hδ.of_forall_smul_eq _ _ _ _ e e' (f := FreeGroup.map t)
    (fun w ↦ congrArg q (FreeGroup.lift_map ε t w)) (fun w ↦ ?_)
    fun (g : 𝐏[k, H].obj (.of k k)) hg ↦ ?_
  · rw [CrossedCocycle.comapOfEq_apply, CrossedCocycle.comap_apply, FreeGroup.lift_map]
  · -- The component of `𝟙` at `k` is the identity by definition.
    have hg : g • c.comap (FreeGroup.lift (ε ∘ t)) = c.comap (FreeGroup.lift (ε ∘ t)) := hg
    rw [← CrossedCocycle.comap_smul, CrossedCocycle.comap_lift_eq_comap_lift_iff] at hg
    exact (CrossedCocycle.comapOfEq_smul c _ _ g).symm.trans (by rw [hstab g hg])

end Tuples

end TauCeti.crossedCocycleFunctor
