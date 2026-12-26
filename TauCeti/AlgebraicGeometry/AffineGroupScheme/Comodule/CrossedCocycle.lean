/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Coaction
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.GroupTheory.CrossedCocycle.Restriction.CoordinateRing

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

## Main results

* `TauCeti.crossedCocycleFunctor.isClosed_orbit_iff_of_surjective`: restriction along a surjective
  homomorphism preserves and reflects closed orbits.
* `TauCeti.crossedCocycleFunctor.isClosed_orbit_tuple_iff`: the comparison with the tuple of the
  values at generators.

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

variable {k H : Type u} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] {Q : Type v} [Monoid Q]
  (N : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (hN : ∀ ⦃S T : CommAlgCat.{u} k⦄ (g : S ⟶ T),
    Function.Injective g.hom → Function.Injective (N.map g))
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
    N.map f (φ R q n) = φ T q (N.map f n))
  (ν : HopfAlgebra.pointsFunctor.{u, u, u} (R := k) (H := H) ⟶ N)

/-- If the tuples of points of `N` with a nonempty index type are representable, then `N`
preserves injective maps. -/
private theorem map_injective_of_corepresentableBy_pi {k : Type u} [CommRing k]
    (N : CommAlgCat.{u} k ⥤ GrpCat.{u}) {I : Type w} {T : CommAlgCat.{u} k}
    (E : (FunctorToTypes.pi fun _ : I ↦ N ⋙ forget _root_.GrpCat).CorepresentableBy T)
    (i : I) ⦃S S' : CommAlgCat.{u} k⦄ (g : S ⟶ S') (hg : Function.Injective g.hom) :
    Function.Injective (N.map g) := fun a b hab ↦ by
  -- Compare the constant tuples.
  have h : (E.homEquiv (Y := S)).symm (fun _ ↦ a) ≫ g =
      (E.homEquiv (Y := S)).symm (fun _ ↦ b) ≫ g := by
    refine E.homEquiv.injective <| (E.homEquiv_comp g _).trans <|
      (congrArg _ (E.homEquiv.apply_symm_apply _)).trans ?_
    refine Eq.trans ?_ ((E.homEquiv_comp g _).trans
      (congrArg _ (E.homEquiv.apply_symm_apply _))).symm
    exact funext fun _ ↦ hab
  have hpq : (E.homEquiv (Y := S)).symm (fun _ ↦ a) = (E.homEquiv (Y := S)).symm fun _ ↦ b :=
    CommAlgCat.hom_ext <| AlgHom.ext fun y ↦ hg (congrArg (fun q : T ⟶ S' ↦ q.hom y) h)
  exact congrFun ((E.homEquiv (Y := S)).symm.injective hpq) i

/-- If `Γ` is trivial and has a crossed cocycle with values in the `k`-points, then every
homomorphism into the coordinate ring of the crossed cocycles of `Γ` is surjective. -/
private theorem surjective_of_forall_eq_one {k : Type u} [CommRing k]
    (N : CommAlgCat.{u} k ⥤ GrpCat.{u}) {Γ : Type w} [Monoid Γ]
    (α : ∀ R, Γ →* MulAut (N.obj R))
    (hα : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) (γ : Γ) (n : N.obj R),
      N.map f (α R γ n) = α S γ (N.map f n))
    {A T : CommAlgCat.{u} k} (e : (crossedCocycleFunctor N α hα).CorepresentableBy A)
    (hΓ : ∀ γ : Γ, γ = 1) (c : CrossedCocycle (α (.of k k))) (t : T ⟶ A) :
    Function.Surjective t.hom := fun x ↦ by
  -- The structure map of `A` is surjective.
  let ε : A ⟶ .of k k := (e.homEquiv (Y := .of k k)).symm c
  have hε : ε ≫ CommAlgCat.ofHom (Algebra.ofId k A) = 𝟙 A :=
    e.homEquiv.injective <| CrossedCocycle.ext fun γ ↦ by
      rw [hΓ γ]
      exact (CrossedCocycle.apply_one _).trans (CrossedCocycle.apply_one _).symm
  exact ⟨algebraMap k T (ε.hom x), (t.hom.commutes _).trans
    (congrArg (fun q : A ⟶ A ↦ q.hom x) hε)⟩

/-- The comparison of closed orbits, for a homomorphism `t` of coordinate rings that classifies
the restriction along `f` and is surjective. -/
private theorem isClosed_orbit_iff_of_classifies {Δ : Type w} [Monoid Δ] {Δ' : Type w'}
    [Monoid Δ'] {θ' : Δ' →* Q} (f : Δ →* Δ') {A A' : CommAlgCat.{u} k}
    (e : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp (θ'.comp f))
        fun _ _ g δ n ↦ hφ g (θ'.comp f δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor N
      (fun R ↦ (φ R).comp θ') fun _ _ g δ n ↦ hφ g (θ' δ) n).CorepresentableBy A')
    {t : A ⟶ A'}
    (ht : ∀ δ, DFunLike.coe (F := CrossedCocycle ((φ A').comp (θ'.comp f))) (e.homEquiv t) δ =
      DFunLike.coe (F := CrossedCocycle ((φ A').comp θ')) (e'.homEquiv (𝟙 A')) (f δ))
    (ht' : Function.Surjective t.hom)
    {c : CrossedCocycle ((φ (.of k k)).comp (θ'.comp f))}
    {c' : CrossedCocycle ((φ (.of k k)).comp θ')}
    (hc : ∀ δ, c δ = c' (f δ))
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    {x' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A']}
    (hx : toUnit 𝐗[k, k] ≫ x =
      (algSpec (CommRingCat.of k)).map ((e.homEquiv (Y := .of k k)).symm c).op)
    (hx' : toUnit 𝐗[k, k] ≫ x' =
      (algSpec (CommRingCat.of k)).map ((e'.homEquiv (Y := .of k k)).symm c').op) :
    letI := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
    letI := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
    IsClosed (SchemeAction.orbit 𝐆[k, H] x) ↔ IsClosed (SchemeAction.orbit 𝐆[k, H] x') := by
  have h (δ : Δ) : θ' (f δ) = θ'.comp f δ := rfl
  let := (gaugeAction _ φ hφ ν (θ'.comp f) e).toComoduleAlgebra
  let := (gaugeAction _ φ hφ ν θ' e').toComoduleAlgebra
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
            (gaugeAction _ φ hφ ν (θ'.comp f) e))).symm
  have : IsClosedImmersion m.left := by
    -- `t` is `CommAlgCat.ofHom t.hom` up to eta.
    rw [show m.left = Spec.map (CommRingCat.ofHom (t.hom : A →+* A')) from
      algSpec_map_left_ofAlgHom k t.hom]
    exact IsClosedImmersion.spec_of_surjective _ ht'
  rw [← hxm]
  exact SchemeAction.isClosed_orbit_comp_iff 𝐆[k, H] x' m m.left.isClosedEmbedding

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
  -- `t` classifies the restriction of the universal crossed cocycle `d` of `Δ'`.
  let d : CrossedCocycle ((φ A').comp θ') := e'.homEquiv (𝟙 A')
  let d₀ : CrossedCocycle ((φ A').comp (θ'.comp f)) := d.comap f
  let t : A ⟶ A' := (e.homEquiv (Y := A')).symm d₀
  have ht (δ : Δ) : DFunLike.coe (F := CrossedCocycle ((φ A').comp (θ'.comp f))) (e.homEquiv t) δ =
      DFunLike.coe (F := CrossedCocycle ((φ A').comp θ')) (e'.homEquiv (𝟙 A')) (f δ) :=
    (congrArg (fun c : CrossedCocycle ((φ A').comp (θ'.comp f)) ↦ c δ)
      ((e.homEquiv (Y := A')).apply_symm_apply d₀)).trans (d.comap_apply f δ)
  exact isClosed_orbit_iff_of_classifies N φ hφ ν f e e' ht
    (surjective_of_homEquiv_apply_eq _ _ _ _ _ e e' ht hN hf) hc hx hx'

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
  -- `t` classifies the restriction of the universal crossed cocycle `d` of `Γ`.
  let d : CrossedCocycle ((φ A).comp θ) := e.homEquiv (𝟙 A)
  let d₀ : CrossedCocycle ((φ A).comp (θ.comp (FreeGroup.lift s))) := d.comap (FreeGroup.lift s)
  let t : T ⟶ A := ((E.ofIso F.symm).homEquiv (Y := A)).symm d₀
  have ht (δ : FreeGroup I) :
      DFunLike.coe (F := CrossedCocycle ((φ A).comp (θ.comp (FreeGroup.lift s))))
          ((E.ofIso F.symm).homEquiv t) δ =
        DFunLike.coe (F := CrossedCocycle ((φ A).comp θ)) (e.homEquiv (𝟙 A))
          (FreeGroup.lift s δ) :=
    (congrArg (fun c : CrossedCocycle ((φ A).comp (θ.comp (FreeGroup.lift s))) ↦ c δ)
      (((E.ofIso F.symm).homEquiv (Y := A)).apply_symm_apply d₀)).trans
        (d.comap_apply (FreeGroup.lift s) δ)
  have ht' : Function.Surjective t.hom := by
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · -- `Γ` is trivial, so the structure map of `A` is surjective.
      have hΓ (γ : Γ) : γ = 1 := by
        have hγ : γ ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top γ
        rwa [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hγ
      exact surjective_of_forall_eq_one N _ _ e hΓ c t
    · -- The constant tuples show that `N` preserves injective maps.
      exact surjective_of_homEquiv_apply_eq _ _ _ _ _ (E.ofIso F.symm) e ht
        (map_injective_of_corepresentableBy_pi N E i)
        (FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs)
  exact isClosed_orbit_iff_of_classifies N φ hφ ν (FreeGroup.lift s) (E.ofIso F.symm) e ht ht'
    (fun δ ↦ c.comap_apply (FreeGroup.lift s) δ) hx₀ hy

end TauCeti.crossedCocycleFunctor
