/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Colimit
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# The gauge coaction on the coordinate ring of crossed cocycles

Let `G = Spec H` be an affine group over a commutative ring `k`, let a group `Q` act on `G`, and let
`η : Δ →* Q` be a homomorphism. Suppose that the functor of crossed cocycles of `Δ` with values in
`G` is represented by an affine scheme `Spec A`. The group `G` acts on this scheme by gauge
transformations. This file constructs the coaction `A → A ⊗[k] H` of this action, and it proves that
the coinvariants of `A` are the natural functions on crossed cocycles that are invariant under gauge
transformations. So the affine quotient of the scheme of crossed cocycles is the spectrum of the
algebra `cocycleInvariants` which the excursion algebra uses.

The gauge action is a left action. The right action which gives the coaction is
`c · g = g⁻¹ • c`.

The coaction comes from a general construction: an action of the points of `H` on a functor that is
corepresented by `A` makes `A` a comodule algebra.

## Main definitions

* `TauCeti.ComoduleAlgebra.NaturalAction.ofCorepresentableBy`: the natural action of `Spec H` on
  `Spec A` that an action on a corepresentable functor gives.
* `TauCeti.InvariantWordAlgebra.gaugeAction`: the gauge action on the coordinate ring of the crossed
  cocycles. Its comodule algebra is `(gaugeAction …).toComoduleAlgebra`.
* `TauCeti.InvariantWordAlgebra.cocycleInvariantsEquiv`: the algebra of the gauge invariant
  functions is isomorphic to the algebra of the coinvariants.

## Main results

* `TauCeti.InvariantWordAlgebra.gaugeAction_act_homEquiv_symm`: the action on points is
  `c · g = g⁻¹ • c`.
* `TauCeti.InvariantWordAlgebra.gaugeAction_coactAlgHom_of_homEquiv_symm_eq_id`: the coaction
  classifies the gauge transform of the universal crossed cocycle by the inverse of the universal
  point.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
* G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, Section 3.
-/

public section

open CategoryTheory WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u v w

namespace TauCeti

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

noncomputable section

namespace ComoduleAlgebra.NaturalAction

variable {F : CommAlgCat.{u} k ⥤ Type w} {A : CommAlgCat.{u} k} (e : F.CorepresentableBy A)
  (act : ∀ S : CommAlgCat.{u} k, F.obj S → WithConv (H →ₐ[k] S) → F.obj S)
  (act_one : ∀ S x, act S x 1 = x)
  (act_mul : ∀ S x g h, act S x (g * h) = act S (act S x g) h)
  (map_act : ∀ {S T : CommAlgCat.{u} k} (a : S ⟶ T) (x : F.obj S) (g : WithConv (H →ₐ[k] S)),
    F.map a (act S x g) = act T (F.map a x) (AlgHom.mapValue a.hom g))

include map_act in
/-- The action on homomorphisms out of `A` is compatible with the change of the algebra. -/
private theorem comp_symm_act {S T : CommAlgCat.{u} k} (a : S ⟶ T) (p : A ⟶ S)
    (g : WithConv (H →ₐ[k] S)) :
    e.homEquiv.symm (act S (e.homEquiv p) g) ≫ a =
      e.homEquiv.symm (act T (e.homEquiv (p ≫ a)) (AlgHom.mapValue a.hom g)) := by
  rw [e.homEquiv_symm_comp, map_act, e.homEquiv_comp]

include map_act in
/-- `comp_symm_act` on the side of the functor, with the composite point and the image of the group
point as variables. -/
private theorem homEquiv_comp_symm_act {S T : CommAlgCat.{u} k} (a : S ⟶ T) (p : A ⟶ S) (q : A ⟶ T)
    (hq : p ≫ a = q) (g : WithConv (H →ₐ[k] S)) (h : WithConv (H →ₐ[k] T))
    (hh : AlgHom.mapValue a.hom g = h) :
    e.homEquiv (e.homEquiv.symm (act S (e.homEquiv p) g) ≫ a) = act T (e.homEquiv q) h := by
  subst hq hh
  rw [comp_symm_act e act map_act, Equiv.apply_symm_apply]

/-- Let `F` be a functor on commutative `k`-algebras that is corepresented by `A`. A right action of
the points of `H` on `F`, natural in the algebra, is a natural action of `Spec H` on `Spec A`. -/
def ofCorepresentableBy : NaturalAction k H A where
  act {S} _ _ p g :=
    -- A commutative semiring that is an algebra over a ring is a ring.
    letI := (algebraMap k S).commSemiringToCommRing
    (e.homEquiv.symm (act (.of k S) (e.homEquiv (CommAlgCat.ofHom p)) g)).hom
  act_one {S} _ _ p := by
    let := (algebraMap k S).commSemiringToCommRing
    simp [act_one]
  act_mul {S} _ _ p g h := by
    let := (algebraMap k S).commSemiringToCommRing
    simp [act_mul]
  comp_act {S T} _ _ _ _ a p g := by
    let := (algebraMap k S).commSemiringToCommRing
    let := (algebraMap k T).commSemiringToCommRing
    exact congrArg CommAlgCat.Hom.hom
      (comp_symm_act e act map_act (CommAlgCat.ofHom a) (CommAlgCat.ofHom p) g)

/-- The point of `F` that corresponds to `p · g` is the point of `p`, moved by `g`. -/
theorem homEquiv_ofCorepresentableBy_act {S : CommAlgCat.{u} k} (p : A ⟶ S)
    (g : WithConv (H →ₐ[k] S)) :
    e.homEquiv (CommAlgCat.ofHom
      ((ofCorepresentableBy e act act_one act_mul map_act).act p.hom g)) =
      act S (e.homEquiv p) g := by
  -- The definition uses the ring structure on `S` that comes from `k`. The identity map to the
  -- given ring structure is a homomorphism of algebras, because the two agree on the semiring.
  let R : CommRing S := (algebraMap k S).commSemiringToCommRing
  exact homEquiv_comp_symm_act e act map_act
    (@CommAlgCat.ofHom k _ S S R _ S.commRing _ (AlgHom.id k S))
    (@CommAlgCat.ofHom k _ A S A.commRing _ R _ p.hom) p
    (CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)) g g
    ((AlgHom.mapValue_apply _ _).trans (congrArg toConv (AlgHom.ext fun _ ↦ rfl)))

end ComoduleAlgebra.NaturalAction

namespace InvariantWordAlgebra

open ComoduleAlgebra

variable {Q : Type v} [Monoid Q] (N : CommAlgCat.{u} k ⥤ GrpCat.{u})
  (φ : ∀ R, Q →* MulAut (N.obj R))
  (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n))
  (ν : HopfAlgebra.pointsFunctor (R := k) (H := H) ≅ N)
  {Δ : Type w} [Monoid Δ] (η : Δ →* Q) {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
    fun _ _ a δ n ↦ hφ a (η δ) n).CorepresentableBy A)

private theorem inv_map_one_smul {M G X : Type*} [Monoid M] [Group G] [MulAction G X] (f : M →* G)
    (x : X) : (f 1)⁻¹ • x = x := by
  rw [map_one, inv_one, one_smul]

private theorem inv_map_mul_smul {M G X : Type*} [Monoid M] [Group G] [MulAction G X] (f : M →* G)
    (a b : M) (x : X) : (f (a * b))⁻¹ • x = (f b)⁻¹ • (f a)⁻¹ • x := by
  rw [map_mul, mul_inv_rev, mul_smul]

/-- The gauge transform by the inverse of a point is natural in the algebra. -/
private theorem map_inv_smul {S T : CommAlgCat.{u} k} (a : S ⟶ T)
    (c : CrossedCocycle ((φ S).comp η)) (g : WithConv (H →ₐ[k] S)) :
    (((ν.hom.app S).hom g)⁻¹ • c).map (α' := (φ T).comp η) (N.map a).hom
        (fun δ n ↦ hφ a (η δ) n) =
      ((ν.hom.app T).hom (AlgHom.mapValue a.hom g))⁻¹ •
        c.map (α' := (φ T).comp η) (N.map a).hom fun δ n ↦ hφ a (η δ) n := by
  have h : (N.map a).hom (((ν.hom.app S).hom g)⁻¹) =
      ((ν.hom.app T).hom (AlgHom.mapValue a.hom g))⁻¹ :=
    (map_inv (N.map a).hom _).trans
      (congrArg (fun n : N.obj T ↦ n⁻¹) (NatTrans.naturality_apply ν.hom a g).symm)
  exact (CrossedCocycle.map_smul (α' := (φ T).comp η) (N.map a).hom (fun δ n ↦ hφ a (η δ) n)
    _ c).trans (congrArg (· • c.map (α' := (φ T).comp η) (N.map a).hom fun δ n ↦ hφ a (η δ) n) h)

/-- **The gauge action on the scheme of crossed cocycles.** Let `N` be the group functor of points
of `Spec H`, and let `Spec A` represent the crossed cocycles with values in `N`. A point `g` moves
the crossed cocycle `c` to `g⁻¹ • c`. -/
def gaugeAction : NaturalAction k H A :=
  .ofCorepresentableBy e
    (fun S (c : CrossedCocycle ((φ S).comp η)) g ↦ ((ν.hom.app S).hom g)⁻¹ • c)
    (fun S (c : CrossedCocycle ((φ S).comp η)) ↦ inv_map_one_smul (ν.hom.app S).hom c)
    (fun S (c : CrossedCocycle ((φ S).comp η)) g h ↦
      inv_map_mul_smul (ν.hom.app S).hom g h c)
    fun {_ _} a c g ↦ map_inv_smul N φ hφ ν η a c g

/-- The crossed cocycle of the point `p · g` is the gauge transform of the crossed cocycle of `p`.
The `id` only gives the value of the functor its type of crossed cocycles. -/
private theorem homEquiv_gaugeAction_act {S : CommAlgCat.{u} k} (p : A ⟶ S)
    (g : WithConv (H →ₐ[k] S)) :
    e.homEquiv (CommAlgCat.ofHom ((gaugeAction N φ hφ ν η e).act p.hom g)) =
      ((ν.hom.app S).hom g)⁻¹ • id (α := CrossedCocycle ((φ S).comp η)) (e.homEquiv p) :=
  NaturalAction.homEquiv_ofCorepresentableBy_act e _ _ _
    (fun {_ _} a c g ↦ map_inv_smul N φ hφ ν η a c g) p g

/-- A point `g` of `Spec H` moves the point of `Spec A` of a crossed cocycle `c` to the point of
`g⁻¹ • c`. -/
theorem gaugeAction_act_homEquiv_symm {S : CommAlgCat.{u} k} (c : CrossedCocycle ((φ S).comp η))
    (g : WithConv (H →ₐ[k] S)) :
    (gaugeAction N φ hφ ν η e).act ((e.homEquiv (Y := S)).symm c).hom g =
      ((e.homEquiv (Y := S)).symm (((ν.hom.app S).hom g)⁻¹ • c)).hom :=
  congrArg CommAlgCat.Hom.hom <| (Equiv.eq_symm_apply (e.homEquiv (Y := S))).2 <|
    (homEquiv_gaugeAction_act N φ hφ ν η e _ g).trans <|
      congrArg (fun d : CrossedCocycle ((φ S).comp η) ↦ ((ν.hom.app S).hom g)⁻¹ • d)
        ((e.homEquiv (Y := S)).apply_symm_apply c)

/-- Let `c` be the universal crossed cocycle, whose point is the identity of `A`. The coaction is
the point of `Spec A` with values in `A ⊗[k] H` of the crossed cocycle `g⁻¹ • c`, where `g` is the
universal point of `Spec H`. -/
theorem gaugeAction_coactAlgHom_of_homEquiv_symm_eq_id {c : CrossedCocycle ((φ A).comp η)}
    (hc : (e.homEquiv (Y := A)).symm c = 𝟙 A) :
    (gaugeAction N φ hφ ν η e).coactAlgHom =
      ((e.homEquiv (Y := .of k (A ⊗[k] H))).symm
        (((ν.hom.app (.of k (A ⊗[k] H))).hom (toConv includeRight))⁻¹ •
          c.map (N.map (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H))).hom
            fun δ n ↦ hφ _ (η δ) n)).hom := by
  have h := e.homEquiv_symm_comp c (CommAlgCat.ofHom (includeLeft : A →ₐ[k] A ⊗[k] H))
  rw [hc, Category.id_comp] at h
  rw [NaturalAction.coactAlgHom_def]
  exact (congrArg (fun p : A ⟶ .of k (A ⊗[k] H) ↦
    (gaugeAction N φ hφ ν η e).act p.hom (toConv includeRight)) h).trans
      (gaugeAction_act_homEquiv_symm N φ hφ ν η e _ _)

/-- **Gauge invariant functions are coinvariants.** If `Spec A` represents the crossed cocycles,
then the algebra of the gauge invariant natural functions on crossed cocycles is isomorphic to the
algebra of the coinvariants of `A` for the gauge coaction. A function goes to its value at the
universal crossed cocycle. -/
def cocycleInvariantsEquiv :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    cocycleInvariants N φ hφ η ≃ₐ[k] coinvariants k H A :=
  letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
  { toFun F := ⟨F.val A (e.homEquiv (𝟙 A)), by
      obtain ⟨hn, hi⟩ := mem_cocycleInvariants.1 F.property
      let T : CommAlgCat.{u} k := .of k (A ⊗[k] H)
      have key (p : A ⟶ T) : p.hom (F.val A (e.homEquiv (𝟙 A))) = F.val T (e.homEquiv p) :=
        (hn p _).trans (congrArg (F.val T) (e.homEquiv_eq p).symm)
      have hc : e.homEquiv (CommAlgCat.ofHom (gaugeAction N φ hφ ν η e).coactAlgHom : A ⟶ T) =
          ((ν.hom.app T).hom (toConv includeRight))⁻¹ • id (α := CrossedCocycle ((φ T).comp η))
            (e.homEquiv (CommAlgCat.ofHom includeLeft)) := by
        rw [NaturalAction.coactAlgHom_def]
        exact homEquiv_gaugeAction_act N φ hφ ν η e (S := T) (CommAlgCat.ofHom includeLeft)
          (toConv includeRight)
      rw [mem_coinvariants]
      exact (NaturalAction.coact_toComoduleAlgebra (gaugeAction N φ hφ ν η e) _).trans <|
        (key (CommAlgCat.ofHom (gaugeAction N φ hφ ν η e).coactAlgHom)).trans <|
          (congrArg (F.val T) hc).trans <|
            (hi T _ _).trans (key (CommAlgCat.ofHom includeLeft)).symm⟩
    invFun a := ⟨fun R c ↦ (e.homEquiv.symm c).hom a.val, mem_cocycleInvariants.2 ⟨
      fun {R S} f c ↦ congrArg (fun p : A ⟶ S ↦ p.hom a.val) (e.homEquiv_symm_comp c f),
      fun R g c ↦ by
        obtain ⟨p, rfl⟩ := e.homEquiv.surjective c
        let g' : WithConv (H →ₐ[k] R) := (ν.inv.app R).hom g⁻¹
        have hg : ((ν.hom.app R).hom g')⁻¹ = g :=
          (congrArg (fun n : N.obj R ↦ n⁻¹)
            (ConcreteCategory.congr_hom (ν.inv_hom_id_app R) g⁻¹)).trans (inv_inv g)
        have h := (homEquiv_gaugeAction_act N φ hφ ν η e p g').trans
          (congrArg (fun n : N.obj R ↦ n • id (α := CrossedCocycle ((φ R).comp η))
            (e.homEquiv p)) hg)
        have hp := (AlgHom.congr_fun
          (NaturalAction.pointAct_toComoduleAlgebra (gaugeAction N φ hφ ν η e) p.hom g')
            a.val).symm.trans (pointAct_apply_of_mem_coinvariants a.property p.hom g')
        exact (congrArg (fun q : A ⟶ R ↦ q.hom a.val) (e.homEquiv.symm_apply_eq.2 h.symm)).trans
          (hp.trans (congrArg (fun q : A ⟶ R ↦ q.hom a.val)
            (e.homEquiv.symm_apply_apply p)).symm)⟩⟩
    left_inv F := Subtype.ext <| funext fun R ↦ funext fun c ↦ by
      obtain ⟨p, rfl⟩ := e.homEquiv.surjective c
      refine (congrArg (fun q : A ⟶ R ↦ q.hom _) (e.homEquiv.symm_apply_apply p)).trans ?_
      exact ((mem_cocycleInvariants.1 F.property).1 p _).trans
        (congrArg (F.val R) (e.homEquiv_eq p).symm)
    right_inv a := Subtype.ext <|
      congrArg (fun q : A ⟶ A ↦ q.hom a.val) (e.homEquiv.symm_apply_apply (𝟙 A))
    map_mul' _ _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

/-- The coinvariant of a gauge invariant function is its value at the universal crossed cocycle. -/
@[simp]
theorem coe_cocycleInvariantsEquiv_apply (F : cocycleInvariants N φ hφ η) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    (cocycleInvariantsEquiv N φ hφ ν η e F : A) = F.val A (e.homEquiv (𝟙 A)) :=
  (rfl)

/-- The function of a coinvariant `a` at the crossed cocycle `c` is the value of `a` at the point of
`Spec A` that corresponds to `c`. -/
@[simp]
theorem cocycleInvariantsEquiv_symm_apply (R : CommAlgCat.{u} k)
    (c : CrossedCocycle ((φ R).comp η)) :
    letI := (gaugeAction N φ hφ ν η e).toComoduleAlgebra
    ∀ a : coinvariants k H A, ((cocycleInvariantsEquiv N φ hφ ν η e).symm a).val R c =
      (e.homEquiv.symm c).hom a :=
  fun _ ↦ (rfl)

end InvariantWordAlgebra

end

end TauCeti
