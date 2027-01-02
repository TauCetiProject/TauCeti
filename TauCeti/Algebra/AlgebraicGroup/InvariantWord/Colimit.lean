/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Functor
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.FreeGroup.MarkedTuple
import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.FreeGroup.Basis
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# The invariant word algebra as a colimit of invariant functions on crossed cocycles

Let `N` be a group functor on commutative `k`-algebras with an action of an abstract group `Q`, and
let `q : Γ →* Q` be a homomorphism of groups. For a homomorphism `η : Δ →* Q`, the crossed cocycles
of `Δ` with values in `N` form a functor on commutative `k`-algebras, and `N` acts on it by gauge
transformations. This file studies the algebra `cocycleInvariants N φ hφ η` of the natural functions
on this functor that are invariant under gauge transformations.

A marked tuple `X` in `Γ` is a homomorphism from a free group `F_n` to `Γ`, so it gives the algebra
of invariant functions for `F_n → Γ → Q`. These algebras form a diagram on the category of marked
tuples. The main result is that `InvariantWordAlgebra N φ hφ q`, which is defined by generators and
relations, is the colimit of this diagram. Fargues and Scholze define the excursion algebra as such
a colimit. Here a function on crossed cocycles is a function on points that is natural in the
coefficient algebra.

The key step is that an invariant function on the crossed cocycles of `F_n` is the restriction of an
invariant function on all `n`-tuples in `N ⋊ Q`: extend it by zero to the tuples with other
components in `Q`.

## Main definitions

* `TauCeti.InvariantWordAlgebra.cocycleInvariants`: the natural invariant functions on crossed
  cocycles.
* `TauCeti.InvariantWordAlgebra.evalUniversal`: the evaluation of invariant functions at the
  universal crossed cocycle, if the crossed cocycles are corepresentable.
* `TauCeti.InvariantWordAlgebra.cocycleInvariantsMap`: the pullback of invariant functions along
  the restriction of crossed cocycles to a homomorphism over `Q`.
* `TauCeti.InvariantWordAlgebra.cocycleInvariantsCongr`: the isomorphism of the algebras of
  invariant functions along an isomorphism over `Q`.
* `TauCeti.InvariantWordAlgebra.toCocycleInvariants`: the restriction of invariant functions on
  tuples to crossed cocycles of a free group.
* `TauCeti.InvariantWordAlgebra.ιCocycle`: the structure maps of the colimit.
* `TauCeti.InvariantWordAlgebra.descCocycle`: the map out of the colimit that a compatible family
  induces.
* `TauCeti.InvariantWordAlgebra.cocycleInvariantsFunctor` and
  `TauCeti.InvariantWordAlgebra.cocycleInvariantsCocone`: the diagram, and the cocone on its lift to
  the universe of the invariant word algebra.

## Main results

* `TauCeti.InvariantWordAlgebra.val_homEquiv` and
  `TauCeti.InvariantWordAlgebra.evalUniversal_injective`: an invariant function is determined by its
  value at the universal crossed cocycle, if the crossed cocycles are corepresentable.
* `TauCeti.InvariantWordAlgebra.evalUniversal_cocycleInvariantsMap`: the evaluation at the universal
  crossed cocycle is natural in `Δ`.
* `TauCeti.InvariantWordAlgebra.isTorsionFree_cocycleInvariants`: the invariant functions are
  torsion-free if a torsion-free algebra corepresents the crossed cocycles.
* `CategoryTheory.Functor.CorepresentableBy.exists_finset_forall_val_eq`: if an algebra of finite
  type over a Noetherian ring corepresents the crossed cocycles, then finitely many invariant
  functions decide the values of all.
* `TauCeti.InvariantWordAlgebra.toCocycleInvariants_surjective`: extension by zero.
* `TauCeti.InvariantWordAlgebra.ιCocycle_surjective`: the structure map at a surjection from a free
  group is surjective.
* `TauCeti.InvariantWordAlgebra.descCocycle_comp_ιCocycle` and
  `TauCeti.InvariantWordAlgebra.algHom_ext_ιCocycle`: the universal property, for algebras in every
  universe.
* `TauCeti.InvariantWordAlgebra.isColimitCocycleInvariantsCocone`: the cocone is a colimit.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Definition VIII.3.4 and Section VIII.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w a b

namespace TauCeti.InvariantWordAlgebra

noncomputable section

section Invariants

variable {k : Type u} [CommRing k] {Q : Type v} [Monoid Q]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))
variable {Δ Δ' Δ'' : Type*} [Monoid Δ] [Monoid Δ'] [Monoid Δ'']

/-- The algebra of the functions on crossed cocycles of `Δ` with values in `N`, for the action
through `η : Δ →* Q`, that are natural in the coefficient algebra and invariant under gauge
transformations by points of `N`. -/
def cocycleInvariants (η : Δ →* Q) :
    Subalgebra k (∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R) :=
  naturalInvariants (fun a c ↦ c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n)
    fun R (g : N.obj R) c ↦ g • c

variable {N φ hφ} in
/-- A function on crossed cocycles is in `cocycleInvariants` if it is natural in the algebra and
invariant under gauge transformations. -/
@[simp]
theorem mem_cocycleInvariants {η : Δ →* Q}
    {f : ∀ R : CommAlgCat.{a} k, CrossedCocycle ((φ R).comp η) → R} :
    f ∈ cocycleInvariants N φ hφ η ↔
      (∀ {R S : CommAlgCat.{a} k} (a : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)),
        a.hom (f R c) = f S (c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n)) ∧
      ∀ R (g : N.obj R) (c : CrossedCocycle ((φ R).comp η)), f R (g • c) = f R c :=
  mem_naturalInvariants

/-- If `A` corepresents the crossed cocycles, then an invariant function at the crossed cocycle
classified by `p : A ⟶ S` is the image under `p` of its value at the universal crossed cocycle. -/
theorem val_homEquiv (η : Δ →* Q) {A : CommAlgCat.{a} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
    (F : cocycleInvariants N φ hφ η) {S : CommAlgCat.{a} k} (p : A ⟶ S) :
    F.val S (e.homEquiv p) = p.hom (F.val A (e.homEquiv (𝟙 A))) :=
  (congrArg (F.val S) ((e.homEquiv_eq p).trans (crossedCocycleFunctor_map_eq_map _ _ _ p _))).trans
    ((mem_cocycleInvariants.1 F.property).1 p _).symm

/-- If `A` corepresents the crossed cocycles, then the evaluation of invariant functions at the
universal crossed cocycle is a homomorphism of algebras to `A`. -/
def evalUniversal (η : Δ →* Q) {A : CommAlgCat.{a} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A) : cocycleInvariants N φ hφ η →ₐ[k] A :=
  ((Pi.evalAlgHom k _ (e.homEquiv (𝟙 A))).comp (Pi.evalAlgHom k _ A)).comp
    (cocycleInvariants N φ hφ η).val

@[simp]
theorem evalUniversal_apply (η : Δ →* Q) {A : CommAlgCat.{a} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A) (F : cocycleInvariants N φ hφ η) :
    evalUniversal N φ hφ η e F = F.val A (e.homEquiv (𝟙 A)) :=
  (rfl)

/-- If `A` corepresents the crossed cocycles, then the evaluation of invariant functions at the
universal crossed cocycle is injective. -/
theorem evalUniversal_injective (η : Δ →* Q) {A : CommAlgCat.{a} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A) :
    Function.Injective (evalUniversal N φ hφ η e) :=
  fun F G h ↦ Subtype.ext <| funext fun R ↦ funext fun c ↦ by
    rw [evalUniversal_apply, evalUniversal_apply] at h
    obtain ⟨p, rfl⟩ := e.homEquiv.surjective c
    exact (val_homEquiv N φ hφ η e F p).trans
      ((congrArg p.hom h).trans (val_homEquiv N φ hφ η e G p).symm)

/-- If a torsion-free algebra corepresents the crossed cocycles, then the algebra of the invariant
functions on crossed cocycles is torsion-free. -/
theorem isTorsionFree_cocycleInvariants (η : Δ →* Q) {A : CommAlgCat.{a} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A) [Module.IsTorsionFree k A] :
    Module.IsTorsionFree k (cocycleInvariants N φ hφ η) :=
  (evalUniversal_injective N φ hφ η e).moduleIsTorsionFree _ (map_smul _)

variable {N φ hφ} in
/-- **Finitely many gauge invariant functions decide the values of all.** Let `k` be Noetherian and
let an algebra `A` of finite type represent the crossed cocycles. The algebra of the gauge invariant
functions need not be finitely generated, but it has a finite subset `s` such that two crossed
cocycles with the same values on `s` have the same values on each gauge invariant function. -/
theorem _root_.CategoryTheory.Functor.CorepresentableBy.exists_finset_forall_val_eq
    [IsNoetherianRing k] {η : Δ →* Q} {A : CommAlgCat.{a} k} [Algebra.FiniteType k A]
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A) :
    ∃ s : Finset (cocycleInvariants N φ hφ η), ∀ (S : CommAlgCat.{a} k)
      (c c' : CrossedCocycle ((φ S).comp η)), (∀ F ∈ s, F.val S c = F.val S c') →
        ∀ F : cocycleInvariants N φ hφ η, F.val S c = F.val S c' := by
  classical
  let E := evalUniversal N φ hφ η e
  obtain ⟨t, ht, h⟩ := Set.exists_finset_subset_forall_eqOn (R := k) (Set.range E)
  obtain ⟨s, rfl⟩ := Finset.subset_range_iff.1 ht
  refine ⟨s, fun S c c' hs F ↦ ?_⟩
  have key (c : CrossedCocycle ((φ S).comp η)) (F : cocycleInvariants N φ hφ η) :
      F.val S c = ((e.homEquiv (Y := S)).symm c).hom (E F) :=
    (congrArg (F.val S) ((e.homEquiv (Y := S)).apply_symm_apply c).symm).trans <|
      (val_homEquiv N φ hφ η e F _).trans <|
        congrArg ((e.homEquiv (Y := S)).symm c).hom (evalUniversal_apply N φ hφ η e F).symm
  rw [key, key]
  refine h _ _ (fun x hx ↦ ?_) ⟨F, rfl⟩
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  rw [← key, ← key]
  exact hs F hF

variable {η : Δ →* Q} {η' : Δ' →* Q} {η'' : Δ'' →* Q}

/-- For a homomorphism `f` over `Q`, the actions of `Δ` for `η` and for `η'.comp f` agree. -/
private theorem comp_action {R : CommAlgCat.{a} k} {f : Δ →* Δ'} (h : η'.comp f = η) :
    ((φ R).comp η').comp f = (φ R).comp η := by
  rw [MonoidHom.comp_assoc, h]

/-- The pullback of invariant functions along the restriction of crossed cocycles to a homomorphism
`f : Δ →* Δ'` over `Q`. -/
def cocycleInvariantsMap (f : Δ →* Δ') (h : η'.comp f = η) :
    cocycleInvariants N φ hφ η →ₐ[k] cocycleInvariants N φ hφ η' where
  toFun F := ⟨fun R c ↦ F.val R (c.comapOfEq f (comp_action N φ h)), mem_cocycleInvariants.mpr ⟨
    fun a c ↦ ((mem_cocycleInvariants.mp F.property).1 a _).trans <|
      congrArg (F.val _) (c.comapOfEq_map f _ _ (N.map a).hom _).symm,
    fun R g c ↦ (congrArg (F.val R) (c.comapOfEq_smul f _ g)).trans <|
      (mem_cocycleInvariants.mp F.property).2 R g _⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The value of `cocycleInvariantsMap f h F` at `c` is the value of `F` at the restriction of `c`
along `f`, as a crossed cocycle for the action through `η`. -/
@[simp]
theorem cocycleInvariantsMap_apply (f : Δ →* Δ') (h : η'.comp f = η)
    (F : cocycleInvariants N φ hφ η) (R : CommAlgCat.{a} k)
    (c : CrossedCocycle ((φ R).comp η')) :
    (cocycleInvariantsMap N φ hφ f h F).val R c =
      F.val R (c.comapOfEq f (by rw [MonoidHom.comp_assoc, h])) :=
  (rfl)

/-- The value of `cocycleInvariantsMap f h F` at `c` is the value of `F` at each crossed cocycle
with the values `c (f δ)`. -/
theorem cocycleInvariantsMap_apply_eq (f : Δ →* Δ') (h : η'.comp f = η)
    (F : cocycleInvariants N φ hφ η) {R : CommAlgCat.{a} k} (c : CrossedCocycle ((φ R).comp η'))
    (c' : CrossedCocycle ((φ R).comp η)) (hc : ∀ δ, c' δ = c (f δ)) :
    (cocycleInvariantsMap N φ hφ f h F).val R c = F.val R c' :=
  congrArg (F.val R) (CrossedCocycle.ext fun δ ↦ by rw [CrossedCocycle.comapOfEq_apply, hc])

/-- The evaluation at the universal crossed cocycle carries the pullback of invariant functions
along the restriction of crossed cocycles to the homomorphism
`TauCeti.crossedCocycleFunctor.comapHom` of the corepresenting algebras. -/
theorem evalUniversal_cocycleInvariantsMap {A A' : CommAlgCat.{a} k}
    (e : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η)
      fun _ _ f δ n ↦ hφ f (η δ) n).CorepresentableBy A)
    (e' : (crossedCocycleFunctor N (fun R ↦ (φ R).comp η')
      fun _ _ f δ n ↦ hφ f (η' δ) n).CorepresentableBy A')
    (f : Δ →* Δ') (h : η'.comp f = η) (F : cocycleInvariants N φ hφ η) :
    evalUniversal N φ hφ η' e' (cocycleInvariantsMap N φ hφ f h F) =
      (crossedCocycleFunctor.comapHom e e' f fun _ ↦ by rw [MonoidHom.comp_assoc, h]).hom
        (evalUniversal N φ hφ η e F) := by
  rw [evalUniversal_apply, evalUniversal_apply, ← val_homEquiv N φ hφ η e F]
  exact cocycleInvariantsMap_apply_eq N φ hφ f h F _ _
    (crossedCocycleFunctor.homEquiv_comapHom_apply e e' f _)

/-- The pullback along the identity is the identity. -/
@[simp]
theorem cocycleInvariantsMap_id :
    cocycleInvariantsMap N φ hφ (MonoidHom.id Δ) (MonoidHom.comp_id η) = AlgHom.id k _ :=
  AlgHom.ext fun F ↦ Subtype.ext <| funext fun _ ↦ funext fun c ↦
    congrArg (F.val _) (c.comapOfEq_id _)

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem cocycleInvariantsMap_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    cocycleInvariantsMap N φ hφ (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      (cocycleInvariantsMap N φ hφ g h').comp (cocycleInvariantsMap N φ hφ f h) :=
  AlgHom.ext fun F ↦ Subtype.ext <| funext fun _ ↦ funext fun c ↦
    congrArg (F.val _) (c.comapOfEq_comapOfEq g _ f _).symm

/-- The pullback along `g` of the pullback along `f` is the pullback along `g.comp f`. -/
@[simp]
theorem cocycleInvariantsMap_cocycleInvariantsMap (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') (F : cocycleInvariants N φ hφ η) :
    cocycleInvariantsMap N φ hφ g h' (cocycleInvariantsMap N φ hφ f h F) =
      cocycleInvariantsMap N φ hφ (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) F :=
  (AlgHom.congr_fun (cocycleInvariantsMap_comp N φ hφ f h g h') F).symm

/-- The isomorphism of the algebras of invariant functions on crossed cocycles along an isomorphism
`e : Δ ≃* Δ'` over `Q`. In both directions it is the pullback along the restriction of crossed
cocycles. -/
def cocycleInvariantsCongr (e : Δ ≃* Δ') (h : η'.comp e.toMonoidHom = η) :
    cocycleInvariants N φ hφ η ≃ₐ[k] cocycleInvariants N φ hφ η' :=
  .ofAlgHom (cocycleInvariantsMap N φ hφ e.toMonoidHom h)
    (cocycleInvariantsMap N φ hφ e.symm.toMonoidHom (by subst h; ext; simp))
    (by
      rw [← cocycleInvariantsMap_comp]
      convert cocycleInvariantsMap_id N φ hφ using 2
      exact MonoidHom.ext e.apply_symm_apply)
    (by
      rw [← cocycleInvariantsMap_comp]
      convert cocycleInvariantsMap_id N φ hφ using 2
      exact MonoidHom.ext e.symm_apply_apply)

/-- The isomorphism along `e` is the pullback of invariant functions along `e`. -/
@[simp]
theorem cocycleInvariantsCongr_apply (e : Δ ≃* Δ') (h : η'.comp e.toMonoidHom = η)
    (F : cocycleInvariants N φ hφ η) :
    cocycleInvariantsCongr N φ hφ e h F = cocycleInvariantsMap N φ hφ e.toMonoidHom h F :=
  (rfl)

/-- The inverse of the isomorphism along `e` is the pullback of invariant functions along
`e.symm`. -/
@[simp]
theorem cocycleInvariantsCongr_symm_apply (e : Δ ≃* Δ') (h : η'.comp e.toMonoidHom = η)
    (F : cocycleInvariants N φ hφ η') :
    (cocycleInvariantsCongr N φ hφ e h).symm F =
      cocycleInvariantsMap N φ hφ e.symm.toMonoidHom (by subst h; ext; simp) F :=
  (rfl)

variable {Γ : Type w} [Group Γ] (q : Γ →* Q)

/-- The diagram of the algebras of invariant functions on the crossed cocycles of finite free groups
over `Γ`, indexed by the marked tuples in `Γ`. -/
@[expose]
def cocycleInvariantsFunctor : MarkedTuple Γ ⥤ CommAlgCat.{max u (a + 1) b} k where
  obj X := .of k (cocycleInvariants N φ hφ (q.comp X.mark))
  map u := CommAlgCat.ofHom <| cocycleInvariantsMap N φ hφ u.toMonoidHom
    (q.comp_mark_comp_toMonoidHom u)
  map_id _ := CommAlgCat.hom_ext (cocycleInvariantsMap_id N φ hφ)
  map_comp _ _ := CommAlgCat.hom_ext (cocycleInvariantsMap_comp N φ hφ _ _ _ _)

/-- The diagram has the algebra of invariant functions for `F_n → Γ → Q` at a marked tuple. -/
@[simp]
theorem cocycleInvariantsFunctor_obj (X : MarkedTuple Γ) :
    (cocycleInvariantsFunctor N φ hφ q).obj X =
      .of k (cocycleInvariants N φ hφ (q.comp X.mark)) :=
  (rfl)

/-- The transition maps of the diagram are the pullbacks of invariant functions. -/
@[simp]
theorem cocycleInvariantsFunctor_map {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (cocycleInvariantsFunctor N φ hφ q).map u = CommAlgCat.ofHom
      (cocycleInvariantsMap N φ hφ u.toMonoidHom (q.comp_mark_comp_toMonoidHom u)) :=
  (rfl)

end Invariants

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))

section FreeGroup

variable {m n : ℕ}

private theorem points_map_toSemidirectHom {η : FreeGroup (Fin n) →* Q} {R S : CommAlgCat.{a} k}
    (a : R ⟶ S) (c : CrossedCocycle ((φ R).comp η)) (w : FreeGroup (Fin n)) :
    (points N φ hφ).map a (c.toSemidirectHom w) =
      (c.map (N.map a).hom fun δ n ↦ hφ a (η δ) n).toSemidirectHom w :=
  (GrpCat.semidirectProductFunctor_map_apply ..).trans <| DFunLike.congr_fun
    (CrossedCocycle.toSemidirectHom_map (β' := φ S) (N.map a).hom (MonoidHom.id Q) (hφ a) c).symm w

/-- The restriction of an invariant function on `n`-tuples in `N ⋊ Q` to the crossed cocycles of the
free group `F_n`: a crossed cocycle `c` gives the tuple of the elements `(c x, η x)` for the
generators `x`. -/
def toCocycleInvariants (η : FreeGroup (Fin n) →* Q) :
    invariants N φ hφ n →ₐ[k] cocycleInvariants N φ hφ η where
  toFun F := ⟨fun R c ↦ F.val R (c.toSemidirectHom ∘ FreeGroup.of), mem_cocycleInvariants.mpr ⟨
    fun a c ↦ ((mem_invariants.mp F.property).1 a _).trans <| congrArg (F.val _) <|
      funext fun i ↦ points_map_toSemidirectHom N φ hφ a c (FreeGroup.of i),
    fun R g c ↦ Eq.trans (congrArg (F.val R) <| funext fun i ↦
      CrossedCocycle.toSemidirectHom_smul g c (FreeGroup.of i))
        ((mem_invariants.mp F.property).2 R g _)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The value of the restriction of `F` at a crossed cocycle is the value of `F` at the tuple of
the images of the generators in `N ⋊ Q`. -/
@[simp]
theorem toCocycleInvariants_apply (η : FreeGroup (Fin n) →* Q) (F : invariants N φ hφ n)
    (R : CommAlgCat.{a} k) (c : CrossedCocycle ((φ R).comp η)) :
    (toCocycleInvariants N φ hφ η F).val R c = F.val R (c.toSemidirectHom ∘ FreeGroup.of) :=
  (rfl)

section Extend

variable {N φ hφ} {η : FreeGroup (Fin n) →* Q} (F : cocycleInvariants N φ hφ η)
  {R : CommAlgCat.{a} k}

open scoped Classical in
/-- The extension by zero of an invariant function on crossed cocycles to all tuples. -/
private def extend (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R) : R :=
  if ∀ i, (x i).right = η (FreeGroup.of i) then
    F.val R (CrossedCocycle.ofFreeGroup fun i ↦ (x i).left) else 0

private theorem extend_eq (x : Fin n → (points N φ hφ).obj R)
    (hx : ∀ i, (x i).right = η (FreeGroup.of i)) (c : CrossedCocycle ((φ R).comp η))
    (hc : ∀ i, (x i).left = c (FreeGroup.of i)) : extend F R x = F.val R c :=
  (ite_eq_left hx).trans <| congrArg (F.val R) <| CrossedCocycle.ext_freeGroup fun i ↦
    (CrossedCocycle.ofFreeGroup_of _ i).trans (hc i)

private theorem extend_eq_zero (x : Fin n → (points N φ hφ).obj R)
    (hx : ¬∀ i, (x i).right = η (FreeGroup.of i)) : extend F R x = 0 :=
  ite_eq_right hx

private theorem extend_mem : extend F ∈ invariants N φ hφ n := by
  refine mem_invariants.mpr ⟨fun {R S} a x ↦ ?_, fun R g x ↦ ?_⟩
  · -- The map `a` acts on the components in `N` and does not change the components in `Q`.
    by_cases hx : ∀ i, (x i).right = η (FreeGroup.of i)
    · refine (congrArg a.hom (extend_eq F x hx (CrossedCocycle.ofFreeGroup fun i ↦ (x i).left)
        fun i ↦ (CrossedCocycle.ofFreeGroup_of (fun i ↦ (x i).left) i).symm)).trans <|
          ((mem_cocycleInvariants.mp F.property).1 a _).trans
          (extend_eq F ((points N φ hφ).map a ∘ x)
            (fun i ↦ (points_map_right _ _ _ a (x i)).trans (hx i)) _
            fun i ↦ (points_map_left _ _ _ a (x i)).trans ?_).symm
      rw [← CrossedCocycle.ofFreeGroup_comp, CrossedCocycle.ofFreeGroup_of]
      exact (Function.comp_apply (f := (N.map a).hom) (g := fun i ↦ (x i).left)).symm
    · exact (congrArg a.hom (extend_eq_zero F x hx)).trans <| (map_zero a.hom).trans
        (extend_eq_zero F ((points N φ hφ).map a ∘ x) fun h ↦
          hx fun i ↦ (points_map_right _ _ _ a (x i)).symm.trans (h i)).symm
  · have h (y : N.obj R ⋊[φ R] Q) : (MulAut.conj (SemidirectProduct.inl g) y).right = y.right :=
      SemidirectProduct.conj_inl_right g y
    by_cases hx : ∀ i, (x i).right = η (FreeGroup.of i)
    · let c : CrossedCocycle ((φ R).comp η) := .ofFreeGroup fun i ↦ (x i).left
      refine (extend_eq F _ (fun i ↦ (h (x i)).trans (hx i)) (g • c) fun i ↦ ?_).trans <|
        ((mem_cocycleInvariants.mp F.property).2 R g _).trans
          (extend_eq F x hx _ fun i ↦
            (CrossedCocycle.ofFreeGroup_of (fun i ↦ (x i).left) i).symm).symm
      have e := CrossedCocycle.toSemidirectHom_smul g c (FreeGroup.of i)
      have e' : c.toSemidirectHom (FreeGroup.of i) = x i :=
        (DFunLike.congr_fun (CrossedCocycle.toSemidirectHom_ofFreeGroup x hx) _).trans
          FreeGroup.lift_apply_of
      rw [e'] at e
      exact (congrArg SemidirectProduct.left e).symm.trans (CrossedCocycle.left_toSemidirectHom _ _)
    · exact (extend_eq_zero F _ fun h' ↦ hx fun i ↦ (h (x i)).symm.trans (h' i)).trans
        (extend_eq_zero F x hx).symm

end Extend

/-- Every invariant function on the crossed cocycles of a free group is the restriction of an
invariant function on tuples: its extension by zero. -/
theorem toCocycleInvariants_surjective (η : FreeGroup (Fin n) →* Q) :
    Function.Surjective (toCocycleInvariants N φ hφ η) := fun F ↦
  ⟨⟨extend F, extend_mem F⟩, Subtype.ext <| funext fun _ ↦ funext fun c ↦
    extend_eq F _ (fun _ ↦ c.right_toSemidirectHom _) c fun _ ↦ c.left_toSemidirectHom _⟩

/-- The pullback of the restriction of `F` along a homomorphism of free groups is the restriction of
the pullback of `F` along the words that this homomorphism assigns to the generators. -/
@[simp]
theorem cocycleInvariantsMap_toCocycleInvariants {η : FreeGroup (Fin m) →* Q}
    {η' : FreeGroup (Fin n) →* Q} (f : FreeGroup (Fin m) →* FreeGroup (Fin n))
    (h : η'.comp f = η) (F : invariants N φ hφ m) :
    cocycleInvariantsMap N φ hφ f h (toCocycleInvariants N φ hφ η F) =
      toCocycleInvariants N φ hφ η' (substitute N φ hφ (f ∘ FreeGroup.of) F) := by
  subst h
  refine Subtype.ext <| funext fun R ↦ funext fun c ↦ ?_
  have e : FreeGroup.lift (c.toSemidirectHom ∘ FreeGroup.of) = c.toSemidirectHom :=
    FreeGroup.lift_hom_comp_of _
  refine (cocycleInvariantsMap_apply_eq N φ hφ f rfl _ c (c.comap f)
    (c.comap_apply f)).trans ?_
  rw [toCocycleInvariants_apply, toCocycleInvariants_apply]
  refine Eq.trans (congrArg (F.val R) <| funext fun i ↦ ?_) (substitute_apply N φ hφ _ F R _).symm
  exact (DFunLike.congr_fun (c.toSemidirectHom_comap f) (FreeGroup.of i)).trans
    (DFunLike.congr_fun e (f (FreeGroup.of i))).symm

end FreeGroup

section Colimit

variable {Γ : Type w} [Group Γ] (q : Γ →* Q) {m n : ℕ}

/-- Two invariant functions on tuples with the same restriction to the crossed cocycles of `F_n`
have the same class at the tuple of the generators. -/
private theorem ι_eq_of_toCocycleInvariants_eq (μ : FreeGroup (Fin n) →* Γ)
    {F F' : invariants N φ hφ n}
    (e : toCocycleInvariants N φ hφ (q.comp μ) F = toCocycleInvariants N φ hφ (q.comp μ) F') :
    ι N φ hφ q (μ ∘ FreeGroup.of) F = ι N φ hφ q (μ ∘ FreeGroup.of) F' :=
  ι_comp_eq (μ ∘ FreeGroup.of) id F F' fun R x hx ↦ by
    let c : CrossedCocycle ((φ R).comp (q.comp μ)) := .ofFreeGroup fun i ↦ (x i).left
    have h : F.val R (c.toSemidirectHom ∘ FreeGroup.of) =
        F'.val R (c.toSemidirectHom ∘ FreeGroup.of) :=
      congrArg (fun G : cocycleInvariants N φ hφ (q.comp μ) ↦ G.val R c) e
    have e' : (CrossedCocycle.ofFreeGroup (α := (φ R).comp (q.comp μ)) fun i ↦
        (x i).left).toSemidirectHom ∘ FreeGroup.of = x :=
      (congrArg (fun f : FreeGroup (Fin n) →* N.obj R ⋊[φ R] Q ↦ ⇑f ∘ FreeGroup.of)
        (CrossedCocycle.toSemidirectHom_ofFreeGroup x hx)).trans (FreeGroup.lift_comp_of x)
    exact (congrArg (F.val R) e').symm.trans (h.trans (congrArg (F'.val R) e'))

/-- The structure map of the colimit at a homomorphism `μ` from a free group to `Γ`. It sends the
restriction of an invariant function on tuples to the class of this function at the tuple of the
images of the generators (`ιCocycle_toCocycleInvariants`). -/
def ιCocycle (μ : FreeGroup (Fin n) →* Γ) :
    cocycleInvariants N φ hφ (q.comp μ) →ₐ[k] InvariantWordAlgebra N φ hφ q :=
  AlgHom.liftOfSurjective _ (toCocycleInvariants_surjective N φ hφ (q.comp μ))
    (ι N φ hφ q (μ ∘ FreeGroup.of)) fun F hF ↦ by
      rw [RingHom.mem_ker] at hF ⊢
      exact (ι_eq_of_toCocycleInvariants_eq N φ hφ q μ (hF.trans (map_zero _).symm)).trans
        (map_zero _)

/-- The structure map sends the restriction of `F` to the class of `F`. -/
@[simp]
theorem ιCocycle_toCocycleInvariants (μ : FreeGroup (Fin n) →* Γ) (F : invariants N φ hφ n) :
    ιCocycle N φ hφ q μ (toCocycleInvariants N φ hφ (q.comp μ) F) =
      ι N φ hφ q (μ ∘ FreeGroup.of) F :=
  AlgHom.liftOfSurjective_apply _ _ _ _ F

/-- The structure maps are compatible with homomorphisms of free groups over `Γ`. -/
@[simp]
theorem ιCocycle_cocycleInvariantsMap {μ : FreeGroup (Fin m) →* Γ} {ν : FreeGroup (Fin n) →* Γ}
    (f : FreeGroup (Fin m) →* FreeGroup (Fin n)) (h : ν.comp f = μ)
    (F : cocycleInvariants N φ hφ (q.comp μ)) :
    ιCocycle N φ hφ q ν (cocycleInvariantsMap N φ hφ f (by rw [MonoidHom.comp_assoc, h]) F) =
      ιCocycle N φ hφ q μ F := by
  obtain ⟨F, rfl⟩ := toCocycleInvariants_surjective N φ hφ (q.comp μ) F
  rw [cocycleInvariantsMap_toCocycleInvariants, ιCocycle_toCocycleInvariants,
    ιCocycle_toCocycleInvariants, ι_substitute]
  refine congrArg (fun γ ↦ ι N φ hφ q γ F) <| funext fun i ↦ ?_
  have e : FreeGroup.lift (ν ∘ FreeGroup.of) = ν :=
    FreeGroup.lift_hom_comp_of _
  simp [e, ← h]

/-- The structure map at a surjection from a free group is surjective: each element of the invariant
word algebra comes from an invariant function on the crossed cocycles of this free group. -/
theorem ιCocycle_surjective {μ : FreeGroup (Fin n) →* Γ} (hμ : Function.Surjective μ) :
    Function.Surjective (ιCocycle N φ hφ q μ) := fun x ↦ by
  obtain ⟨m, γ, f, rfl⟩ := exists_ι_eq x
  obtain ⟨w, hν⟩ :=
    (FreeGroupBasis.ofFreeGroup (Fin m)).exists_comp_eq_of_surjective hμ (FreeGroup.lift γ)
  refine ⟨_, (ιCocycle_cocycleInvariantsMap N φ hφ q _ hν
    (toCocycleInvariants N φ hφ _ f)).trans ?_⟩
  rw [ιCocycle_toCocycleInvariants, FreeGroup.lift_comp_of]

/-- The algebra homomorphism that `g : Γ →* Γ'` over `Q` induces sends the structure map at `μ` to
the structure map at `g ∘ μ`. The two homomorphisms `q ∘ μ` and `q' ∘ g ∘ μ` to `Q` are equal by
`hg`, and the pullback along the identity compares their algebras of invariant functions. -/
@[simp]
theorem map_ιCocycle {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q} (g : Γ →* Γ') (hg : q'.comp g = q)
    (μ : FreeGroup (Fin n) →* Γ) (F : cocycleInvariants N φ hφ (q.comp μ)) :
    map N φ hφ g hg (ιCocycle N φ hφ q μ F) =
      ιCocycle N φ hφ q' (g.comp μ) (cocycleInvariantsMap N φ hφ (MonoidHom.id _)
        (by rw [MonoidHom.comp_id, ← MonoidHom.comp_assoc, hg]) F) := by
  obtain ⟨F, rfl⟩ := toCocycleInvariants_surjective N φ hφ (q.comp μ) F
  rw [cocycleInvariantsMap_toCocycleInvariants, ιCocycle_toCocycleInvariants,
    ιCocycle_toCocycleInvariants, map_ι, ι_substitute]
  exact congrArg (fun γ ↦ ι N φ hφ q' γ F) <| funext fun i ↦ by simp

variable {N φ hφ q} in
/-- Algebra homomorphisms out of the invariant word algebra are equal if their composites with all
structure maps are equal. -/
theorem algHom_ext_ιCocycle {B : Type*} [Semiring B] [Algebra k B]
    {f g : InvariantWordAlgebra N φ hφ q →ₐ[k] B}
    (h : ∀ X : MarkedTuple Γ,
      f.comp (ιCocycle N φ hφ q X.mark) = g.comp (ιCocycle N φ hφ q X.mark)) : f = g :=
  hom_ext fun {n} γ F ↦ by
    have e := DFunLike.congr_fun (h ⟨n, FreeGroup.lift γ⟩) (toCocycleInvariants N φ hφ _ F)
    have hγ : FreeGroup.lift γ ∘ FreeGroup.of = γ := FreeGroup.lift_comp_of γ
    simpa only [AlgHom.comp_apply, ιCocycle_toCocycleInvariants, hγ] using e

section Desc

variable {N φ hφ} {B : Type*} [CommSemiring B] [Algebra k B]
  (G : ∀ X : MarkedTuple Γ, cocycleInvariants N φ hφ (q.comp X.mark) →ₐ[k] B)
  (hG : ∀ {X Y : MarkedTuple Γ} (u : X ⟶ Y),
    (G Y).comp (cocycleInvariantsMap N φ hφ u.toMonoidHom
      (q.comp_mark_comp_toMonoidHom u)) = G X)

include hG in
/-- A compatible family on the invariant functions on crossed cocycles gives a family on the
invariant functions on tuples that is compatible with word substitution. -/
private theorem comp_toCocycleInvariants_eq (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
    (F : invariants N φ hφ m) (F' : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      F.val R (FreeGroup.lift x ∘ t) = F'.val R x) :
    (G ⟨m, FreeGroup.lift (FreeGroup.lift γ ∘ t)⟩).comp (toCocycleInvariants N φ hφ _) F =
      (G ⟨n, FreeGroup.lift γ⟩).comp (toCocycleInvariants N φ hφ _) F' := by
  let u : (⟨m, FreeGroup.lift (FreeGroup.lift γ ∘ t)⟩ : MarkedTuple Γ) ⟶ ⟨n, FreeGroup.lift γ⟩ :=
    ⟨FreeGroup.lift t, FreeGroup.comp_lift (FreeGroup.lift γ) t⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hG u, AlgHom.comp_apply,
    cocycleInvariantsMap_toCocycleInvariants]
  refine congrArg _ <| Subtype.ext <| funext fun R ↦ funext fun c ↦ ?_
  have e : (u.toMonoidHom ∘ FreeGroup.of : Fin m → FreeGroup (Fin n)) = t :=
    -- The morphism `u` is given by the homomorphism `FreeGroup.lift t`.
    FreeGroup.lift_comp_of t
  rw [e]
  exact (substitute_apply N φ hφ t F R _).trans <|
    pull R (c.toSemidirectHom ∘ FreeGroup.of) fun i ↦
      (c.right_toSemidirectHom _).trans (congrArg q FreeGroup.lift_apply_of)

/-- The homomorphism out of the invariant word algebra that a compatible family of homomorphisms on
the algebras of invariant functions induces. -/
def descCocycle : InvariantWordAlgebra N φ hφ q →ₐ[k] B :=
  lift q (fun {n} γ ↦ (G ⟨n, FreeGroup.lift γ⟩).comp (toCocycleInvariants N φ hφ _))
    (comp_toCocycleInvariants_eq q G hG)

/-- The composite of the induced homomorphism with a structure map is the given homomorphism. -/
@[simp]
theorem descCocycle_comp_ιCocycle (X : MarkedTuple Γ) :
    (descCocycle q G hG).comp (ιCocycle N φ hφ q X.mark) = G X := by
  obtain ⟨n, μ⟩ := X
  obtain ⟨γ, rfl⟩ := FreeGroup.lift.surjective μ
  refine AlgHom.ext fun F ↦ ?_
  obtain ⟨F, rfl⟩ := toCocycleInvariants_surjective N φ hφ _ F
  have hγ : FreeGroup.lift γ ∘ FreeGroup.of = γ := FreeGroup.lift_comp_of γ
  rw [AlgHom.comp_apply, ιCocycle_toCocycleInvariants, hγ]
  exact lift_ι _ (comp_toCocycleInvariants_eq q G hG) γ F

/-- The induced homomorphism on the values of a structure map. -/
@[simp]
theorem descCocycle_ιCocycle (X : MarkedTuple Γ) (F : cocycleInvariants N φ hφ (q.comp X.mark)) :
    descCocycle q G hG (ιCocycle N φ hφ q X.mark F) = G X F :=
  DFunLike.congr_fun (descCocycle_comp_ιCocycle q G hG X) F

/-- The induced homomorphism on the generators of the presentation. -/
@[simp]
theorem descCocycle_ι (γ : Fin n → Γ) (F : invariants N φ hφ n) :
    descCocycle q G hG (ι N φ hφ q γ F) =
      G ⟨n, FreeGroup.lift γ⟩ (toCocycleInvariants N φ hφ _ F) :=
  lift_ι _ (comp_toCocycleInvariants_eq q G hG) γ F

end Desc

end Colimit

section Cocone

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {Γ : Type w} [Group Γ]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))
variable (q : Γ →* Q)

/-- The cocone of the structure maps on the invariant word algebra. The generators of this algebra
use elements of `Γ` and functions on points of `N ⋊ Q`, so its universe also contains the universes
of `Γ` and `Q`. The algebras in the diagram do not need them, and the diagram is lifted to the
universe of the vertex. -/
@[expose]
def cocycleInvariantsCocone :
    Cocone (cocycleInvariantsFunctor N φ hφ q ⋙ CommAlgCat.uliftFunctor.{max v w} k) where
  pt := .of k (InvariantWordAlgebra N φ hφ q)
  ι :=
    { app X := CommAlgCat.ofHom <| (ιCocycle N φ hφ q X.mark).comp (ULift.algEquiv :
        ULift.{max v w} (cocycleInvariants N φ hφ (q.comp X.mark)) ≃ₐ[k] _).toAlgHom
      naturality _ _ u := CommAlgCat.hom_ext <| AlgHom.ext fun F ↦
        ιCocycle_cocycleInvariantsMap N φ hφ q u.toMonoidHom u.mark_comp F.down }

/-- The vertex of the cocone is the invariant word algebra. -/
@[simp]
theorem cocycleInvariantsCocone_pt :
    (cocycleInvariantsCocone N φ hφ q).pt = .of k (InvariantWordAlgebra N φ hφ q) :=
  (rfl)

/-- The components of the cocone are the structure maps `ιCocycle` on the lifted algebras. -/
@[simp]
theorem cocycleInvariantsCocone_ι_app (X : MarkedTuple Γ) :
    (cocycleInvariantsCocone N φ hφ q).ι.app X =
      CommAlgCat.ofHom ((ιCocycle N φ hφ q X.mark).comp (ULift.algEquiv :
        ULift.{max v w} (cocycleInvariants N φ hφ (q.comp X.mark)) ≃ₐ[k] _).toAlgHom) :=
  (rfl)

section Desc

variable {N φ hφ q}
  (s : Cocone (cocycleInvariantsFunctor N φ hφ q ⋙ CommAlgCat.uliftFunctor.{max v w} k))

/-- The components of a cocone as homomorphisms out of the algebras before the lift. -/
private def coconeHom (X : MarkedTuple Γ) : cocycleInvariants N φ hφ (q.comp X.mark) →ₐ[k] s.pt :=
  (s.ι.app X).hom.comp ULift.algEquiv.symm.toAlgHom

private theorem coconeHom_comp {X Y : MarkedTuple Γ} (u : X ⟶ Y) :
    (coconeHom s Y).comp (cocycleInvariantsMap N φ hφ u.toMonoidHom
      (q.comp_mark_comp_toMonoidHom u)) = coconeHom s X :=
  AlgHom.ext fun F ↦ congrArg (fun f ↦ f.hom (ULift.up F)) (s.w u)

/-- The morphism from the vertex of `cocycleInvariantsCocone` to the vertex of a cocone. -/
private def coconeDesc : (cocycleInvariantsCocone N φ hφ q).pt ⟶ s.pt :=
  CommAlgCat.ofHom (descCocycle q (coconeHom s) (coconeHom_comp s))

private theorem ι_app_comp_coconeDesc (X : MarkedTuple Γ) :
    (cocycleInvariantsCocone N φ hφ q).ι.app X ≫ coconeDesc s = s.ι.app X :=
  CommAlgCat.hom_ext <| AlgHom.ext fun F ↦
    descCocycle_ιCocycle q (coconeHom s) (coconeHom_comp s) X F.down

end Desc

/-- The invariant word algebra is the colimit of the algebras of invariant functions on the crossed
cocycles of finite free groups over `Γ`, lifted to its universe. -/
def isColimitCocycleInvariantsCocone : IsColimit (cocycleInvariantsCocone N φ hφ q) where
  desc := coconeDesc
  fac := ι_app_comp_coconeDesc
  uniq s _ h := CommAlgCat.hom_ext <| algHom_ext_ιCocycle fun X ↦
    AlgHom.ext fun F ↦ congrArg (fun f ↦ f.hom (ULift.up F))
      ((h X).trans (ι_app_comp_coconeDesc s X).symm)

end Cocone

end

end TauCeti.InvariantWordAlgebra
