/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.SemidirectProduct
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.GroupTheory.FreeGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.RingTheory.Ideal.Maps

/-!
# Invariant functions and word relations

Let `N` be a group functor on commutative `k`-algebras with an action of an abstract group `Q`, and
let `q : Γ →* Q` be a homomorphism of groups. This file presents a commutative `k`-algebra by
generators and relations. A generator is a tuple `γ : Fin n → Γ` with a natural function `f` on
`n`-tuples in `N ⋊ Q` that is invariant under simultaneous conjugation by `N`. The relations say
that a generator is a `k`-algebra homomorphism in `f`, and that substitution of words in the
tuple agrees with substitution in the function, on the component of `(N ⋊ Q)ⁿ` given by `q ∘ γ`.

This is a presentation by invariant functions on points. It is meant to model the algebra of
excursion operators of V. Lafforgue that Fargues and Scholze use. This file does not prove the
identification with that algebra. A homomorphism out of the presentation is a compatible family of
homomorphisms on invariant functions.

## Main results

* `TauCeti.InvariantWordAlgebra.points`: the functor of points of the semidirect product.
* `TauCeti.InvariantWordAlgebra.points_map_left` and
  `TauCeti.InvariantWordAlgebra.points_map_right`: its maps in coordinates.
* `TauCeti.InvariantWordAlgebra.map_one_apply`: the trivial action is natural.
* `TauCeti.InvariantWordAlgebra.naturalInvariants`: the algebra of natural functions on a family of
  types that are invariant under given operations.
* `TauCeti.InvariantWordAlgebra.invariants`: the algebra of natural functions on tuples that are
  invariant under conjugation.
* `TauCeti.InvariantWordAlgebra.mem_invariants`: the two conditions on an invariant function.
* `TauCeti.InvariantWordAlgebra`: the presented quotient algebra, with its `CommRing` and
  `Algebra k` instances.
* `TauCeti.InvariantWordAlgebra.ι`: the algebra homomorphism at a tuple.
* `TauCeti.InvariantWordAlgebra.ι_freeGroupLift_comp_eq`: compatibility with word substitution.
* `TauCeti.InvariantWordAlgebra.ι_comp_eq`: compatibility with reindexing.
* `TauCeti.InvariantWordAlgebra.reindex` and `TauCeti.InvariantWordAlgebra.ι_reindex`: the pullback
  of invariant functions along a reindexing as a homomorphism of algebras, and its class.
* `TauCeti.InvariantWordAlgebra.componentFunctions` and
  `TauCeti.InvariantWordAlgebra.ι_componentFunctions`: the invariant functions that depend only on
  the coordinates in `Q`, and their classes, which are constants.
* `TauCeti.InvariantWordAlgebra.lift`: the homomorphism induced by a compatible family.
* `TauCeti.InvariantWordAlgebra.lift_ι` and `TauCeti.InvariantWordAlgebra.lift_comp_ι`: its value on
  generator classes.
* `TauCeti.InvariantWordAlgebra.hom_ext`: uniqueness of maps given their generator values.
* `TauCeti.InvariantWordAlgebra.map`: functoriality in homomorphisms of groups over `Q`, with
  `TauCeti.InvariantWordAlgebra.map_id`, `TauCeti.InvariantWordAlgebra.map_comp` and
  `TauCeti.InvariantWordAlgebra.map_surjective`.
* `TauCeti.InvariantWordAlgebra.congr`: the isomorphism induced by an isomorphism over `Q`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3 and Definition VIII.3.4.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719-891.
-/

public section

open CategoryTheory MvPolynomial

universe u v w a b

namespace TauCeti

noncomputable section

variable {k : Type u} [CommRing k] {Γ : Type w} [Group Γ] {Q : Type v} [Group Q]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})

namespace InvariantWordAlgebra

/-- The trivial action on a group-valued functor is natural in the coefficient algebra. -/
theorem map_one_apply ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (s : Q) (x : N.obj R) :
    N.map f ((1 : Q →* MulAut (N.obj R)) s x) = (1 : Q →* MulAut (N.obj T)) s (N.map f x) := by
  simp

end InvariantWordAlgebra

variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))

namespace InvariantWordAlgebra

/-- The functor of points of the semidirect product of `N` by the constant group `Q`. -/
abbrev points : CommAlgCat.{a} k ⥤ GrpCat.{max b v} :=
  GrpCat.semidirectProductFunctor N
    ((Functor.const (CommAlgCat.{a} k)).obj (GrpCat.of Q)) φ fun _ _ a q n ↦ hφ a q n

/-- A homomorphism of value algebras acts on the normal coordinate of a point through `N`. -/
@[simp]
theorem points_map_left {R S : CommAlgCat.{a} k} (a : R ⟶ S) (y : (points N φ hφ).obj R) :
    ((points N φ hφ).map a y).left = N.map a y.left :=
  congrArg SemidirectProduct.left (GrpCat.semidirectProductFunctor_map_apply ..)

/-- A homomorphism of value algebras does not change the coordinate of a point in `Q`. -/
@[simp]
theorem points_map_right {R S : CommAlgCat.{a} k} (a : R ⟶ S) (y : (points N φ hφ).obj R) :
    ((points N φ hφ).map a y).right = y.right :=
  congrArg SemidirectProduct.right (GrpCat.semidirectProductFunctor_map_apply ..)

/-- Let `X R` be a family of types for the commutative `k`-algebras `R`, with maps `m a` for the
homomorphisms `a` and with operations `act R g`. This is the algebra of the functions on `X` with
values in the coefficient algebra that are natural in this algebra and invariant under all
operations. -/
def naturalInvariants {X : CommAlgCat.{a} k → Type*} {G : CommAlgCat.{a} k → Type*}
    (m : ∀ {R S : CommAlgCat.{a} k}, (R ⟶ S) → X R → X S) (act : ∀ R, G R → X R → X R) :
    Subalgebra k (∀ R : CommAlgCat.{a} k, X R → R) where
  carrier := {f | (∀ {R S : CommAlgCat.{a} k} (a : R ⟶ S) x, a.hom (f R x) = f S (m a x)) ∧
    ∀ R (g : G R) x, f R (act R g x) = f R x}
  add_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun a x => (map_add a.hom _ _).trans (congrArg₂ (· + ·) (hf a x) (hh a x)),
      fun R g x => congrArg₂ (· + ·) (hf' R g x) (hh' R g x)⟩
  mul_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun a x => (map_mul a.hom _ _).trans (congrArg₂ (· * ·) (hf a x) (hh a x)),
      fun R g x => congrArg₂ (· * ·) (hf' R g x) (hh' R g x)⟩
  algebraMap_mem' c := ⟨fun a _ => a.hom.commutes c, fun _ _ _ => rfl⟩

/-- A function is in `naturalInvariants` if it is natural in the algebra and invariant under all
operations. -/
@[simp]
theorem mem_naturalInvariants {X : CommAlgCat.{a} k → Type*} {G : CommAlgCat.{a} k → Type*}
    {m : ∀ {R S : CommAlgCat.{a} k}, (R ⟶ S) → X R → X S} {act : ∀ R, G R → X R → X R}
    {f : ∀ R : CommAlgCat.{a} k, X R → R} :
    f ∈ naturalInvariants m act ↔
      (∀ {R S : CommAlgCat.{a} k} (a : R ⟶ S) x, a.hom (f R x) = f S (m a x)) ∧
        ∀ R (g : G R) x, f R (act R g x) = f R x :=
  Iff.rfl

/-- Natural functions on tuples invariant under simultaneous conjugation by points of `N`. -/
def invariants (n : ℕ) :
    Subalgebra k (∀ R : CommAlgCat.{a} k, (Fin n → (points N φ hφ).obj R) → R) :=
  naturalInvariants (fun a x ↦ (points N φ hφ).map a ∘ x)
    fun R (g : N.obj R) x ↦ MulAut.conj (SemidirectProduct.inl g) ∘ x

variable {N φ hφ} in
/-- A function on tuples is invariant if it is natural in the algebra and unchanged by simultaneous
conjugation by points of `N`. -/
@[simp]
theorem mem_invariants {n : ℕ}
    {f : ∀ R : CommAlgCat.{a} k, (Fin n → (points N φ hφ).obj R) → R} :
    f ∈ invariants N φ hφ n ↔
      (∀ {R S : CommAlgCat.{a} k} (a : R ⟶ S) x,
        a.hom (f R x) = f S ((points N φ hφ).map a ∘ x)) ∧
      ∀ R (g : N.obj R) x, f R (MulAut.conj (SemidirectProduct.inl g) ∘ x) = f R x :=
  Iff.rfl

/-- The index type of the generators: a tuple in the group together with an invariant function on
tuples of that length. It is an implementation detail of `TauCeti.InvariantWordAlgebra`. Its body is
exposed because the compiler needs it for that definition. -/
abbrev Generator (Γ : Type w) : Type _ := Σ n : ℕ, (Fin n → Γ) × invariants N φ hφ n

/-- Algebra relations and word substitution relations on the prescribed quotient component. -/
private inductive Relation (q : Γ →* Q) : MvPolynomial (Generator N φ hφ Γ) k → Prop
  | scalar {n : ℕ} (γ : Fin n → Γ) (a : k) :
      Relation q (X ⟨n, γ, algebraMap k _ a⟩ - C a)
  | add {n : ℕ} (γ : Fin n → Γ) (f h : invariants N φ hφ n) :
      Relation q (X ⟨n, γ, f + h⟩ - (X ⟨n, γ, f⟩ + X ⟨n, γ, h⟩))
  | mul {n : ℕ} (γ : Fin n → Γ) (f h : invariants N φ hφ n) :
      Relation q (X ⟨n, γ, f * h⟩ - X ⟨n, γ, f⟩ * X ⟨n, γ, h⟩)
  | word {m n : ℕ} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n)
      (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
      Relation q (X ⟨m, FreeGroup.lift γ ∘ t, f⟩ - X ⟨n, γ, h⟩)

/-- The ideal that the algebra and word substitution relations generate. It is an implementation
detail of `TauCeti.InvariantWordAlgebra`. -/
def relIdeal (q : Γ →* Q) : Ideal (MvPolynomial (Generator N φ hφ Γ) k) :=
  Ideal.span {p | Relation N φ hφ q p}

end InvariantWordAlgebra

/-- The polynomial algebra modulo the algebra and word substitution relations. The definition and
its ring and algebra structures are exposed, so that for `k = ℤ` the algebra structure agrees by
definition with the one of a ring over `ℤ`. Use `ι`, `induction_on` and `lift` in place of the
presentation. -/
@[expose] def InvariantWordAlgebra (q : Γ →* Q) : Type _ :=
  MvPolynomial (InvariantWordAlgebra.Generator N φ hφ Γ) k ⧸ InvariantWordAlgebra.relIdeal N φ hφ q

instance (q : Γ →* Q) : CommRing (InvariantWordAlgebra N φ hφ q) :=
  inferInstanceAs (CommRing (MvPolynomial (InvariantWordAlgebra.Generator N φ hφ Γ) k ⧸
    InvariantWordAlgebra.relIdeal N φ hφ q))

instance (q : Γ →* Q) : Algebra k (InvariantWordAlgebra N φ hφ q) :=
  inferInstanceAs (Algebra k (MvPolynomial (InvariantWordAlgebra.Generator N φ hφ Γ) k ⧸
    InvariantWordAlgebra.relIdeal N φ hφ q))

namespace InvariantWordAlgebra

variable {m n : ℕ} {q : Γ →* Q}

/-- The quotient map of the presentation. The type `InvariantWordAlgebra` is this quotient by
definition. The map is private: it defines `ι` and proves the lemmas on `ι` and `lift`. -/
private def mk (q : Γ →* Q) :
    MvPolynomial (Generator N φ hφ Γ) k →ₐ[k] InvariantWordAlgebra N φ hφ q :=
  Ideal.Quotient.mkₐ k (relIdeal N φ hφ q)

private theorem mk_surjective (q : Γ →* Q) : Function.Surjective (mk N φ hφ q) :=
  Ideal.Quotient.mkₐ_surjective k (relIdeal N φ hφ q)

private theorem mk_eq_mk {p p' : MvPolynomial (Generator N φ hφ Γ) k}
    (h : Relation N φ hφ q (p - p')) : mk N φ hφ q p = mk N φ hφ q p' :=
  have e := congrFun (Ideal.Quotient.mkₐ_eq_mk k (relIdeal N φ hφ q))
  (e p).trans ((Ideal.Quotient.eq.mpr (Ideal.subset_span h)).trans (e p').symm)

/-- The class of a constant invariant function is the constant. -/
private theorem mk_X_algebraMap (q : Γ →* Q) (γ : Fin n → Γ) (a : k) :
    mk N φ hφ q (X ⟨n, γ, algebraMap k _ a⟩) = algebraMap k _ a :=
  (mk_eq_mk N φ hφ (Relation.scalar γ a)).trans (MvPolynomial.algHom_C _ a)

/-- The algebra homomorphism sending an invariant function to its class at a tuple. -/
def ι (q : Γ →* Q) (γ : Fin n → Γ) :
    invariants N φ hφ n →ₐ[k] InvariantWordAlgebra N φ hφ q where
  toFun f := mk N φ hφ q (X ⟨n, γ, f⟩)
  map_one' := by simpa only [map_one] using mk_X_algebraMap N φ hφ q γ 1
  map_mul' f h := (mk_eq_mk N φ hφ (Relation.mul γ f h)).trans (map_mul _ _ _)
  map_zero' := by simpa only [map_zero] using mk_X_algebraMap N φ hφ q γ 0
  map_add' f h := (mk_eq_mk N φ hφ (Relation.add γ f h)).trans (map_add _ _ _)
  commutes' := mk_X_algebraMap N φ hφ q γ

private theorem ι_apply (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    ι N φ hφ q γ f = mk N φ hφ q (X ⟨n, γ, f⟩) :=
  rfl

variable {N φ hφ} in
/-- Compatible substitution of words preserves generator classes. -/
theorem ι_freeGroupLift_comp_eq (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
    (f : invariants N φ hφ m) (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    ι N φ hφ q (FreeGroup.lift γ ∘ t) f = ι N φ hφ q γ h := by
  rw [ι_apply, ι_apply]
  exact mk_eq_mk N φ hφ (Relation.word γ t f h pull)

variable {N φ hφ} in
/-- Compatible reindexing preserves generator classes. The two functions have to agree only on the
tuples with the prescribed components in `Q`. -/
theorem ι_comp_eq (γ : Fin n → Γ) (g : Fin m → Fin n) (f : invariants N φ hφ m)
    (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R (x ∘ g) = h.val R x) :
    ι N φ hφ q (γ ∘ g) f = ι N φ hφ q γ h := by
  simpa [Function.comp_def] using ι_freeGroupLift_comp_eq (q := q) γ (FreeGroup.of ∘ g) f h
    (by intro R x hx; simpa [Function.comp_def] using pull R x hx)

/-- The pullback of invariant functions along a reindexing of the coordinates, as a homomorphism of
algebras. -/
def reindex (g : Fin m → Fin n) : invariants N φ hφ m →ₐ[k] invariants N φ hφ n where
  toFun f := ⟨fun R x ↦ f.val R (x ∘ g), fun a x ↦ f.property.1 a (x ∘ g),
    fun R y x ↦ f.property.2 R y (x ∘ g)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem reindex_apply (g : Fin m → Fin n) (f : invariants N φ hφ m) (R : CommAlgCat.{a} k)
    (x : Fin n → (points N φ hφ).obj R) : (reindex N φ hφ g f).val R x = f.val R (x ∘ g) :=
  (rfl)

/-- Successive reindexings compose. -/
@[simp]
theorem reindex_reindex {l : ℕ} (g : Fin m → Fin n) (h : Fin l → Fin m)
    (f : invariants N φ hφ l) :
    reindex N φ hφ g (reindex N φ hφ h f) = reindex N φ hφ (g ∘ h) f := by
  ext R x
  simp only [reindex_apply, Function.comp_assoc]

/-- The class of the pullback of `f` along `g` at `γ` is the class of `f` at `γ ∘ g`. -/
@[simp]
theorem ι_reindex (γ : Fin n → Γ) (g : Fin m → Fin n) (f : invariants N φ hφ m) :
    ι N φ hφ q γ (reindex N φ hφ g f) = ι N φ hφ q (γ ∘ g) f :=
  (ι_comp_eq γ g f _ fun _ _ _ ↦ rfl).symm

/-- The pullback of invariant functions along a substitution of words, as a homomorphism of
algebras: the value at a tuple `x` is the value of the function at the words `t` in `x`. -/
def substitute (t : Fin m → FreeGroup (Fin n)) :
    invariants N φ hφ m →ₐ[k] invariants N φ hφ n where
  toFun f := ⟨fun R x ↦ f.val R (FreeGroup.lift x ∘ t),
    fun a x ↦ (f.property.1 a _).trans <| congrArg (f.val _) <| funext fun i ↦
      FreeGroup.hom_map_lift ((points N φ hφ).map a).hom x (t i),
    fun R g x ↦ (congrArg (f.val R) <| funext fun i ↦ (FreeGroup.hom_map_lift
      (MulAut.conj (SemidirectProduct.inl g)).toMonoidHom x (t i)).symm).trans
        (f.property.2 R g _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem substitute_apply (t : Fin m → FreeGroup (Fin n)) (f : invariants N φ hφ m)
    (R : CommAlgCat.{a} k) (x : Fin n → (points N φ hφ).obj R) :
    (substitute N φ hφ t f).val R x = f.val R (FreeGroup.lift x ∘ t) :=
  (rfl)

/-- Successive substitutions of words compose. -/
@[simp]
theorem substitute_substitute {l : ℕ} (s : Fin m → FreeGroup (Fin n))
    (t : Fin l → FreeGroup (Fin m)) (f : invariants N φ hφ l) :
    substitute N φ hφ s (substitute N φ hφ t f) =
      substitute N φ hφ (FreeGroup.lift s ∘ t) f := by
  ext R x
  simp only [substitute_apply, FreeGroup.lift_comp_lift_comp]

/-- The class of the pullback of `f` along the words `t` at `γ` is the class of `f` at the values
of the words in `γ`. -/
@[simp]
theorem ι_substitute (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n)) (f : invariants N φ hφ m) :
    ι N φ hφ q γ (substitute N φ hφ t f) = ι N φ hφ q (FreeGroup.lift γ ∘ t) f :=
  (ι_freeGroupLift_comp_eq γ t f _ fun _ _ _ ↦ rfl).symm

/-- The substitution of generators is the reindexing of the coordinates. -/
@[simp]
theorem substitute_of_comp (g : Fin m → Fin n) :
    substitute N φ hφ (FreeGroup.of ∘ g) = reindex N φ hφ g := by
  ext f R x
  rw [substitute_apply, reindex_apply]
  exact congrArg (f.val R) (funext fun i ↦ FreeGroup.lift_apply_of)

/-- The functions on tuples in `N ⋊ Q` that depend only on the coordinates in `Q`. They are natural
in the algebra, and conjugation by points of `N` does not change them. The indicator function of `s`
gives the idempotent of the component `s` of `(N ⋊ Q)ⁿ`. -/
def componentFunctions : ((Fin n → Q) → k) →ₐ[k] invariants N φ hφ n :=
  (AlgHom.pi fun R : CommAlgCat.{a} k ↦ AlgHom.pi fun x : Fin n → (points N φ hφ).obj R ↦
    (Algebra.ofId k R).comp (Pi.evalAlgHom k _ fun i ↦ (x i).right)).codRestrict _ fun g ↦
      mem_invariants.mpr ⟨
        fun a x ↦ (a.hom.commutes _).trans <| congrArg (fun s ↦ algebraMap k _ (g s)) <|
          funext fun i ↦ (points_map_right N φ hφ a (x i)).symm,
        fun R y x ↦ congrArg (fun s ↦ algebraMap k R (g s)) <|
          funext fun i ↦ SemidirectProduct.conj_inl_right y (x i)⟩

@[simp]
theorem componentFunctions_apply (g : (Fin n → Q) → k) (R : CommAlgCat.{a} k)
    (x : Fin n → (points N φ hφ).obj R) :
    (componentFunctions N φ hφ g).val R x = algebraMap k R (g fun i ↦ (x i).right) :=
  (rfl)

/-- The pullback along words `t` of a function of the coordinates in `Q` is the function of the
values of the words `t` in these coordinates. -/
@[simp]
theorem substitute_componentFunctions (t : Fin m → FreeGroup (Fin n)) (g : (Fin m → Q) → k) :
    substitute N φ hφ t (componentFunctions N φ hφ g) =
      componentFunctions N φ hφ fun s ↦ g (FreeGroup.lift s ∘ t) := by
  ext R x
  rw [substitute_apply, componentFunctions_apply, componentFunctions_apply]
  exact congrArg (fun s ↦ algebraMap k R (g s)) <| funext fun i ↦
    FreeGroup.hom_map_lift SemidirectProduct.rightHom x (t i)

/-- The pullback along a reindexing of a function of the coordinates in `Q`. -/
@[simp]
theorem reindex_componentFunctions (ζ : Fin m → Fin n) (g : (Fin m → Q) → k) :
    reindex N φ hφ ζ (componentFunctions N φ hφ g) =
      componentFunctions N φ hφ fun s ↦ g (s ∘ ζ) := by
  ext R x
  simp only [reindex_apply, componentFunctions_apply, Function.comp_def]

/-- The class at `γ` of a function of the coordinates in `Q` is its value at `q ∘ γ`. -/
@[simp]
theorem ι_componentFunctions (γ : Fin n → Γ) (g : (Fin n → Q) → k) :
    ι N φ hφ q γ (componentFunctions N φ hφ g) = algebraMap k _ (g (q ∘ γ)) := by
  rw [← (ι N φ hφ q γ).commutes]
  refine ι_comp_eq γ id _ _ fun R x hx ↦ ?_
  rw [componentFunctions_apply]
  exact congrArg (fun s ↦ algebraMap k R (g s)) (funext hx)

/-- Two invariant functions that agree on the component `s` of `(N ⋊ Q)ⁿ` have the same product with
the idempotent of this component. -/
theorem componentFunctions_single_mul_eq_of_forall [DecidableEq (Fin n → Q)] {s : Fin n → Q}
    {f h : invariants N φ hφ n}
    (e : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = s i) →
      f.val R x = h.val R x) :
    componentFunctions N φ hφ (Pi.single s 1) * f =
      componentFunctions N φ hφ (Pi.single s 1) * h := by
  ext R x
  simp only [MulMemClass.coe_mul, Pi.mul_apply, componentFunctions_apply]
  by_cases hx : (fun i ↦ (x i).right) = s
  · rw [e R x (congrFun hx)]
  · rw [Pi.single_eq_of_ne hx, map_zero, zero_mul, zero_mul]

/-- Two classes have the form `ι γ f` and `ι γ f'` with one common tuple `γ`. -/
private theorem exists_ι_eq_ι {n₁ n₂ : ℕ} (γ₁ : Fin n₁ → Γ) (γ₂ : Fin n₂ → Γ)
    (f₁ : invariants N φ hφ n₁) (f₂ : invariants N φ hφ n₂) :
    ∃ (γ : Fin (n₁ + n₂) → Γ) (f f' : invariants N φ hφ (n₁ + n₂)),
      ι N φ hφ q γ f = ι N φ hφ q γ₁ f₁ ∧ ι N φ hφ q γ f' = ι N φ hφ q γ₂ f₂ := by
  refine ⟨Fin.append γ₁ γ₂, reindex N φ hφ (Fin.castAdd n₂) f₁,
    reindex N φ hφ (Fin.natAdd n₁) f₂, ?_, ?_⟩
  · rw [ι_reindex, show Fin.append γ₁ γ₂ ∘ Fin.castAdd n₂ = γ₁ from
      funext (Fin.append_left γ₁ γ₂)]
  · rw [ι_reindex, show Fin.append γ₁ γ₂ ∘ Fin.natAdd n₁ = γ₂ from
      funext (Fin.append_right γ₁ γ₂)]

variable {N φ hφ} in
/-- Each element of the presentation is the class of one invariant function at one tuple. -/
theorem exists_ι_eq (x : InvariantWordAlgebra N φ hφ q) :
    ∃ (n : ℕ) (γ : Fin n → Γ) (f : invariants N φ hφ n), ι N φ hφ q γ f = x := by
  obtain ⟨p, rfl⟩ := mk_surjective N φ hφ q x
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Fin.elim0, algebraMap k _ a, ?_⟩
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  | add p p' hp hp' =>
    obtain ⟨_, γ₁, f₁, h₁⟩ := hp
    obtain ⟨_, γ₂, f₂, h₂⟩ := hp'
    obtain ⟨γ, f, f', h, h'⟩ := exists_ι_eq_ι N φ hφ (q := q) γ₁ γ₂ f₁ f₂
    exact ⟨_, γ, f + f', by rw [map_add, map_add, h, h', h₁, h₂]⟩
  | mul_X p i hp =>
    obtain ⟨_, γ₁, f₁, h₁⟩ := hp
    obtain ⟨γ, f, f', h, h'⟩ := exists_ι_eq_ι N φ hφ (q := q) γ₁ i.2.1 f₁ i.2.2
    exact ⟨_, γ, f * f', by rw [map_mul, map_mul, h, h', h₁, ι_apply]⟩

variable {N φ hφ} in
/-- Induction on the elements of the presentation: a property that holds for the classes `ι γ f`
holds for all elements. -/
@[elab_as_elim]
theorem induction_on {motive : InvariantWordAlgebra N φ hφ q → Prop}
    (x : InvariantWordAlgebra N φ hφ q)
    (ι : ∀ {n : ℕ} (γ : Fin n → Γ) (f : invariants N φ hφ n), motive (ι N φ hφ q γ f)) :
    motive x := by
  obtain ⟨_, γ, f, rfl⟩ := exists_ι_eq x
  exact ι γ f

/-- The classes `ι γ f` generate the presentation as an algebra. -/
@[simp]
theorem adjoin_range_ι (q : Γ →* Q) :
    Algebra.adjoin k (⋃ (n : ℕ) (γ : Fin n → Γ), Set.range (ι N φ hφ q γ)) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  induction x using induction_on with
  | ι γ f => exact Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨_, γ, f, rfl⟩)

/-- The evaluation of the polynomial variables kills all algebra and word relations. -/
private theorem span_relation_le_ker {B : Type*} [CommSemiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h) :
    relIdeal N φ hφ q ≤
      RingHom.ker (aeval (R := k) fun p : Generator N φ hφ Γ => F p.2.1 p.2.2).toRingHom := by
  refine Ideal.span_le.mpr fun p hp => ?_
  rw [SetLike.mem_coe]
  cases hp with
  | scalar γ a => exact (RingHom.sub_mem_ker_iff_eq _).mpr (by simp)
  | add γ f h => exact (RingHom.sub_mem_ker_iff_eq _).mpr (by simp)
  | mul γ f h => exact (RingHom.sub_mem_ker_iff_eq _).mpr (by simp)
  | word γ t f h pull =>
    exact (RingHom.sub_mem_ker_iff_eq _).mpr (by
      simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] using compat γ t f h pull)

variable {N φ hφ} in
/-- The homomorphism `lift` for a commutative algebra of values. -/
private def liftComm (q : Γ →* Q) {B : Type*} [CommSemiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h) :
    InvariantWordAlgebra N φ hφ q →ₐ[k] B :=
  Ideal.Quotient.liftₐ (relIdeal N φ hφ q)
    (aeval (R := k) fun p : Generator N φ hφ Γ => F p.2.1 p.2.2)
    fun _ hp => RingHom.mem_ker.mp (span_relation_le_ker N φ hφ F compat hp)

variable {N φ hφ} in
private theorem liftComm_ι {B : Type*} [CommSemiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    liftComm q F compat (ι N φ hφ q γ f) = F γ f := by
  have e := Ideal.Quotient.liftₐ_comp (relIdeal N φ hφ q)
    (aeval (R := k) fun p : Generator N φ hφ Γ => F p.2.1 p.2.2)
    fun _ hp => RingHom.mem_ker.mp (span_relation_le_ker N φ hφ F compat hp)
  rw [ι_apply]
  exact (AlgHom.congr_fun e (X ⟨n, γ, f⟩)).trans (aeval_X _ _)

variable {N φ hφ} in
/-- The values of a compatible family commute, because they are values at one common tuple. -/
private theorem commute_of_compat {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (γ : Fin m → Γ) (δ : Fin n → Γ) (f : invariants N φ hφ m) (h : invariants N φ hφ n) :
    Commute (F γ f) (F δ h) := by
  have key {l : ℕ} (ζ : Fin l → Fin (m + n)) (f : invariants N φ hφ l) :
      F (Fin.append γ δ ∘ ζ) f = F (Fin.append γ δ) (reindex N φ hφ ζ f) := by
    simpa [Function.comp_def] using compat (Fin.append γ δ) (FreeGroup.of ∘ ζ) f
      (reindex N φ hφ ζ f) fun R x _ ↦ by simp [Function.comp_def]
  have hγ : Fin.append γ δ ∘ Fin.castAdd n = γ := funext (Fin.append_left γ δ)
  have hδ : Fin.append γ δ ∘ Fin.natAdd m = δ := funext (Fin.append_right γ δ)
  have hf := key (Fin.castAdd n) f
  have hh := key (Fin.natAdd m) h
  rw [hγ] at hf
  rw [hδ] at hh
  rw [hf, hh]
  exact (Commute.all _ _).map _

variable {N φ hφ} in
/-- The values of a compatible family generate a commutative algebra. -/
private theorem isMulCommutative_adjoin_of_compat {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h) :
    IsMulCommutative (Algebra.adjoin k
      {b | ∃ (n : ℕ) (γ : Fin n → Γ) (f : invariants N φ hφ n), F γ f = b}) :=
  Algebra.isMulCommutative_adjoin k <| by
    rintro _ ⟨_, γ, f, rfl⟩ _ ⟨_, δ, h, rfl⟩ _
    exact commute_of_compat F compat γ δ f h

open scoped IsMulCommutative in
variable {N φ hφ} in
/-- A compatible family of algebra homomorphisms induces an algebra homomorphism. The algebra of
values does not have to be commutative, because the values of a compatible family commute. -/
def lift (q : Γ →* Q) {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h) :
    InvariantWordAlgebra N φ hφ q →ₐ[k] B :=
  let s : Set B := {b | ∃ (n : ℕ) (γ : Fin n → Γ) (f : invariants N φ hφ n), F γ f = b}
  haveI : IsMulCommutative (Algebra.adjoin k s) := isMulCommutative_adjoin_of_compat F compat
  let F' {n} (γ : Fin n → Γ) : invariants N φ hφ n →ₐ[k] Algebra.adjoin k s :=
    (F γ).codRestrict _ fun f ↦ Algebra.subset_adjoin ⟨n, γ, f, rfl⟩
  (Algebra.adjoin k s).val.comp <| liftComm q F' fun γ t f h pull ↦
    Subtype.ext (compat γ t f h pull)

open scoped IsMulCommutative in
variable {N φ hφ} in
/-- The induced homomorphism takes each generator class to its prescribed value. -/
@[simp] theorem lift_ι {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    lift q F compat (ι N φ hφ q γ f) = F γ f := by
  have := isMulCommutative_adjoin_of_compat F compat
  rw [lift, AlgHom.comp_apply]
  exact congrArg Subtype.val <|
    liftComm_ι _ (fun γ t f h pull ↦ Subtype.ext (compat γ t f h pull)) γ f

variable {N φ hφ} in
/-- The induced homomorphism restricts to the prescribed homomorphism at each tuple. -/
@[simp] theorem lift_comp_ι {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (γ : Fin n → Γ) : (lift q F compat).comp (ι N φ hφ q γ) = F γ :=
  AlgHom.ext fun f ↦ lift_ι F compat γ f

variable {N φ hφ} in
/-- Algebra homomorphisms from the presentation agree if they agree on all generator classes. -/
@[ext] theorem hom_ext {B : Type*} [Semiring B] [Algebra k B]
    {f g : InvariantWordAlgebra N φ hφ q →ₐ[k] B}
    (h : ∀ {n} (γ : Fin n → Γ) (a : invariants N φ hφ n),
      f (ι N φ hφ q γ a) = g (ι N φ hφ q γ a)) : f = g := by
  have hm : f.comp (mk N φ hφ q) = g.comp (mk N φ hφ q) :=
    MvPolynomial.algHom_ext fun p => by
      simpa only [ι_apply, AlgHom.comp_apply] using h p.2.1 p.2.2
  exact (AlgHom.cancel_right (mk_surjective N φ hφ q)).mp hm

section Map

variable {Γ' Γ'' : Type*} [Group Γ'] [Group Γ''] {q' : Γ' →* Q} {q'' : Γ'' →* Q}

variable {N φ hφ} in
/-- If a family `F` for `Γ'` is compatible with word substitution as in `lift`, then so is the
family `γ ↦ F (g ∘ γ)` for a homomorphism `g : Γ →* Γ'` over `Q`. -/
theorem comp_freeGroupLift_comp_eq {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ') → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ') (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q' (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (g : Γ →* Γ') (hg : q'.comp g = q) (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
    (f : invariants N φ hφ m) (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    F (g ∘ FreeGroup.lift γ ∘ t) f = F (g ∘ γ) h := by
  have e : g ∘ FreeGroup.lift γ ∘ t = FreeGroup.lift (g ∘ γ) ∘ t :=
    funext fun i ↦ FreeGroup.hom_map_lift g γ (t i)
  rw [e]
  exact compat (g ∘ γ) t f h fun R x hx ↦
    pull R x fun i ↦ (hx i).trans (DFunLike.congr_fun hg (γ i))

variable {N φ hφ} in
/-- The classes at the tuples `g ∘ γ` satisfy the relations for word substitution at `γ`. -/
private theorem ι_comp_lift_comp_eq (g : Γ →* Γ') (hg : q'.comp g = q) (γ : Fin n → Γ)
    (t : Fin m → FreeGroup (Fin n)) (f : invariants N φ hφ m) (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    ι N φ hφ q' (g ∘ FreeGroup.lift γ ∘ t) f = ι N φ hφ q' (g ∘ γ) h :=
  comp_freeGroupLift_comp_eq (fun γ ↦ ι N φ hφ q' γ) ι_freeGroupLift_comp_eq g hg γ t f h pull

/-- The homomorphism induced by a homomorphism `g : Γ →* Γ'` over `Q`. It sends the class of an
invariant function at a tuple `γ` to the class of the same function at the tuple `g ∘ γ`. -/
def map (g : Γ →* Γ') (hg : q'.comp g = q) :
    InvariantWordAlgebra N φ hφ q →ₐ[k] InvariantWordAlgebra N φ hφ q' :=
  lift q (fun γ ↦ ι N φ hφ q' (g ∘ γ)) (ι_comp_lift_comp_eq g hg)

/-- The induced homomorphism sends the class at `γ` to the class at `g ∘ γ`. -/
@[simp]
theorem map_ι (g : Γ →* Γ') (hg : q'.comp g = q) (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    map N φ hφ g hg (ι N φ hφ q γ f) = ι N φ hφ q' (g ∘ γ) f :=
  lift_ι (fun γ ↦ ι N φ hφ q' (g ∘ γ)) (ι_comp_lift_comp_eq g hg) γ f

/-- The induced homomorphism restricts at `γ` to the generator homomorphism at `g ∘ γ`. -/
@[simp]
theorem map_comp_ι (g : Γ →* Γ') (hg : q'.comp g = q) (γ : Fin n → Γ) :
    (map N φ hφ g hg).comp (ι N φ hφ q γ) = ι N φ hφ q' (g ∘ γ) :=
  AlgHom.ext (map_ι N φ hφ g hg γ)

variable {N φ hφ} in
/-- The homomorphism that a compatible family `F` for `Γ'` induces, after the homomorphism that `g`
induces, is the homomorphism of the family `γ ↦ F (g ∘ γ)`. -/
@[simp]
theorem lift_comp_map {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ') → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ') (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q' (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (g : Γ →* Γ') (hg : q'.comp g = q) :
    (lift q' F compat).comp (map N φ hφ g hg) =
      lift q (fun γ ↦ F (g ∘ γ)) (comp_freeGroupLift_comp_eq F compat g hg) :=
  hom_ext fun γ f ↦ by
    rw [AlgHom.comp_apply, map_ι, lift_ι]
    exact (lift_ι (fun γ ↦ F (g ∘ γ)) (comp_freeGroupLift_comp_eq F compat g hg) γ f).symm

variable {N φ hφ} in
/-- The value of the homomorphism that a compatible family `F` for `Γ'` induces, at an element that
comes from `Γ`. -/
@[simp]
theorem lift_map {B : Type*} [Semiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ') → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ') (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q' (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (g : Γ →* Γ') (hg : q'.comp g = q) (x : InvariantWordAlgebra N φ hφ q) :
    lift q' F compat (map N φ hφ g hg x) =
      lift q (fun γ ↦ F (g ∘ γ)) (comp_freeGroupLift_comp_eq F compat g hg) x :=
  AlgHom.congr_fun (lift_comp_map F compat g hg) x

/-- The identity of `Γ` induces the identity. -/
@[simp]
theorem map_id : map N φ hφ (MonoidHom.id Γ) (MonoidHom.comp_id q) = AlgHom.id k _ :=
  hom_ext fun γ f ↦ map_ι N φ hφ (MonoidHom.id Γ) (MonoidHom.comp_id q) γ f

/-- A composite homomorphism induces the composite of the induced homomorphisms. -/
theorem map_comp (g : Γ →* Γ') (hg : q'.comp g = q) (g' : Γ' →* Γ'') (hg' : q''.comp g' = q') :
    map N φ hφ (g'.comp g) (by rw [← MonoidHom.comp_assoc, hg', hg]) =
      (map N φ hφ g' hg').comp (map N φ hφ g hg) :=
  hom_ext fun γ f ↦ by
    rw [AlgHom.comp_apply, map_ι, map_ι, map_ι, MonoidHom.coe_comp, Function.comp_assoc]

/-- Two successive induced homomorphisms agree with the one that the composite induces. -/
@[simp]
theorem map_map (g : Γ →* Γ') (hg : q'.comp g = q) (g' : Γ' →* Γ'') (hg' : q''.comp g' = q')
    (x : InvariantWordAlgebra N φ hφ q) :
    map N φ hφ g' hg' (map N φ hφ g hg x) =
      map N φ hφ (g'.comp g) (by rw [← MonoidHom.comp_assoc, hg', hg]) x :=
  (AlgHom.congr_fun (map_comp N φ hφ g hg g' hg') x).symm

/-- A surjective homomorphism of groups over `Q` induces a surjective homomorphism of algebras. -/
theorem map_surjective {g : Γ →* Γ'} (hg : q'.comp g = q) (h : Function.Surjective g) :
    Function.Surjective (map N φ hφ g hg) := fun y ↦ by
  obtain ⟨n, γ, f, rfl⟩ := exists_ι_eq y
  obtain ⟨γ, rfl⟩ := h.comp_left γ
  exact ⟨ι N φ hφ q γ f, map_ι N φ hφ g hg γ f⟩

/-- The isomorphism induced by an isomorphism of groups over `Q`. -/
def congr (e : Γ ≃* Γ') (he : q'.comp e.toMonoidHom = q) :
    InvariantWordAlgebra N φ hφ q ≃ₐ[k] InvariantWordAlgebra N φ hφ q' :=
  have he' : q.comp e.symm.toMonoidHom = q' :=
    MonoidHom.ext fun x ↦ by simp [← he]
  .ofAlgHom (map N φ hφ e.toMonoidHom he) (map N φ hφ e.symm.toMonoidHom he')
    (hom_ext fun γ f ↦ by simp [← Function.comp_assoc])
    (hom_ext fun γ f ↦ by simp [← Function.comp_assoc])

/-- The induced isomorphism sends the class at `γ` to the class at `e ∘ γ`. -/
@[simp]
theorem congr_ι (e : Γ ≃* Γ') (he : q'.comp e.toMonoidHom = q) (γ : Fin n → Γ)
    (f : invariants N φ hφ n) :
    congr N φ hφ e he (ι N φ hφ q γ f) = ι N φ hφ q' (e ∘ γ) f :=
  map_ι N φ hφ e.toMonoidHom he γ f

/-- The inverse of the induced isomorphism sends the class at `γ` to the class at `e.symm ∘ γ`. -/
@[simp]
theorem congr_symm_ι (e : Γ ≃* Γ') (he : q'.comp e.toMonoidHom = q) (γ : Fin n → Γ')
    (f : invariants N φ hφ n) :
    (congr N φ hφ e he).symm (ι N φ hφ q' γ f) = ι N φ hφ q (e.symm ∘ γ) f := by
  rw [AlgEquiv.symm_apply_eq, congr_ι, ← Function.comp_assoc, MulEquiv.self_comp_symm,
    Function.id_comp]

/-- The induced isomorphism is the homomorphism that `e` induces. -/
@[simp]
theorem toAlgHom_congr (e : Γ ≃* Γ') (he : q'.comp e.toMonoidHom = q) :
    (congr N φ hφ e he : InvariantWordAlgebra N φ hφ q →ₐ[k] InvariantWordAlgebra N φ hφ q') =
      map N φ hφ e.toMonoidHom he :=
  hom_ext fun γ f ↦ (congr_ι N φ hφ e he γ f).trans (map_ι N φ hφ e.toMonoidHom he γ f).symm

/-- The identity of `Γ` induces the identity isomorphism. -/
@[simp]
theorem congr_refl :
    congr N φ hφ (MulEquiv.refl Γ) (MonoidHom.comp_id q) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext fun γ f ↦
    congr_ι N φ hφ (MulEquiv.refl Γ) (MonoidHom.comp_id q) γ f

/-- The inverse isomorphism of groups induces the inverse isomorphism of algebras. -/
theorem congr_symm (e : Γ ≃* Γ') (he : q'.comp e.toMonoidHom = q) :
    (congr N φ hφ e he).symm =
      congr N φ hφ e.symm (MonoidHom.ext fun x ↦ by simp [← he]) :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext fun γ f ↦
    (congr_symm_ι N φ hφ e he γ f).trans (congr_ι N φ hφ e.symm _ γ f).symm

/-- A composite of isomorphisms of groups induces the composite of the induced isomorphisms. -/
theorem congr_trans (e : Γ ≃* Γ') (he : q'.comp e.toMonoidHom = q) (e' : Γ' ≃* Γ'')
    (he' : q''.comp e'.toMonoidHom = q') :
    (congr N φ hφ e he).trans (congr N φ hφ e' he') =
      congr N φ hφ (e.trans e') (MonoidHom.ext fun x ↦ by simp [← he, ← he']) :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext fun γ f ↦
    (congrArg (congr N φ hφ e' he') (congr_ι N φ hφ e he γ f)).trans <|
      (congr_ι N φ hφ e' he' (e ∘ γ) f).trans (congr_ι N φ hφ (e.trans e') _ γ f).symm

end Map

end InvariantWordAlgebra
end
end TauCeti
