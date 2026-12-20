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
* `TauCeti.InvariantWordAlgebra.invariants`: the algebra of natural invariant functions.
* `TauCeti.InvariantWordAlgebra.mem_invariants`: the two conditions on an invariant function.
* `TauCeti.InvariantWordAlgebra`: the presented quotient algebra, with its `CommRing` and
  `Algebra k` instances.
* `TauCeti.InvariantWordAlgebra.ι`: the algebra homomorphism at a tuple.
* `TauCeti.InvariantWordAlgebra.ι_freeGroupLift_comp_eq`: compatibility with word substitution.
* `TauCeti.InvariantWordAlgebra.ι_comp_eq`: compatibility with reindexing.
* `TauCeti.InvariantWordAlgebra.lift`: the homomorphism induced by a compatible family.
* `TauCeti.InvariantWordAlgebra.lift_ι` and `TauCeti.InvariantWordAlgebra.lift_comp_ι`: its value on
  generator classes.
* `TauCeti.InvariantWordAlgebra.hom_ext`: uniqueness of maps given their generator values.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3 and Definition VIII.3.4.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719-891.
-/

public section

open CategoryTheory MvPolynomial

universe u w

namespace TauCeti

noncomputable section

variable {k : Type u} [CommRing k] {Γ : Type w} [Group Γ] {Q : Type u} [Group Q]
variable (N : CommAlgCat.{u} k ⥤ GrpCat.{u})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))

namespace InvariantWordAlgebra

/-- The functor of points of the semidirect product of `N` by the constant group `Q`. -/
abbrev points : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  GrpCat.semidirectProductFunctor N
    ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of Q)) φ fun _ _ a q n ↦ hφ a q n

/-- Natural functions on tuples invariant under simultaneous conjugation by points of `N`. -/
def invariants (n : ℕ) :
    Subalgebra k (∀ R : CommAlgCat.{u} k, (Fin n → (points N φ hφ).obj R) → R) where
  carrier := {f | (∀ {R S : CommAlgCat.{u} k} (a : R ⟶ S) x,
    a.hom (f R x) = f S ((points N φ hφ).map a ∘ x)) ∧
    ∀ R (g : N.obj R) x, f R (MulAut.conj (SemidirectProduct.inl g) ∘ x) = f R x}
  add_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun a x => (map_add a.hom _ _).trans (congrArg₂ (· + ·) (hf a x) (hh a x)),
      fun R g x => congrArg₂ (· + ·) (hf' R g x) (hh' R g x)⟩
  mul_mem' := by
    rintro f h ⟨hf, hf'⟩ ⟨hh, hh'⟩
    exact ⟨fun a x => (map_mul a.hom _ _).trans (congrArg₂ (· * ·) (hf a x) (hh a x)),
      fun R g x => congrArg₂ (· * ·) (hf' R g x) (hh' R g x)⟩
  algebraMap_mem' c := ⟨fun a _ => a.hom.commutes c, fun _ _ _ => rfl⟩

variable {N φ hφ} in
/-- A function on tuples is invariant if it is natural in the algebra and unchanged by simultaneous
conjugation by points of `N`. -/
@[simp]
theorem mem_invariants {n : ℕ}
    {f : ∀ R : CommAlgCat.{u} k, (Fin n → (points N φ hφ).obj R) → R} :
    f ∈ invariants N φ hφ n ↔
      (∀ {R S : CommAlgCat.{u} k} (a : R ⟶ S) x,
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

/-- The class map into the quotient of the polynomial algebra. It is the body of `ι`. -/
private def ιQuot (q : Γ →* Q) (γ : Fin n → Γ) :
    invariants N φ hφ n →ₐ[k] MvPolynomial (Generator N φ hφ Γ) k ⧸ relIdeal N φ hφ q where
  toFun f := Ideal.Quotient.mk _ (X ⟨n, γ, f⟩)
  map_mul' f h := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.mul γ f h))
  map_add' f h := by
    rw [← map_add]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.add γ f h))
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (relIdeal N φ hφ q))]
    exact Ideal.Quotient.eq.mpr <| Ideal.subset_span <| by
      simpa using Relation.scalar (N := N) (φ := φ) (hφ := hφ) (q := q) γ (0 : k)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (relIdeal N φ hφ q))]
    exact Ideal.Quotient.eq.mpr <| Ideal.subset_span <| by
      simpa using Relation.scalar (N := N) (φ := φ) (hφ := hφ) (q := q) γ (1 : k)
  commutes' a := by
    rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.scalar γ a))

/-- The quotient map of the presentation. The lemmas `ι_apply`, `mk_eq_mk`, `mk_surjective` and
`lift_mk` below are the only places that unfold `ι` and `lift`. -/
private def mk (q : Γ →* Q) :
    MvPolynomial (Generator N φ hφ Γ) k →ₐ[k] InvariantWordAlgebra N φ hφ q :=
  Ideal.Quotient.mkₐ k (relIdeal N φ hφ q)

private theorem mk_surjective (q : Γ →* Q) : Function.Surjective (mk N φ hφ q) :=
  Ideal.Quotient.mk_surjective

private theorem mk_eq_mk {p p' : MvPolynomial (Generator N φ hφ Γ) k}
    (h : Relation N φ hφ q (p - p')) : mk N φ hφ q p = mk N φ hφ q p' :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span h)

/-- The algebra homomorphism sending an invariant function to its class at a tuple. -/
def ι (q : Γ →* Q) (γ : Fin n → Γ) :
    invariants N φ hφ n →ₐ[k] InvariantWordAlgebra N φ hφ q :=
  ιQuot N φ hφ q γ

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

variable {N φ hφ} in
/-- Induction on the elements of the presentation: a property that holds for the scalars and for the
classes `ι γ f`, and that is stable under sums and products, holds for all elements. -/
@[elab_as_elim]
theorem induction_on {motive : InvariantWordAlgebra N φ hφ q → Prop}
    (x : InvariantWordAlgebra N φ hφ q) (algebraMap : ∀ a : k, motive (algebraMap k _ a))
    (ι : ∀ {n : ℕ} (γ : Fin n → Γ) (f : invariants N φ hφ n), motive (ι N φ hφ q γ f))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive x := by
  obtain ⟨p, rfl⟩ := mk_surjective N φ hφ q x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact algebraMap a
  | add p p' hp hp' =>
    rw [map_add]
    exact add _ _ hp hp'
  | mul_X p i hp =>
    rw [map_mul]
    have hi := ι i.2.1 i.2.2
    rw [ι_apply] at hi
    exact mul _ _ hp hi

/-- The classes `ι γ f` generate the presentation as an algebra. -/
@[simp]
theorem adjoin_range_ι (q : Γ →* Q) :
    Algebra.adjoin k (⋃ (n : ℕ) (γ : Fin n → Γ), Set.range (ι N φ hφ q γ)) = ⊤ := by
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  induction x using induction_on with
  | algebraMap a => exact Subalgebra.algebraMap_mem _ a
  | ι γ f => exact Algebra.subset_adjoin (Set.mem_iUnion₂.mpr ⟨_, γ, f, rfl⟩)
  | add x y hx hy => exact add_mem hx hy
  | mul x y hx hy => exact mul_mem hx hy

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
/-- A compatible family of algebra homomorphisms induces an algebra homomorphism. -/
def lift (q : Γ →* Q) {B : Type*} [CommSemiring B] [Algebra k B]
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
private theorem lift_mk {B : Type*} [CommSemiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (p : MvPolynomial (Generator N φ hφ Γ) k) :
    lift q F compat (mk N φ hφ q p) =
      aeval (R := k) (fun p : Generator N φ hφ Γ => F p.2.1 p.2.2) p :=
  rfl

variable {N φ hφ} in
/-- The induced homomorphism takes each generator class to its prescribed value. -/
@[simp] theorem lift_ι {B : Type*} [CommSemiring B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    lift q F compat (ι N φ hφ q γ f) = F γ f := by
  rw [ι_apply, lift_mk, aeval_X]

variable {N φ hφ} in
/-- The induced homomorphism restricts to the prescribed homomorphism at each tuple. -/
@[simp] theorem lift_comp_ι {B : Type*} [CommSemiring B] [Algebra k B]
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
  refine AlgHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := mk_surjective N φ hφ q x
  exact AlgHom.congr_fun hm p

end InvariantWordAlgebra
end
end TauCeti
