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

/-!
# Invariant functions and word relations

Let `N` be a group functor on commutative `k`-algebras with an action of an abstract group `Q`, and
let `q : Γ →* Q` be a homomorphism of groups. This file presents a commutative `k`-algebra by
generators and relations. A generator is a tuple `γ : Fin n → Γ` with a natural function `f` on
`n`-tuples in `N ⋊ Q` that is invariant under simultaneous conjugation by `N`. The relations say
that a generator is a `k`-algebra homomorphism in `f`, and that substitution of words in the
tuple agrees with substitution in the function, on the component of `(N ⋊ Q)ⁿ` given by `q ∘ γ`.

This is the form of the algebra of excursion operators of V. Lafforgue that Fargues and Scholze use:
a homomorphism out of it is a compatible family of homomorphisms on invariant functions.

## Main results

* `TauCeti.InvariantWordAlgebra.points`: the functor of points of the semidirect product.
* `TauCeti.InvariantWordAlgebra.invariants`: the algebra of natural invariant functions.
* `TauCeti.InvariantWordAlgebra.mem_invariants`: the two conditions on an invariant function.
* `TauCeti.InvariantWordAlgebra.Generator`: the polynomial variable index type.
* `TauCeti.InvariantWordAlgebra.Relation`: the algebra and word relations.
* `TauCeti.InvariantWordAlgebra`: the presented quotient algebra.
* `TauCeti.InvariantWordAlgebra.ι`: the algebra homomorphism at a tuple.
* `TauCeti.InvariantWordAlgebra.ι_apply`: its formula on invariant functions.
* `TauCeti.InvariantWordAlgebra.word`: compatibility with word substitution.
* `TauCeti.InvariantWordAlgebra.reindex`: compatibility with reindexing.
* `TauCeti.InvariantWordAlgebra.lift`: the homomorphism induced by a compatible family.
* `TauCeti.InvariantWordAlgebra.lift_ι`: its value on generator classes.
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

/-- Natural functions on tuples invariant under conjugation by the group of points. -/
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

/-- A function on tuples is invariant if it is natural in the algebra and unchanged by simultaneous
conjugation by points of `N`. -/
theorem mem_invariants {n : ℕ}
    {f : ∀ R : CommAlgCat.{u} k, (Fin n → (points N φ hφ).obj R) → R} :
    f ∈ invariants N φ hφ n ↔
      (∀ {R S : CommAlgCat.{u} k} (a : R ⟶ S) x,
        a.hom (f R x) = f S ((points N φ hφ).map a ∘ x)) ∧
      ∀ R (g : N.obj R) x, f R (MulAut.conj (SemidirectProduct.inl g) ∘ x) = f R x :=
  Iff.rfl

/-- A tuple in the group together with an invariant function on tuples of that length. -/
abbrev Generator (Γ : Type w) := Σ n : ℕ, (Fin n → Γ) × invariants N φ hφ n

/-- Algebra relations and word substitution relations on the prescribed quotient component. -/
inductive Relation (q : Γ →* Q) : MvPolynomial (Generator N φ hφ Γ) k → Prop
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

end InvariantWordAlgebra

/-- The polynomial algebra modulo the algebra and word substitution relations. -/
abbrev InvariantWordAlgebra (q : Γ →* Q) :=
  MvPolynomial (InvariantWordAlgebra.Generator N φ hφ Γ) k ⧸
    Ideal.span {p | InvariantWordAlgebra.Relation N φ hφ q p}

namespace InvariantWordAlgebra

variable {m n : ℕ} {q : Γ →* Q}

/-- The algebra homomorphism sending an invariant function to its class at a tuple. -/
def ι (q : Γ →* Q) (γ : Fin n → Γ) :
    invariants N φ hφ n →ₐ[k] InvariantWordAlgebra N φ hφ q where
  toFun f := Ideal.Quotient.mk _ (X ⟨n, γ, f⟩)
  map_mul' f h := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.mul γ f h))
  map_add' f h := by
    rw [← map_add]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.add γ f h))
  map_zero' := Ideal.Quotient.eq.mpr <| Ideal.subset_span <| by
    simpa using Relation.scalar (N := N) (φ := φ) (hφ := hφ) (q := q) γ (0 : k)
  map_one' := Ideal.Quotient.eq.mpr <| Ideal.subset_span <| by
    simpa using Relation.scalar (N := N) (φ := φ) (hφ := hφ) (q := q) γ (1 : k)
  commutes' a :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.scalar γ a))

/-- The class map evaluated on an invariant function is the class of its polynomial variable. -/
theorem ι_apply (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    ι N φ hφ q γ f = Ideal.Quotient.mk _ (X ⟨n, γ, f⟩) :=
  (rfl)

/-- Compatible substitution of words preserves generator classes. -/
theorem word (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
    (f : invariants N φ hφ m) (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    ι N φ hφ q (FreeGroup.lift γ ∘ t) f = ι N φ hφ q γ h :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span (Relation.word γ t f h pull))

/-- Compatible reindexing preserves generator classes. -/
theorem reindex (γ : Fin n → Γ) (g : Fin m → Fin n) (f : invariants N φ hφ m)
    (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), f.val R (x ∘ g) = h.val R x) :
    ι N φ hφ q (γ ∘ g) f = ι N φ hφ q γ h := by
  simpa [Function.comp_def] using word N φ hφ (q := q) γ (FreeGroup.of ∘ g) f h
    (by intro R x _; simpa [Function.comp_def] using pull R x)

/-- A compatible family of algebra homomorphisms induces an algebra homomorphism. -/
def lift {B : Type*} [CommRing B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h) :
    InvariantWordAlgebra N φ hφ q →ₐ[k] B := by
  let ev : MvPolynomial (Generator N φ hφ Γ) k →ₐ[k] B :=
    aeval fun p => F p.2.1 p.2.2
  have kill : Ideal.span {p | Relation N φ hφ q p} ≤ RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    cases hp with
    | scalar γ a => simp [ev]
    | add γ f h => simp [ev]
    | mul γ f h => simp [ev]
    | word γ t f h pull => simp [ev, compat γ t f h pull]
  exact Ideal.Quotient.liftₐ _ ev (fun _ hp => RingHom.mem_ker.mp (kill hp))

/-- The induced homomorphism takes each generator class to its prescribed value. -/
@[simp] theorem lift_ι {B : Type*} [CommRing B] [Algebra k B]
    (F : ∀ {n}, (Fin n → Γ) → invariants N φ hφ n →ₐ[k] B)
    (compat : ∀ {m n} (γ : Fin n → Γ) (t : Fin m → FreeGroup (Fin n))
      (f : invariants N φ hφ m) (h : invariants N φ hφ n),
      (∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
        f.val R (FreeGroup.lift x ∘ t) = h.val R x) → F (FreeGroup.lift γ ∘ t) f = F γ h)
    (γ : Fin n → Γ) (f : invariants N φ hφ n) :
    lift N φ hφ (q := q) F compat (ι N φ hφ q γ f) = F γ f := by
  -- Evaluate the polynomial variable representing the given tuple and function.
  change aeval (fun p : Generator N φ hφ Γ => F p.2.1 p.2.2) (X ⟨n, γ, f⟩) = _
  exact aeval_X _ _

/-- Algebra homomorphisms from the presentation agree if they agree on all generator classes. -/
theorem hom_ext {B : Type*} [CommRing B] [Algebra k B]
    {f g : InvariantWordAlgebra N φ hφ q →ₐ[k] B}
    (h : ∀ {n} (γ : Fin n → Γ) (a : invariants N φ hφ n),
      f (ι N φ hφ q γ a) = g (ι N φ hφ q γ a)) : f = g := by
  have eq : f.comp (Ideal.Quotient.mkₐ k _) = g.comp (Ideal.Quotient.mkₐ k _) := by
    apply MvPolynomial.algHom_ext
    intro p
    exact h p.2.1 p.2.2
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun eq p

end InvariantWordAlgebra
end
end TauCeti
