/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Restricting a representation to an invariant submodule

An algebra map `φ : A →ₐ[R] Module.End S M` whose image preserves an `S`-submodule `p` restricts to
an algebra map `A →ₐ[R] Module.End S p`, sending `a` to the restriction of `φ a`. This is the
algebra-map form of `LinearMap.restrict`; it presents an invariant subspace of a representation,
such as an eigenspace of a central or commuting element, as a representation in its own right.

For two nested invariant submodules, `LinearMap.conj_restrict_restrict_comapSubtypeEquivOfLe`
identifies the restriction in two steps with direct restriction. If the endomorphism fixes
each vector in a submodule, `LinearMap.restrict_eq_one_of_forall_apply_eq` gives the identity
on that submodule.

## Main definitions

* `AlgHom.restrictEnd`: the restriction of `φ` to an invariant submodule `p`.
-/

public section

namespace AlgHom

variable {R S A M : Type*} [CommSemiring R] [Semiring S] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module S M] [Module R M] [SMul R S] [SMulCommClass S R M]
  [IsScalarTower R S M]

/-- An algebra map `φ` into the endomorphisms of `M` whose image preserves a submodule `p`
restricts to an algebra map into the endomorphisms of `p`, sending `a` to the restriction of
`φ a`. -/
def restrictEnd (φ : A →ₐ[R] Module.End S M) (p : Submodule S M)
    (hp : ∀ a, ∀ x ∈ p, φ a x ∈ p) : A →ₐ[R] Module.End S p where
  toFun a := (φ a).restrict (hp a)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
  commutes' r := by ext; simp [LinearMap.restrict_apply]

/-- The action of a single element in the restricted algebra action is its endomorphism
restricted to the invariant submodule. -/
theorem restrictEnd_apply (φ : A →ₐ[R] Module.End S M) (p : Submodule S M)
    (hp : ∀ a, ∀ x ∈ p, φ a x ∈ p) (a : A) :
    φ.restrictEnd p hp a = (φ a).restrict (hp a) :=
  (rfl)

@[simp]
theorem coe_restrictEnd_apply (φ : A →ₐ[R] Module.End S M) (p : Submodule S M)
    (hp : ∀ a, ∀ x ∈ p, φ a x ∈ p) (a : A) (x : p) :
    (φ.restrictEnd p hp a x : M) = φ a x :=
  (rfl)

end AlgHom

/-- A unipotent endomorphism restricts to a unipotent endomorphism
on every invariant submodule. -/
theorem Module.End.isNilpotent_restrict_sub_one {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {D : Submodule R M} {F : Module.End R M}
    (hd : ∀ x ∈ D, F x ∈ D) (hu : IsNilpotent (F - 1)) :
    IsNilpotent (F.restrict hd - 1) := by
  have h1 : Set.MapsTo (1 : Module.End R M) D D := fun _ hx ↦ hx
  have he : (1 : Module.End R D) = (1 : Module.End R M).restrict h1 := by
    -- Both maps return the input subtype with the same underlying value.
    exact LinearMap.ext fun _ ↦ Subtype.ext rfl
  rw [he, LinearMap.restrict_sub hd h1]
  exact Module.End.isNilpotent.restrict _ hu

namespace LinearMap

/-- Restricting an endomorphism to a submodule of fixed vectors gives the identity. -/
theorem restrict_eq_one_of_forall_apply_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {F : Module.End R M} {D : Submodule R M} (hf : ∀ x ∈ D, F x = x) :
    F.restrict (p := D) (q := D) (fun x hx ↦ (hf x hx).symm ▸ hx) = 1 :=
  LinearMap.ext fun x ↦ Subtype.ext (hf x x.property)

/-- For nested invariant submodules, the canonical equivalence takes restriction
in two steps to direct restriction. -/
theorem conj_restrict_restrict_comapSubtypeEquivOfLe {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {F : Module.End R M} {A D : Submodule R M}
    (hle : A ≤ D) (ha : ∀ x ∈ A, F x ∈ A) (hd : ∀ x ∈ D, F x ∈ D) :
    (Submodule.comapSubtypeEquivOfLe hle).conj
      ((F.restrict hd).restrict (p := A.comap D.subtype) (q := A.comap D.subtype)
        (fun x hx ↦ ha x.val hx)) = F.restrict ha := by
  exact LinearMap.ext fun _ ↦ Subtype.ext rfl

end LinearMap
