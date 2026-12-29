/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
import Mathlib.Algebra.Group.Pi.Torsion

/-!
# Transport and flipping of homomorphisms

For a homomorphism `f : M →* N` and a commutative monoid `P`, Mathlib's `MonoidHom.compHom' f` is
precomposition with `f`, as a homomorphism `(N →* P) →* M →* P`. This file records that it is
bijective as soon as `f` is: `Hom(-, P)` takes isomorphisms to isomorphisms. The bundled form of
this fact is Mathlib's `MulEquiv.monoidHomCongrLeft`; the statement here is the one to use when
the isomorphism is given as a homomorphism known to be bijective, and the precomposition map is
the unbundled `compHom'`.

Dually, for `f : N →* P` between commutative monoids, `MonoidHom.compHom f` is postcomposition with
`f`, as a homomorphism `(M →* N) →* M →* P`. It is bijective as soon as `f` is injective and its
range contains every `n`-th root of unity of `P`, provided every element of `M` satisfies
`a ^ n = 1`: a homomorphism out of `M` takes values in the `n`-th roots of unity, so `Hom(M, -)`
sees such an `f` as an isomorphism. This is the form in which an injection of coefficient groups
whose image is the `n`-torsion induces bijections on duals.

Homomorphisms into a torsion-free commutative monoid form a torsion-free monoid, as they embed
into the torsion-free monoid of all functions. With `TauCeti.IsAddTorsionFree.to_twoUniqueSums`
this gives unique sums on a character lattice `N →+ ℤ`, as used for monoid algebras of characters.

The same transport principle applies to biadditive pairings: bijective changes of both variables
and of the target preserve bijectivity of the curried homomorphism.
Flipping a biadditive pairing also preserves equivariance under a common scalar action.

## Main results

* `MonoidHom.compHom'_bijective`, `AddMonoidHom.compHom'_bijective`: precomposition with a bijective
  homomorphism is bijective on homomorphisms into a commutative monoid.
* `MonoidHom.compHom_bijective_of_forall_pow_eq_one`,
  `AddMonoidHom.compHom_bijective_of_forall_nsmul_eq_zero`: postcomposition with an injective
  homomorphism onto the `n`-th roots of unity is bijective on homomorphisms out of a monoid killed
  by `n`.
* `MonoidHom.compHom_bijective`, `AddMonoidHom.compHom_bijective`: postcomposition with a bijective
  homomorphism is bijective on homomorphisms out of any unital magma.
* `AddMonoidHom.bijective_of_bijective_pairing`: bijectivity of a curried biadditive pairing is
  preserved by bijective changes of variables and target.
* `MonoidHom.instIsMulTorsionFree`, `AddMonoidHom.instIsAddTorsionFree`: homomorphisms into a
  torsion-free commutative monoid form a torsion-free monoid.
* `AddMonoidHom.flip_map_smul`: flipping a biadditive pairing preserves equivariance.
* `TauCeti.forall_eq_zero_and_exists_eq_of_bijective_of_addEquiv`: a pairing that reads, through
  additive equivalences, as a bijective curried homomorphism separates the points of its second
  argument, and every homomorphism out of its first argument is pairing with some point.
-/

public section

namespace TauCeti

variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [CommMonoid P]

/-- Precomposition with a bijective homomorphism is bijective on homomorphisms into a commutative
monoid: `Hom(-, P)` takes isomorphisms to isomorphisms. The inverse is precomposition with the
inverse bijection. -/
@[to_additive /-- Precomposition with a bijective homomorphism is bijective on homomorphisms into
a commutative additive monoid: `Hom(-, P)` takes isomorphisms to isomorphisms. The inverse is
precomposition with the inverse bijection. -/]
theorem _root_.MonoidHom.compHom'_bijective {f : M →* N} (hf : Function.Bijective f) :
    Function.Bijective (MonoidHom.compHom' f : (N →* P) →* M →* P) := by
  convert (MulEquiv.ofBijective f hf).symm.monoidHomCongrLeft.bijective using 1
  ext φ m
  simp

/-- Postcomposition with a bijective homomorphism `f : N →* P` is bijective on homomorphisms out
of any unital magma: `Hom(M, -)` takes isomorphisms to isomorphisms. The bundled form is Mathlib's
`MulEquiv.monoidHomCongrRight`. -/
@[to_additive /-- Postcomposition with a bijective homomorphism `f : N →+ P` is bijective on
homomorphisms out of any additive unital magma: `Hom(M, -)` takes isomorphisms to isomorphisms.
The bundled form is Mathlib's `AddEquiv.addMonoidHomCongrRight`. -/]
theorem _root_.MonoidHom.compHom_bijective {M N P : Type*} [MulOneClass M] [CommMonoid N]
    [CommMonoid P] {f : N →* P} (hf : Function.Bijective f) :
    Function.Bijective (MonoidHom.compHom f : (M →* N) →* M →* P) := by
  convert (MulEquiv.ofBijective f hf).monoidHomCongrRight.bijective using 1
  ext φ m
  simp

/-- Bijectivity of a curried biadditive pairing is preserved by bijective changes of variables
and target. -/
theorem _root_.AddMonoidHom.bijective_of_bijective_pairing
    {X X' Y Y' Z Z' : Type*}
    [AddZero X] [AddZero X'] [AddZeroClass Y] [AddZeroClass Y']
    [AddCommMonoid Z] [AddCommMonoid Z']
    (P : X →+ Y →+ Z) (P' : X' →+ Y' →+ Z')
    (eX : X' →+ X) (eY : Y' →+ Y) (eZ : Z →+ Z')
    (hX : Function.Bijective eX) (hY : Function.Bijective eY)
    (hZ : Function.Bijective eZ) (hP : Function.Bijective P)
    (hcomm : ∀ x y, P' x y = eZ (P (eX x) (eY y))) :
    Function.Bijective P' := by
  have h : (P' : X' → Y' →+ Z') =
      (AddMonoidHom.compHom eZ : (Y' →+ Z) → Y' →+ Z') ∘
        (AddMonoidHom.compHom' eY) ∘ P ∘ eX := by
    funext x
    ext y
    simpa using hcomm x y
  rw [h]
  exact (AddMonoidHom.compHom_bijective hZ).comp
    ((AddMonoidHom.compHom'_bijective hY).comp (hP.comp hX))

/-- A pairing `pair : X → Y → Z` that reads, through additive equivalences `eX` and `eY`, as a
bijective curried homomorphism `α : Y₀ → (X₀ →+ Z)` separates the points of its second argument,
and every homomorphism `X →+ Z` is pairing with some point of `Y`. -/
theorem forall_eq_zero_and_exists_eq_of_bijective_of_addEquiv {X Y X₀ Y₀ Z : Type*}
    [AddZeroClass X] [AddZeroClass Y] [AddZeroClass X₀] [AddZeroClass Y₀] [AddCommMonoid Z]
    (pair : X → Y → Z) (eX : X₀ ≃+ X) (eY : Y₀ ≃+ Y) (α : Y₀ →+ X₀ →+ Z)
    (hα : Function.Bijective α) (h : ∀ x y, pair (eX x) (eY y) = α y x) :
    (∀ y : Y, (∀ x : X, pair x y = 0) → y = 0) ∧
      ∀ ψ : X →+ Z, ∃ y : Y, ∀ x : X, pair x y = ψ x := by
  refine ⟨fun y hy => ?_, fun ψ => ?_⟩
  · have hα0 : α (eY.symm y) = α 0 := by
      ext x
      rw [← h, eY.apply_symm_apply, map_zero, zero_apply]
      exact hy _
    rw [← eY.apply_symm_apply y, hα.1 hα0, map_zero]
  · obtain ⟨y, hy⟩ := hα.2 (ψ.comp eX.toAddMonoidHom)
    refine ⟨eY y, fun x => ?_⟩
    rw [← eX.apply_symm_apply x, h, hy, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]

/-- Postcomposition with an injective homomorphism `f : N →* P` is bijective on homomorphisms out
of a monoid `M` all of whose elements satisfy `a ^ n = 1`, provided the range of `f` contains every
`n`-th root of unity of `P`: every homomorphism `M →* P` takes values in the `n`-th roots of unity,
hence in the range of `f`, and so lifts uniquely through `f`. -/
@[to_additive /-- Postcomposition with an injective homomorphism `f : N →+ P` is bijective on
homomorphisms out of an additive monoid `M` all of whose elements satisfy `n • a = 0`, provided the
range of `f` contains every element of `P` killed by `n`: every homomorphism `M →+ P` takes values
in the `n`-torsion, hence in the range of `f`, and so lifts uniquely through `f`. -/]
theorem _root_.MonoidHom.compHom_bijective_of_forall_pow_eq_one {M N P : Type*} [Monoid M]
    [CommMonoid N] [CommMonoid P] {f : N →* P} (hf : Function.Injective f) {n : ℕ}
    (hM : ∀ a : M, a ^ n = 1) (hf' : ∀ y : P, y ^ n = 1 → ∃ x, f x = y) :
    Function.Bijective (MonoidHom.compHom f : (M →* N) →* M →* P) := by
  apply (Function.bijective_iff_existsUnique _).2
  intro ψ
  simpa only [MonoidHom.ext_iff, MonoidHom.compHom_apply_apply, MonoidHom.comp_apply] using
    (ψ.existsUnique_comp_eq_iff_of_injective f hf).mpr
      fun a => hf' (ψ a) (by rw [← map_pow, hM, map_one])

end TauCeti

/-- A group homomorphism equals its pointwise inverse exactly when it takes the same value at
each element and its inverse. -/
@[to_additive /-- An additive group homomorphism equals its pointwise negative exactly when it
takes the same value at each element and its negative. -/]
theorem MonoidHom.inv_eq_self_iff_forall_apply_inv_eq {G H : Type*} [Group G] [CommGroup H]
    (f : G →* H) : f⁻¹ = f ↔ ∀ x, f x⁻¹ = f x := by
  simp only [MonoidHom.ext_iff, inv_apply, map_inv]

/-- When every group element is a square, only the trivial homomorphism is invariant
under inversion. -/
@[to_additive /-- When every additive group element is a double, only the zero homomorphism
is invariant under negation. -/]
theorem MonoidHom.forall_apply_inv_eq_iff_eq_one {G M : Type*} [Group G] [MulOneClass M]
    (hG : ∀ g : G, IsSquare g) (f : G →* M) : (∀ g, f g⁻¹ = f g) ↔ f = 1 := by
  constructor
  · intro h
    ext g
    obtain ⟨x, rfl⟩ := hG g
    rw [map_mul, one_apply]
    exact (congrArg (· * f x) (h x).symm).trans (by rw [← map_mul, inv_mul_cancel, map_one])
  · rintro rfl g
    rfl

/-- Homomorphisms into a torsion-free commutative monoid form a torsion-free monoid. -/
@[to_additive /-- Homomorphisms into a torsion-free commutative additive monoid form a torsion-free
additive monoid. -/]
instance MonoidHom.instIsMulTorsionFree {M N : Type*} [MulOneClass M] [CommMonoid N]
    [IsMulTorsionFree N] : IsMulTorsionFree (M →* N) :=
  DFunLike.coe_injective.isMulTorsionFree (FunLike.coeMonoidHom (M →* N))

namespace AddMonoidHom

/-- Flipping a biadditive pairing preserves equivariance under a common scalar action. -/
theorem flip_map_smul {S M N P : Type*} [AddZeroClass M] [AddZeroClass N] [AddCommMonoid P]
    [SMul S M] [SMul S N] [SMul S P] (μ : M →+ N →+ P)
    (hμ : ∀ (a : S) (m : M) (n : N), μ (a • m) (a • n) = a • μ m n) :
    ∀ (a : S) (n : N) (m : M), μ.flip (a • n) (a • m) = a • μ.flip n m := by
  intro a n m
  simpa only [flip_apply] using hμ a m n

end AddMonoidHom
