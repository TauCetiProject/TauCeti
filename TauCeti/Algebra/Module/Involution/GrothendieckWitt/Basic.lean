/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.WittGroup.Hyperbolic
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import TauCeti.GroupTheory.Congruence.Quotient
import TauCeti.RingTheory.GrothendieckRing

/-!
# The symmetric Grothendieck–Witt group of a module with involution

Let `J` be a module with involution on `M` over a ring `R`. The
**symmetric Grothendieck–Witt group** `GW₀(R; M)` is the group completion of the commutative monoid
of isometry classes of nonsingular symmetric `M`-valued forms on finitely generated projective
modules, under orthogonal sum. Two forms have the same class if and only if they become isometric
after adding the same form to both.

The symmetric Witt group `W(R; M)` is the quotient of `GW₀(R; M)` by the classes of metabolic forms.
No relation between metabolic and hyperbolic forms is imposed in `GW₀(R; M)`; it is a theorem that,
for an invertible coefficient, a form with a Lagrangian `N` has the class of the hyperbolic form
`H(N)`. In particular `[b] + [-b]` is the class of a hyperbolic form.

## Main definitions

* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup`: the group `GW₀(R; M)`.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.lift`: its universal property.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.toSymmetricWittGroup`: the quotient
  map `GW₀(R; M) → W(R; M)`.

## Main results

* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.mk_eq_mk_iff`: when two forms have
  the same class.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.mk_eq_mk_hyperbolic`: a form with a
  Lagrangian `N` has the class of `H(N)`.
* `TauCeti.ModuleWithInvolution.SymmetricGrothendieckWittGroup.mk_add_mk_neg`: the classes of `b`
  and `-b` add up to that of the hyperbolic form on the module of `b`.

## References

* M. Knebusch, *Grothendieck- und Wittringe von nichtausgearteten symmetrischen Bilinearformen*,
  Sitzungsber. Heidelb. Akad. Wiss. Math.-Natur. Kl. 1969/70, 93–157.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Theorem 1.
-/

public section

noncomputable section

universe u v

namespace TauCeti.ModuleWithInvolution

open NonsingularSymmetricForm
open Algebra (GrothendieckAddGroup)

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {J : ModuleWithInvolution R M}

variable (J) in
/-- The **symmetric Grothendieck–Witt group** `GW₀(R; M)`: the group completion of the commutative
monoid of isometry classes of nonsingular symmetric `M`-valued forms on finitely generated
projective modules. -/
def SymmetricGrothendieckWittGroup : Type (max u (v + 1)) :=
  GrothendieckAddGroup (IsometryClass J)

namespace SymmetricGrothendieckWittGroup

variable {X Y : J.NonsingularSymmetricForm}

/-- The group structure is that of the group completion. -/
@[no_expose] instance : AddCommGroup J.SymmetricGrothendieckWittGroup :=
  inferInstanceAs (AddCommGroup (GrothendieckAddGroup (IsometryClass J)))

/-- The map from isometry classes to their group completion. -/
private def ofIsometryClass : IsometryClass J →+ J.SymmetricGrothendieckWittGroup :=
  GrothendieckAddGroup.of

/-- The class of a form in the symmetric Grothendieck–Witt group. -/
def mk (X : J.NonsingularSymmetricForm) : J.SymmetricGrothendieckWittGroup :=
  ofIsometryClass ⟦X⟧

/-- The class of a form is that of its isometry class, by definition. -/
private lemma ofIsometryClass_mk (X : J.NonsingularSymmetricForm) : ofIsometryClass ⟦X⟧ = mk X :=
  rfl

/-- **Equality in the symmetric Grothendieck–Witt group.** Two forms have the same class if and only
if they become isometric after adding the same form to both. -/
theorem mk_eq_mk_iff : mk X = mk Y ↔
    ∃ A : J.NonsingularSymmetricForm, IsIsometric (X.orthogonalSum A) (Y.orthogonalSum A) := by
  -- By definition, `mk X` is the image of `⟦X⟧` in the group completion.
  refine GrothendieckAddGroup.of_eq_of_iff.trans <| Quotient.mk_surjective.exists.trans <|
    exists_congr fun A ↦ ?_
  rw [← IsometryClass.mk_eq_mk_iff, IsometryClass.mk_orthogonalSum, IsometryClass.mk_orthogonalSum]

/-- Isometric forms have the same class in the symmetric Grothendieck–Witt group. -/
theorem mk_eq_mk_of_isIsometric (h : IsIsometric X Y) : mk X = mk Y := by
  rw [← ofIsometryClass_mk, ← ofIsometryClass_mk, IsometryClass.mk_eq_mk_iff.2 h]

/-- The class of an orthogonal sum is the sum of the classes. -/
@[simp]
theorem mk_orthogonalSum (X Y : J.NonsingularSymmetricForm) :
    mk (X.orthogonalSum Y) = mk X + mk Y := by
  simp only [← ofIsometryClass_mk, IsometryClass.mk_orthogonalSum, map_add]

/-- The class of the zero form is zero. -/
@[simp]
theorem mk_zero : mk (0 : J.NonsingularSymmetricForm) = 0 := by
  rw [← ofIsometryClass_mk, IsometryClass.mk_zero, map_zero]

/-- Every element of the symmetric Grothendieck–Witt group is a difference of classes of forms. -/
theorem exists_eq_sub (x : J.SymmetricGrothendieckWittGroup) : ∃ X Y, x = mk X - mk Y := by
  obtain ⟨a, b, h⟩ := GrothendieckAddGroup.exists_eq_sub_of x
  obtain ⟨X, rfl⟩ := Quotient.mk_surjective a
  obtain ⟨Y, rfl⟩ := Quotient.mk_surjective b
  -- By definition, `mk X` is the image of `⟦X⟧` in the group completion.
  exact ⟨X, Y, h⟩

/-! ### The universal property -/

section Lift

variable {A : Type*} [AddCommGroup A]

/-- **The universal property of the symmetric Grothendieck–Witt group.** An isometry invariant of
nonsingular symmetric forms with values in an abelian group that is additive under orthogonal sums
factors through the symmetric Grothendieck–Witt group. -/
def lift (f : J.NonsingularSymmetricForm → A) (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y)
    (hf' : ∀ X Y, IsIsometric X Y → f X = f Y) : J.SymmetricGrothendieckWittGroup →+ A :=
  GrothendieckAddGroup.lift <|
    Quotient.liftAddMonoidHom IsometryClass.mk_zero IsometryClass.mk_orthogonalSum f hf'
      (by simpa [hf] using hf' _ _ (isIsometric_zero_orthogonalSum 0)) hf

/-- The homomorphism induced by an additive invariant `f` takes the class of `X` to `f X`. -/
@[simp]
theorem lift_mk (f : J.NonsingularSymmetricForm → A)
    (hf : ∀ X Y, f (X.orthogonalSum Y) = f X + f Y) (hf' : ∀ X Y, IsIsometric X Y → f X = f Y)
    (X : J.NonsingularSymmetricForm) : lift f hf hf' (mk X) = f X :=
  -- By definition, `mk X` is the image of `⟦X⟧` in the group completion.
  (GrothendieckAddGroup.lift_of _ _).trans (Quotient.liftAddMonoidHom_mk _ _ f _ _ hf X)

end Lift

/-- Homomorphisms out of the symmetric Grothendieck–Witt group agree if they agree on classes of
forms. -/
@[ext]
theorem hom_ext {A : Type*} [AddMonoid A] {f g : J.SymmetricGrothendieckWittGroup →+ A}
    (h : ∀ X, f (mk X) = g (mk X)) : f = g :=
  AddMonoidHom.ext fun x ↦ by
    obtain ⟨X, Y, rfl⟩ := exists_eq_sub x
    exact (f.eqLocus g).sub_mem (h X) (h Y)

/-! ### The quotient map to the symmetric Witt group -/

variable (J) in
/-- The homomorphism `GW₀(R; M) → W(R; M)` which sends the class of a form to its Witt class. -/
def toSymmetricWittGroup : J.SymmetricGrothendieckWittGroup →+ J.SymmetricWittGroup :=
  lift .mk SymmetricWittGroup.mk_orthogonalSum
    fun _ _ ↦ SymmetricWittGroup.mk_eq_mk_of_isIsometric

/-- The homomorphism to the symmetric Witt group sends the class of a form to its Witt class. -/
@[simp]
theorem toSymmetricWittGroup_mk (X : J.NonsingularSymmetricForm) :
    toSymmetricWittGroup J (mk X) = .mk X :=
  lift_mk ..

variable (J) in
/-- Every Witt class is the class of a form. -/
theorem toSymmetricWittGroup_surjective : Function.Surjective (toSymmetricWittGroup J) :=
  SymmetricWittGroup.mk_surjective.forall.2 fun X ↦ ⟨mk X, toSymmetricWittGroup_mk X⟩

/-- An element of `GW₀(R; M)` has Witt class zero if and only if it is a difference of classes of
metabolic forms. -/
theorem toSymmetricWittGroup_eq_zero_iff {x : J.SymmetricGrothendieckWittGroup} :
    toSymmetricWittGroup J x = 0 ↔ ∃ A B, IsMetabolic A ∧ IsMetabolic B ∧ x = mk A - mk B := by
  constructor
  · obtain ⟨X, Y, rfl⟩ := exists_eq_sub x
    rw [map_sub, toSymmetricWittGroup_mk, toSymmetricWittGroup_mk, sub_eq_zero,
      SymmetricWittGroup.mk_eq_mk_iff]
    rintro ⟨A, B, hA, hB, h⟩
    refine ⟨B, A, hB, hA, ?_⟩
    have h' := mk_eq_mk_of_isIsometric h
    rw [mk_orthogonalSum, mk_orthogonalSum] at h'
    rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
  · rintro ⟨A, B, hA, hB, rfl⟩
    rw [map_sub, toSymmetricWittGroup_mk, toSymmetricWittGroup_mk,
      SymmetricWittGroup.mk_eq_zero_of_isMetabolic hA,
      SymmetricWittGroup.mk_eq_zero_of_isMetabolic hB, sub_zero]

/-! ### Classes of metabolic forms -/

section Metabolic

variable (hJ : J.IsInvertible)

/-- **A form with a Lagrangian `N` has the class of the hyperbolic form `H(N)`** in the symmetric
Grothendieck–Witt group. -/
theorem mk_eq_mk_hyperbolic {N : Submodule R X.carrier} [Module.Finite R N] [Module.Projective R N]
    (hN : IsLagrangian X.form.toLinearMap N) : mk X = mk (hyperbolic hJ N) :=
  let ⟨A, _, h⟩ := exists_isIsometric_orthogonalSum_hyperbolic hJ hN
  mk_eq_mk_iff.2 ⟨A, h⟩

/-- The class of `b ⊕ (-b)` is that of the hyperbolic form on the underlying module of `b`. -/
theorem mk_add_mk_neg (X : J.NonsingularSymmetricForm) :
    mk X + mk (-X) = mk (hyperbolic hJ X.carrier) := by
  let d : X.carrier →ₗ[R] (X.orthogonalSum (-X)).carrier := LinearMap.id.prod LinearMap.id
  let e : X.carrier ≃ₗ[R] LinearMap.range d := .ofInjective d fun _ _ h ↦ congrArg Prod.fst h
  have : Module.Finite R (LinearMap.range d) := .equiv e
  have : Module.Projective R (LinearMap.range d) := Module.Projective.of_equiv e
  rw [← mk_orthogonalSum, mk_eq_mk_of_isIsometric (isIsometric_hyperbolic_congr hJ e)]
  refine mk_eq_mk_hyperbolic hJ ?_
  rw [orthogonalSum_form, neg_form]
  exact isLagrangian_range_prod_id_id X.form

end Metabolic

end SymmetricGrothendieckWittGroup

end TauCeti.ModuleWithInvolution
