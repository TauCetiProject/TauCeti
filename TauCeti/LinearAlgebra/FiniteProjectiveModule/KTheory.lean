/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.GrothendieckGroup
public import TauCeti.LinearAlgebra.FiniteProjectiveModule.Basic

/-!
# `K₀` of finitely generated projective modules over a principal ideal domain

Over a principal ideal domain `R`, such as `ℤ`, every finitely generated projective module is free,
so the rank identifies the monoid of isomorphism classes of these modules under direct sum with `ℕ`,
and the set `K₀(R)` of path components of their group completion with `ℤ`.

## Main definitions

* `TauCeti.FiniteProjectiveModule.free`: the free module `R^l`.
* `TauCeti.FiniteProjectiveModule.skeletonMulEquiv`: the isomorphism from the monoid of isomorphism
  classes to `ℕ`, given by the rank.
* `TauCeti.FiniteProjectiveModule.kGroupZeroEquivInt`: the bijection `K₀(R) ≃ ℤ`, sending the
  component of a pair `(X, Y)` to the difference of the ranks.

## References

* C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter IV, §4.
-/

public section

open CategoryTheory MonoidalCategory Module Algebra

universe w u

namespace TauCeti.FiniteProjectiveModule

/-- The free module `R^l` as a finitely generated projective module. -/
abbrev free (R : Type u) [Ring R] (l : Type w) [Finite l] :
    FiniteProjectiveModule.{max u w} R where
  carrier := l → R

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

variable {R} in
/-- Over a principal ideal domain, a finitely generated projective module is isomorphic to `Rⁿ`,
where `n` is its rank. -/
theorem nonempty_iso_free (X : FiniteProjectiveModule.{u} R) :
    Nonempty (X ≅ free R (Fin (finrank R X))) := by
  have : Module.Free R X := Module.free_of_finite_type_torsion_free'
  exact ⟨isoMk (LinearEquiv.ofFinrankEq X (Fin (finrank R X) → R) (by simp))⟩

/-- **Isomorphism classes of finitely generated projective modules over a principal ideal domain
are counted by the rank.** The monoid of isomorphism classes, under direct sum, is isomorphic to
`ℕ`. -/
noncomputable def skeletonMulEquiv :
    Skeleton (FiniteProjectiveModule.{u} R) ≃* Multiplicative ℕ where
  toFun := Quotient.lift (fun X ↦ .ofAdd (finrank R X))
    fun _ _ ⟨e⟩ ↦ congrArg Multiplicative.ofAdd (ConcreteCategory.hom e.hom).finrank_eq
  -- Below, the class of `X` in the quotient is `toSkeleton X` by definition, and the lift takes the
  -- value `.ofAdd (finrank R X)` on it.
  invFun n := toSkeleton (free R (Fin n.toAdd))
  left_inv x := by
    induction x using Quotient.inductionOn with | h X => ?_
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨X.nonempty_iso_free.some.symm⟩
  right_inv n := finrank_fin_fun R
  map_mul' x y := by
    induction x using Quotient.inductionOn with | h X => ?_
    induction y using Quotient.inductionOn with | h Y => ?_
    have : Module.Free R X := Module.free_of_finite_type_torsion_free'
    have : Module.Free R Y := Module.free_of_finite_type_torsion_free'
    exact (congrArg _ (Skeleton.toSkeleton_tensorObj X Y).symm).trans
      (congrArg Multiplicative.ofAdd (finrank_prod (R := R) (M := X) (M' := Y)))

@[simp]
theorem skeletonMulEquiv_toSkeleton (X : FiniteProjectiveModule.{u} R) :
    skeletonMulEquiv R (toSkeleton X) = .ofAdd (finrank R X) :=
  (rfl)

@[simp]
theorem skeletonMulEquiv_symm_ofAdd (n : ℕ) :
    (skeletonMulEquiv R).symm (.ofAdd n) = toSkeleton (free R (Fin n)) :=
  (rfl)

open MonoidalActionCategory TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

/-- **`K₀(R) ≃ ℤ`** over a principal ideal domain, by the rank. Here `K₀(R)` is the set of path
components of the group completion of finitely generated projective modules under direct sum. -/
noncomputable def kGroupZeroEquivInt : KGroup (FiniteProjectiveModule.{u} R) 0 ≃ ℤ :=
  (kGroupZeroEquiv (FiniteProjectiveModule.{u} R)).trans <|
    (GrothendieckGroup.mulEquivMultiplicativeInt (skeletonMulEquiv R)).toEquiv.trans
      Multiplicative.toAdd

/-- The component of the vertex of a pair `(X, Y)` corresponds to the difference of the ranks. -/
@[simp]
theorem kGroupZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex
    (x : Loc (FiniteProjectiveModule.{u} R) (FiniteProjectiveModule.{u} R)) :
    kGroupZeroEquivInt R (HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x))) =
      finrank R x.of.1 - finrank R x.of.2 := by
  have h (X : FiniteProjectiveModule.{u} R) := GrothendieckGroup.mulEquivMultiplicativeInt_of
    (skeletonMulEquiv R) (toSkeleton X)
  simpa [kGroupZeroEquivInt, kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex, locClass_def]
    using congrArg Multiplicative.toAdd (congrArg₂ (· / ·) (h x.of.1) (h x.of.2))

end TauCeti.FiniteProjectiveModule
