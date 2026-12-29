/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.GrothendieckGroup
public import TauCeti.LinearAlgebra.SymplecticModule.Monoidal

/-!
# Symplectic K-theory

The symplectic K-theory space of a commutative ring `R` is the group completion of the symmetric
monoidal groupoid `TauCeti.SymplecticModule R` of symplectic modules under orthogonal sum, in
Quillen's form `KSp(R) = B(S⁻¹S)` (`TauCeti.MonoidalActionCategory.kTheorySpace`). The symplectic
K-groups `KSpₙ(R)` are its homotopy groups.

Over a principal ideal domain, such as `ℤ`, the half-rank identifies the monoid of isometry classes
of symplectic modules with `ℕ`, and hence `KSp₀(R)` with `ℤ`.

## Main definitions

* `TauCeti.SymplecticModule.skeletonMulEquiv`: the isomorphism from the monoid of isometry classes
  of symplectic modules over a principal ideal domain to `ℕ`, given by the half-rank.
* `TauCeti.kSpSpace`, `TauCeti.KSp`: the symplectic K-theory space and the symplectic K-groups.
* `TauCeti.kSpZeroEquivInt`: the bijection `KSp₀(R) ≃ ℤ` over a principal ideal domain, sending the
  component of a pair `(X, Y)` to the difference of the half-ranks.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §3.1.
* C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter IV, §4.
-/

public section

open CategoryTheory MonoidalCategory Algebra

universe u

namespace TauCeti

variable (R : Type u) [CommRing R]

namespace SymplecticModule

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **Isometry classes of symplectic modules over a principal ideal domain are counted by the
half-rank.** The monoid of isometry classes, under orthogonal sum, is isomorphic to `ℕ`. -/
noncomputable def skeletonMulEquiv : Skeleton (SymplecticModule.{u} R) ≃* Multiplicative ℕ where
  toFun := Quotient.lift (fun X ↦ .ofAdd X.halfRank)
    fun _ _ ⟨e⟩ ↦ congrArg Multiplicative.ofAdd (halfRank_eq_of_iso e)
  -- Below, the class of `X` in the quotient is `toSkeleton X` by definition, and the lift takes the
  -- value `.ofAdd X.halfRank` on it.
  invFun n := toSkeleton (standard R (Fin n.toAdd))
  left_inv x := by
    induction x using Quotient.inductionOn with | h X => ?_
    exact toSkeleton_eq_toSkeleton_iff.2 ⟨X.nonempty_iso_standard.some.symm⟩
  right_inv n := (halfRank_standard (Fin n.toAdd)).trans (Fintype.card_fin _)
  map_mul' x y := by
    induction x using Quotient.inductionOn with | h X => ?_
    induction y using Quotient.inductionOn with | h Y => ?_
    exact (congrArg _ (Skeleton.toSkeleton_tensorObj X Y).symm).trans
      (congrArg Multiplicative.ofAdd (halfRank_tensorObj X Y))

@[simp]
theorem skeletonMulEquiv_toSkeleton (X : SymplecticModule.{u} R) :
    skeletonMulEquiv R (toSkeleton X) = .ofAdd X.halfRank :=
  (rfl)

@[simp]
theorem skeletonMulEquiv_symm_ofAdd (n : ℕ) :
    (skeletonMulEquiv R).symm (.ofAdd n) = toSkeleton (standard R (Fin n)) :=
  (rfl)

end SymplecticModule

open MonoidalActionCategory TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

/-- **The symplectic K-theory space** `KSp(R)` of a commutative ring `R`: the group completion
`B(S⁻¹S)` of the groupoid `S` of symplectic `R`-modules under orthogonal sum. -/
noncomputable abbrev kSpSpace : TopCat.{u + 1} :=
  kTheorySpace (SymplecticModule.{u} R)

/-- **The symplectic K-groups** `KSpₙ(R) = πₙ(KSp(R))` of a commutative ring `R`, based at the
vertex of the zero module. For `n = 0` this is the set of path components of `KSp(R)`. -/
abbrev KSp (n : ℕ) : Type (u + 1) :=
  KGroup (SymplecticModule.{u} R) n

section KSpZero

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **`KSp₀(R) ≃ ℤ`** over a principal ideal domain, by the half-rank. -/
noncomputable def kSpZeroEquivInt : KSp R 0 ≃ ℤ :=
  (kGroupZeroEquiv (SymplecticModule.{u} R)).trans <|
    (GrothendieckGroup.mulEquivMultiplicativeInt
      (SymplecticModule.skeletonMulEquiv R)).toEquiv.trans Multiplicative.toAdd

/-- The component of the vertex of a pair `(X, Y)` of symplectic modules corresponds to the
difference of their half-ranks. -/
@[simp]
theorem kSpZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex
    (x : Loc (SymplecticModule.{u} R) (SymplecticModule.{u} R)) :
    kSpZeroEquivInt R (HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex x))) =
      x.of.1.halfRank - x.of.2.halfRank := by
  have h (X : SymplecticModule.{u} R) := GrothendieckGroup.mulEquivMultiplicativeInt_of
    (SymplecticModule.skeletonMulEquiv R) (toSkeleton X)
  simpa [kSpZeroEquivInt, kGroupZeroEquiv_pi0EquivZerothHomotopy_symm_mk_vertex, locClass_def] using
    congrArg Multiplicative.toAdd (congrArg₂ (· / ·) (h x.of.1) (h x.of.2))

/-- The base point of `KSp(R)` corresponds to `0`. -/
@[simp]
theorem kSpZeroEquivInt_mk_const : kSpZeroEquivInt R ⟦GenLoop.const⟧ = 0 := by
  -- As for `kGroupZeroEquiv_mk_const`, `Equiv.trans_apply` applies only after the base point is
  -- written as `pi0EquivZerothHomotopy.symm` of its path component, which has type `KSp R 0`.
  rw [← HomotopyGroup.pi0EquivZerothHomotopy.symm_apply_apply ⟦GenLoop.const⟧,
    HomotopyGroup.pi0EquivZerothHomotopy_mk, GenLoop.const_apply,
    kSpZeroEquivInt_pi0EquivZerothHomotopy_symm_mk_vertex]
  simp

/-- The integer `m - n` corresponds to the component of the vertex of the pair of standard
symplectic modules of half-ranks `m` and `n`. -/
theorem kSpZeroEquivInt_symm_natCast_sub_natCast (m n : ℕ) :
    (kSpZeroEquivInt R).symm (m - n) = HomotopyGroup.pi0EquivZerothHomotopy.symm (.mk (vertex
      ⟨(SymplecticModule.standard R (Fin m), SymplecticModule.standard R (Fin n))⟩)) :=
  (Equiv.symm_apply_eq _).2 <| by simp

/-- The integer `0` corresponds to the base point of `KSp(R)`. -/
@[simp]
theorem kSpZeroEquivInt_symm_zero : (kSpZeroEquivInt R).symm 0 = ⟦GenLoop.const⟧ :=
  (Equiv.symm_apply_eq _).2 (kSpZeroEquivInt_mk_const R).symm

end KSpZero

end TauCeti
