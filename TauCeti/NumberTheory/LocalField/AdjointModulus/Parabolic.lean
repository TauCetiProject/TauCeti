/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
import TauCeti.Algebra.AlgebraicGroup.Parabolic.AdjointDeterminant

/-!
# The modular character of a parabolic subgroup over a local field

Let `P` be a parabolic subgroup of a smooth connected affine group `G` over a nonarchimedean local
field `E` of any characteristic, for instance of a reductive group, and let `N` be the unipotent
radical of `P`. This file proves that the modular character of the locally compact group `P(E)` is

`δ_P(p) = |det (Ad p | Lie N)|_E`,

the normalized absolute value of the determinant of the adjoint action on the Lie algebra of `N`.

The modular character of `P(E)` is `|det (Ad p | Lie P)|_E` by
`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`, and the determinants on `Lie P` and
`Lie N` agree because `P ⧸ N` is a connected reductive group. With this convention the modular
character of the upper triangular Borel subgroup of `GL₂(E)` is `|a / d|_E` at `diag(a, d)`.

The unipotent radical is the geometric one: `N` is a normal closed subgroup of `P` over `E` whose
base change to an algebraic closure is the unipotent radical there. In characteristic zero the
unipotent radical of `P` over `E` has this property.

## Main declarations

* `TauCeti.LocalIntegration.modularCharacter_eq_of_isParabolic`: the modular character of `P(E)`.
* `TauCeti.LocalIntegration.modularCharacter_eq_of_isParabolic_of_charZero`: the case of
  characteristic zero, with `N` the unipotent radical over `E`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5, p. 16.
-/

public section

open CategoryTheory MeasureTheory
open scoped NNReal TauCeti.PointTopology

universe u

namespace TauCeti.LocalIntegration

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {G : FiniteTypeCommHopfAlgCat.{u, u} E} [Algebra.Smooth E G] {P : HopfIdeal E G}

/-- **The modular character of a parabolic subgroup** over a nonarchimedean local field `E` of any
characteristic is `|det (Ad p | Lie N)|_E`. Here `P` is a parabolic subgroup of a smooth connected
affine group, and `N` is a normal closed subgroup of `P` whose base change to an algebraic closure
is the unipotent radical of `P` there. -/
theorem modularCharacter_eq_of_isParabolic (hP : HopfIdeal.IsParabolic E G.obj P)
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    {N : HopfIdeal E (FiniteTypeCommHopfAlgCat.quotient G P)} (hN : N.IsNormal)
    (hrad : CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure E) N =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure E)
          (FiniteTypeCommHopfAlgCat.quotient G P)))
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G P →ₐ[E] E)) :
    Measure.modularCharacter p =
      (normalizedAbsoluteValue E (LinearMap.det (hN.adjointRepresentation E p)) : ℝ≥0) := by
  have : Algebra.Smooth E (FiniteTypeCommHopfAlgCat.quotient G P) :=
    (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  rw [modularCharacter_eq_adjointModulus, adjointModulus_apply,
    hP.det_adjointRepresentation_eq_of_baseChangeHopfIdeal_eq hG hN hrad]

/-- **The modular character of a parabolic subgroup** over a nonarchimedean local field `E` of
characteristic zero is `|det (Ad p | Lie R_u(P))|_E`. -/
theorem modularCharacter_eq_of_isParabolic_of_charZero [CharZero E]
    (hP : HopfIdeal.IsParabolic E G.obj P)
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    (p : WithConv (FiniteTypeCommHopfAlgCat.quotient G P →ₐ[E] E)) :
    Measure.modularCharacter p =
      (normalizedAbsoluteValue E (LinearMap.det
        ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient G P)).adjointRepresentation E p)) : ℝ≥0) := by
  have : Algebra.Smooth E (FiniteTypeCommHopfAlgCat.quotient G P) :=
    (smoothCommHopfAlgProperty_iff _).mp hP.smooth
  rw [modularCharacter_eq_adjointModulus, adjointModulus_apply,
    hP.det_adjointRepresentation_eq_unipotentRadical hG]

end TauCeti.LocalIntegration
