/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Levi.DiagonalTorus
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive

/-!
# Cohomology of the upper triangular subgroup of `GLₙ`

Let `k` be a field and let `w` be an injective weight vector. The cocharacter
`t ↦ diag(t ^ w₁, …, t ^ wₙ)` of `GLₙ` has the diagonal torus as its centralizer. The torus is
linearly reductive in every characteristic, so the vanishing theorems for the cohomology of a
dynamic parabolic (`BialgHom.isZero_cohomology_parabolic_of_weightFiltration_eq_bot`) apply to the
Borel subgroup defined by `w`. For the standard decreasing weights this Borel subgroup is the group
`Bₙ` of upper triangular matrices, and `Hⁱ(Bₙ, k) = 0` for every `i > 0`.

## Main results

* `TauCeti.GeneralLinear.isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter`: the
  centralizer of the cocharacter of an injective weight vector is linearly reductive.
* `TauCeti.GeneralLinear.UpperTriangular.isZero_cohomology_succ_trivial`: the trivial module
  of `Bₙ` has no cohomology in positive degree.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.4.10 and II.4.11.
-/

public section

open CategoryTheory Limits TauCeti.Comodule TauCeti.Comodule.Cohomology TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u

variable (k : Type u) [Field k]

/-- The dynamic Levi subgroup of `GLₙ` defined by an injective weight vector is the diagonal torus,
so it is linearly reductive in every characteristic. -/
theorem isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter {n : ℕ}
    {w : Fin n → ℤ} (hw : Function.Injective w) :
    Coalgebra.IsLinearlyReductive.{u, u, u} k
      (coordinateHopfAlgebra k n ⧸
        (leviDefiningHopfIdeal (weightCocharacter (R := k) w)).toIdeal) := by
  rw [Dynamic.leviDefiningHopfIdeal_weightCocharacter]
  exact (linearlyReductiveCommHopfAlgProperty_iff k (weightLeviCoordinateHopfAlgebra k w)).mp
    ((linearlyReductiveCommHopfAlgProperty.{u, u} k).prop_of_iso
      (weightLeviDiagonalCoordinateIso k w hw).symm
      (linearlyReductiveCommHopfAlgProperty_monoidAlgebra k _))

/-- **The trivial module of the upper triangular Borel subgroup of `GLₙ` has no cohomology in
positive degree**: `Hⁱ⁺¹(Bₙ, k) = 0` over every field `k`. -/
theorem UpperTriangular.isZero_cohomology_succ_trivial (n i : ℕ) :
    letI : Comodule k (coordinateHopfAlgebra k n) k := trivial
    IsZero (cohomology.{u, u, u} k (coordinateHopfAlgebra k n) k (i + 1)) := by
  have h := (weightCocharacter (weights n)).isZero_cohomology_succ_parabolic_trivial
    (isLinearlyReductive_leviDefiningHopfIdeal_weightCocharacter k
      (weights_injective n)) i
  rw [Dynamic.parabolicDefiningHopfIdeal_weightCocharacter] at h
  exact h

end TauCeti.GeneralLinear
