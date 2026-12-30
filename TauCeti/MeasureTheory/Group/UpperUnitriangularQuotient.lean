/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Unique

/-!
# The units of a ring as a quotient of `GL₁`

Let `R` be a topological ring and `N ⊆ GLₙ(R)` the upper-unitriangular matrices. For `n = 1` the
group `N` is trivial, so `N \ GL₁(R)` is `Rˣ`. The measurable equivalence
`TauCeti.unitsEquivUpperUnitriangularQuotient` is this identification. It transports measures on
`Rˣ` to `N \ GL₁(R)`.
-/

public section
noncomputable section

open Matrix MeasureTheory

namespace TauCeti

variable {R : Type*} [Ring R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace Rˣ]
  [MeasurableSpace (GL (Fin 1) R)] [BorelSpace (GL (Fin 1) R)]

private theorem measurable_uniqueContinuousMulEquiv_out :
    Measurable fun q : UpperUnitriangularQuotient (Fin 1) R ↦
      GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R q.out :=
  measurable_from_quotient.2 <| by
    simpa only [Function.comp_def, Quotient.mk''_eq_mk,
      UpperUnitriangularQuotient.out_mk_of_subsingleton] using
      (map_continuous (GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R)).measurable

variable (R) in
/-- The identification of `Rˣ` with `N \ GL₁(R)`, sending `a` to the coset of the `1 × 1` matrix
`a`. -/
def unitsEquivUpperUnitriangularQuotient : Rˣ ≃ᵐ UpperUnitriangularQuotient (Fin 1) R where
  toFun a := Quotient.mk _ ((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R).symm a)
  invFun q := GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R q.out
  left_inv a := by
    simp only [UpperUnitriangularQuotient.out_mk_of_subsingleton,
      ContinuousMulEquiv.apply_symm_apply]
  right_inv q := by simp only [ContinuousMulEquiv.symm_apply_apply, Quotient.out_eq]
  measurable_toFun := measurable_quotient_mk''.comp (map_continuous _).measurable
  measurable_invFun := measurable_uniqueContinuousMulEquiv_out

/-- The coset of the `1 × 1` matrix `a`. -/
@[simp]
theorem unitsEquivUpperUnitriangularQuotient_apply (a : Rˣ) :
    unitsEquivUpperUnitriangularQuotient R a =
      Quotient.mk _ ((GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R).symm a) :=
  (rfl)

/-- The inverse sends a coset to the entry of its only element. -/
@[simp]
theorem unitsEquivUpperUnitriangularQuotient_symm_apply (q : UpperUnitriangularQuotient (Fin 1) R) :
    (unitsEquivUpperUnitriangularQuotient R).symm q =
      GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R q.out :=
  (rfl)

theorem out_unitsEquivUpperUnitriangularQuotient (a : Rˣ) :
    (unitsEquivUpperUnitriangularQuotient R a).out =
      (GeneralLinearGroup.uniqueContinuousMulEquiv (Fin 1) R).symm a := by
  rw [unitsEquivUpperUnitriangularQuotient_apply, UpperUnitriangularQuotient.out_mk_of_subsingleton]

end TauCeti
