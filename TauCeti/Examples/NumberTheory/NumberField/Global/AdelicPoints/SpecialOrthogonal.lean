/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.Reductive
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.DetKernel.Reductive
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility

/-!
# Example: the class number of the special orthogonal group of a rational quadratic form

Let `C` be an invertible symmetric matrix over `ℚ`, and let `SO(C)` be the special orthogonal group
over `ℚ` which consists of the matrices `g` of determinant `1` with `g C gᵀ = C`. This group is
reductive, so `SO(C)(ℚ)\SO(C)(𝔸_f)/U` is finite for every open subgroup `U`. If
`U` is the stabilizer of a lattice, this is the theorem that a proper genus contains finitely many
proper classes of lattices.
-/

public section

open Matrix NumberField
open TauCeti TauCeti.AdelicPoints TauCeti.PointTopology
open TauCeti.ConstantForm

namespace TauCeti.SpecialOrthogonalExample

variable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℚ}

/-- **Finiteness of the class number of a special orthogonal group.** Let `C` be an invertible
symmetric matrix over `ℚ`, and let `SO(C)` be its special orthogonal group. Then
`SO(C)(ℚ)\SO(C)(𝔸_f)/U` is finite for every open subgroup `U`. -/
theorem finite_classSet (hC : C.IsSymm) (hdet : C.det ≠ 0)
    {U : Subgroup (FiniteAdelicPoints ℤ ℚ (detKernelCoordinateHopfAlgebra ℚ n C))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints ℤ ℚ (detKernelCoordinateHopfAlgebra ℚ n C)))) :
    Finite (ClassSet U) := by
  have hred := reductiveCommHopfAlgProperty_finiteTypeDetKernelCoordinateHopfAlgebra hC hdet
  have hlin := (linearlyReductiveCommHopfAlgProperty_iff ℚ _).1 hred.linearlyReductive
  rw [finiteTypeDetKernelCoordinateHopfAlgebra_obj] at hlin
  exact finite_classSet_of_isLinearlyReductive hlin hU

end TauCeti.SpecialOrthogonalExample
