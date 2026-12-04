/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy

/-!
# Specialization of Young permutation modules and Murphy elements

Coefficient change preserves the unnormalized Young row symmetrizer, the row-standard
tableau vectors, and Murphy's elements. The parabolic base-change equivalence therefore
sends the scalar extension of the Dipper–James tableau basis to the tableau basis at the
specialized parameter. These identities hold over arbitrary commutative coefficient rings,
including singular parameters; the symmetrizer is never normalized.

The conventions for Murphy's elements are those in
`TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy`, following Murphy,
*The representations of Hecke algebras of type A_n* (1995), and Mathas,
*Iwahori–Hecke algebras and Schur algebras of the symmetric group* (1999), Sections 3.2–3.3.
-/

public section

open scoped TensorProduct

namespace TauCeti.TypeAHeckeAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} (h : algebraMap R S q = q')

/-- The unnormalized Young row symmetrizer specializes to the row symmetrizer. -/
@[simp]
theorem map_youngRowSymmetrizer {n : ℕ} (ν : n.Partition) :
    map n h (youngRowSymmetrizer q ν) = youngRowSymmetrizer q' ν := by
  simp only [youngRowSymmetrizer_def, map_parabolicEigenSum, h]

/-- Young permutation modules commute with scalar extension, via the parabolic
base-change equivalence. -/
noncomputable def youngPermutationModuleBaseChange {n : ℕ} (ν : n.Partition) :
    S ⊗[R] youngPermutationModule q ν ≃ₗ[S] youngPermutationModule q' ν :=
  let eR := (LinearEquiv.ofEq (youngPermutationModule q ν)
    (permutationModule (q := q) (permCoxeterSystem n) (youngParabolicSet ν))
    (youngPermutationModule_def q ν)).restrictScalars R
  let eS := (LinearEquiv.ofEq
    (permutationModule (q := q') (permCoxeterSystem n) (youngParabolicSet ν))
    (youngPermutationModule q' ν) (youngPermutationModule_def q' ν).symm).restrictScalars S
  (eR.baseChange R S _ _).trans
    ((permutationModuleBaseChange (permCoxeterSystem n) (youngParabolicSet ν) h).trans eS)

/-- On pure tensors the Young module equivalence is the ambient coefficient map,
followed by scalar multiplication. -/
@[simp]
theorem coe_youngPermutationModuleBaseChange_tmul {n : ℕ} (ν : n.Partition) (s : S)
    (x : youngPermutationModule q ν) :
    (youngPermutationModuleBaseChange h ν (s ⊗ₜ x) : TypeAHeckeAlgebra S q' n) =
      s • map n h (x : TypeAHeckeAlgebra R q n) := by
  simp only [youngPermutationModuleBaseChange, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.restrictScalars_apply, LinearEquiv.coe_ofEq_apply,
    permutationModuleBaseChange_tmul, Submodule.coe_smul_of_tower,
    coe_permutationModuleMap]

/-- Scalar extension of a Young permutation module preserves its tableau basis. -/
@[simp]
theorem youngPermutationModuleBaseChange_one_tmul_basis (μ : YoungDiagram)
    (t : RowStandardTableau μ) :
    youngPermutationModuleBaseChange h (shapePartition μ)
        (1 ⊗ₜ youngPermutationModuleBasis q μ t) = youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleBaseChange_tmul,
    coe_youngPermutationModuleBasis, map_mul, map_Tw, map_youngRowSymmetrizer, one_smul]

/-- The inverse Young module equivalence lifts a specialized tableau vector to its
original pure tensor. -/
@[simp]
theorem youngPermutationModuleBaseChange_symm_basis (μ : YoungDiagram)
    (t : RowStandardTableau μ) :
    (youngPermutationModuleBaseChange h (shapePartition μ)).symm
        (youngPermutationModuleBasis q' μ t) = 1 ⊗ₜ youngPermutationModuleBasis q μ t := by
  apply (youngPermutationModuleBaseChange h (shapePartition μ)).injective
  simp only [LinearEquiv.apply_symm_apply, youngPermutationModuleBaseChange_one_tmul_basis]

/-- Murphy's elements specialize with their tableau indices unchanged. In particular
the same elements are defined at roots of unity, without spectral denominators. -/
@[simp]
theorem map_murphyElement {μ : YoungDiagram} (s t : RowStandardTableau μ) :
    map μ.card h (murphyElement q s t) = murphyElement q' s t := by
  simp only [murphyElement_def, map_mul, map_Tw, map_youngRowSymmetrizer]

end TauCeti.TypeAHeckeAlgebra
