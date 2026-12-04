/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy

/-!
# Coefficient change of Young permutation modules and Murphy elements

Coefficient change preserves the unnormalized Young row symmetrizer and Murphy's elements
with their tableau indices unchanged. These identities identify the images of the integral
Murphy elements when specializing a change-of-basis matrix from a universal coefficient
ring. The base-change equivalence of parabolic permutation modules also carries the
row-standard-tableau basis to the basis with the same tableau indices. These results hold
over arbitrary commutative coefficient rings, including singular parameters; the symmetrizer
is never normalized.

The conventions for Murphy's elements are those in
`TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy`, following Murphy,
*The representations of Hecke algebras of type A_n* (1995), and Mathas,
*Iwahori–Hecke algebras and Schur algebras of the symmetric group* (1999), Sections 3.2–3.3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} (h : algebraMap R S q = q')

/-- The unnormalized Young row symmetrizer specializes to the row symmetrizer. -/
@[simp]
theorem map_youngRowSymmetrizer {n : ℕ} (ν : n.Partition) :
    map n h (youngRowSymmetrizer q ν) = youngRowSymmetrizer q' ν := by
  simp only [youngRowSymmetrizer_def, map_parabolicEigenSum, h]

/-- Murphy's elements specialize with their tableau indices unchanged. In particular
the same elements are defined at roots of unity, without spectral denominators. -/
@[simp]
theorem map_murphyElement {μ : YoungDiagram} (s t : RowStandardTableau μ) :
    map μ.card h (murphyElement q s t) = murphyElement q' s t := by
  simp only [murphyElement_def, map_mul, map_Tw, map_youngRowSymmetrizer]

/-- Extension of coefficients of a Young permutation module, as the specialization of the
parabolic permutation-module equivalence. -/
noncomputable def youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition) :
    S ⊗[R] youngPermutationModule q ν ≃ₗ[S] youngPermutationModule q' ν :=
  (LinearEquiv.baseChange R S _ _
    ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q ν)).restrictScalars R)).trans
    ((permutationModuleBaseChangeEquiv (permCoxeterSystem n) (youngParabolicSet ν) h).trans
      ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q' ν).symm).restrictScalars S))

/-- On pure tensors the Young-module equivalence is scalar multiplication followed by
coefficient change of the underlying Hecke element. -/
@[simp]
theorem coe_youngPermutationModuleBaseChangeEquiv_tmul {n : ℕ} (ν : n.Partition) (s : S)
    (v : youngPermutationModule q ν) :
    (youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ[R] v) : TypeAHeckeAlgebra S q' n) =
      s • map n h v := by
  simp only [youngPermutationModuleBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.restrictScalars_apply, LinearEquiv.coe_ofEq_apply,
    permutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul_of_tower, coe_permutationModuleMap]

/-- Scalar extension specializes the Young tableau basis with its indices unchanged,
without any restriction on the parameter or the coefficient algebra. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_tmul_basis
    (μ : YoungDiagram) (s : S) (t : RowStandardTableau μ) :
    youngPermutationModuleBaseChangeEquiv h (shapePartition μ)
        (s ⊗ₜ[R] youngPermutationModuleBasis q μ t) =
      s • youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, coe_youngPermutationModuleBasis,
    Submodule.coe_smul_of_tower, map_mul, map_Tw, map_youngRowSymmetrizer]

/-- The inverse specialization equivalence recovers the integral tableau basis tensor. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_symm_basis
    (μ : YoungDiagram) (t : RowStandardTableau μ) :
    (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).symm
        (youngPermutationModuleBasis q' μ t) =
      1 ⊗ₜ[R] youngPermutationModuleBasis q μ t := by
  apply (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).injective
  simp

/-- The Young specialization equivalence intertwines the Hecke action on pure tensors. -/
theorem youngPermutationModuleBaseChangeEquiv_tmul_smul {n : ℕ} (ν : n.Partition)
    (s : S) (a : TypeAHeckeAlgebra R q n) (v : youngPermutationModule q ν) :
    youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ[R] (a • v)) =
      map n h a • youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ[R] v) := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul,
    smul_eq_mul, map_mul, mul_smul_comm]

end TauCeti.TypeAHeckeAlgebra
