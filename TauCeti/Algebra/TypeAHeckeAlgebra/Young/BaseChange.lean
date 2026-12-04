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
ring. They hold over arbitrary commutative coefficient rings, including singular parameters;
the symmetrizer is never normalized.

The Young permutation module itself commutes with scalar extension, with its row-standard
tableau basis unchanged. The comparison is the restriction of the ambient Hecke algebra's
coefficient map, and intertwines left multiplication by every Hecke element.

The conventions for Murphy's elements are those in
`TauCeti.Algebra.TypeAHeckeAlgebra.Young.Murphy`, following Murphy,
*The representations of Hecke algebras of type A_n* (1995), and Mathas,
*Iwahori–Hecke algebras and Schur algebras of the symmetric group* (1999), Sections 3.2–3.3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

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

open scoped TensorProduct

/-- The unnormalized Young permutation module commutes with arbitrary coefficient extension.
The map is canonical on pure tensors and preserves the row-standard tableau basis. -/
noncomputable def youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition) :
    S ⊗[R] youngPermutationModule q ν ≃ₗ[S] youngPermutationModule q' ν :=
  (((LinearEquiv.ofEq _ _ (youngPermutationModule_def q ν)).restrictScalars R).baseChange
    R S).trans
      ((permutationModuleBaseChangeEquiv (permCoxeterSystem n) (youngParabolicSet ν) h).trans
        ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q' ν).symm).restrictScalars S))

/-- The Young module comparison is coefficient change on underlying algebra elements. -/
@[simp]
theorem coe_youngPermutationModuleBaseChangeEquiv_tmul {n : ℕ} (ν : n.Partition)
    (s : S) (v : youngPermutationModule q ν) :
    (youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ v) : TypeAHeckeAlgebra S q' n) =
      s • map n h v := by
  dsimp only [youngPermutationModuleBaseChangeEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  simp only [LinearEquiv.baseChange_tmul, LinearEquiv.restrictScalars_apply,
    LinearEquiv.coe_ofEq_apply, coe_permutationModuleBaseChangeEquiv,
    LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
    algebraTensorAlgEquiv_tmul]

/-- Scalar extension preserves the Dipper–James row-standard tableau basis. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_one_tmul_basis {μ : YoungDiagram}
    (t : RowStandardTableau μ) :
    youngPermutationModuleBaseChangeEquiv h (shapePartition μ)
        (1 ⊗ₜ youngPermutationModuleBasis q μ t) = youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, one_smul,
    coe_youngPermutationModuleBasis, map_mul, map_Tw, map_youngRowSymmetrizer]

/-- The inverse Young module comparison is explicit on row-standard tableaux. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_symm_basis {μ : YoungDiagram}
    (t : RowStandardTableau μ) :
    (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).symm
        (youngPermutationModuleBasis q' μ t) = 1 ⊗ₜ youngPermutationModuleBasis q μ t := by
  apply (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).injective
  simp only [LinearEquiv.apply_symm_apply,
    youngPermutationModuleBaseChangeEquiv_one_tmul_basis]

/-- The Young module comparison intertwines the Hecke action on pure tensors. -/
theorem youngPermutationModuleBaseChangeEquiv_tmul_smul {n : ℕ} (ν : n.Partition)
    (s : S) (x : TypeAHeckeAlgebra R q n) (v : youngPermutationModule q ν) :
    youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ (x • v)) =
      map n h x • youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ v) := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul,
    smul_eq_mul, map_mul, mul_smul_comm]

end TauCeti.TypeAHeckeAlgebra
