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

/-- The extended Young-module inclusion agrees with the module equivalence and the algebra
base-change equivalence on every tensor. -/
theorem coe_youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition)
    (z : S ⊗[R] youngPermutationModule q ν) :
    (youngPermutationModuleBaseChangeEquiv h ν z : TypeAHeckeAlgebra S q' n) =
      algebraTensorAlgEquiv n h
        (((youngPermutationModule q ν).subtype.restrictScalars R).baseChange S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, LinearMap.baseChange_tmul,
      LinearMap.restrictScalars_apply, Submodule.subtype_apply, algebraTensorAlgEquiv_tmul]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

/-- The Young specialization equivalence intertwines the scalar-extended Hecke action on
all tensors. -/
theorem youngPermutationModuleBaseChangeEquiv_baseChange_lsmul {n : ℕ} (ν : n.Partition)
    (a : TypeAHeckeAlgebra R q n) (z : S ⊗[R] youngPermutationModule q ν) :
    youngPermutationModuleBaseChangeEquiv h ν
        ((Algebra.lsmul R R (youngPermutationModule q ν) a).baseChange S z) =
      map n h a • youngPermutationModuleBaseChangeEquiv h ν z := by
  let e := LinearEquiv.baseChange R S _ _
    ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q ν)).restrictScalars R)
  have he : e ((Algebra.lsmul R R (youngPermutationModule q ν) a).baseChange S z) =
      (Algebra.lsmul R R
        (permutationModule (q := q) (permCoxeterSystem n) (youngParabolicSet ν)) a).baseChange S
          (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul s v =>
      simp only [e, LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
        LinearEquiv.restrictScalars_apply, Algebra.lsmul_apply]
      -- Equality transport changes only membership proofs, so it preserves the Hecke action.
      congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  apply Subtype.ext
  simp only [youngPermutationModuleBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.coe_ofEq_apply, Submodule.coe_smul]
  rw [he, permutationModuleBaseChangeEquiv_baseChange_lsmul, Submodule.coe_smul]

end TauCeti.TypeAHeckeAlgebra
