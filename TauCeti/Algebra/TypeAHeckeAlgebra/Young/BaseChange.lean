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

Scalar extension of the Young permutation module is its specialized permutation module,
with each row-standard tableau basis vector unchanged. The equivalence is compatible with
the ambient Hecke algebra coefficient map, so it can transport integral tableau constructions
to modular and root-of-unity fibers.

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

/-- Murphy's elements specialize with their tableau indices unchanged. In particular
the same elements are defined at roots of unity, without spectral denominators. -/
@[simp]
theorem map_murphyElement {μ : YoungDiagram} (s t : RowStandardTableau μ) :
    map μ.card h (murphyElement q s t) = murphyElement q' s t := by
  simp only [murphyElement_def, map_mul, map_Tw, map_youngRowSymmetrizer]

/-- Young permutation modules commute with every extension of commutative coefficient rings,
including specialization to singular Hecke parameters. -/
noncomputable def youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition) :
    S ⊗[R] youngPermutationModule (R := R) q ν ≃ₗ[S] youngPermutationModule q' ν :=
  (((LinearEquiv.ofEq _ _ (youngPermutationModule_def q ν)).restrictScalars R).baseChange
    R S _ _).trans <|
    (permutationModuleBaseChangeEquiv (permCoxeterSystem n) (youngParabolicSet ν) h).trans
      ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q' ν).symm).restrictScalars S)

/-- On pure tensors the Young permutation-module equivalence agrees with the ambient
coefficient map. -/
@[simp]
theorem coe_youngPermutationModuleBaseChangeEquiv_tmul {n : ℕ} (ν : n.Partition)
    (s : S) (x : youngPermutationModule (R := R) q ν) :
    (youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ[R] x) : TypeAHeckeAlgebra S q' n) =
      s • map n h x := by
  simp only [youngPermutationModuleBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, LinearEquiv.restrictScalars_apply,
    LinearEquiv.coe_ofEq_apply, permutationModuleBaseChangeEquiv_tmul,
    Submodule.coe_smul_of_tower, coe_permutationModuleMap]

/-- The Young specialization equivalence commutes with the inclusions into the ambient Hecke
algebras and the algebra base-change equivalence. -/
theorem coe_youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition)
    (x : S ⊗[R] youngPermutationModule (R := R) q ν) :
    (youngPermutationModuleBaseChangeEquiv h ν x : TypeAHeckeAlgebra S q' n) =
      algebraTensorAlgEquiv n h
        (((youngPermutationModule (R := R) q ν).subtype.restrictScalars R).baseChange S x) := by
  induction x with
  | tmul s x =>
    simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, LinearMap.baseChange_tmul,
      LinearMap.restrictScalars_apply, Submodule.subtype_apply, algebraTensorAlgEquiv_tmul]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

/-- The inclusion of a Young permutation ideal remains injective after every scalar extension,
including nonflat coefficient extensions. -/
theorem baseChange_youngPermutationModule_subtype_injective {n : ℕ} (ν : n.Partition) :
    Function.Injective
      (((youngPermutationModule (R := R) q ν).subtype.restrictScalars R).baseChange S) := by
  rw [youngPermutationModule_def q ν]
  exact baseChange_permutationModule_subtype_injective (R := R) (S := S) (q := q)
    (permCoxeterSystem n) (youngParabolicSet ν)

/-- Scalar extension preserves the row-standard tableau basis of a Young permutation module. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_tmul_basis (μ : YoungDiagram)
    (t : RowStandardTableau μ) :
    youngPermutationModuleBaseChangeEquiv h (shapePartition μ)
        (1 ⊗ₜ[R] youngPermutationModuleBasis q μ t) =
      youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp only [coe_youngPermutationModuleBaseChangeEquiv_tmul, one_smul,
    coe_youngPermutationModuleBasis, map_mul, map_Tw, map_youngRowSymmetrizer]

/-- The inverse specialization equivalence lifts each row-standard tableau vector to its
tensor with `1`. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_symm_basis (μ : YoungDiagram)
    (t : RowStandardTableau μ) :
    (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).symm
        (youngPermutationModuleBasis q' μ t) =
      1 ⊗ₜ[R] youngPermutationModuleBasis q μ t := by
  apply (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).injective
  simp only [LinearEquiv.apply_symm_apply, youngPermutationModuleBaseChangeEquiv_tmul_basis]

/-- The Young permutation-module equivalence intertwines the extended Hecke action with
left multiplication in the specialized permutation ideal. -/
theorem youngPermutationModuleBaseChangeEquiv_baseChange_lsmul {n : ℕ} (ν : n.Partition)
    (a : TypeAHeckeAlgebra R q n) (x : S ⊗[R] youngPermutationModule (R := R) q ν) :
    youngPermutationModuleBaseChangeEquiv h ν
        ((Algebra.lsmul R R (youngPermutationModule (R := R) q ν) a).baseChange S x) =
      map n h a • youngPermutationModuleBaseChangeEquiv h ν x := by
  induction x with
  | tmul s x =>
    apply Subtype.ext
    simp only [LinearMap.baseChange_tmul, Algebra.lsmul_apply,
      coe_youngPermutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul,
      smul_eq_mul, map_mul, mul_smul_comm]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

end TauCeti.TypeAHeckeAlgebra
