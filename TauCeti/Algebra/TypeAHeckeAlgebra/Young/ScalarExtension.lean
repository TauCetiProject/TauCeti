/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.ScalarExtension
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Form
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Scalar extension of integral Young permutation modules

The principal Young ideal commutes with every change of coefficients, without a flatness
hypothesis: its minimal-coset basis specializes to the same basis. The equivalence here
identifies the actual ideals inside the specialized Hecke algebras, intertwines their
Hecke actions, and preserves the row-standard tableau coordinates and integral forms.
These are the ambient module and pairing in the integral Specht construction. In particular,
coefficient reduction and specialization to roots of unity require no quantum factorial
or spectral denominator to be invertible.

The map and equivalence specialize the parabolic constructions from
`Parabolic.ScalarExtension`, transporting along `youngPermutationModule_def`. Their bijectivity
is proved there using Mathlib's `Module.Basis.baseChange` and `Module.Basis.equiv`.
The pairing here is the ambient tableau form; it is not the cellular Gram form.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

open scoped TensorProduct

namespace TauCeti.TypeAHeckeAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} (h : algebraMap R S q = q')

/-- Coefficient change on the Young ideal, transported from the parabolic coefficient map. -/
noncomputable def youngPermutationModuleMap {n : ℕ} (ν : n.Partition) :
    youngPermutationModule q ν →ₗ[R] youngPermutationModule q' ν :=
  ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q' ν)).symm.restrictScalars R).toLinearMap ∘ₗ
    permutationModuleMap (permCoxeterSystem n) (youngParabolicSet ν) h ∘ₗ
      (LinearEquiv.ofEq _ _ (youngPermutationModule_def q ν)).toLinearMap.restrictScalars R

/-- The restricted coefficient map agrees with coefficient change in the ambient algebra. -/
@[simp]
theorem coe_youngPermutationModuleMap {n : ℕ} (ν : n.Partition)
    (x : youngPermutationModule q ν) :
    (youngPermutationModuleMap h ν x : TypeAHeckeAlgebra S q' n) = map n h x := by
  simp [youngPermutationModuleMap, LinearEquiv.coe_ofEq_apply]

/-- The row-standard tableau basis specializes with its tableau index unchanged. -/
@[simp]
theorem youngPermutationModuleMap_basis (μ : YoungDiagram) (t : RowStandardTableau μ) :
    youngPermutationModuleMap h (shapePartition μ) (youngPermutationModuleBasis q μ t) =
      youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp [youngRowSymmetrizer_def, h]

/-- Young permutation ideals commute with arbitrary scalar extension. This transports
`permutationModuleBaseChangeEquiv` to the partition-indexed ideal, with no flatness assumption. -/
noncomputable def youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition) :
    S ⊗[R] youngPermutationModule q ν ≃ₗ[S] youngPermutationModule q' ν :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q ν)).restrictScalars R)).trans
    ((permutationModuleBaseChangeEquiv (permCoxeterSystem n) (youngParabolicSet ν) h).trans
      ((LinearEquiv.ofEq _ _ (youngPermutationModule_def q' ν)).symm.restrictScalars S))

/-- The scalar extension equivalence on pure tensors is the restricted coefficient map. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_tmul {n : ℕ} (ν : n.Partition)
    (s : S) (x : youngPermutationModule q ν) :
    youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ[R] x) =
      s • youngPermutationModuleMap h ν x := by
  simp [youngPermutationModuleBaseChangeEquiv, youngPermutationModuleMap]

/-- The inverse equivalence on a specialized row-standard tableau vector. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_symm_basis (μ : YoungDiagram)
    (t : RowStandardTableau μ) :
    (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).symm
        (youngPermutationModuleBasis q' μ t) =
      1 ⊗ₜ[R] youngPermutationModuleBasis q μ t := by
  apply (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).injective
  simp

/-- Tableau coordinates of a specialized vector are obtained by applying the coefficient map. -/
@[simp]
theorem youngPermutationModuleBasis_repr_youngPermutationModuleMap (μ : YoungDiagram)
    (x : youngPermutationModule q (shapePartition μ)) (t : RowStandardTableau μ) :
    (youngPermutationModuleBasis q' μ).repr (youngPermutationModuleMap h (shapePartition μ) x) t =
      algebraMap R S ((youngPermutationModuleBasis q μ).repr x t) := by
  classical
  let f := ((youngPermutationModuleBasis q' μ).coord t).restrictScalars R ∘ₗ
    youngPermutationModuleMap h (shapePartition μ)
  let g := (Algebra.linearMap R S) ∘ₗ (youngPermutationModuleBasis q μ).coord t
  have hf : f = g := by
    apply (youngPermutationModuleBasis q μ).ext
    intro u
    simp [f, g, Module.Basis.coord_apply, Finsupp.single_apply]
  exact LinearMap.congr_fun hf x

/-- Scalar extension preserves the integral ambient pairing used in the Specht construction. -/
@[simp]
theorem youngPermutationModuleForm_baseChangeEquiv (μ : YoungDiagram)
    (x y : S ⊗[R] youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q' μ
        (youngPermutationModuleBaseChangeEquiv h (shapePartition μ) x)
        (youngPermutationModuleBaseChangeEquiv h (shapePartition μ) y) =
      (youngPermutationModuleForm q μ).baseChange S x y := by
  let f := (youngPermutationModuleForm q' μ).comp
    (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).toLinearMap
    (youngPermutationModuleBaseChangeEquiv h (shapePartition μ)).toLinearMap
  have hf : f = (youngPermutationModuleForm q μ).baseChange S := by
    apply ((youngPermutationModuleBasis q μ).baseChange S).ext
    intro s
    apply ((youngPermutationModuleBasis q μ).baseChange S).ext
    intro t
    simp [f, LinearMap.BilinForm.comp_apply, youngPermutationModuleForm,
      Module.Basis.toDual_apply]
  exact LinearMap.congr_fun₂ hf x y

/-- The integral tableau form specializes by the coefficient map, including at singular fibres. -/
@[simp]
theorem youngPermutationModuleForm_youngPermutationModuleMap (μ : YoungDiagram)
    (x y : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q' μ (youngPermutationModuleMap h (shapePartition μ) x)
        (youngPermutationModuleMap h (shapePartition μ) y) =
      algebraMap R S (youngPermutationModuleForm q μ x y) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    youngPermutationModuleForm_baseChangeEquiv h μ (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)

end TauCeti.TypeAHeckeAlgebra
