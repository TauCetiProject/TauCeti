/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Young.Form
public import Mathlib.LinearAlgebra.TensorProduct.Basis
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

The construction uses Mathlib's `Module.Basis.baseChange` and `Module.Basis.equiv`, applied
to the Dipper–James basis from `Young.PermutationModule`.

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

/-- Coefficient change restricts to the integral Young permutation ideal. -/
def youngPermutationModuleMap {n : ℕ} (ν : n.Partition) :
    youngPermutationModule q ν →ₗ[R] youngPermutationModule q' ν where
  toFun x := ⟨map n h x, by
    obtain ⟨a, ha⟩ := (mem_youngPermutationModule_iff q ν x).mp x.property
    exact (mem_youngPermutationModule_iff q' ν _).mpr
      ⟨map n h a, by rw [← map_youngRowSymmetrizer h, ← map_mul, ha]⟩⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (map_smul _ _ _)

/-- The restricted coefficient map agrees with coefficient change in the ambient algebra. -/
@[simp]
theorem coe_youngPermutationModuleMap {n : ℕ} (ν : n.Partition)
    (x : youngPermutationModule q ν) :
    (youngPermutationModuleMap h ν x : TypeAHeckeAlgebra S q' n) = map n h x :=
  (rfl)

/-- The minimal-coset basis specializes with its permutation index unchanged. -/
@[simp]
theorem youngPermutationModuleMap_cosetBasis {n : ℕ} (ν : n.Partition)
    (d : {d : Equiv.Perm (Fin n) //
      (permCoxeterSystem n).IsMinimalCosetRep (youngParabolicSet ν) d}) :
    youngPermutationModuleMap h ν (youngPermutationModuleCosetBasis q ν d) =
      youngPermutationModuleCosetBasis q' ν d := by
  apply Subtype.ext
  simp

/-- The row-standard tableau basis specializes with its tableau index unchanged. -/
@[simp]
theorem youngPermutationModuleMap_basis (μ : YoungDiagram) (t : RowStandardTableau μ) :
    youngPermutationModuleMap h (shapePartition μ) (youngPermutationModuleBasis q μ t) =
      youngPermutationModuleBasis q' μ t := by
  apply Subtype.ext
  simp

/-- Coefficient change intertwines the action on the actual Young ideals. -/
@[simp]
theorem youngPermutationModuleMap_smul {n : ℕ} (ν : n.Partition)
    (a : TypeAHeckeAlgebra R q n) (x : youngPermutationModule q ν) :
    youngPermutationModuleMap h ν (a • x) = map n h a • youngPermutationModuleMap h ν x := by
  apply Subtype.ext
  simp [smul_eq_mul]

/-- Young permutation ideals commute with arbitrary scalar extension. No flatness of `S`
over `R` is required, even when a row quantum factorial vanishes after specialization. -/
noncomputable def youngPermutationModuleBaseChangeEquiv {n : ℕ} (ν : n.Partition) :
    S ⊗[R] youngPermutationModule q ν ≃ₗ[S] youngPermutationModule q' ν := by
  let e := ((youngPermutationModuleCosetBasis q ν).baseChange S).equiv
    (youngPermutationModuleCosetBasis q' ν) (Equiv.refl _)
  have he : (youngPermutationModuleMap h ν).liftBaseChange S = e.toLinearMap := by
    apply ((youngPermutationModuleCosetBasis q ν).baseChange S).ext
    intro d
    dsimp only [e, LinearEquiv.coe_toLinearMap]
    rw [Module.Basis.equiv_apply]
    simp
  exact LinearEquiv.ofBijective ((youngPermutationModuleMap h ν).liftBaseChange S)
    (by rw [he]; exact e.bijective)

/-- The scalar extension equivalence on pure tensors is the restricted coefficient map. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_tmul {n : ℕ} (ν : n.Partition)
    (s : S) (x : youngPermutationModule q ν) :
    youngPermutationModuleBaseChangeEquiv h ν (s ⊗ₜ[R] x) =
      s • youngPermutationModuleMap h ν x := by
  rfl

/-- The inverse equivalence on a specialized minimal-coset basis vector. -/
@[simp]
theorem youngPermutationModuleBaseChangeEquiv_symm_cosetBasis {n : ℕ} (ν : n.Partition)
    (d : {d : Equiv.Perm (Fin n) //
      (permCoxeterSystem n).IsMinimalCosetRep (youngParabolicSet ν) d}) :
    (youngPermutationModuleBaseChangeEquiv h ν).symm
        (youngPermutationModuleCosetBasis q' ν d) =
      1 ⊗ₜ[R] youngPermutationModuleCosetBasis q ν d := by
  apply (youngPermutationModuleBaseChangeEquiv h ν).injective
  simp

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
theorem youngPermutationModuleBasis_repr_map (μ : YoungDiagram)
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
theorem youngPermutationModuleForm_map (μ : YoungDiagram)
    (x y : youngPermutationModule q (shapePartition μ)) :
    youngPermutationModuleForm q' μ (youngPermutationModuleMap h (shapePartition μ) x)
        (youngPermutationModuleMap h (shapePartition μ) y) =
      algebraMap R S (youngPermutationModuleForm q μ x y) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    youngPermutationModuleForm_baseChangeEquiv h μ (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)

end TauCeti.TypeAHeckeAlgebra
