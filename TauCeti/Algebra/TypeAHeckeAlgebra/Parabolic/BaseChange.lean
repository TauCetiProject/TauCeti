/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.TypeAHeckeAlgebra.BaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule

/-!
# Base change of parabolic Hecke permutation modules

The unnormalized parabolic symmetrizer specializes coefficientwise. Consequently the
permutation module `H C_J(q)` commutes with arbitrary scalar extension: tensoring its
minimal-coset basis gives the minimal-coset basis at the new parameter. The equivalence is
the restriction of coefficient change in the ambient Hecke algebra, and intertwines left
multiplication. No flatness or nonvanishing quantum factorial is required, so this applies
also to specializations at roots of unity and in positive characteristic.

The integral permutation modules and their bases are those of Dipper–James,
*Representations of Hecke algebras of general linear groups* (1986), Section 3, and
Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group* (1999), Chapter 3.
The scalar-extension construction uses Mathlib's `Module.Basis.baseChange`.
-/

public section

open scoped TensorProduct

namespace TauCeti.TypeAHeckeAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} {n : ℕ}
variable {W : Type*} [Group W]
variable (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
variable (h : algebraMap R S q = q')

/-- Coefficient change preserves every weighted parabolic sum, without an eigenvalue
condition on its weight. -/
@[simp]
theorem map_parabolicEigenSum (a : R) :
    map n h (parabolicEigenSum (q := q) cs J a) =
      parabolicEigenSum (q := q') cs J (algebraMap R S a) := by
  classical
  let := Fintype.ofFinite (cs.parabolic J)
  simp only [parabolicEigenSum_eq_sum, map_sum, map_smul, map_Tw,
    ← map_pow, algebraMap_smul]

/-- Coefficient change on a permutation module is the restriction of the ambient
Hecke algebra map. -/
noncomputable def permutationModuleMap :
    permutationModule (q := q) cs J →ₗ[R] permutationModule (q := q') cs J :=
  ((map n h).toLinearMap.comp
    ((permutationModule (q := q) cs J).subtype.restrictScalars R)).codRestrict
      ((permutationModule (q := q') cs J).restrictScalars R) fun x ↦ by
      obtain ⟨y, hy⟩ := (mem_permutationModule_iff cs J x.val).mp x.property
      apply (mem_permutationModule_iff (q := q') cs J _).mpr
      exact ⟨map n h y, by
        simpa only [map_mul, map_parabolicEigenSum, h, LinearMap.comp_apply,
          LinearMap.restrictScalars_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
          using congrArg (map n h) hy⟩

/-- The module coefficient map agrees with coefficient change in the ambient algebra. -/
@[simp]
theorem coe_permutationModuleMap (x : permutationModule (q := q) cs J) :
    (permutationModuleMap cs J h x : TypeAHeckeAlgebra S q' n) = map n h x := (rfl)

/-- Coefficient change sends each minimal-coset basis vector to the vector with the
same index. -/
@[simp]
theorem permutationModuleMap_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleMap cs J h (permutationModuleBasis (q := q) cs J d) =
      permutationModuleBasis (q := q') cs J d := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, coe_permutationModuleBasis, map_mul,
    map_Tw, map_parabolicEigenSum, h]

/-- The coefficient map intertwines the original and specialized Hecke actions. -/
theorem permutationModuleMap_smul (a : TypeAHeckeAlgebra R q n)
    (x : permutationModule (q := q) cs J) :
    permutationModuleMap cs J h (a • x) = map n h a • permutationModuleMap cs J h x := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, Submodule.coe_smul, smul_eq_mul, map_mul]

/-- Parabolic permutation modules commute with scalar extension, with their
minimal-coset bases preserved. This holds for arbitrary coefficient algebras. -/
noncomputable def permutationModuleBaseChange :
    S ⊗[R] permutationModule (q := q) cs J ≃ₗ[S] permutationModule (q := q') cs J :=
  LinearEquiv.ofBijective ((permutationModuleMap cs J h).liftBaseChange S) <| by
    let e := ((permutationModuleBasis (q := q) cs J).baseChange S).equiv
      (permutationModuleBasis (q := q') cs J) (Equiv.refl _)
    have he : (permutationModuleMap cs J h).liftBaseChange S = e.toLinearMap := by
      apply ((permutationModuleBasis (q := q) cs J).baseChange S).ext
      intro d
      simp only [LinearEquiv.coe_toLinearMap, e, Module.Basis.equiv_apply, Equiv.refl_apply]
      rw [Module.Basis.baseChange_apply, LinearMap.liftBaseChange_tmul,
        permutationModuleMap_basis, one_smul]
    rw [he]
    exact e.bijective

/-- The base-change equivalence is the scalar extension of coefficient change. -/
theorem permutationModuleBaseChange_toLinearMap :
    (permutationModuleBaseChange cs J h).toLinearMap =
      (permutationModuleMap cs J h).liftBaseChange S := (rfl)

/-- Evaluation on arbitrary pure tensors identifies base change with the ambient
coefficient map followed by scalar multiplication. -/
@[simp]
theorem permutationModuleBaseChange_tmul (s : S)
    (x : permutationModule (q := q) cs J) :
    permutationModuleBaseChange cs J h (s ⊗ₜ x) = s • permutationModuleMap cs J h x := (rfl)

/-- The inverse equivalence sends a specialized coset vector to its original pure tensor. -/
@[simp]
theorem permutationModuleBaseChange_symm_basis
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (permutationModuleBaseChange cs J h).symm (permutationModuleBasis (q := q') cs J d) =
      1 ⊗ₜ permutationModuleBasis (q := q) cs J d := by
  apply (permutationModuleBaseChange cs J h).injective
  simp only [LinearEquiv.apply_symm_apply, permutationModuleBaseChange_tmul,
    permutationModuleMap_basis, one_smul]

/-- Base change intertwines the scalar extension of left multiplication with the
specialized Hecke action on every tensor. -/
theorem permutationModuleBaseChange_intertwines (a : TypeAHeckeAlgebra R q n)
    (x : S ⊗[R] permutationModule (q := q) cs J) :
    permutationModuleBaseChange cs J h
        ((DistribSMul.toLinearMap R (permutationModule (q := q) cs J) a).baseChange S x) =
      map n h a • permutationModuleBaseChange cs J h x := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [LinearMap.baseChange_tmul, DistribSMul.toLinearMap_apply,
      permutationModuleBaseChange_tmul, permutationModuleMap_smul, smul_comm s (map n h a)]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

end TauCeti.TypeAHeckeAlgebra
