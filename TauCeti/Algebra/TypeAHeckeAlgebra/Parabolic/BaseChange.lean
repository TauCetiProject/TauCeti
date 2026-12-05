/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.Form
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.BaseChange

/-!
# Base change of parabolic Hecke permutation modules

The left ideal `H C_J(q)` commutes with every extension of the commutative coefficient
ring. The comparison sends `s ⊗ x` to `s • map x`, preserves the minimal-coset basis,
intertwines the Hecke action, and identifies the scalar extension of the integral
permutation-module form with the form over the new ring.

No flatness or invertibility of a parabolic quantum factorial is required. In particular,
the ambient permutation modules and their forms can be specialized at roots of unity
before constructing Specht submodules; the comparison does not assert that radicals of
forms commute with arbitrary specialization.

The construction uses Mathlib's `Module.Basis.baseChange` and tensor-product lift.
The form comparison follows the cellular comparison in
`TauCeti.Algebra.Cellular.BaseChange`.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {q : Rˣ} {q' : Sˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
variable (h : algebraMap R S q = q')

/-- Coefficient change restricted to the parabolic permutation ideal. -/
noncomputable def permutationModuleMap :
    permutationModule (q := q) cs J →ₗ[R] permutationModule (q := q') cs J :=
  LinearMap.codRestrict ((permutationModule (q := q') cs J).restrictScalars R)
    ((map n h).toLinearMap.comp
      ((permutationModule (q := q) cs J).subtype.restrictScalars R)) fun x ↦ by
    obtain ⟨a, ha⟩ := (mem_permutationModule_iff cs J _).mp x.property
    exact (mem_permutationModule_iff cs J _).mpr ⟨map n h a, by
      simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.subtype_apply, AlgHom.toLinearMap_apply, map_mul, map_parabolicEigenSum, h]
        using congrArg (map n h) ha⟩

/-- The restricted map is the ambient Hecke coefficient-change map. -/
@[simp]
theorem coe_permutationModuleMap (x : permutationModule (q := q) cs J) :
    (permutationModuleMap cs J h x : TypeAHeckeAlgebra S q' n) =
      map n h (x : TypeAHeckeAlgebra R q n) := (rfl)

/-- Coefficient change preserves each minimal-coset basis vector. -/
@[simp↓]
theorem permutationModuleMap_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleMap cs J h (permutationModuleBasis (q := q) cs J d) =
      permutationModuleBasis (q := q') cs J d := by
  apply Subtype.ext
  simp [h]

/-- The restricted coefficient map intertwines multiplication by Hecke elements. -/
@[simp]
theorem permutationModuleMap_smul (a : TypeAHeckeAlgebra R q n)
    (x : permutationModule (q := q) cs J) :
    permutationModuleMap cs J h (a • x) = map n h a • permutationModuleMap cs J h x := by
  apply Subtype.ext
  simp

/-- Scalar extension of the parabolic permutation ideal is the permutation ideal over the
new coefficient ring, with the same minimal-coset basis. -/
noncomputable def permutationModuleBaseChangeEquiv :
    S ⊗[R] permutationModule (q := q) cs J ≃ₗ[S] permutationModule (q := q') cs J := by
  let f := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : S →ₗ[S] S).smulRight (permutationModuleMap cs J h))
  refine LinearEquiv.ofBijective f ?_
  have hf : f = ((permutationModuleBasis (q := q) cs J).baseChange S).equiv
      (permutationModuleBasis (q := q') cs J) (Equiv.refl _) := by
    apply ((permutationModuleBasis (q := q) cs J).baseChange S).ext
    intro d
    calc
      f ((permutationModuleBasis (q := q) cs J).baseChange S d) =
          permutationModuleBasis (q := q') cs J d := by simp [f]
      _ = _ := (((permutationModuleBasis (q := q) cs J).baseChange S).equiv_apply d
        (permutationModuleBasis (q := q') cs J) (Equiv.refl _)).symm
  rw [hf]
  exact LinearEquiv.bijective _

/-- On pure tensors the comparison is scalar multiplication after coefficient change. -/
@[simp↓]
theorem permutationModuleBaseChangeEquiv_tmul (s : S)
    (x : permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h (s ⊗ₜ[R] x) =
      s • permutationModuleMap cs J h x := by
  simp [permutationModuleBaseChangeEquiv]

/-- The inverse comparison on a coset basis vector. -/
@[simp↓]
theorem permutationModuleBaseChangeEquiv_symm_basis
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (permutationModuleBaseChangeEquiv cs J h).symm
      (permutationModuleBasis (q := q') cs J d) =
        1 ⊗ₜ[R] permutationModuleBasis (q := q) cs J d := by
  apply (permutationModuleBaseChangeEquiv cs J h).injective
  simp

/-- The comparison intertwines the scalar extension of each Hecke operator. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_smul (a : TypeAHeckeAlgebra R q n)
    (x : S ⊗[R] permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h
        (((Algebra.lsmul R R (permutationModule (q := q) cs J)) a).baseChange S x) =
      map n h a • permutationModuleBaseChangeEquiv cs J h x := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    simp [permutationModuleBaseChangeEquiv_tmul cs J h, permutationModuleMap_smul,
      smul_comm (map n h a) s]
  | add x y hx hy => simp [hx, hy, smul_add]

/-- The comparison identifies the scalar-extended form with the integral form over `S`. -/
@[simp]
theorem permutationModuleForm_baseChangeEquiv
    (x y : S ⊗[R] permutationModule (q := q) cs J) :
    permutationModuleForm cs J (permutationModuleBaseChangeEquiv cs J h x)
        (permutationModuleBaseChangeEquiv cs J h y) =
      (permutationModuleForm (q := q) cs J).baseChange S x y := by
  classical
  let e := permutationModuleBaseChangeEquiv cs J h
  have hf : (permutationModuleForm cs J).comp e.toLinearMap e.toLinearMap =
      (permutationModuleForm (q := q) cs J).baseChange S := by
    apply LinearMap.BilinForm.ext_basis ((permutationModuleBasis (q := q) cs J).baseChange S)
    intro d f
    simp [e, LinearMap.BilinForm.comp_apply, Module.Basis.toDual_apply]
  exact LinearMap.congr_fun₂ hf x y

/-- Coefficient change preserves the integral form, without normalizing the symmetrizer. -/
@[simp]
theorem permutationModuleForm_map
    (x y : permutationModule (q := q) cs J) :
    permutationModuleForm cs J (permutationModuleMap cs J h x) (permutationModuleMap cs J h y) =
      algebraMap R S (permutationModuleForm cs J x y) := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    permutationModuleForm_baseChangeEquiv cs J h (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)

end TauCeti.TypeAHeckeAlgebra
