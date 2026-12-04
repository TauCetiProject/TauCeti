/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Base change of parabolic Hecke permutation modules

The integral permutation module `H C_J(q)` commutes with extension of coefficients:
`S ⊗[R] (H_R C_J(q)) ≃ₗ[S] H_S C_J(q')`, where `q'` is the image of `q`.
The equivalence sends `s ⊗ v` to `s` times the coefficient change of `v`, carries each
minimal-coset basis vector to the vector with the same index, and intertwines the Hecke
actions. No flatness, invertible quantum factorial, or separation of the Hecke roots is
required. In particular this specializes the ambient permutation modules of the integral
Specht construction at roots of unity and in positive characteristic.

The proof uses the integral minimal-coset basis, rather than treating extension of scalars
as preserving arbitrary submodules. In fact, the base-changed inclusion in the Hecke algebra
is injective even for a nonflat coefficient algebra.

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
variable {q : Rˣ} {q' : Sˣ} {n : ℕ} {W : Type*} [Group W]
variable (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
variable (h : algebraMap R S q = q')

/-- Coefficient change on the integral parabolic permutation module. -/
noncomputable def permutationModuleMap :
    permutationModule (q := q) cs J →ₗ[R] permutationModule (q := q') cs J :=
  ((map n h).toLinearMap.comp
    ((permutationModule (q := q) cs J).subtype.restrictScalars R)).codRestrict
      ((permutationModule (q := q') cs J).restrictScalars R) fun v => by
      obtain ⟨a, ha⟩ := (mem_permutationModule_iff cs J v.val).mp v.property
      apply (mem_permutationModule_iff cs J _).mpr
      refine ⟨map n h a, ?_⟩
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.subtype_apply, AlgHom.toLinearMap_apply, ← ha, map_mul,
        map_parabolicEigenSum, h]

/-- The underlying algebra element is the usual coefficient-change map. -/
@[simp]
theorem coe_permutationModuleMap (v : permutationModule (q := q) cs J) :
    (permutationModuleMap cs J h v : TypeAHeckeAlgebra S q' n) = map n h v := by
  -- The restrictions only attach membership proofs; both underlying functions are `map n h`.
  rfl

/-- Coefficient change preserves the integral minimal-coset basis. -/
@[simp]
theorem permutationModuleMap_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleMap cs J h (permutationModuleBasis (q := q) cs J d) =
      permutationModuleBasis (q := q') cs J d := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, coe_permutationModuleBasis, map_mul, map_Tw,
    map_parabolicEigenSum, h]

/-- Coefficient change intertwines the Hecke actions on permutation modules. -/
theorem permutationModuleMap_smul (a : TypeAHeckeAlgebra R q n)
    (v : permutationModule (q := q) cs J) :
    permutationModuleMap cs J h (a • v) = map n h a • permutationModuleMap cs J h v := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, Submodule.coe_smul, smul_eq_mul, map_mul]

/-- Extension of coefficients of an integral parabolic permutation module, with the same
minimal-coset basis. This holds for every coefficient algebra, including nonflat ones. -/
noncomputable def permutationModuleBaseChangeEquiv :
    S ⊗[R] permutationModule (q := q) cs J ≃ₗ[S] permutationModule (q := q') cs J :=
  LinearEquiv.ofBijective ((permutationModuleMap cs J h).liftBaseChange S) <| by
    have he : (permutationModuleMap cs J h).liftBaseChange S =
        (((permutationModuleBasis (q := q) cs J).baseChange S).equiv
          (permutationModuleBasis (q := q') cs J) (Equiv.refl _)).toLinearMap := by
      apply ((permutationModuleBasis (q := q) cs J).baseChange S).ext
      intro d
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
        Module.Basis.baseChange_apply]
      simp
    rw [he]
    exact LinearEquiv.bijective _

/-- On a pure tensor, extension of coefficients multiplies the specialized vector by its
scalar tensor factor. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_tmul (s : S)
    (v : permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h (s ⊗ₜ[R] v) =
      s • permutationModuleMap cs J h v := by
  simp only [permutationModuleBaseChangeEquiv, LinearEquiv.ofBijective_apply,
    LinearMap.liftBaseChange_tmul]

/-- The inverse equivalence recovers the pure tensor of each coset basis vector. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_symm_basis
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (permutationModuleBaseChangeEquiv cs J h).symm
        (permutationModuleBasis (q := q') cs J d) =
      1 ⊗ₜ[R] permutationModuleBasis (q := q) cs J d := by
  apply (permutationModuleBaseChangeEquiv cs J h).injective
  simp

/-- The extended inclusion into the Hecke algebra agrees with the module equivalence and
the algebra base-change equivalence. -/
theorem coe_permutationModuleBaseChangeEquiv
    (z : S ⊗[R] permutationModule (q := q) cs J) :
    (permutationModuleBaseChangeEquiv cs J h z : TypeAHeckeAlgebra S q' n) =
      algebraTensorAlgEquiv n h
        (((permutationModule (q := q) cs J).subtype.restrictScalars R).baseChange S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    simp only [permutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul_of_tower,
      coe_permutationModuleMap, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, algebraTensorAlgEquiv_tmul]
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

/-- The inclusion of the permutation module remains injective after arbitrary coefficient
extension. Flatness of `S` over `R` is not needed. -/
theorem baseChange_permutationModule_subtype_injective :
    Function.Injective
      (((permutationModule (q := q) cs J).subtype.restrictScalars R).baseChange S) := by
  let qS : Sˣ := Units.map (algebraMap R S) q
  have hs : algebraMap R S q = (qS : S) := (Units.coe_map _ _).symm
  intro x y hxy
  apply (permutationModuleBaseChangeEquiv cs J hs).injective
  apply Subtype.ext
  simp only [coe_permutationModuleBaseChangeEquiv cs J hs, hxy]

/-- The scalar extension of the action of any Hecke element is intertwined with the action
of its coefficient change. This is an identity of operators on all tensors. -/
theorem permutationModuleBaseChangeEquiv_baseChange_lsmul (a : TypeAHeckeAlgebra R q n)
    (z : S ⊗[R] permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h
        (((Algebra.lsmul R R (permutationModule (q := q) cs J)) a).baseChange S z) =
      map n h a • permutationModuleBaseChangeEquiv cs J h z := by
  induction z using TensorProduct.inductionOn with
  | tmul s v =>
    simp only [LinearMap.baseChange_tmul, Algebra.lsmul_apply,
      permutationModuleBaseChangeEquiv_tmul, permutationModuleMap_smul,
      smul_comm s (map n h a)]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

end TauCeti.TypeAHeckeAlgebra
