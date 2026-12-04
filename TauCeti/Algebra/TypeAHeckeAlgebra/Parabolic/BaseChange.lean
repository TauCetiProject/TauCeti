/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.BaseChange

/-!
# Scalar extension of parabolic Hecke permutation modules

The canonical map `S ⊗[R] H_R C_J(q) → H_S C_J(q')` is an isomorphism whenever the
unit parameter `q` maps to `q'`. It sends `s ⊗ v` to `s` times the coefficient change
of `v`, preserves the minimal-coset basis, and intertwines the Hecke actions.

No flatness or invertibility of a quantum factorial is needed: the unnormalized
permutation ideals have the same coset basis over both coefficient rings. Thus these
ambient modules for Specht constructions specialize also at singular parameters.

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
  {q : Rˣ} {q' : Sˣ} {n : ℕ} {W : Type*} [Group W]
  (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
  (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]
  (h : algebraMap R S q = q')

/-- Coefficient change restricts to the unnormalized parabolic permutation ideals. -/
noncomputable def permutationModuleMap :
    permutationModule (q := q) cs J →ₗ[R] permutationModule (q := q') cs J :=
  ((map n h).toLinearMap.comp
    ((permutationModule cs J).subtype.restrictScalars R)).codRestrict
      ((permutationModule (q := q') cs J).restrictScalars R) fun v ↦ by
      obtain ⟨x, hx⟩ := (mem_permutationModule_iff cs J v.val).mp v.property
      apply (mem_permutationModule_iff cs J _).mpr
      refine ⟨map n h x, ?_⟩
      simpa only [map_mul, map_parabolicEigenSum, h, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
        using congrArg (map n h) hx

/-- The restricted coefficient map is the ambient coefficient map on underlying elements. -/
@[simp]
theorem coe_permutationModuleMap (v : permutationModule (q := q) cs J) :
    (permutationModuleMap cs J h v : TypeAHeckeAlgebra S q' n) = map n h v := (rfl)

/-- Coefficient change preserves the minimal-coset basis and its indices. -/
@[simp]
theorem permutationModuleMap_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleMap cs J h (permutationModuleBasis cs J d) =
      permutationModuleBasis (q := q') cs J d := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, coe_permutationModuleBasis, map_mul, map_Tw,
    map_parabolicEigenSum, h]

/-- The coefficient map intertwines left multiplication by every Hecke element. -/
theorem permutationModuleMap_smul (x : TypeAHeckeAlgebra R q n)
    (v : permutationModule (q := q) cs J) :
    permutationModuleMap cs J h (x • v) = map n h x • permutationModuleMap cs J h v := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, Submodule.coe_smul, smul_eq_mul, map_mul]

/-- Scalar extension of the unnormalized parabolic permutation ideal. It is the canonical
coefficient map on pure tensors, even for nonflat coefficient extensions. -/
noncomputable def permutationModuleBaseChangeEquiv :
    S ⊗[R] permutationModule (q := q) cs J ≃ₗ[S] permutationModule (q := q') cs J :=
  LinearEquiv.ofBijective ((permutationModuleMap cs J h).liftBaseChange S) <| by
    let e := ((permutationModuleBasis (q := q) cs J).baseChange S).equiv
      (permutationModuleBasis (q := q') cs J) (Equiv.refl _)
    have he : (permutationModuleMap cs J h).liftBaseChange S = e.toLinearMap := by
      apply ((permutationModuleBasis (q := q) cs J).baseChange S).ext
      intro d
      simpa only [Module.Basis.baseChange_apply, LinearMap.liftBaseChange_one_tmul,
        permutationModuleMap_basis, LinearEquiv.coe_toLinearMap, Equiv.refl_apply] using
        (((permutationModuleBasis (q := q) cs J).baseChange S).equiv_apply d
          (permutationModuleBasis (q := q') cs J) (Equiv.refl _)).symm
    rw [he]
    exact e.bijective

/-- On every pure tensor the equivalence is the canonical coefficient map. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_tmul (s : S)
    (v : permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h (s ⊗ₜ v) =
      s • permutationModuleMap cs J h v := (rfl)

/-- The inverse sends a coset vector to the same vector tensored with one. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_symm_basis
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (permutationModuleBaseChangeEquiv cs J h).symm (permutationModuleBasis cs J d) =
      1 ⊗ₜ permutationModuleBasis (q := q) cs J d := by
  apply (permutationModuleBaseChangeEquiv cs J h).injective
  simp

/-- Scalar extension of the permutation ideal commutes with its inclusion in the Hecke
algebra and the ambient algebra's scalar-extension equivalence. -/
@[simp]
theorem coe_permutationModuleBaseChangeEquiv
    (z : S ⊗[R] permutationModule (q := q) cs J) :
    (permutationModuleBaseChangeEquiv cs J h z : TypeAHeckeAlgebra S q' n) =
      algebraTensorAlgEquiv n h
        (((permutationModule cs J).subtype.restrictScalars R).lTensor S z) := by
  induction z with
  | tmul s v =>
    simp only [permutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul_of_tower,
      coe_permutationModuleMap, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, algebraTensorAlgEquiv_tmul]
  | add z w hz hw => simp only [map_add, Submodule.coe_add, hz, hw]

/-- Scalar extension intertwines the original Hecke action on the right tensor factor
with left multiplication by the specialized Hecke element. -/
theorem permutationModuleBaseChangeEquiv_lTensor (x : TypeAHeckeAlgebra R q n)
    (z : S ⊗[R] permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h
        ((Algebra.lsmul R R (permutationModule (q := q) cs J) x).lTensor S z) =
      map n h x • permutationModuleBaseChangeEquiv cs J h z := by
  induction z with
  | tmul s v =>
    simp only [LinearMap.lTensor_tmul, Algebra.lsmul_apply,
      permutationModuleBaseChangeEquiv_tmul, permutationModuleMap_smul]
    exact smul_comm _ _ _
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]

end TauCeti.TypeAHeckeAlgebra
