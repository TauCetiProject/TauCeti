/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.BaseChange

/-!
# Scalar extension of parabolic Hecke permutation modules

For an arbitrary homomorphism of commutative coefficient rings, scalar extension of the left
ideal `H C_J(q)` is the left ideal of the specialized row symmetrizer. The equivalence sends
`s ⊗ v` to `s • map v`, preserves the minimal-coset basis, and intertwines the Hecke action.
In particular, the inclusion of the ideal into the Hecke algebra stays injective after this
scalar extension, although the coefficient algebra need not be flat.

This allows integral constructions in permutation modules to be specialized at singular
parameters without identifying an abstract tensor product with its image by assumption.
No parabolic quantum factorial is inverted.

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

/-- Coefficient change carries the parabolic permutation ideal into its specialization. -/
theorem map_mem_permutationModule {x : TypeAHeckeAlgebra R q n}
    (hx : x ∈ permutationModule cs J) : map n h x ∈ permutationModule cs J := by
  obtain ⟨y, rfl⟩ := (mem_permutationModule_iff cs J x).mp hx
  rw [map_mul, map_parabolicEigenSum, h]
  exact (mem_permutationModule_iff cs J _).mpr ⟨map n h y, rfl⟩

/-- Coefficient change restricted to the parabolic permutation module. -/
noncomputable def permutationModuleMap :
    permutationModule (q := q) cs J →ₗ[R] permutationModule (q := q') cs J :=
  ((map n h).toLinearMap.comp ((permutationModule cs J).subtype.restrictScalars R)).codRestrict
    ((permutationModule cs J).restrictScalars R) fun x ↦ map_mem_permutationModule cs J h x.property

/-- The restricted coefficient map agrees with the algebra coefficient map. -/
@[simp]
theorem coe_permutationModuleMap (x : permutationModule (q := q) cs J) :
    (permutationModuleMap cs J h x : TypeAHeckeAlgebra S q' n) = map n h x := (rfl)

/-- Coefficient change preserves every minimal-coset permutation vector. -/
@[simp]
theorem permutationModuleMap_basis (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleMap cs J h (permutationModuleBasis cs J d) =
      permutationModuleBasis (q := q') cs J d := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, coe_permutationModuleBasis, map_mul,
    map_Tw, map_parabolicEigenSum, h]

/-- The restricted coefficient map intertwines left multiplication by the Hecke algebra. -/
theorem permutationModuleMap_smul (a : TypeAHeckeAlgebra R q n)
    (x : permutationModule (q := q) cs J) :
    permutationModuleMap cs J h (a • x) = map n h a • permutationModuleMap cs J h x := by
  apply Subtype.ext
  simp only [coe_permutationModuleMap, Submodule.coe_smul, smul_eq_mul, map_mul]

/-- Scalar extension of a parabolic permutation module is its specialized permutation module.
This holds for arbitrary coefficient algebras, without flatness or root-separation assumptions. -/
noncomputable def permutationModuleBaseChangeEquiv :
    S ⊗[R] permutationModule (q := q) cs J ≃ₗ[S] permutationModule (q := q') cs J :=
  ((permutationModuleBasis (q := q) cs J).isBaseChange_of_map_basis
    (permutationModuleBasis (q := q') cs J) (permutationModuleMap cs J h)
    (permutationModuleMap_basis cs J h)).equiv

/-- On pure tensors the specialization equivalence is `s ⊗ x ↦ s • map x`. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_tmul (s : S)
    (x : permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h (s ⊗ₜ[R] x) =
      s • permutationModuleMap cs J h x := by
  exact IsBaseChange.equiv_tmul _ s x

/-- The inverse specialization equivalence sends each coset vector to its integral tensor. -/
@[simp]
theorem permutationModuleBaseChangeEquiv_symm_basis
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    (permutationModuleBaseChangeEquiv cs J h).symm (permutationModuleBasis cs J d) =
      1 ⊗ₜ[R] permutationModuleBasis cs J d := by
  apply (permutationModuleBaseChangeEquiv cs J h).injective
  simp only [LinearEquiv.apply_symm_apply, permutationModuleBaseChangeEquiv_tmul,
    permutationModuleMap_basis, one_smul]

/-- The specialization equivalence is compatible with the embeddings in the ambient Hecke
algebras and the algebra base-change equivalence. -/
theorem coe_permutationModuleBaseChangeEquiv
    (x : S ⊗[R] permutationModule (q := q) cs J) :
    (permutationModuleBaseChangeEquiv cs J h x : TypeAHeckeAlgebra S q' n) =
      algebraTensorAlgEquiv n h
        (((permutationModule (q := q) cs J).subtype.restrictScalars R).baseChange S x) := by
  induction x with
  | tmul s x =>
    simp only [permutationModuleBaseChangeEquiv_tmul, Submodule.coe_smul_of_tower,
      coe_permutationModuleMap, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply,
      Submodule.subtype_apply, algebraTensorAlgEquiv_tmul]
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

/-- The inclusion of a parabolic permutation ideal remains injective after every scalar
extension, even when the coefficient algebra is not flat. -/
theorem baseChange_permutationModule_subtype_injective :
    Function.Injective
      (((permutationModule (q := q) cs J).subtype.restrictScalars R).baseChange S) := by
  let qS : Sˣ := Units.map (algebraMap R S) q
  have hS : algebraMap R S (q : R) = (qS : S) := by simp [qS]
  intro x y hxy
  apply (permutationModuleBaseChangeEquiv cs J hS).injective
  apply Subtype.ext
  rw [coe_permutationModuleBaseChangeEquiv, coe_permutationModuleBaseChangeEquiv, hxy]

/-- Specialization intertwines the extended action of every integral Hecke element with
left multiplication by its coefficient image. -/
theorem permutationModuleBaseChangeEquiv_baseChange_lsmul
    (a : TypeAHeckeAlgebra R q n) (x : S ⊗[R] permutationModule (q := q) cs J) :
    permutationModuleBaseChangeEquiv cs J h
        ((Algebra.lsmul R R (permutationModule (q := q) cs J) a).baseChange S x) =
      map n h a • permutationModuleBaseChangeEquiv cs J h x := by
  induction x with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, Algebra.lsmul_apply,
      permutationModuleBaseChangeEquiv_tmul, permutationModuleBaseChangeEquiv_tmul,
      permutationModuleMap_smul]
    exact smul_comm s (map n h a) _
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

end TauCeti.TypeAHeckeAlgebra
