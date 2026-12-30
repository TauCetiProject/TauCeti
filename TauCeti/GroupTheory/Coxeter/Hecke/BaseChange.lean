/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.GroupTheory.Coxeter.Hecke.Basic

/-!
# Base change of Coxeter Hecke algebras

For a Coxeter matrix `M`, a commutative semiring `R` and an `R`-algebra `S` that is a commutative
semiring, extending scalars carries the quadratic parameter `c` to its image in `S`. The braid
relations are unchanged.

## Main results

* `CoxeterMatrix.HeckeAlgebra.map` changes coefficients. The formulas `map_T` and `map_Tw`
  preserve generators and reduced-word elements. The latter uses a Coxeter system for `M`.
  The laws `map_id` and `map_map` cover identity and successive extensions.
* `CoxeterMatrix.HeckeAlgebra.algebraTensorAlgEquiv` identifies the scalar extension with
  the Hecke algebra at the new parameter. The formulas `algebraTensorAlgEquiv_tmul`,
  `algebraTensorAlgEquiv_tmul_T` and `algebraTensorAlgEquiv_tmul_Tw` give the forward map.
  The formulas `algebraTensorAlgEquiv_symm_map`, `algebraTensorAlgEquiv_symm_T` and
  `algebraTensorAlgEquiv_symm_Tw` give its inverse. The two formulas for `Tw` use a Coxeter system.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the
  Hecke rings of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §3.
* The construction follows the type A case in `TauCeti.TypeAHeckeAlgebra.algebraTensorAlgEquiv`,
  using `AlgHom.liftEquiv` for scalar extension.
* OpenAI Codex assisted with the formalization.
-/

public section

open scoped TensorProduct

namespace CoxeterMatrix.HeckeAlgebra

variable {B R S : Type*} (M : CoxeterMatrix B) [CommSemiring R] [CommSemiring S]
  [Algebra R S] {c : R} {d : S}

/-- Coefficient change sends each generator to the corresponding generator at the mapped
parameter. -/
def map (h : algebraMap R S c = d) : M.HeckeAlgebra c →ₐ[R] M.HeckeAlgebra d :=
  lift (T M d) (fun i ↦ by rw [T_mul_self, ← h, IsScalarTower.algebraMap_smul])
    (prod_map_T_braidWord M d)

/-- Coefficient change preserves the generator index. -/
@[simp]
theorem map_T (h : algebraMap R S c = d) (i : B) : map M h (T M c i) = T M d i := by
  rw [map, lift_T]

/-- Changing coefficients along the identity fixes every element. -/
@[simp]
theorem map_id (x : M.HeckeAlgebra c) : map M (Algebra.algebraMap_self_apply c) x = x := by
  have he : map M (Algebra.algebraMap_self_apply c) = AlgHom.id R _ :=
    hom_ext fun i ↦ by rw [map_T, AlgHom.id_apply]
  rw [he, AlgHom.id_apply]

/-- Successive coefficient changes agree with the change along the composite algebra map. -/
theorem map_map {U : Type*} [CommSemiring U] [Algebra S U] [Algebra R U] [IsScalarTower R S U]
    {e : U} (h : algebraMap R S c = d) (h' : algebraMap S U d = e) (x : M.HeckeAlgebra c) :
    map M h' (map M h x) =
      map M (by rw [IsScalarTower.algebraMap_apply R S U, h, h']) x := by
  have he : ((map M h').restrictScalars R).comp (map M h) =
      map M (by rw [IsScalarTower.algebraMap_apply R S U, h, h']) :=
    hom_ext fun i ↦ by simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, map_T]
  exact DFunLike.congr_fun he x

variable {M} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- Coefficient change preserves the reduced-word element of every group element. -/
@[simp]
theorem map_Tw (h : algebraMap R S c = d) (w : W) :
    map M h (Tw c cs w) = Tw d cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd hω, Tw_wordProd hω, map_list_prod, List.map_map]
  simp only [Function.comp_def, map_T]

variable (M)

/-- Extending scalars to a commutative `R`-algebra `S` gives the Hecke algebra at the image
of the quadratic parameter. -/
noncomputable def algebraTensorAlgEquiv (h : algebraMap R S c = d) :
    S ⊗[R] M.HeckeAlgebra c ≃ₐ[S] M.HeckeAlgebra d := by
  let f := AlgHom.liftEquiv R S _ _ (map M h)
  let j : M.HeckeAlgebra c →ₐ[R] S ⊗[R] M.HeckeAlgebra c := Algebra.TensorProduct.includeRight
  let g : M.HeckeAlgebra d →ₐ[S] S ⊗[R] M.HeckeAlgebra c :=
    lift (fun i ↦ j (T M c i))
      (fun i ↦ by
        simp only [← map_mul, T_mul_self, map_add, map_smul, map_one, ← h,
          IsScalarTower.algebraMap_smul])
      (fun i k ↦ by
        simpa only [map_list_prod, List.map_map, Function.comp_def] using
          congrArg j (prod_map_T_braidWord M c i k))
  have hg (i : B) : g (T M d i) = 1 ⊗ₜ T M c i := by
    simp only [g, lift_T, j, Algebra.TensorProduct.includeRight_apply]
  refine AlgEquiv.ofAlgHom f g (hom_ext fun i ↦ ?_) (Algebra.TensorProduct.ext_ring ?_)
  · simp only [AlgHom.comp_apply, hg, f, AlgHom.liftEquiv_tmul, one_smul, map_T, AlgHom.id_apply]
  · apply hom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, f, AlgHom.liftEquiv_tmul, one_smul, map_T, hg,
      AlgHom.id_apply]

/-- On a pure tensor, scalar extension multiplies the coefficient change by the first factor. -/
@[simp]
theorem algebraTensorAlgEquiv_tmul (h : algebraMap R S c = d) (s : S) (x : M.HeckeAlgebra c) :
    algebraTensorAlgEquiv M h (s ⊗ₜ x) = s • map M h x := by
  rw [algebraTensorAlgEquiv, AlgEquiv.ofAlgHom_apply, AlgHom.liftEquiv_tmul]

/-- The extended generator has the original index. -/
theorem algebraTensorAlgEquiv_tmul_T (h : algebraMap R S c = d) (s : S) (i : B) :
    algebraTensorAlgEquiv M h (s ⊗ₜ T M c i) = s • T M d i := by
  rw [algebraTensorAlgEquiv_tmul, map_T]

/-- The inverse sends the coefficient change of an element to its tensor with one. -/
theorem algebraTensorAlgEquiv_symm_map (h : algebraMap R S c = d) (x : M.HeckeAlgebra c) :
    (algebraTensorAlgEquiv M h).symm (map M h x) = 1 ⊗ₜ x := by
  rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_tmul, one_smul]

/-- The inverse sends each generator to the tensor of one with the corresponding generator. -/
@[simp]
theorem algebraTensorAlgEquiv_symm_T (h : algebraMap R S c = d) (i : B) :
    (algebraTensorAlgEquiv M h).symm (T M d i) = 1 ⊗ₜ T M c i := by
  rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_tmul_T, one_smul]

variable {M}

/-- The extended basis vector has the same Coxeter index. -/
theorem algebraTensorAlgEquiv_tmul_Tw (h : algebraMap R S c = d) (s : S) (w : W) :
    algebraTensorAlgEquiv M h (s ⊗ₜ Tw c cs w) = s • Tw d cs w := by
  rw [algebraTensorAlgEquiv_tmul, map_Tw]

/-- The inverse sends each basis vector to the tensor of one with the original vector. -/
@[simp]
theorem algebraTensorAlgEquiv_symm_Tw (h : algebraMap R S c = d) (w : W) :
    (algebraTensorAlgEquiv M h).symm (Tw d cs w) = 1 ⊗ₜ Tw c cs w := by
  rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_tmul_Tw, one_smul]

end CoxeterMatrix.HeckeAlgebra
