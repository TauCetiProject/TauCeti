/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Grading
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Contraction of one factor of a tensor product of modules

Let `A` be a bialgebra over a commutative semiring `R`, and let `M` and `N` be `A`-modules. A linear
functional `ξ` on `M` gives the `R`-linear map `M ⊗ N → N`, `m ⊗ n ↦ ξ(m) n`. This file defines it
on the module `BialgebraModule.Tensor R A M N` and describes it on composites. It also defines the
contraction `m ⊗ n ↦ η(n) m` of the second factor with a functional `η` on `N`, which is
`LinearMap.tensorComponent` on the native tensor product. The two maps are not `A`-linear in
general.

## Main definitions

* `TauCeti.BialgebraModule.contractFst`: the map `m ⊗ n ↦ ξ(m) n`.
* `TauCeti.BialgebraModule.contractSnd`: the map `m ⊗ n ↦ η(n) m`.

## Main results

* `TauCeti.BialgebraModule.contractFst_lTensor`: the contraction is natural in `N`, for all
  `R`-linear maps.
* `TauCeti.BialgebraModule.contractFst_assoc_rTensor`: for a linear map `φ : B → M ⊗ V`, the
  contraction of `(φ ⊗ id)(x) ∈ M ⊗ (V ⊗ N)` is the image of `x` under `(contraction ∘ φ) ⊗ id`.
* `TauCeti.BialgebraModule.contractFst_mem_piece`: if addition of degrees is left-cancellative and
  `ξ` vanishes outside degree `p`, the contraction maps `(M ⊗ N)_(p + q)` to `N_q`.
* `TauCeti.BialgebraModule.eq_of_forall_contractSnd_eq`: if `N` is projective over `R`, the
  contractions of the second factor separate the points of `M ⊗ N`.
* `TauCeti.BialgebraModule.finite_setOf_exists_homogeneousComponent_contractSnd_ne_zero`: if `M` is
  graded, only finitely many degrees occur in the contractions of the second factor of a tensor.
* `TauCeti.BialgebraModule.apply_contractSnd`: contracting one factor and then the other gives the
  same scalar in both orders.
-/

public section

open scoped TensorProduct

namespace TauCeti.BialgebraModule

section Basic

variable {R : Type*} (A : Type*) {M N P V B : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
  [AddCommMonoid V] [Module R V] [Module A V] [IsScalarTower R A V]
  [AddCommMonoid B] [Module R B] [Module A B] [IsScalarTower R A B]

/-- The contraction `M ⊗ N → N`, `m ⊗ n ↦ ξ(m) n`, of the first factor with a functional `ξ`. -/
noncomputable def contractFst (ξ : Module.Dual R M) : Tensor R A M N →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap ∘ₗ ξ.rTensor N ∘ₗ (tensorEquiv R A M N).toLinearMap

/-- On the native tensor product, the contraction is `ξ ⊗ id` followed by `R ⊗ N ≃ N`. -/
theorem contractFst_apply (ξ : Module.Dual R M) (x : Tensor R A M N) :
    contractFst A ξ x = TensorProduct.lid R N (ξ.rTensor N (tensorEquiv R A M N x)) := (rfl)

/-- The contraction of a pure tensor. -/
@[simp]
theorem contractFst_tmul (ξ : Module.Dual R M) (m : M) (n : N) :
    contractFst A ξ (tmul R A m n) = ξ m • n := by
  simp [contractFst_apply]

/-- **The contraction is natural in the second factor**, for every `R`-linear map `f`. -/
theorem contractFst_lTensor (ξ : Module.Dual R M) (f : N →ₗ[R] P) (x : Tensor R A M N) :
    contractFst A ξ ((tensorEquiv R A M P).symm (f.lTensor M (tensorEquiv R A M N x))) =
      f (contractFst A ξ x) := by
  rw [contractFst_apply, contractFst_apply, LinearEquiv.apply_symm_apply,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply]

/-- The contraction of the image of a tensor under two intertwiners. -/
theorem contractFst_tensorMap (ξ : Module.Dual R V) (f : M →ₗ[A] V) (g : N →ₗ[A] P)
    (x : Tensor R A M N) : contractFst A ξ (tensorMap R A f g x) =
      g (contractFst A (ξ ∘ₗ f.restrictScalars R) x) := by
  rw [contractFst_apply, contractFst_apply, tensorEquiv_tensorMap, LinearMap.rTensor_map,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, LinearMap.lid_lTensor_apply,
    LinearMap.restrictScalars_apply]

/-- After reassociation, the `V ⊗ N`-valued contraction on `(M ⊗ V) ⊗ N` is the `V`-valued
contraction on `M ⊗ V`, tensored with `N`. -/
theorem contractFst_assoc (ξ : Module.Dual R M) (x : Tensor R A (Tensor R A M V) N) :
    contractFst A ξ (assoc R A M V N x) = (tensorEquiv R A V N).symm
      ((contractFst A ξ).rTensor N (tensorEquiv R A (Tensor R A M V) N x)) := by
  rw [contractFst_apply, tensorEquiv_assoc, ← LinearMap.lTensor_def, ← LinearMap.rTensor_def,
    ← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply, LinearMap.rTensor_tensor,
    TensorProduct.lid_tensor]
  simp [contractFst, LinearMap.rTensor_comp_apply, ← LinearEquiv.coe_rTensor]

/-- The contraction of the first factor of `(M ⊗ V) ⊗ N`, after reassociation, contracts `M ⊗ V`. -/
@[simp]
theorem contractFst_assoc_tmul (ξ : Module.Dual R M) (y : Tensor R A M V) (n : N) :
    contractFst A ξ (assoc R A M V N (tmul R A y n)) = tmul R A (contractFst A ξ y) n := by
  simp [contractFst_assoc]

/-- **Two steps**: let `φ : B → M ⊗ V` be a linear map and `x ∈ B ⊗ N`. The `V ⊗ N`-valued
contraction of `(φ ⊗ id)(x)` is the image of `x` under `(contraction ∘ φ) ⊗ id`. -/
theorem contractFst_assoc_rTensor (ξ : Module.Dual R M) (φ : B →ₗ[R] Tensor R A M V)
    (x : Tensor R A B N) :
    contractFst A ξ (assoc R A M V N ((tensorEquiv R A (Tensor R A M V) N).symm
        (φ.rTensor N (tensorEquiv R A B N x)))) =
      (tensorEquiv R A V N).symm ((contractFst A ξ ∘ₗ φ).rTensor N (tensorEquiv R A B N x)) := by
  rw [contractFst_assoc, LinearEquiv.apply_symm_apply, LinearMap.rTensor_comp_apply]

/-! ### The second factor -/

/-- The contraction `M ⊗ N → M`, `m ⊗ n ↦ η(n) m`, of the second factor with a functional `η`. -/
noncomputable def contractSnd (η : Module.Dual R N) : Tensor R A M N →ₗ[R] M :=
  LinearMap.tensorComponent η ∘ₗ (tensorEquiv R A M N).toLinearMap

/-- On the native tensor product, the contraction of the second factor is
`LinearMap.tensorComponent`. -/
theorem contractSnd_apply (η : Module.Dual R N) (x : Tensor R A M N) :
    contractSnd A η x = LinearMap.tensorComponent η (tensorEquiv R A M N x) := (rfl)

/-- The contraction of the second factor of a pure tensor. -/
@[simp]
theorem contractSnd_tmul (η : Module.Dual R N) (m : M) (n : N) :
    contractSnd A η (tmul R A m n) = η n • m := by
  simp [contractSnd_apply]

/-- The contraction of the second factor of the image of a tensor under two intertwiners. -/
theorem contractSnd_tensorMap (η : Module.Dual R P) (f : M →ₗ[A] V) (g : N →ₗ[A] P)
    (x : Tensor R A M N) : contractSnd A η (tensorMap R A f g x) =
      f (contractSnd A (η ∘ₗ g.restrictScalars R) x) := by
  simp [contractSnd_apply]

/-- **The contractions of the second factor separate points** if `N` is projective over `R`. -/
theorem eq_of_forall_contractSnd_eq [Module.Projective R N] {x y : Tensor R A M N}
    (h : ∀ η : Module.Dual R N, contractSnd A η x = contractSnd A η y) : x = y :=
  (tensorEquiv R A M N).injective (TensorProduct.tensor_eq_of_forall_tensorComponent_eq h)

/-- Contracting the second factor with `η` and then applying `ξ` is contracting the first factor
with `ξ` and then applying `η`. -/
theorem apply_contractSnd (ξ : Module.Dual R M) (η : Module.Dual R N) (x : Tensor R A M N) :
    ξ (contractSnd A η x) = η (contractFst A ξ x) :=
  LinearMap.congr_fun (LinearMap.comp_tensorComponent ξ η) (tensorEquiv R A M N x)

end Basic

section Support

variable {R : Type*} (A : Type*) {M N ι : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [DecidableEq ι] {G : InternalGrading R M ι}

/-- Let `M` be graded, by any index type. For a tensor `x ∈ M ⊗ N`, only finitely many degrees occur
in the contractions of the second factor of `x`, for all functionals on `N` together. -/
theorem finite_setOf_exists_homogeneousComponent_contractSnd_ne_zero (x : Tensor R A M N) :
    {i | ∃ η : Module.Dual R N,
      homogeneousComponent G.piece i (contractSnd A η x) ≠ 0}.Finite := by
  classical
  induction x using Tensor.inductionOn with
  | htmul m n =>
    refine (DirectSum.decompose G.piece m).support.finite_toSet.subset fun i ⟨η, hη⟩ => ?_
    rw [contractSnd_tmul, map_smul, homogeneousComponent_apply] at hη
    refine Finset.mem_coe.2 (DFinsupp.mem_support_iff.2 fun h0 => hη ?_)
    rw [h0, Submodule.coe_zero, smul_zero]
  | hadd x y hx hy =>
    refine (hx.union hy).subset fun i ⟨η, hη⟩ => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
    exact hη (by rw [map_add, map_add, h.1, h.2, add_zero])

end Support

section Grading

variable {R : Type*} (A : Type*) {M N ι : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
  [DecidableEq ι] [Add ι] [IsLeftCancelAdd ι]
  {G : InternalGrading R M ι} {H : InternalGrading R N ι}

/-- Let addition of degrees be left-cancellative. If `ξ` vanishes on the pieces of degree different
from `p`, the contraction maps `(M ⊗ N)_(p + q)` to `N_q`. -/
theorem contractFst_mem_piece {ξ : Module.Dual R M} {p q : ι}
    (hξ : ∀ i, i ≠ p → ∀ m ∈ G.piece i, ξ m = 0) {x : Tensor R A M N}
    (hx : x ∈ ((G.tensorProduct H).map (tensorEquiv R A M N).symm).piece (p + q)) :
    contractFst A ξ x ∈ H.piece q := by
  refine map_tensorProduct_piece_le_of_add_eq (C := (H.piece q).comap (contractFst A ξ))
    (fun i j hij m hm n hn => ?_) hx
  rw [Submodule.mem_comap, contractFst_tmul]
  by_cases hi : i = p
  · subst hi
    exact Submodule.smul_mem _ _ (add_left_cancel hij ▸ hn)
  · rw [hξ i hi m hm, zero_smul]
    exact zero_mem _

end Grading

end TauCeti.BialgebraModule
