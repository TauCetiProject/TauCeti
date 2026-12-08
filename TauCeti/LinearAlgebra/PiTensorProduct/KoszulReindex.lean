/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.SignedDifferential
public import TauCeti.LinearAlgebra.Matrix.OrderedSignCover.Reindex
import Mathlib.LinearAlgebra.PiTensorProduct.DirectSum

/-!
# Koszul reindexing of finite tensor products

Reindexing a tensor product of graded modules multiplies a homogeneous tensor by
`(-1)^(pᵢ pⱼ)` for each pair of factors whose order is reversed, where `pᵢ` and `pⱼ`
are their degrees. These reindexings compose and commute with the signed tensor
differential. In particular, permutations act without signs on tensors of even-degree
factors, as needed for the tensor power of an even-degree cocycle in the Evens norm.

The sign calculation uses `Matrix.inversionSign` for the matrix with every entry equal
to one. The construction of the linear map uses Mathlib's `PiTensorProduct.ofDirectSumEquiv`
to apply that sign separately on each multidegree.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §§4–5.
-/

public section

open scoped DirectSum TensorProduct
open Finset

namespace Equiv

variable {ι κ η : Type*} [Fintype ι] [LinearOrder ι] [LinearOrder κ] [LinearOrder η]

/-- The Koszul sign of moving the letter of degree `p i` from position `i` to position `e i`. -/
noncomputable def koszulSign (e : ι ≃ κ) (p : ι → ℤ) : ℤˣ :=
  Matrix.inversionSign (Matrix.of fun _ _ ↦ 1) e p

/-- Each reversed pair contributes the product of its degrees to the exponent of the sign. -/
theorem koszulSign_eq_negOnePow (e : ι ≃ κ) (p : ι → ℤ) :
    e.koszulSign p = (∑ i, ∑ j, if j < i ∧ e i < e j then p i * p j else 0).negOnePow := by
  simp [koszulSign, Matrix.inversionSign_def, Matrix.inversionForm_apply]

/-- Leaving all positions fixed has sign one. -/
@[simp]
theorem koszulSign_refl (p : ι → ℤ) : (Equiv.refl ι).koszulSign p = 1 :=
  Matrix.inversionSign_refl _ _

omit [Fintype ι] [LinearOrder ι] [LinearOrder κ] in
private theorem reindex_ones (e : ι ≃ κ) :
    Matrix.reindex e e (Matrix.of fun _ _ ↦ (1 : ℤ)) = Matrix.of fun _ _ ↦ (1 : ℤ) := by
  ext
  rfl

/-- Relabelling twice multiplies the signs, with the degrees relabelled after the first step. -/
theorem koszulSign_trans [Fintype κ] (e : ι ≃ κ) (f : κ ≃ η) (p : ι → ℤ) :
    (e.trans f).koszulSign p = e.koszulSign p * f.koszulSign (p ∘ e.symm) := by
  simpa only [koszulSign, reindex_ones] using
    Matrix.inversionSign_trans (Matrix.of fun _ _ ↦ (1 : ℤ)) e (by rfl) f p

/-- If every letter has even degree, reindexing has sign one. -/
theorem koszulSign_eq_one_of_even (e : ι ≃ κ) {p : ι → ℤ} (hp : ∀ i, Even (p i)) :
    e.koszulSign p = 1 := by
  rw [koszulSign_eq_negOnePow, Int.negOnePow_eq_one_iff]
  refine even_sum _ fun i _ ↦ even_sum _ fun j _ ↦ ?_
  split_ifs
  · exact (hp i).mul_right _
  · exact Even.zero

private theorem orderedSignForm_one_single (p : ι → ℤ) (i : ι) :
    Matrix.orderedSignForm (Matrix.of fun _ _ ↦ 1) (Pi.single i 1) p =
      ∑ j with j < i, p j := by
  rw [Matrix.orderedSignForm_apply, Finset.sum_eq_single i]
  · simp [Finset.sum_filter]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Moving the slot differentiated in a tensor changes its preceding-slot sign by the
change in Koszul sign caused by raising that slot's degree. -/
private theorem koszulSign_add_single [Fintype κ] (e : ι ≃ κ) (p : ι → ℤ) (i : ι) :
    (∑ j with j < i, p j).negOnePow * e.koszulSign (p + Pi.single i 1) =
      (∑ j with j < e i, p (e.symm j)).negOnePow * e.koszulSign p := by
  have h := Matrix.negOnePow_orderedSignForm_mul_inversionSign_add
    (Matrix.of fun _ _ ↦ (1 : ℤ)) e (by rfl) (Pi.single i 1) p
  rw [reindex_ones] at h
  simpa only [koszulSign, add_comm (Pi.single i 1) p, orderedSignForm_one_single,
    Pi.single_comp_equiv, symm_symm, Function.comp_apply, Matrix.inversionSign_single,
    mul_one, one_mul] using h

end Equiv

namespace TauCeti.PiTensorProduct

section GradedExt

variable {R ι A : Type*} [CommSemiring R] [Fintype ι] [DecidableEq A]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  (G : ∀ i, InternalGrading R (M i) A)

/-- Expand a finite tensor of internally graded modules into a direct sum of multidegrees. -/
private noncomputable def multidegreeEquiv :
    (⨂[R] i, M i) ≃ₗ[R] ⨁ p : ι → A, ⨂[R] i, (G i).piece (p i) :=
  (PiTensorProduct.congr fun i ↦ DirectSum.decomposeLinearEquiv (G i).piece).trans
    PiTensorProduct.ofDirectSumEquiv

private theorem multidegreeEquiv_tprod {p : ι → A} {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ (G i).piece (p i)) :
    multidegreeEquiv G (PiTensorProduct.tprod R x) =
      DirectSum.lof R _ _ p (PiTensorProduct.tprod R (fun i ↦ ⟨x i, hx i⟩)) := by
  classical
  simp only [multidegreeEquiv, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    DirectSum.decomposeLinearEquiv_apply]
  have h : (fun i ↦ DirectSum.decompose (G i).piece (x i)) =
      (fun i ↦ DirectSum.lof R A (fun q ↦ ↥((G i).piece q)) (p i) ⟨x i, hx i⟩) :=
    funext fun i ↦ (DirectSum.decompose_of_mem (G i).piece (hx i)).trans
      (DirectSum.lof_eq_of R A (fun q ↦ ↥((G i).piece q)) _ _).symm
  rw [h]
  exact PiTensorProduct.ofDirectSumEquiv_tprod_lof
    (M := fun i q ↦ ↥((G i).piece q)) p (fun i ↦ ⟨x i, hx i⟩)

omit [Fintype ι] in
/-- To compare linear maps out of a tensor product of graded modules, it suffices to test
them on pure tensors of homogeneous vectors. -/
theorem linearMap_ext_of_tprod_mem [Finite ι] {N : Type*} [AddCommMonoid N] [Module R N]
    {f g : (⨂[R] i, M i) →ₗ[R] N}
    (h : ∀ (p : ι → A) (x : ∀ i, M i), (∀ i, x i ∈ (G i).piece (p i)) →
      f (PiTensorProduct.tprod R x) = g (PiTensorProduct.tprod R x)) : f = g := by
  classical
  let := Fintype.ofFinite ι
  suffices f ∘ₗ (multidegreeEquiv G).symm.toLinearMap =
      g ∘ₗ (multidegreeEquiv G).symm.toLinearMap by
    exact LinearMap.ext fun x ↦ by
      simpa using LinearMap.congr_fun this (multidegreeEquiv G x)
  apply DirectSum.linearMap_ext
  intro p
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  have hx : (multidegreeEquiv G).symm (DirectSum.lof R _ _ p (PiTensorProduct.tprod R x)) =
      PiTensorProduct.tprod R (fun i ↦ (x i : M i)) :=
    (LinearEquiv.symm_apply_eq _).2 (multidegreeEquiv_tprod G (fun i ↦ (x i).property)).symm
  simpa only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, hx] using h p (fun i ↦ (x i : M i)) (fun i ↦ (x i).property)

end GradedExt

variable {R ι κ η : Type*} [CommRing R] [Fintype ι]
  {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  (G : ∀ i, InternalGrading R (M i) ℤ)

variable [LinearOrder ι] [LinearOrder κ] [LinearOrder η]

/-- Relabel the factors of a tensor product of graded modules, inserting the Koszul sign on
each multidegree. -/
noncomputable def koszulReindex (e : ι ≃ κ) :
    (⨂[R] i, M i) →ₗ[R] ⨂[R] j, M (e.symm j) := by
  classical
  exact (DirectSum.toModule R _ _ fun p ↦
    (((e.koszulSign p : ℤˣ) : ℤ) : R) •
      (PiTensorProduct.reindex R M e).toLinearMap ∘ₗ
        PiTensorProduct.map (fun i ↦ ((G i).piece (p i)).subtype)) ∘ₗ
    (multidegreeEquiv G).toLinearMap

/-- On homogeneous pure tensors, Koszul reindexing permutes the factors and multiplies by
the sign of that permutation of graded letters. -/
theorem koszulReindex_tprod (e : ι ≃ κ) {p : ι → ℤ} {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ (G i).piece (p i)) :
    koszulReindex G e (PiTensorProduct.tprod R x) =
      (((e.koszulSign p : ℤˣ) : ℤ) : R) • PiTensorProduct.tprod R (fun j ↦ x (e.symm j)) := by
  classical
  simp only [koszulReindex, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    multidegreeEquiv_tprod G hx, DirectSum.toModule_lof, LinearMap.smul_apply,
    PiTensorProduct.map_tprod, Submodule.subtype_apply, PiTensorProduct.reindex_tprod]

/-- Leaving all slots fixed acts as the identity on the tensor product. -/
@[simp]
theorem koszulReindex_refl : koszulReindex G (Equiv.refl ι) = LinearMap.id := by
  apply linearMap_ext_of_tprod_mem G
  intro p x hx
  rw [koszulReindex_tprod G _ hx]
  rw [Equiv.koszulSign_refl, Units.val_one, Int.cast_one, one_smul]
  rfl

/-- Koszul reindexing is functorial in the relabelling. -/
theorem koszulReindex_trans [Fintype κ] (e : ι ≃ κ) (f : κ ≃ η) :
    koszulReindex G (e.trans f) =
      koszulReindex (fun j ↦ G (e.symm j)) f ∘ₗ koszulReindex G e := by
  apply linearMap_ext_of_tprod_mem G
  intro p x hx
  refine Eq.trans ?_ (LinearMap.comp_apply
    (koszulReindex (fun j ↦ G (e.symm j)) f) (koszulReindex G e) _).symm
  rw [koszulReindex_tprod G _ hx, koszulReindex_tprod G _ hx, map_smul,
    koszulReindex_tprod (fun j ↦ G (e.symm j)) f (fun j ↦ hx (e.symm j)),
    Equiv.koszulSign_trans, Units.val_mul, Int.cast_mul, mul_smul]
  rfl

/-- No signs appear on a pure tensor whose factors all have even degree. -/
theorem koszulReindex_tprod_of_even (e : ι ≃ κ) {p : ι → ℤ} {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ (G i).piece (p i)) (hp : ∀ i, Even (p i)) :
    koszulReindex G e (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun j ↦ x (e.symm j)) := by
  rw [koszulReindex_tprod G e hx, e.koszulSign_eq_one_of_even hp]
  simp

omit [Fintype ι] in
private theorem prod_cast_negOnePow (s : Finset ι) (p : ι → ℤ) :
    (∏ j ∈ s, (((p j).negOnePow : ℤ) : R)) = (((∑ j ∈ s, p j).negOnePow : ℤ) : R) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Int.negOnePow_add, Units.val_mul,
      Int.cast_mul]

variable [Fintype κ]

/-- Koszul reindexing preserves the total degree. -/
theorem isHomogeneous_koszulReindex (e : ι ≃ κ) :
    LinearMap.IsHomogeneous (koszulReindex G e) (totalDegreePiece ι fun i ↦ (G i).piece)
      (totalDegreePiece κ fun j ↦ (G (e.symm j)).piece) 0 := by
  refine LinearMap.isHomogeneous_def.2 fun n x hx ↦ ?_
  rw [add_zero]
  refine (totalDegreePiece_le_iff
    (P := (totalDegreePiece κ (fun j ↦ (G (e.symm j)).piece) n).comap
      (koszulReindex G e))).2 (fun p m hm hsum ↦ ?_) hx
  rw [Submodule.mem_comap, koszulReindex_tprod G e hm]
  apply Submodule.smul_mem
  rw [← hsum, ← e.symm.sum_comp]
  exact tprod_mem_totalDegreePiece (fun j ↦ hm (e.symm j))

variable (d : ∀ i, Module.End R (M i))

omit [Fintype ι] in
private theorem update_mem_add_single {p : ι → ℤ} {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ (G i).piece (p i))
    (hd : ∀ i, LinearMap.IsHomogeneous (d i) (G i).piece (G i).piece 1) (i j : ι) :
    Function.update x i (d i (x i)) j ∈ (G j).piece ((p + Pi.single i (1 : ℤ) : ι → ℤ) j) := by
  rcases eq_or_ne j i with rfl | hj
  · simpa using (hd j).map_mem (hx j)
  · simpa [hj] using hx j

/-- Koszul reindexing is a chain map for the signed tensor differential, with the same
differential in each relabelled factor. -/
theorem koszulReindex_comp_signedDifferential (e : ι ≃ κ)
    (hd : ∀ i, LinearMap.IsHomogeneous (d i) (G i).piece (G i).piece 1) :
    koszulReindex G e ∘ₗ signedDifferential G d =
      signedDifferential (fun j ↦ G (e.symm j)) (fun j ↦ d (e.symm j)) ∘ₗ
        koszulReindex G e := by
  apply linearMap_ext_of_tprod_mem G
  intro p x hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, signedDifferential_tprod_of_mem G d hx,
    koszulReindex_tprod G e hx, map_smul,
    signedDifferential_tprod_of_mem (fun j ↦ G (e.symm j)) (fun j ↦ d (e.symm j))
      (fun j ↦ hx (e.symm j)), map_sum, Finset.smul_sum, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, koszulReindex_tprod G e (update_mem_add_single G d hx hd (e.symm k)),
    Function.update_comp_eq_of_injective' x e.symm.injective k (d _ (x _)),
    smul_smul, smul_smul, prod_cast_negOnePow, prod_cast_negOnePow,
    mul_comm (((e.koszulSign p : ℤˣ) : ℤ) : R)]
  congr 1
  have h := e.koszulSign_add_single p (e.symm k)
  simp only [Equiv.apply_symm_apply] at h
  simpa only [Units.val_mul, Int.cast_mul] using
    congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) h

end TauCeti.PiTensorProduct
