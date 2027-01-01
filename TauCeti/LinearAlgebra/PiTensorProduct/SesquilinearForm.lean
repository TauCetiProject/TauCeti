/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.LinearAlgebra.PiTensorProduct.Map

/-!
# The product of sesquilinear forms on a tensor product of a finite family

Sesquilinear forms `B i` on the modules `M i × N i`, for `i` in a finite set, have a product
`PiTensorProduct.sesqForm B` on `(⨂ i, M i) × (⨂ i, N i)`, with value `∏ i, B i (x i) (y i)` on the
pure tensors `⨂ₜ i, x i` and `⨂ₜ i, y i`. The forms are linear in the second variable and semilinear
in the first one, along any homomorphism of scalars, so bilinear forms are included.

If `M = N` and the `B i` are Hermitian, then so is their product. Over `ℝ` or `ℂ` the product of
positive definite forms is positive definite: a tensor lies in the tensor product of
finite-dimensional subspaces, and its pairing with itself is the sum of the squared absolute values
of its coordinates in the tensor product of orthonormal bases. Nothing is assumed about the
dimensions of the `M i`.

## Main definitions

* `PiTensorProduct.sesqForm`: the product of a finite family of sesquilinear forms.

## Main results

* `PiTensorProduct.sesqForm_tprod_tprod`: its value on pure tensors, which characterizes it
  (`PiTensorProduct.eq_sesqForm_iff`).
* `PiTensorProduct.sesqForm_map_map`: the product form is natural in the modules.
* `PiTensorProduct.isSymm_sesqForm`: a product of Hermitian forms is Hermitian.
* `PiTensorProduct.isPosDef_sesqForm`: a product of positive definite forms is positive definite.

## References

* The definition, its API and the proof of positivity follow the inner product on a binary tensor
  product in Mathlib's `Mathlib/Analysis/InnerProductSpace/TensorProduct.lean`, by Monica Omar. Here
  the family is finite, and the forms are on spaces without a chosen norm.
-/

public section

noncomputable section

open scoped TensorProduct

namespace PiTensorProduct

variable {ι : Type*} [Finite ι]

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : S →+* R} {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module S (M i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]

/-- **The product of a finite family of sesquilinear forms** `B i`, as a sesquilinear form on the
tensor products. On pure tensors its value is `∏ i, B i (x i) (y i)`. -/
def sesqForm (B : ∀ i, M i →ₛₗ[σ] N i →ₗ[R] R) : (⨂[S] i, M i) →ₛₗ[σ] (⨂[R] i, N i) →ₗ[R] R :=
  dualDistrib ∘ₛₗ map B

/-- The product form multiplies the values of the factors on pure tensors. -/
@[simp]
theorem sesqForm_tprod_tprod [Fintype ι] (B : ∀ i, M i →ₛₗ[σ] N i →ₗ[R] R) (x : ∀ i, M i)
    (y : ∀ i, N i) : sesqForm B (tprod S x) (tprod R y) = ∏ i, B i (x i) (y i) := by
  rw [sesqForm, LinearMap.comp_apply, map_tprod, dualDistrib_apply]

/-- The product form is the only sesquilinear form with its values on pure tensors. -/
theorem eq_sesqForm_iff [Fintype ι] {B : ∀ i, M i →ₛₗ[σ] N i →ₗ[R] R}
    {C : (⨂[S] i, M i) →ₛₗ[σ] (⨂[R] i, N i) →ₗ[R] R} :
    C = sesqForm B ↔ ∀ x y, C (tprod S x) (tprod R y) = ∏ i, B i (x i) (y i) := by
  refine ⟨by rintro rfl; exact sesqForm_tprod_tprod B, fun h ↦ ?_⟩
  ext x y
  simp [h]

/-- The product form is natural: evaluating it on the images of tensor maps is the same as
pulling back the factors. -/
theorem sesqForm_map_map {M' N' : ι → Type*} [∀ i, AddCommMonoid (M' i)] [∀ i, Module S (M' i)]
    [∀ i, AddCommMonoid (N' i)] [∀ i, Module R (N' i)] (B : ∀ i, M i →ₛₗ[σ] N i →ₗ[R] R)
    (f : ∀ i, M' i →ₗ[S] M i) (g : ∀ i, N' i →ₗ[R] N i) (x : ⨂[S] i, M' i) (y : ⨂[R] i, N' i) :
    sesqForm B (map f x) (map g y) = sesqForm (fun i ↦ ((B i).comp (f i)).compl₂ (g i)) x y := by
  have := Fintype.ofFinite ι
  have h : ((sesqForm B).comp (map f)).compl₂ (map g) =
      sesqForm fun i ↦ ((B i).comp (f i)).compl₂ (g i) :=
    eq_sesqForm_iff.2 fun x y ↦ by simp
  simpa using LinearMap.congr_fun₂ h x y

end Semiring

/-- A product of Hermitian forms is Hermitian. The conjugation `σ` is any involution of the scalars;
for `σ = id` the statement is about symmetric bilinear forms. -/
theorem isSymm_sesqForm {R : Type*} [CommSemiring R] {σ : R →+* R} [RingHomInvPair σ σ]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {B : ∀ i, M i →ₛₗ[σ] M i →ₗ[R] R} (hB : ∀ i, (B i).IsSymm) : (sesqForm B).IsSymm := by
  have := Fintype.ofFinite ι
  refine ⟨fun x y ↦ ?_⟩
  induction x using PiTensorProduct.induction_on with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | smul_tprod s y => simp [(hB _).eq, mul_left_comm]

/-- **A product of positive definite forms is positive definite.** The spaces may be
infinite-dimensional. -/
instance isPosDef_sesqForm {𝕜 : Type*} [RCLike 𝕜] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module 𝕜 (V i)] (B : ∀ i, V i →ₗ⋆[𝕜] V i →ₗ[𝕜] 𝕜) [∀ i, (B i).IsPosDef] :
    (sesqForm B).IsPosDef := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨isSymm_sesqForm fun i ↦ LinearMap.IsPosDef.isSymm, fun x hx ↦ ?_⟩
  -- Put `x` in a tensor product of finite-dimensional subspaces, and choose orthonormal bases.
  obtain ⟨S, hS, y, rfl⟩ := exists_fg_mem_range_map_subtype x
  have (i : ι) : FiniteDimensional 𝕜 (S i) := .of_fg (hS i)
  have hB (i : ι) := LinearMap.IsPosDef.comp_compl₂ (B i) (S i).subtype_injective
  choose b hb using fun i ↦ (hB i).isSymm.exists_basis_orthonormal (hB i).re_apply_self_pos
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Submodule.subtype_apply] at hb
  let c := Basis.piTensorProduct b
  have hc (p q) : sesqForm B (map (fun i ↦ (S i).subtype) (c p))
      (map (fun i ↦ (S i).subtype) (c q)) = if p = q then 1 else 0 := by
    simp [c, hb, Fintype.prod_ite_zero, funext_iff]
  have h : sesqForm B (map (fun i ↦ (S i).subtype) y) (map (fun i ↦ (S i).subtype) y) =
      ((∑ p, ‖c.repr y p‖ ^ 2 : ℝ) : 𝕜) := by
    conv_lhs => rw [← c.sum_repr y]
    simp [-Module.Basis.sum_repr, hc, RCLike.mul_conj]
  obtain ⟨p, hp⟩ := DFunLike.ne_iff.1 fun h : c.repr y = 0 ↦
    hx (by rw [c.repr.map_eq_zero_iff.1 h, map_zero])
  rw [h, RCLike.ofReal_re]
  exact Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨p, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hp) 2⟩

end PiTensorProduct
