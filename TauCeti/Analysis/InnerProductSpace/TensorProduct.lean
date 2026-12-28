/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Gram matrices of tensor products

The Gram matrix of the pairwise tensor products of two families is the Kronecker product of
their Gram matrices. In particular this holds for the tensor product of two bases.

Every element of `M ⊗[𝕜] V`, for a module `M` and an inner product space `V`, is a finite sum of
elementary tensors `m i ⊗ₜ e i` whose second factors form an orthonormal family
(`TensorProduct.exists_orthonormal_sum_tmul_eq`): expand the second factors of any finite
representation in an orthonormal basis of their span.

If `sᵢ` and `tⱼ` are Parseval frames of `V` and `W`, so that `v = ∑ᵢ ⟪sᵢ, v⟫ sᵢ` and
`w = ∑ⱼ ⟪tⱼ, w⟫ tⱼ`, then the pure tensors `sᵢ ⊗ tⱼ` are a Parseval frame of `V ⊗[𝕜] W`
(`TensorProduct.sum_inner_tmul_smul_tmul`).

The norm of a finite sum of pure tensors is given by the inner products of the factors:
`‖∑ₐ xₐ ⊗ yₐ‖² = ∑ₐ ∑ₐ' ⟪xₐ, xₐ'⟫ ⟪yₐ, yₐ'⟫` (`TensorProduct.norm_sum_tmul_sq`), which is
`∑ᵢ ‖xᵢ‖²` when the second factors are orthonormal
(`TensorProduct.norm_sum_tmul_sq_of_orthonormal`).

Consequently a bound `‖g u‖ ≤ K ‖f u‖` between two linear maps `f`, `g` from a vector space into
inner product spaces passes to finite sums of pure tensors:
`‖∑ₐ g uₐ ⊗ yₐ‖ ≤ K ‖∑ₐ f uₐ ⊗ yₐ‖` (`TensorProduct.norm_sum_tmul_le_of_norm_le_left`), and
likewise in the second factor (`TensorProduct.norm_sum_tmul_le_of_norm_le_right`). For `f` the
identity of an inner product space this is Mathlib's `ContinuousLinearMap.norm_rTensor_le`; the
relative form applies to operators known only through a bound on the readings `f u` of their
arguments, such as operators on sections of a vector bundle read in charts.
-/

public section

open scoped Kronecker TensorProduct InnerProductSpace

variable {𝕜 V W ι κ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- The Gram matrix of the pairwise tensor products of two vector families. -/
theorem Matrix.gram_tensorProduct (v : ι → V) (w : κ → W) :
    Matrix.gram 𝕜 (fun p : ι × κ ↦ v p.1 ⊗ₜ[𝕜] w p.2) =
      Matrix.gram 𝕜 v ⊗ₖ Matrix.gram 𝕜 w := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.gram_apply, TensorProduct.inner_tmul, Matrix.kronecker_apply]

/-- The Gram matrix of a tensor product basis is the Kronecker product of the two Gram matrices. -/
theorem Module.Basis.gram_tensorProduct
    (b : Module.Basis ι 𝕜 V) (c : Module.Basis κ 𝕜 W) :
    Matrix.gram 𝕜 (b.tensorProduct c) = Matrix.gram 𝕜 b ⊗ₖ Matrix.gram 𝕜 c := by
  have h : (b.tensorProduct c : ι × κ → V ⊗[𝕜] W) =
      fun p ↦ b p.1 ⊗ₜ[𝕜] c p.2 :=
    funext fun p ↦ Module.Basis.tensorProduct_apply' b c p
  rw [h]
  exact Matrix.gram_tensorProduct b c

/-- Every element of `M ⊗[𝕜] V` is a finite sum of elementary tensors `m i ⊗ₜ e i` whose second
factors `e i` form an orthonormal family. -/
theorem TensorProduct.exists_orthonormal_sum_tmul_eq {M : Type*} [AddCommMonoid M] [Module 𝕜 M]
    (x : M ⊗[𝕜] V) :
    ∃ (n : ℕ) (m : Fin n → M) (e : Fin n → V), Orthonormal 𝕜 e ∧ x = ∑ i, m i ⊗ₜ[𝕜] e i := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  -- An orthonormal basis of the span of the second factors.
  set W : Submodule 𝕜 V := Submodule.span 𝕜 (S.image Prod.snd : Set V)
  let b := stdOrthonormalBasis 𝕜 W
  have hexp (y : M × V) (hy : y ∈ S) : ∑ i, ⟪(b i : V), y.2⟫_𝕜 • (b i : V) = y.2 := by
    have hmem : y.2 ∈ W :=
      Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hy))
    simpa only [Submodule.coe_inner, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr' ⟨y.2, hmem⟩)
  refine ⟨_, fun i ↦ ∑ y ∈ S, ⟪(b i : V), y.2⟫_𝕜 • y.1, fun i ↦ (b i : V),
    b.orthonormal.comp_linearIsometry W.subtypeₗᵢ, ?_⟩
  calc ∑ y ∈ S, y.1 ⊗ₜ[𝕜] y.2
      = ∑ y ∈ S, y.1 ⊗ₜ[𝕜] ∑ i, ⟪(b i : V), y.2⟫_𝕜 • (b i : V) :=
        Finset.sum_congr rfl fun y hy ↦ by rw [hexp y hy]
    _ = ∑ i, (∑ y ∈ S, ⟪(b i : V), y.2⟫_𝕜 • y.1) ⊗ₜ[𝕜] (b i : V) := by
        simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        exact Finset.sum_comm

/-- **Pure tensors of Parseval frames are a Parseval frame.** If `v = ∑ᵢ ⟪sᵢ, v⟫ sᵢ` for every
`v ∈ V` and `w = ∑ⱼ ⟪tⱼ, w⟫ tⱼ` for every `w ∈ W`, then `z = ∑ᵢⱼ ⟪sᵢ ⊗ tⱼ, z⟫ (sᵢ ⊗ tⱼ)` for
every `z ∈ V ⊗[𝕜] W`. -/
theorem TensorProduct.sum_inner_tmul_smul_tmul [Fintype ι] [Fintype κ] {s : ι → V} {t : κ → W}
    (hs : ∀ v, ∑ i, ⟪s i, v⟫_𝕜 • s i = v) (ht : ∀ w, ∑ j, ⟪t j, w⟫_𝕜 • t j = w)
    (z : V ⊗[𝕜] W) :
    ∑ q : ι × κ, ⟪s q.1 ⊗ₜ[𝕜] t q.2, z⟫_𝕜 • (s q.1 ⊗ₜ[𝕜] t q.2) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    conv_rhs => rw [← hs v, ← ht w]
    rw [TensorProduct.sum_tmul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.smul_tmul_smul]
    exact congrArg (· • _) (TensorProduct.inner_tmul ..)
  | add z z' hz hz' =>
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib, hz, hz']

/-- **The norm of a sum of pure tensors.** In the tensor product of two inner product spaces,
`‖∑ₐ xₐ ⊗ yₐ‖² = ∑ₐ ∑ₐ' ⟪xₐ, xₐ'⟫ ⟪yₐ, yₐ'⟫`. -/
theorem TensorProduct.norm_sum_tmul_sq {α : Type*} (s : Finset α) (x : α → V) (y : α → W) :
    (‖∑ a ∈ s, x a ⊗ₜ[𝕜] y a‖ : 𝕜) ^ 2 =
      ∑ a ∈ s, ∑ a' ∈ s, ⟪x a, x a'⟫_𝕜 * ⟪y a, y a'⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq_to_K]
  simp only [sum_inner, inner_sum, TensorProduct.inner_tmul]
  exact Finset.sum_comm

/-- **The norm of a sum of pure tensors with orthonormal second factors.** If `e` is an
orthonormal family, then `‖∑ᵢ xᵢ ⊗ eᵢ‖² = ∑ᵢ ‖xᵢ‖²`. -/
theorem TensorProduct.norm_sum_tmul_sq_of_orthonormal [Fintype ι] (x : ι → V) {e : ι → W}
    (he : Orthonormal 𝕜 e) : ‖∑ i, x i ⊗ₜ[𝕜] e i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  classical
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  push_cast
  rw [TensorProduct.norm_sum_tmul_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [orthonormal_iff_ite.1 he, inner_self_eq_norm_sq_to_K]

/-- **Relative bounds pass to sums of pure tensors, in the first factor.** Let `f : U → V` and
`g : U → V'` be linear maps from a vector space into inner product spaces with
`‖g u‖ ≤ K ‖f u‖` for every `u`. Then for all finite families `uₐ` in `U` and `yₐ` in an inner
product space `W`,

`‖∑ₐ g uₐ ⊗ yₐ‖ ≤ K ‖∑ₐ f uₐ ⊗ yₐ‖`. -/
theorem TensorProduct.norm_sum_tmul_le_of_norm_le_left {U V' : Type*} [AddCommGroup U]
    [Module 𝕜 U] [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V'] (f : U →ₗ[𝕜] V)
    (g : U →ₗ[𝕜] V') {K : ℝ} (hK : ∀ u, ‖g u‖ ≤ K * ‖f u‖) {α : Type*} (s : Finset α) (u : α → U)
    (y : α → W) :
    ‖∑ a ∈ s, g (u a) ⊗ₜ[𝕜] y a‖ ≤ K * ‖∑ a ∈ s, f (u a) ⊗ₜ[𝕜] y a‖ := by
  -- Write `∑ₐ uₐ ⊗ yₐ` with orthonormal second factors `eᵢ`; both sides are then computed by
  -- `TensorProduct.norm_sum_tmul_sq_of_orthonormal`.
  obtain ⟨k, m, e, he, hz⟩ := TensorProduct.exists_orthonormal_sum_tmul_eq (M := U)
    (∑ a ∈ s, u a ⊗ₜ[𝕜] y a)
  have hg : ∑ a ∈ s, g (u a) ⊗ₜ[𝕜] y a = ∑ i, g (m i) ⊗ₜ[𝕜] e i := by
    simpa [map_sum] using congrArg (g.rTensor W) hz
  have hf : ∑ a ∈ s, f (u a) ⊗ₜ[𝕜] y a = ∑ i, f (m i) ⊗ₜ[𝕜] e i := by
    simpa [map_sum] using congrArg (f.rTensor W) hz
  rw [hg, hf]
  rcases lt_or_ge K 0 with hK0 | hK0
  · -- For `K < 0` the bound forces `g = 0`.
    have hg₀ (v : U) : g v = 0 := norm_le_zero_iff.1 <|
      (hK v).trans (mul_nonpos_of_nonpos_of_nonneg hK0.le (norm_nonneg _))
    simp only [hg₀, TensorProduct.zero_tmul, Finset.sum_const_zero, norm_zero]
    have hf₀ (v : U) : f v = 0 := norm_le_zero_iff.1 <| (nonpos_of_mul_nonneg_right
      ((norm_nonneg _).trans (hK v)) hK0)
    simp [hf₀]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, TensorProduct.norm_sum_tmul_sq_of_orthonormal _ he,
    TensorProduct.norm_sum_tmul_sq_of_orthonormal _ he, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK (m i)) 2

/-- **Relative bounds pass to sums of pure tensors, in the second factor.** Let `f : U → V` and
`g : U → V'` be linear maps from a vector space into inner product spaces with
`‖g u‖ ≤ K ‖f u‖` for every `u`. Then for all finite families `yₐ` in an inner product space `W`
and `uₐ` in `U`,

`‖∑ₐ yₐ ⊗ g uₐ‖ ≤ K ‖∑ₐ yₐ ⊗ f uₐ‖`. -/
theorem TensorProduct.norm_sum_tmul_le_of_norm_le_right {U V' : Type*} [AddCommGroup U]
    [Module 𝕜 U] [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V'] (f : U →ₗ[𝕜] V)
    (g : U →ₗ[𝕜] V') {K : ℝ} (hK : ∀ u, ‖g u‖ ≤ K * ‖f u‖) {α : Type*} (s : Finset α) (y : α → W)
    (u : α → U) :
    ‖∑ a ∈ s, y a ⊗ₜ[𝕜] g (u a)‖ ≤ K * ‖∑ a ∈ s, y a ⊗ₜ[𝕜] f (u a)‖ := by
  rw [← TensorProduct.norm_comm (∑ a ∈ s, y a ⊗ₜ[𝕜] g (u a)),
    ← TensorProduct.norm_comm (∑ a ∈ s, y a ⊗ₜ[𝕜] f (u a)), map_sum, map_sum]
  simp only [TensorProduct.comm_tmul]
  exact TensorProduct.norm_sum_tmul_le_of_norm_le_left f g hK s u y
