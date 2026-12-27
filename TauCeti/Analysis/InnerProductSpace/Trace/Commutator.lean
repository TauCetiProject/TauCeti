/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The trace of `[T, T*]` on an invariant subspace

Let `T` be an endomorphism of an inner product space with an adjoint `T*`, and `W` a
finite-dimensional subspace invariant under `T` and under `[T, T*] = T T* - T* T`. The trace of
`[T, T*]` on `W` is positive unless `W` is invariant under `T*`: in an orthonormal basis `b` of `W`
it is `∑ i, (‖T* (b i)‖² - ‖T (b i)‖²)`, and the Hilbert-Schmidt norm of `T` on `W` equals that of
the compression of `T*` to `W`.

The operators `T` and `S = T*` are given by the relation `⟪T x, y⟫ = ⟪x, S y⟫`, so that the result
also applies to an adjoint pair for a positive definite bilinear form on a space without a chosen
norm.

## Main results

* `OrthonormalBasis.sum_norm_sq_apply_eq_sum_norm_sq_starProjection`: the equality of the two
  Hilbert-Schmidt norms.
* `LinearMap.trace_restrict_commutator_pos`: positivity, for an inner product space over `ℝ` or
  `ℂ`.
* `LinearMap.BilinForm.trace_restrict_commutator_pos`: positivity, for a real vector space with a
  positive definite symmetric bilinear form.
-/

public section

open Module
open scoped InnerProductSpace

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- For an operator `T` mapping `W` to itself, with adjoint `S`, the Hilbert-Schmidt norm of `T` on
`W` is that of the compression of `S` to `W`. -/
theorem OrthonormalBasis.sum_norm_sq_apply_eq_sum_norm_sq_starProjection {ι : Type*} [Fintype ι]
    {W : Submodule 𝕜 E} [W.HasOrthogonalProjection] (b : OrthonormalBasis ι 𝕜 W)
    {T S : E →ₗ[𝕜] E} (hTS : ∀ x y, ⟪T x, y⟫_𝕜 = ⟪x, S y⟫_𝕜) (hT : ∀ x ∈ W, T x ∈ W) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ i, ‖W.starProjection (S (b i))‖ ^ 2 := by
  have h1 (i) : ‖T (b i)‖ ^ 2 = ∑ j, ‖⟪T (b i), (b j : E)⟫_𝕜‖ ^ 2 :=
    (b.sum_sq_norm_inner_left ⟨T (b i), hT _ (b i).property⟩).symm
  have h2 (j) : ‖W.starProjection (S (b j))‖ ^ 2 = ∑ i, ‖⟪(b i : E), S (b j)⟫_𝕜‖ ^ 2 := by
    refine (b.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (S (b j)))).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp only [h1, h2, hTS]
  exact Finset.sum_comm

/-- **The trace of `[T, T*]` on an invariant subspace is positive** unless the subspace is also
invariant under `T*`. Here `S` is the adjoint of `T`, and the finite-dimensional subspace `W` is
invariant under `T` and under `T S - S T`. -/
theorem LinearMap.trace_restrict_commutator_pos {T S : E →ₗ[𝕜] E}
    (hTS : ∀ x y, ⟪T x, y⟫_𝕜 = ⟪x, S y⟫_𝕜) {W : Submodule 𝕜 E} [FiniteDimensional 𝕜 W]
    (hT : ∀ x ∈ W, T x ∈ W) (hW : ∀ x ∈ W, (T ∘ₗ S - S ∘ₗ T) x ∈ W)
    (hS : ¬ ∀ x ∈ W, S x ∈ W) :
    0 < RCLike.re (((T ∘ₗ S - S ∘ₗ T).restrict hW).trace 𝕜 W) := by
  let b := stdOrthonormalBasis 𝕜 W
  have hterm (i) : RCLike.re ⟪b i, (T ∘ₗ S - S ∘ₗ T).restrict hW (b i)⟫_𝕜 =
      ‖S (b i)‖ ^ 2 - ‖T (b i)‖ ^ 2 := by
    rw [Submodule.coe_inner, LinearMap.coe_restrict_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, inner_sub_right, map_sub, ← hTS,
      inner_self_eq_norm_sq, ← inner_conj_symm (𝕜 := 𝕜) (b i : E) (T (S (b i))), hTS,
      RCLike.conj_re, inner_self_eq_norm_sq]
  rw [LinearMap.trace_eq_sum_inner _ b, map_sum]
  simp only [hterm]
  rw [Finset.sum_sub_distrib, sub_pos, b.sum_norm_sq_apply_eq_sum_norm_sq_starProjection hTS hT]
  -- some `S (b i)` is not in `W`, so its norm drops under the projection to `W`
  obtain ⟨i, hi⟩ : ∃ i, S (b i) ∉ W := by
    by_contra! h
    refine hS fun x hx ↦ ?_
    have hle : Submodule.span 𝕜 (Set.range b) ≤ (W.comap S).comap W.subtype :=
      Submodule.span_le.2 (Set.range_subset_iff.2 h)
    rw [← b.coe_toBasis, b.toBasis.span_eq] at hle
    exact hle (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [W.norm_sq_eq_add_norm_sq_starProjection (S (b j))]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [W.norm_sq_eq_add_norm_sq_starProjection (S (b i))]
    refine lt_add_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h ↦ hi ?_))
    rw [← W.starProjection_add_starProjection_orthogonal (S (b i)), h, add_zero]
    exact W.starProjection_apply_mem _

end InnerProductSpace

/-- **The trace of `[T, T*]` on an invariant subspace is positive** unless the subspace is also
invariant under `T*`, for adjoints with respect to a positive definite symmetric bilinear form `B`
on a real vector space. -/
theorem LinearMap.BilinForm.trace_restrict_commutator_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) {T S : V →ₗ[ℝ] V} (hTS : ∀ x y, B (T x) y = B x (S y))
    {W : Submodule ℝ V} [FiniteDimensional ℝ W] (hT : ∀ x ∈ W, T x ∈ W)
    (hW : ∀ x ∈ W, (T ∘ₗ S - S ∘ₗ T) x ∈ W)
    (hS : ¬ ∀ x ∈ W, S x ∈ W) : 0 < ((T ∘ₗ S - S ∘ₗ T).restrict hW).trace ℝ W := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner x y := B x y
      conj_inner_symm x y := by simp [hB.eq y x]
      re_inner_nonneg x := hpos.nonneg x
      add_left x y z := by simp
      smul_left x y r := by simp
      definite x hx := hpos.anisotropic x hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  -- the inner product is `B` by definition
  exact LinearMap.trace_restrict_commutator_pos (𝕜 := ℝ) hTS hT hW hS
