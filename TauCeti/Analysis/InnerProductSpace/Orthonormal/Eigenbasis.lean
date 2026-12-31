/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.Eigenspace.Dominant
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# Projections onto eigenspaces in an orthonormal eigenbasis

For an orthonormal eigenbasis `b` of `T`, with `T (b i) = d i • b i`, the orthogonal projection
onto the eigenspace of `λ` keeps the coordinates of index `i` with `d i = λ` and kills the
others, so it commutes with `T`. Likewise, the orthogonal projection onto the dominant subspace
at level `α` keeps the coordinates of index `i` with `α ≤ ‖d i‖` and kills the others.

## Main results

* `OrthonormalBasis.repr_pow_apply_of_eigenbasis`: in an orthonormal eigenbasis, the coordinates
  of `(T ^ k) x` are those of `x` scaled by `d i ^ k`.
* `OrthonormalBasis.opNorm_le_of_eigenbasis`: `‖T‖` is at most any nonnegative upper bound for the
  `‖d i‖`.
* `OrthonormalBasis.exists_opNorm_eq_of_eigenbasis`: on a nontrivial space, `‖T‖` is the
  largest of the `‖d i‖`.
* `OrthonormalBasis.sum_mul_inner_pos_of_eigenbasis`: for an operator `A ≠ 0` with an orthonormal
  eigenbasis on a real space, and `f` odd and strictly increasing, `∑ i, f (d i) * ⟪b i, B (b i)⟫`
  is positive for all `B` close to `A / ‖A‖`.
* `OrthonormalBasis.repr_starProjection_eigenspace_apply_of_eigenbasis`: in an orthonormal
  eigenbasis, the projection onto the eigenspace of `λ` keeps the coordinates of index `i` with
  `d i = λ` and kills the others.
* `OrthonormalBasis.repr_sub_starProjection_eigenspace_apply_of_eigenbasis`: coordinates of the
  residual after projection onto the eigenspace.
* `OrthonormalBasis.starProjection_eigenspace_apply_apply_of_eigenbasis`: with an orthonormal
  eigenbasis, `P (T y) = λ • P y`.
* `OrthonormalBasis.starProjection_eigenspace_pow_apply_apply_of_eigenbasis`: the corresponding
  formula for powers of `T`.
* `OrthonormalBasis.sum_starProjection_eigenspace_apply_of_eigenbasis`: resolution of the
  identity, `∑_λ P_λ x = x`, over any finset containing every `d i`.
* `OrthonormalBasis.pow_apply_eq_sum_starProjection_eigenspace_of_eigenbasis`: spectral
  decomposition of the powers, `Tᵏ x = ∑_λ λᵏ P_λ x`.
* `OrthonormalBasis.repr_starProjection_dominantSubspace_apply_of_eigenbasis`: in an orthonormal
  eigenbasis, the projection onto the dominant subspace at level `α` keeps the coordinates of
  index `i` with `α ≤ ‖d i‖` and kills the others;
  `OrthonormalBasis.repr_starProjection_orthogonal_dominantSubspace_apply_of_eigenbasis` is the
  same for its orthogonal complement.
* `OrthonormalBasis.dominantSubspace_eq_top_of_eigenbasis`: if every `d i` has modulus at least
  `α`, the dominant subspace at level `α` is the whole space.
* `OrthonormalBasis.pow_mul_norm_starProjection_dominantSubspace_le_of_eigenbasis` and
  `OrthonormalBasis.norm_starProjection_orthogonal_dominantSubspace_pow_apply_le_of_eigenbasis`:
  `Tᵏ` stretches the component in the dominant subspace by at least `αᵏ`, and shrinks the
  component orthogonal to it by at most `rᵏ` when the other eigenvalues have modulus at most `r`.
-/

public section

namespace OrthonormalBasis

open Module.End
open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι]

/-- The coordinates of `(T ^ k) x` in an orthonormal eigenbasis of `T`, with
`T (b i) = d i • b i`, are the coordinates of `x` scaled by `d i ^ k`. -/
theorem repr_pow_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E} {d : ι → 𝕜}
    (hbd : ∀ i, T (b i) = d i • b i) (k : ℕ) (x : E) (i : ι) :
    b.repr ((T ^ k) x) i = d i ^ k * b.repr x i :=
  b.repr_apply_of_eigenbasis _
    (fun j ↦ HasEigenvector.pow_apply ⟨mem_eigenspace_iff.2 (hbd j), b.toBasis.ne_zero j⟩ k) x i

/-- The norm of an operator with an orthonormal eigenbasis is at most any nonnegative upper bound
for the moduli of the eigenvalues. -/
theorem opNorm_le_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E) {T : E →L[𝕜] E} {d : ι → 𝕜}
    (hbd : ∀ i, T (b i) = d i • b i) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ i, ‖d i‖ ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC₀ fun x ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, b.norm_sq_eq_sum_sq_norm_repr, b.norm_sq_eq_sum_sq_norm_repr x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← T.coe_coe, b.repr_apply_of_eigenbasis (T : E →ₗ[𝕜] E) hbd, norm_mul, mul_pow]
  gcongr
  exact hC i

/-- On a nontrivial space, the norm of an operator with an orthonormal eigenbasis is the largest
modulus of an eigenvalue. -/
theorem exists_opNorm_eq_of_eigenbasis [Nontrivial E] (b : OrthonormalBasis ι 𝕜 E) {T : E →L[𝕜] E}
    {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) : ∃ i, ‖T‖ = ‖d i‖ ∧ ∀ j, ‖d j‖ ≤ ‖d i‖ := by
  have : Nonempty ι := b.toBasis.index_nonempty
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖d i‖
  refine ⟨i, (b.opNorm_le_of_eigenbasis hbd (norm_nonneg _) hi).antisymm ?_, hi⟩
  simpa [hbd, norm_smul] using T.unit_le_opNorm (b i) (b.norm_eq_one i).le

/-- Let `A ≠ 0` have the orthonormal eigenbasis `b`, with `A (b i) = μ i • b i`, on a real inner
product space, and let `f` be odd and strictly increasing. If `B` is so close to `A / ‖A‖` that
`‖B - ‖A‖⁻¹ • A‖` is less than the inverse of the dimension, then
`∑ i, f (μ i) * ⟪b i, B (b i)⟫` is positive. -/
theorem sum_mul_inner_pos_of_eigenbasis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis ι ℝ V) {A B : V →L[ℝ] V} {μ : ι → ℝ} (hb : ∀ i, A (b i) = μ i • b i)
    (hA : A ≠ 0) {f : ℝ → ℝ} (hf : StrictMono f) (hodd : f.Odd)
    (hB : Fintype.card ι * ‖B - ‖A‖⁻¹ • A‖ < 1) :
    0 < ∑ i, f (μ i) * ⟪b i, B (b i)⟫_ℝ := by
  obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hA
  have : Nontrivial V := nontrivial_of_ne _ _ hx
  obtain ⟨j, hj, hmax⟩ := b.exists_opNorm_eq_of_eigenbasis hb
  simp only [Real.norm_eq_abs] at hj hmax
  have hn : 0 < ‖A‖ := norm_pos_iff.2 hA
  -- `f` preserves signs and is increasing in the modulus
  have hpos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := hodd.map_zero ▸ hf.monotone hx
  have hneg {x : ℝ} (hx : x ≤ 0) : f x ≤ 0 := hodd.map_zero ▸ hf.monotone hx
  have habs (x : ℝ) : |f x| = f |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (hpos h)]
    · rw [abs_of_nonpos h, abs_of_nonpos (hneg h), hodd x]
  have hfj : 0 < |f (μ j)| := by
    rw [habs, ← hj]
    exact hodd.map_zero ▸ hf hn
  have hfmax (i) : |f (μ i)| ≤ |f (μ j)| := by
    rw [habs, habs]
    exact hf.monotone (hmax i)
  set D := B - ‖A‖⁻¹ • A with hD
  have hterm (i) :
      |f (μ i)| * (‖A‖⁻¹ * |μ i|) - |f (μ j)| * ‖D‖ ≤ f (μ i) * ⟪b i, B (b i)⟫_ℝ := by
    have hBi : ⟪b i, B (b i)⟫_ℝ = ⟪b i, D (b i)⟫_ℝ + ‖A‖⁻¹ * μ i := by
      rw [hD, sub_apply, smul_apply, hb, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, b.norm_eq_one]
      ring
    have hDi : |⟪b i, D (b i)⟫_ℝ| ≤ ‖D‖ := by
      simpa [b.norm_eq_one] using (abs_real_inner_le_norm (b i) (D (b i))).trans
        (mul_le_mul_of_nonneg_left (D.le_opNorm (b i)) (norm_nonneg _))
    have h1 : -(|f (μ j)| * ‖D‖) ≤ f (μ i) * ⟪b i, D (b i)⟫_ℝ := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]
      exact mul_le_mul (hfmax i) hDi (abs_nonneg _) (abs_nonneg _)
    have h2 : f (μ i) * μ i = |f (μ i)| * |μ i| := by
      rw [← abs_mul, eq_comm, abs_eq_self]
      rcases le_total 0 (μ i) with h | h
      · exact mul_nonneg (hpos h) h
      · exact mul_nonneg_of_nonpos_of_nonpos (hneg h) h
    rw [hBi, mul_add, mul_left_comm (f (μ i)), h2]
    linarith
  calc 0 < |f (μ j)| * (1 - Fintype.card ι * ‖D‖) := mul_pos hfj (sub_pos.2 hB)
    _ = |f (μ j)| * (‖A‖⁻¹ * |μ j|) - Fintype.card ι * (|f (μ j)| * ‖D‖) := by
      rw [← hj, inv_mul_cancel₀ hn.ne']
      ring
    _ ≤ ∑ i, |f (μ i)| * (‖A‖⁻¹ * |μ i|) - Fintype.card ι * (|f (μ j)| * ‖D‖) :=
      sub_le_sub_right (Finset.single_le_sum (f := fun i ↦ |f (μ i)| * (‖A‖⁻¹ * |μ i|))
        (fun i _ ↦ by positivity) (Finset.mem_univ j)) _
    _ = ∑ i, (|f (μ i)| * (‖A‖⁻¹ * |μ i|) - |f (μ j)| * ‖D‖) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i

/-- In an orthonormal eigenbasis `b` of `T`, with `T (b i) = d i • b i`, the orthogonal projection
onto the eigenspace of `λ` keeps the coordinates of index `i` with `d i = λ` and kills the
others. -/
theorem repr_starProjection_eigenspace_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (lam : 𝕜)
    [(eigenspace T lam).HasOrthogonalProjection] (x : E) (i : ι) :
    b.repr ((eigenspace T lam).starProjection x) i = if d i = lam then b.repr x i else 0 := by
  split_ifs with h
  · -- `b i` lies in the eigenspace, to which `x - P x` is orthogonal.
    have hi : b i ∈ eigenspace T lam := by rw [mem_eigenspace_iff, hbd, h]
    have h0 := (eigenspace T lam).starProjection_inner_eq_zero x (b i) hi
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm, ← h0, inner_conj_symm]
  · -- `P x` is an eigenvector of `λ`, so its coordinate of index `i` satisfies
    -- `λ * c = d i * c`.
    have hc := b.repr_apply_of_eigenbasis T hbd ((eigenspace T lam).starProjection x) i
    rw [mem_eigenspace_iff.1 ((eigenspace T lam).starProjection_apply_mem x), map_smul,
      PiLp.smul_apply, smul_eq_mul] at hc
    exact (mul_eq_mul_right_iff.1 hc).resolve_left (Ne.symm h)

/-- Coordinates of the residual after projecting onto the `λ`-eigenspace. -/
theorem repr_sub_starProjection_eigenspace_apply_of_eigenbasis
    (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E} {d : ι → 𝕜}
    (hbd : ∀ i, T (b i) = d i • b i) (lam : 𝕜)
    [(eigenspace T lam).HasOrthogonalProjection] (x : E) (i : ι) :
    b.repr (x - (eigenspace T lam).starProjection x) i =
      if d i = lam then 0 else b.repr x i := by
  simp only [map_sub, PiLp.sub_apply, b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd]
  split_ifs <;> simp

/-- With an orthonormal eigenbasis, the orthogonal projection `P` onto the eigenspace of `λ`
satisfies `P (T y) = λ • P y`; in particular it commutes with `T`. -/
theorem starProjection_eigenspace_apply_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (lam : 𝕜)
    [(eigenspace T lam).HasOrthogonalProjection] (y : E) :
    (eigenspace T lam).starProjection (T y) = lam • (eigenspace T lam).starProjection y := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_starProjection_eigenspace_apply_of_eigenbasis
    hbd, b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd, b.repr_apply_of_eigenbasis T hbd]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- If `T` has an orthonormal eigenbasis, projecting `(T ^ k) y` onto the `λ`-eigenspace
gives `λ ^ k` times the projection of `y`. -/
theorem starProjection_eigenspace_pow_apply_apply_of_eigenbasis
    (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E} {d : ι → 𝕜}
    (hbd : ∀ i, T (b i) = d i • b i) (lam : 𝕜)
    [(eigenspace T lam).HasOrthogonalProjection] (k : ℕ) (y : E) :
    (eigenspace T lam).starProjection ((T ^ k) y) =
      lam ^ k • (eigenspace T lam).starProjection y := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        (eigenspace T lam).starProjection ((T ^ (k + 1)) y) =
            lam • (eigenspace T lam).starProjection ((T ^ k) y) := by
          rw [pow_succ', mul_apply_eq_comp,
            b.starProjection_eigenspace_apply_apply_of_eigenbasis hbd]
        _ = lam ^ (k + 1) • (eigenspace T lam).starProjection y := by
          rw [ih, smul_smul, pow_succ']

/-- **Resolution of the identity.** If `T` has an orthonormal eigenbasis `b`, with
`T (b i) = d i • b i`, a vector is the sum of its orthogonal projections onto the eigenspaces of
`T`, over any finset containing every `d i`. -/
theorem sum_starProjection_eigenspace_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) {s : Finset 𝕜}
    (hs : ∀ i, d i ∈ s) [∀ lam, (eigenspace T lam).HasOrthogonalProjection] (x : E) :
    ∑ lam ∈ s, (eigenspace T lam).starProjection x = x := by
  refine b.repr.injective (PiLp.ext fun i ↦ ?_)
  simp [b.repr_starProjection_eigenspace_apply_of_eigenbasis hbd, hs i]

/-- **Spectral decomposition of the powers.** If `T` has an orthonormal eigenbasis `b`, with
`T (b i) = d i • b i`, then `Tᵏ x = ∑ λᵏ • P_λ x`, where `P_λ` is the orthogonal projection onto
the eigenspace of `λ`, over any finset containing every `d i`. -/
theorem pow_apply_eq_sum_starProjection_eigenspace_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) {s : Finset 𝕜}
    (hs : ∀ i, d i ∈ s) [∀ lam, (eigenspace T lam).HasOrthogonalProjection] (k : ℕ) (x : E) :
    (T ^ k) x = ∑ lam ∈ s, lam ^ k • (eigenspace T lam).starProjection x := by
  conv_lhs => rw [← b.sum_starProjection_eigenspace_apply_of_eigenbasis hbd hs x, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rcases eq_or_ne ((eigenspace T lam).starProjection x) 0 with h0 | h0
  · rw [h0, map_zero, smul_zero]
  · exact (hasEigenvector_iff.mpr ⟨Submodule.starProjection_apply_mem _ x, h0⟩).pow_apply k

/-- In an orthonormal eigenbasis `b` of `T`, with `T (b i) = d i • b i`, the orthogonal projection
onto the dominant subspace of `T` at level `α` keeps the coordinates of index `i` with
`α ≤ ‖d i‖` and kills the others. -/
theorem repr_starProjection_dominantSubspace_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E)
    {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) (α : ℝ)
    [(dominantSubspace T α).HasOrthogonalProjection] (x : E) (i : ι) :
    b.repr ((dominantSubspace T α).starProjection x) i =
      if α ≤ ‖d i‖ then b.repr x i else 0 := by
  split_ifs with h
  · -- `b i` lies in the dominant subspace, to which `x - P x` is orthogonal.
    have hi : b i ∈ dominantSubspace T α :=
      maxGenEigenspace_le_dominantSubspace T h
        (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (hbd i)))
    have h0 := (dominantSubspace T α).starProjection_inner_eq_zero x (b i) hi
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm, ← h0, inner_conj_symm]
  · -- A generalized eigenvector for `μ ≠ d i` has coordinate `i` equal to `0`, since
    -- `(T - μ)ⁿ` multiplies that coordinate by `(d i - μ)ⁿ`.
    have hle : dominantSubspace T α ≤ (𝕜 ∙ b i)ᗮ := by
      refine dominantSubspace_le_iff.2 fun μ hμ y hy ↦ ?_
      obtain ⟨n, hn⟩ := (mem_maxGenEigenspace T μ y).1 hy
      have hc := b.repr_pow_apply_of_eigenbasis (T := T - μ • 1) (d := fun j ↦ d j - μ)
        (fun j ↦ by simp [hbd, sub_smul]) n y i
      rw [hn, map_zero, PiLp.zero_apply, eq_comm, mul_eq_zero] at hc
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← b.repr_apply_apply]
      refine hc.resolve_left (pow_ne_zero _ (sub_ne_zero.2 ?_))
      rintro rfl
      exact h hμ
    rw [b.repr_apply_apply]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (hle ((dominantSubspace T α).starProjection_apply_mem x))

/-- In an orthonormal eigenbasis `b` of `T`, with `T (b i) = d i • b i`, the orthogonal projection
onto the orthogonal complement of the dominant subspace at level `α` keeps the coordinates of
index `i` with `‖d i‖ < α` and kills the others. -/
theorem repr_starProjection_orthogonal_dominantSubspace_apply_of_eigenbasis
    (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    (α : ℝ) [(dominantSubspace T α).HasOrthogonalProjection] (x : E) (i : ι) :
    b.repr ((dominantSubspace T α)ᗮ.starProjection x) i =
      if α ≤ ‖d i‖ then 0 else b.repr x i := by
  rw [Submodule.starProjection_orthogonal_val, map_sub, PiLp.sub_apply,
    b.repr_starProjection_dominantSubspace_apply_of_eigenbasis hbd]
  split_ifs <;> simp

/-- If `T` has an orthonormal eigenbasis `b`, with `T (b i) = d i • b i`, and every `d i` has
modulus at least `α`, then the dominant subspace of `T` at level `α` is the whole space. -/
theorem dominantSubspace_eq_top_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E}
    {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i) {α : ℝ} (hα : ∀ i, α ≤ ‖d i‖) :
    dominantSubspace T α = ⊤ :=
  eq_top_iff.2 fun x _ ↦ b.sum_repr x ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (maxGenEigenspace_le_dominantSubspace T (hα i)
      (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (hbd i))))

/-- In an orthonormal eigenbasis of `T` and for `0 ≤ α`, the power `Tᵏ` stretches the component of
a vector in the dominant subspace at level `α` by a factor of at least `αᵏ`. -/
theorem pow_mul_norm_starProjection_dominantSubspace_le_of_eigenbasis
    (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {α : ℝ} (hα : 0 ≤ α) [(dominantSubspace T α).HasOrthogonalProjection] (k : ℕ) (x : E) :
    α ^ k * ‖(dominantSubspace T α).starProjection x‖ ≤
      ‖(dominantSubspace T α).starProjection ((T ^ k) x)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [← b.repr_apply_apply, b.repr_starProjection_dominantSubspace_apply_of_eigenbasis hbd,
    b.repr_pow_apply_of_eigenbasis hbd]
  split_ifs with hi
  · rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    gcongr
  · simp

/-- In an orthonormal eigenbasis of `T`, if every eigenvalue `d i` of modulus less than `α` has
modulus at most `r`, the power `Tᵏ` shrinks the component of a vector orthogonal to the dominant
subspace at level `α` by a factor of at most `rᵏ`. -/
theorem norm_starProjection_orthogonal_dominantSubspace_pow_apply_le_of_eigenbasis
    (b : OrthonormalBasis ι 𝕜 E) {T : E →ₗ[𝕜] E} {d : ι → 𝕜} (hbd : ∀ i, T (b i) = d i • b i)
    {α r : ℝ} (hr : ∀ i, ‖d i‖ < α → ‖d i‖ ≤ r) [(dominantSubspace T α).HasOrthogonalProjection]
    (k : ℕ) (x : E) :
    ‖(dominantSubspace T α)ᗮ.starProjection ((T ^ k) x)‖ ≤
      r ^ k * ‖(dominantSubspace T α)ᗮ.starProjection x‖ := by
  by_cases hall : ∀ i, α ≤ ‖d i‖
  · -- Then the orthogonal complement of the dominant subspace is `0`.
    have hbot : (dominantSubspace T α)ᗮ = ⊥ := by
      rw [b.dominantSubspace_eq_top_of_eigenbasis hbd hall, Submodule.top_orthogonal_eq_bot]
    have h0 (y : E) : (dominantSubspace T α)ᗮ.starProjection y = 0 :=
      (Submodule.mem_bot 𝕜).1 (hbot ▸ (dominantSubspace T α)ᗮ.starProjection_apply_mem y)
    simp [h0]
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hall
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr i₀ (not_le.1 hi₀))
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [← b.repr_apply_apply,
    b.repr_starProjection_orthogonal_dominantSubspace_apply_of_eigenbasis hbd,
    b.repr_pow_apply_of_eigenbasis hbd]
  split_ifs with hi
  · simp
  · rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    gcongr
    exact hr i (not_le.1 hi)

end OrthonormalBasis
