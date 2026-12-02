/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal eigenbases through a prescribed eigenvector

Let `T` be a linear operator on a real inner product space with an orthonormal basis `b` of
eigenvectors, `T (b i) = μ i • b i`; such an operator is symmetric. Any unit eigenvector `u` of `T`
can be made a member of such a basis without changing the eigenvalue attached to each index
(`OrthonormalBasis.exists_apply_eq_of_apply_eq_smul`). This is how one puts a known eigenvector,
such as the constant function for a stochastic matrix, into the eigenbasis given by the spectral
theorem, where the basis vectors of a repeated eigenvalue are an arbitrary choice.

The new basis is the image of `b` under the reflection in the hyperplane orthogonal to `b i₀ - u`,
where `b i₀` is a basis vector not orthogonal to `u`. That index has the eigenvalue of `u`, the
reflection exchanges `b i₀` and `u` (`Submodule.reflection_sub`), and it commutes with `T` on
eigenvectors because `b i₀ - u` lies in a single eigenspace.
-/

public section

open scoped InnerProductSpace

namespace OrthonormalBasis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- A unit eigenvector of an operator with an orthonormal eigenbasis belongs to an orthonormal
eigenbasis with the same eigenvalues: if `T (b i) = μ i • b i` for an orthonormal basis `b` and
`T u = c • u` with `‖u‖ = 1`, then some orthonormal basis `b'` has `T (b' i) = μ i • b' i` for
every `i` and `b' i₀ = u` at an index with `μ i₀ = c`. -/
theorem exists_apply_eq_of_apply_eq_smul (b : OrthonormalBasis ι ℝ F) {T : F →ₗ[ℝ] F}
    {μ : ι → ℝ} (hb : ∀ i, T (b i) = μ i • b i) {u : F} (hu : ‖u‖ = 1) {c : ℝ}
    (hTu : T u = c • u) :
    ∃ (b' : OrthonormalBasis ι ℝ F) (i₀ : ι),
      b' i₀ = u ∧ μ i₀ = c ∧ ∀ i, T (b' i) = μ i • b' i := by
  -- `T` is symmetric, being diagonal with real entries in an orthonormal basis.
  have hT : T.IsSymmetric := fun x y => by
    conv_lhs => rw [← b.sum_repr' x]
    conv_rhs => rw [← b.sum_repr' y]
    simp only [map_sum, map_smul, hb, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x (b i)]; ring
  -- The eigenvalue of a basis vector is `c` as soon as it is not orthogonal to `u`.
  have hμ : ∀ i, ⟪b i, u⟫_ℝ ≠ 0 → μ i = c := fun i hi => by
    have h := hT (b i) u
    rw [hb, hTu, real_inner_smul_left, real_inner_smul_right] at h
    exact mul_right_cancel₀ hi h
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ⟪b i₀, u⟫_ℝ ≠ 0 := by
    by_contra! h
    have hu0 : u = 0 := by
      rw [← b.sum_repr' u]
      simp [h]
    simp [hu0] at hu
  -- `v = b i₀ - u` is an eigenvector for `c`, so it is orthogonal to the other eigenspaces.
  set v := b i₀ - u with hv
  have hTv : T v = c • v := by
    rw [hv, map_sub, hb, hTu, hμ i₀ hi₀, smul_sub]
  have hvb : ∀ i, ⟪v, b i⟫_ℝ * c = ⟪v, b i⟫_ℝ * μ i := fun i => by
    have h := hT v (b i)
    rw [hTv, hb, real_inner_smul_left, real_inner_smul_right] at h
    linarith
  refine ⟨b.map (ℝ ∙ v)ᗮ.reflection, i₀, ?_, hμ i₀ hi₀, fun i => ?_⟩
  · rw [OrthonormalBasis.map_apply, hv]
    exact Submodule.reflection_sub (by rw [b.norm_eq_one, hu])
  · rw [OrthonormalBasis.map_apply, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply]
    have hc : (⟪v, b i⟫_ℝ / ‖v‖ ^ 2) * c = (⟪v, b i⟫_ℝ / ‖v‖ ^ 2) * μ i := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hvb]
    simp only [RCLike.ofReal_real_eq_id, id_eq, map_neg, map_sub, map_nsmul, map_smul, hb, hTv,
      smul_neg, smul_sub, smul_smul, hc, smul_comm (μ i) (2 : ℕ), mul_comm (μ i)]

end OrthonormalBasis
