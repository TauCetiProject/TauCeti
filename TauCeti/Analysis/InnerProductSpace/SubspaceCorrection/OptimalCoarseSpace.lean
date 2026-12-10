/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Symmetrized
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Optimal coarse spaces for two-level correction

For a smoother `T`, the two-level error operator with coarse space `K` is
`(1 - T) * (1 - K.starProjection)`. Among subspaces of a prescribed dimension
strictly smaller than the ambient dimension, an optimal coarse space is the span of the
eigenvectors of the symmetrized smoother corresponding to its smallest eigenvalues.
The optimal squared norm is one minus the next eigenvalue, even if the smoother is not
contracting.

## References

* J. Xu, L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017), 591–721,
  Theorem 5.6, equations (5.19)–(5.20), pp. 622–623.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), commit 609a366,
  `NASC/Multilevel.lean` (prior formalization of the related two-level identity).
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [FiniteDimensional 𝕜 V] {n : ℕ}

/-- Every eigenvalue of the symmetrized smoother is at most one, whether or not
the forward error operator is a contraction. -/
theorem eigenvalues_symmetrized_le_one (T : V →L[𝕜] V)
    (hn : finrank 𝕜 V = n) (k : Fin n) :
    T.isSelfAdjoint_symmetrized.isSymmetric.eigenvalues hn k ≤ 1 := by
  let hS := T.isSelfAdjoint_symmetrized.isSymmetric
  have h := T.re_inner_symmetrized_apply (hS.eigenvectorBasis hn k)
  rw [← coe_coe, hS.apply_eigenvectorBasis] at h
  simp only [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re] at h
  linarith [sq_nonneg ‖(1 - T) (hS.eigenvectorBasis hn k)‖]

/-- For a coarse space of codimension at least `k + 1`, the squared two-level error norm is at least
one minus the eigenvalue at index `k` in decreasing order of the symmetrized smoother. -/
theorem one_sub_eigenvalue_le_norm_twoLevel_sq (T : V →L[𝕜] V)
    (hn : finrank 𝕜 V = n) (k : Fin n) (K : Submodule 𝕜 V)
    (hK : (k : ℕ) + 1 ≤ finrank 𝕜 Kᗮ) :
    1 - T.isSelfAdjoint_symmetrized.isSymmetric.eigenvalues hn k ≤
      ‖(1 - T) * (1 - K.starProjection)‖ ^ 2 := by
  obtain ⟨x, hx, hx1, hform⟩ :=
    T.isSelfAdjoint_symmetrized.isSymmetric.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
      hn k Kᗮ hK
  simp only [coe_coe, T.re_inner_symmetrized_apply, hx1, one_pow] at hform
  have hnorm := ((1 - T) * (1 - K.starProjection)).le_opNorm x
  rw [← K.starProjection_orthogonal'] at hnorm ⊢
  simp only [ContinuousLinearMap.mul_def]
  simp only [ContinuousLinearMap.mul_def, comp_apply,
    Submodule.starProjection_eq_self_iff.mpr hx, hx1, mul_one] at hnorm
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  linarith

/-- The eigenvector span with indices strictly greater than `k` attains the lower bound
on the squared two-level error norm. Eigenvalues are enumerated in decreasing order. -/
theorem norm_twoLevel_sq_eq_one_sub_eigenvalue (T : V →L[𝕜] V)
    (hn : finrank 𝕜 V = n) (k : Fin n) :
    ‖(1 - T) * (1 - ((T.isSelfAdjoint_symmetrized.isSymmetric.eigenvectorBasis hn).spanIndices
      (Set.Ioi k)).starProjection)‖ ^ 2 =
      1 - T.isSelfAdjoint_symmetrized.isSymmetric.eigenvalues hn k := by
  let hS := T.isSelfAdjoint_symmetrized.isSymmetric
  let b := hS.eigenvectorBasis hn
  let K := b.spanIndices (Set.Ioi k)
  have horth : Kᗮ = b.spanIndices (Set.Iic k) := by
    simp only [K, b.orthogonal_spanIndices, Set.compl_Ioi]
  have hdim : finrank 𝕜 Kᗮ = (k : ℕ) + 1 := by
    rw [horth, ← Finset.coe_Iic, b.finrank_spanIndices, Fin.card_Iic]
  refine le_antisymm ?_ (T.one_sub_eigenvalue_le_norm_twoLevel_sq hn k K hdim.ge)
  have hc : 0 ≤ 1 - hS.eigenvalues hn k :=
    sub_nonneg.mpr (T.eigenvalues_symmetrized_le_one hn k)
  rw [← K.starProjection_orthogonal']
  have hnorm := ((1 - T) * Kᗮ.starProjection).opNorm_le_sqrt_of_forall_sq_norm_le
    (c := 1 - hS.eigenvalues hn k) fun x ↦ by
      have hx : Kᗮ.starProjection x ∈ b.spanIndices (Set.Iic k) :=
        horth ▸ Kᗮ.starProjection_apply_mem x
      have hform := hS.le_re_inner_apply_self_of_mem_spanIndices hn
        (fun i hi ↦ hS.eigenvalues_antitone hn (Set.mem_Iic.mp hi)) hx
      rw [coe_coe, T.re_inner_symmetrized_apply] at hform
      simp only [ContinuousLinearMap.mul_def, comp_apply]
      calc
        ‖(1 - T) (Kᗮ.starProjection x)‖ ^ 2 ≤
            (1 - hS.eigenvalues hn k) * ‖Kᗮ.starProjection x‖ ^ 2 := by linarith
        _ ≤ (1 - hS.eigenvalues hn k) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
              (Kᗮ.norm_starProjection_apply_le x)) hc
  simpa only [Real.sq_sqrt hc] using
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm

/-- **Optimal coarse space** (Xu–Zikatanov): for a prescribed coarse dimension `nc < n`,
where `n` is the ambient dimension, the least squared two-level error norm is one minus
the `(nc + 1)`-st smallest eigenvalue of the symmetrized smoother. The span of the
eigenvectors corresponding to the `nc` smallest eigenvalues attains this value. -/
theorem isLeast_twoLevel_coarseSpace (T : V →L[𝕜] V) {nc : ℕ}
    (hn : finrank 𝕜 V = n) (hnc : nc < n) :
    IsLeast ((fun K : Submodule 𝕜 V ↦ ‖(1 - T) * (1 - K.starProjection)‖ ^ 2) ''
        {K | finrank 𝕜 K = nc})
        (1 - T.isSelfAdjoint_symmetrized.isSymmetric.eigenvalues hn ⟨n - 1 - nc, by omega⟩) ∧
      ‖(1 - T) * (1 - (Submodule.span 𝕜
        (T.isSelfAdjoint_symmetrized.isSymmetric.eigenvectorBasis hn ''
          {i | n - nc ≤ (i : ℕ)})).starProjection)‖ ^ 2 =
        1 - T.isSelfAdjoint_symmetrized.isSymmetric.eigenvalues hn ⟨n - 1 - nc, by omega⟩ := by
  let k : Fin n := ⟨n - 1 - nc, by omega⟩
  let b := T.isSelfAdjoint_symmetrized.isSymmetric.eigenvectorBasis hn
  have hdim : finrank 𝕜 (b.spanIndices (Set.Ioi k)) = nc := by
    rw [← Finset.coe_Ioi, b.finrank_spanIndices, Fin.card_Ioi]
    simp [k]
    omega
  have hopt := T.norm_twoLevel_sq_eq_one_sub_eigenvalue hn k
  have hset : Set.Ioi k = {i : Fin n | n - nc ≤ (i : ℕ)} := by
    ext i
    simp [k, Fin.lt_def]
    omega
  refine ⟨⟨⟨b.spanIndices (Set.Ioi k), hdim, hopt⟩, ?_⟩, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    apply T.one_sub_eigenvalue_le_norm_twoLevel_sq hn k K
    apply le_of_eq
    symm
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [hK, hn]
    simp [k]
    omega
  · rw [hset, b.spanIndices_eq_span] at hopt
    exact hopt

end ContinuousLinearMap
