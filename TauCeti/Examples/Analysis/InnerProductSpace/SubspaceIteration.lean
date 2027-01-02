/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Examples.LinearAlgebra.Eigenspace.Dominant
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
import TauCeti.Analysis.InnerProductSpace.Projection.RankOne
import TauCeti.Analysis.InnerProductSpace.SubspaceIteration.Basic
import TauCeti.Analysis.InnerProductSpace.SubspaceIteration.Tangent
import TauCeti.Examples.Analysis.Normed.Operator.PowerIteration

/-!
# Checks and examples for subspace iteration

Worked cases and counterexamples for `Module.End.exists_projectionGap_map_pow_dominantSubspace_le`
(subspace iteration on a finite-dimensional complex inner product space):

* **The upper-triangular shear `[[2, 1], [0, 1]]` at level `2`** (`shearOp`): the dominant
  subspace is `U = ℂ ∙ e₀` and the subdominant subspace is `ℂ ∙ (e₀ - e₁)`. The starting line
  `W = ℂ ∙ e₁` has the same dimension as `U` and meets the subdominant line only in `0`. Its
  iterates are `W.map (shearOp ^ k) = ℂ ∙ ((2^k - 1) • e₀ + e₁)`, with exact projection gap
  `1 / √((2^k - 1)^2 + 1)` — equal to `1, 1/√2 ≈ 0.7071, 1/√10 ≈ 0.3162, 1/√50 ≈ 0.1414` for
  `k = 0, 1, 2, 3`. Every `r > 1/2` satisfies the ratio hypothesis, while `r = 1/2` does not.
* **Disjointness is needed** (`diag(2, 1)` at level `2`, `W = ℂ ∙ e₁`): `W` has the dimension of
  the dominant subspace `ℂ ∙ e₀`, but `W` equals the subdominant subspace, so `W.map (T ^ k) = W`
  and the projection gap stays `1` for every `k`.
* **`α > 0` is needed** (`0` on `ℂ` at level `0`, `W = ⊤`): the dominant subspace is `⊤`, the
  subdominant subspace is `⊥`, and every `r` satisfies the ratio condition vacuously, yet
  `W.map (0 ^ k) = ⊥` and the projection gap is `1` for every `k ≥ 1`.
* **Diagonal `3 × 3` operator** (`diag(3, 2, 1)` at level `2`): the dominant subspace is the plane
  `ℂ ∙ e₀ ⊔ ℂ ∙ e₁`, the subdominant subspace is `ℂ ∙ e₂`, the ratio condition holds exactly for
  `r > 1/2`, and disjointness from the subdominant subspace holds exactly when `e₂ ∉ W`. For every
  plane `W` with `e₂ ∉ W` and every `r ≥ 1/2`, the projection gap is `O(rᵏ)`.

## Main statements

* `TauCeti.Examples.SubspaceIteration.projectionGap_map_pow_shearOp`: the exact gap
  `1 / √((2^k - 1)^2 + 1)` for `shearOp` starting from `ℂ ∙ e₁`, together with its values at
  `k = 0, 1, 2, 3` and `exists_projectionGap_map_pow_shearOp_le`.
* `TauCeti.Examples.SubspaceIteration.projectionGap_map_pow_diagTwoOne_single_one` and
  `TauCeti.Examples.SubspaceIteration.not_exists_projectionGap_map_pow_diagTwoOne_le`: dropping
  disjointness leaves the gap equal to `1`.
* `TauCeti.Examples.SubspaceIteration.projectionGap_map_zero_pow_top` and
  `TauCeti.Examples.SubspaceIteration.not_exists_projectionGap_map_zero_pow_le`: dropping `α > 0`
  gives gap `1` for every `k ≥ 1`.
* `TauCeti.Examples.SubspaceIteration.exists_projectionGap_map_pow_diagThreeTwoOne_le`: subspace
  iteration for `diag(3, 2, 1)` at level `2`.
-/

public section

open Filter Module Module.End Topology
open scoped InnerProductSpace
open TauCeti.Examples.DominantSubspace

namespace TauCeti.Examples.SubspaceIteration

/-! ### The shear `[[2, 1], [0, 1]]` at level `2` -/

/-- For `shearOp` at level `2`, the ratio condition `‖μ‖ < r * 2` for subdominant eigenvalues
holds exactly when `1 / 2 < r`. -/
theorem forall_hasEigenvalue_lt_two_shearOp_iff (r : ℝ) :
    (∀ μ, shearOp.HasEigenvalue μ → ‖μ‖ < 2 → ‖μ‖ < r * 2) ↔ 1 / 2 < r := by
  simp only [hasEigenvalue_shearOp_iff]
  constructor
  · intro h
    have h1 := h 1 (.inr rfl) (by norm_num)
    norm_num at h1
    linarith
  · rintro hr μ (rfl | rfl) hlt
    · norm_num at hlt
    · norm_num
      linarith

/-- The line `ℂ ∙ e₁` is disjoint from the subdominant subspace `ℂ ∙ (e₀ - e₁)` of `shearOp` at
level `2`. -/
theorem disjoint_span_single_one_subdominantSubspace_shearOp_two :
    Disjoint (ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (shearOp.subdominantSubspace 2) := by
  rw [subdominantSubspace_shearOp_two, Submodule.disjoint_span_singleton' (by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp at h0)]
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
  simp at h0

/-- For `shearOp = [[2, 1], [0, 1]]`, `(shearOp ^ k) e₁ = (2^k - 1) • e₀ + e₁`. -/
theorem pow_shearOp_single_one (k : ℕ) :
    (shearOp ^ k) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      ((2 : ℂ) ^ k - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext i
    fin_cases i <;> simp [pow_succ']
    ring

/-- Starting from `W = ℂ ∙ e₁`, the `k`-th subspace iterate of `shearOp` has projection gap
`1 / √((2^k - 1)^2 + 1)` from the dominant subspace `ℂ ∙ e₀`. -/
theorem projectionGap_map_pow_shearOp (k : ℕ) :
    ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ k)).projectionGap
        (shearOp.dominantSubspace 2) =
      1 / √(((2 : ℝ) ^ k - 1) ^ 2 + 1) := by
  set e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  set e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  set v := ((2 : ℂ) ^ k - 1) • e₀ + e₁ with hv_def
  have hmap : (ℂ ∙ e₁).map (shearOp ^ k) = ℂ ∙ v := by
    rw [Submodule.map_span, Set.image_singleton, pow_shearOp_single_one]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrArg (· 0) h
  have hv : v ≠ 0 := fun h ↦ by simpa [v, e₀, e₁] using congrArg (· 1) h
  have he₁_orth : e₁ ∈ (ℂ ∙ e₀)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hproj : (ℂ ∙ e₀)ᗮ.starProjection v = e₁ := by
    rw [hv_def, map_add, map_smul, ((ℂ ∙ e₀)ᗮ.starProjection_apply_eq_zero_iff).2 (by
        rw [Submodule.orthogonal_orthogonal]
        exact Submodule.mem_span_singleton_self e₀),
      smul_zero, zero_add, Submodule.starProjection_eq_self_iff.2 he₁_orth]
  have hnorm_v : ‖v‖ = √(((2 : ℝ) ^ k - 1) ^ 2 + 1) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1
    have h0 : v 0 = (((2 : ℝ) ^ k - 1 : ℝ) : ℂ) := by simp [v, e₀, e₁]
    have h1 : v 1 = 1 := by simp [v, e₀, e₁]
    rw [h0, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_one, one_pow]
  have key : ∀ (A B : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      A = ℂ ∙ v → B = ℂ ∙ e₀ →
      A.projectionGap B = 1 / √(((2 : ℝ) ^ k - 1) ^ 2 + 1) := by
    rintro A B rfl rfl
    rw [Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
        (by rw [finrank_span_singleton hv, finrank_span_singleton he₀]),
      Submodule.directedProjectionGap_def, ContinuousLinearMap.comp_starProjection_singleton,
      TauCeti.norm_rankOneDivNormSq, hproj, hnorm_v]
    simp [e₁]
  exact key _ _ hmap dominantSubspace_shearOp_two

/-- At `k = 0`, the projection gap for `shearOp` from `ℂ ∙ e₁` to `ℂ ∙ e₀` is `1`. -/
theorem projectionGap_map_pow_shearOp_zero :
    ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 0)).projectionGap
        (shearOp.dominantSubspace 2) = 1 := by
  rw [projectionGap_map_pow_shearOp]
  norm_num

/-- At `k = 1`, the projection gap for `shearOp` from `ℂ ∙ e₁` to `ℂ ∙ e₀` is `1 / √2`. -/
theorem projectionGap_map_pow_shearOp_one :
    ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 1)).projectionGap
        (shearOp.dominantSubspace 2) = 1 / √2 := by
  rw [projectionGap_map_pow_shearOp]
  norm_num

private theorem abs_one_div_sqrt_sub_lt {n q ε : ℝ} (hε : 0 ≤ ε)
    (hlo : (q - ε) ^ 2 * n < 1) (hhi : 1 < (q + ε) ^ 2 * n) :
    |1 / √n - q| < ε := by
  have hn : 0 < n := by
    by_contra h
    have : (q + ε) ^ 2 * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 h)
    linarith
  have hpos : 0 < √n := Real.sqrt_pos.2 hn
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn.le
  have hqε : 0 < q + ε := by
    have hlt : (q - ε) ^ 2 < (q + ε) ^ 2 := by nlinarith
    have hqε0 : 0 < q * ε := by nlinarith
    nlinarith
  rw [abs_sub_lt_iff]
  refine ⟨?_, ?_⟩
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    have hlt : (1 : ℝ) ^ 2 < ((q + ε) * √n) ^ 2 := by rw [mul_pow, hsq]; linarith
    nlinarith [mul_pos hqε hpos]
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hpos]
    rcases le_or_gt (q - ε) 0 with hle | hgt
    · exact (mul_nonpos_of_nonpos_of_nonneg hle hpos.le).trans_lt one_pos
    · have hlt : ((q - ε) * √n) ^ 2 < (1 : ℝ) ^ 2 := by rw [mul_pow, hsq]; linarith
      nlinarith [mul_pos hgt hpos]

/-- At `k = 1`, the projection gap `1 / √2` rounds to `0.7071` to four decimals. -/
theorem abs_projectionGap_map_pow_shearOp_one_sub_lt :
    |((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 1)).projectionGap
        (shearOp.dominantSubspace 2) - 7071 / 10000| < 5 / 10 ^ 5 := by
  rw [projectionGap_map_pow_shearOp_one]
  exact abs_one_div_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- At `k = 2`, the projection gap for `shearOp` from `ℂ ∙ e₁` to `ℂ ∙ e₀` is `1 / √10`. -/
theorem projectionGap_map_pow_shearOp_two :
    ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 2)).projectionGap
        (shearOp.dominantSubspace 2) = 1 / √10 := by
  rw [projectionGap_map_pow_shearOp]
  norm_num

/-- At `k = 2`, the projection gap `1 / √10` rounds to `0.3162` to four decimals. -/
theorem abs_projectionGap_map_pow_shearOp_two_sub_lt :
    |((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 2)).projectionGap
        (shearOp.dominantSubspace 2) - 3162 / 10000| < 5 / 10 ^ 5 := by
  rw [projectionGap_map_pow_shearOp_two]
  exact abs_one_div_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- At `k = 3`, the projection gap for `shearOp` from `ℂ ∙ e₁` to `ℂ ∙ e₀` is `1 / √50`. -/
theorem projectionGap_map_pow_shearOp_three :
    ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 3)).projectionGap
        (shearOp.dominantSubspace 2) = 1 / √50 := by
  rw [projectionGap_map_pow_shearOp]
  norm_num

/-- At `k = 3`, the projection gap `1 / √50` rounds to `0.1414` to four decimals. -/
theorem abs_projectionGap_map_pow_shearOp_three_sub_lt :
    |((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ 3)).projectionGap
        (shearOp.dominantSubspace 2) - 1414 / 10000| < 5 / 10 ^ 5 := by
  rw [projectionGap_map_pow_shearOp_three]
  exact abs_one_div_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num)

/-- Subspace iteration for `shearOp` at level `2` and `W = ℂ ∙ e₁` has `O(rᵏ)` gap for every
`r ≥ 1 / 2`. For `r > 1 / 2` this is an instance of
`Module.End.exists_projectionGap_map_pow_dominantSubspace_le`. -/
theorem exists_projectionGap_map_pow_shearOp_le {r : ℝ} (hr : 1 / 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map (shearOp ^ k)).projectionGap
        (shearOp.dominantSubspace 2) ≤ C * r ^ k := by
  rcases hr.lt_or_eq with hrlt | rfl
  · have he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 :=
      fun h ↦ by simpa using congrArg (· 0) h
    have he₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ≠ 0 :=
      fun h ↦ by simpa using congrArg (· 1) h
    exact shearOp.exists_projectionGap_map_pow_dominantSubspace_le (α := 2) (r := r) (by norm_num)
      ((forall_hasEigenvalue_lt_two_shearOp_iff r).2 hrlt)
      (ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
      (by rw [dominantSubspace_shearOp_two, finrank_span_singleton he₁, finrank_span_singleton he₀])
      disjoint_span_single_one_subdominantSubspace_shearOp_two
  · refine ⟨2, by norm_num, fun k ↦ ?_⟩
    rw [projectionGap_map_pow_shearOp]
    rcases k with _ | k
    · norm_num
    · have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
      have hsq : (2 : ℝ) ^ k ≤ √(((2 : ℝ) ^ (k + 1) - 1) ^ 2 + 1) := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity)]
        have hsq' : ((2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ (k + 1) - 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpow 2
        linarith
      have hpos : 0 < √(((2 : ℝ) ^ (k + 1) - 1) ^ 2 + 1) := by positivity
      have hmul : 2 * (1 / 2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ k)⁻¹ := by
        rw [pow_succ', one_div, inv_pow]
        field_simp
      rw [div_le_iff₀ hpos, hmul, inv_mul_eq_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      linarith

/-! ### Disjointness is needed: `diag(2, 1)` starting at `ℂ ∙ e₁` -/

private theorem toEuclideanLin_diagonal_basisFun {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    ((Matrix.diagonal d).toEuclideanLin : End ℂ (EuclideanSpace ℂ (Fin n)))
        (EuclideanSpace.basisFun (Fin n) ℂ i) =
      d i • EuclideanSpace.basisFun (Fin n) ℂ i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (hasEigenvector_toLin_diagonal d i _).apply_eq_smul

private theorem dominantSubspace_toEuclideanLin_diagonal {n : ℕ} (d : Fin n → ℂ) (α : ℝ) :
    dominantSubspace ((Matrix.diagonal d).toEuclideanLin : End ℂ (EuclideanSpace ℂ (Fin n))) α =
      (EuclideanSpace.basisFun (Fin n) ℂ).spanIndices {i | α ≤ ‖d i‖} := by
  have hspan : Submodule.span ℂ (Set.range (EuclideanSpace.basisFun (Fin n) ℂ)) = ⊤ := by
    simpa [OrthonormalBasis.coe_toBasis] using (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq
  have heig (i : Fin n) : EuclideanSpace.basisFun (Fin n) ℂ i ∈
      maxGenEigenspace ((Matrix.diagonal d).toEuclideanLin : End ℂ (EuclideanSpace ℂ (Fin n)))
        (d i) :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (toEuclideanLin_diagonal_basisFun d i))
  rw [dominantSubspace_eq_span_image _ hspan heig α, OrthonormalBasis.spanIndices_eq_span]

private theorem subdominantSubspace_toEuclideanLin_diagonal {n : ℕ} (d : Fin n → ℂ) (α : ℝ) :
    subdominantSubspace ((Matrix.diagonal d).toEuclideanLin : End ℂ (EuclideanSpace ℂ (Fin n))) α =
      (EuclideanSpace.basisFun (Fin n) ℂ).spanIndices {i | ‖d i‖ < α} := by
  have hspan : Submodule.span ℂ (Set.range (EuclideanSpace.basisFun (Fin n) ℂ)) = ⊤ := by
    simpa [OrthonormalBasis.coe_toBasis] using (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq
  have heig (i : Fin n) : EuclideanSpace.basisFun (Fin n) ℂ i ∈
      maxGenEigenspace ((Matrix.diagonal d).toEuclideanLin : End ℂ (EuclideanSpace ℂ (Fin n)))
        (d i) :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 (toEuclideanLin_diagonal_basisFun d i))
  rw [subdominantSubspace_eq_span_image _ hspan heig α, OrthonormalBasis.spanIndices_eq_span]

private theorem not_exists_one_le_mul_pow {r : ℝ} (hr : r < 1) :
    ¬ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → 1 ≤ C * r ^ k := by
  rintro ⟨C, hC⟩
  rcases lt_or_ge (-1) r with hr1 | hr1
  · have hlim : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.2 ⟨hr1, hr⟩)).const_mul C
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim <| by
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact hC k hk
    norm_num at hle
  · have := mul_le_mul_of_nonpos_right (hC 1 le_rfl) (by linarith : r ≤ 0)
    nlinarith [hC 2 (by omega)]

/-- The dominant subspace of `diag(2, 1)` at level `2` is `ℂ ∙ e₀`. -/
theorem dominantSubspace_diagTwoOne_two :
    dominantSubspace ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 2))) 2 =
      ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  rw [dominantSubspace_toEuclideanLin_diagonal, OrthonormalBasis.spanIndices_eq_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_two,
    EuclideanSpace.basisFun_apply]
  norm_num [eq_comm]

/-- The subdominant subspace of `diag(2, 1)` at level `2` is `ℂ ∙ e₁`. -/
theorem subdominantSubspace_diagTwoOne_two :
    subdominantSubspace ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 2))) 2 =
      ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [subdominantSubspace_toEuclideanLin_diagonal, OrthonormalBasis.spanIndices_eq_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.exists_fin_two,
    EuclideanSpace.basisFun_apply]
  norm_num [eq_comm]

/-- The subdominant line `ℂ ∙ e₁` is fixed by every power of `diag(2, 1)`. -/
theorem map_pow_diagTwoOne_span_single_one (k : ℕ) :
    (ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map
        ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin ^ k) =
      ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [Submodule.map_span, Set.image_singleton,
    TauCeti.Examples.PowerIteration.pow_diagTwoOne_single_one]

/-- Starting `diag(2, 1)` at `W = ℂ ∙ e₁` (the subdominant subspace, of the same dimension as the
dominant subspace) keeps the projection gap equal to `1` for every `k`. -/
theorem projectionGap_map_pow_diagTwoOne_single_one (k : ℕ) :
    ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map
        ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin ^ k)).projectionGap
        (dominantSubspace ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin :
          End ℂ (EuclideanSpace ℂ (Fin 2))) 2) = 1 := by
  simp only [map_pow_diagTwoOne_span_single_one, dominantSubspace_diagTwoOne_two]
  simpa [pow_zero, Module.End.one_eq_id, Submodule.map_id, dominantSubspace_shearOp_two]
    using projectionGap_map_pow_shearOp_zero

/-- Without disjointness from the subdominant subspace, no signed geometric bound
`projectionGap ≤ C * r ^ k` holds for all `k` when `r < 1` (the conclusion of
`Module.End.exists_projectionGap_map_pow_dominantSubspace_le` fails for every `r < 1`). -/
theorem not_exists_projectionGap_map_pow_diagTwoOne_le {r : ℝ} (hr : r < 1) :
    ¬ ∃ C : ℝ, ∀ k : ℕ,
      ((ℂ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).map
          ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin ^ k)).projectionGap
          (dominantSubspace ((Matrix.diagonal ![(2 : ℂ), 1]).toEuclideanLin :
            End ℂ (EuclideanSpace ℂ (Fin 2))) 2) ≤ C * r ^ k := by
  rintro ⟨C, hC⟩
  exact not_exists_one_le_mul_pow hr ⟨C, fun k _ ↦ by
    simpa only [projectionGap_map_pow_diagTwoOne_single_one] using hC k⟩

/-! ### `α > 0` is needed: `T = 0` on `ℂ` at level `0` -/

/-- The dominant subspace of `0 : End ℂ ℂ` at level `0` is `⊤`. -/
@[simp]
theorem dominantSubspace_zero_zero : (0 : End ℂ ℂ).dominantSubspace 0 = ⊤ := by
  refine top_unique ?_
  have h0 : (0 : End ℂ ℂ).eigenspace 0 = ⊤ := by simp [eigenspace_zero]
  exact h0 ▸ eigenspace_le_maxGenEigenspace.trans
    ((0 : End ℂ ℂ).maxGenEigenspace_le_dominantSubspace (by norm_num))

/-- The subdominant subspace of `0 : End ℂ ℂ` at level `0` is `⊥`. -/
@[simp]
theorem subdominantSubspace_zero_zero : (0 : End ℂ ℂ).subdominantSubspace 0 = ⊥ :=
  le_antisymm (subdominantSubspace_le_iff.2 fun μ hμ ↦
    (not_lt_of_ge (norm_nonneg μ) hμ).elim) bot_le

/-- For `k ≥ 1`, `(⊤ : Submodule ℂ ℂ).map ((0 : End ℂ ℂ) ^ k) = ⊥`. -/
theorem map_zero_pow_top {k : ℕ} (hk : 1 ≤ k) :
    (⊤ : Submodule ℂ ℂ).map ((0 : End ℂ ℂ) ^ k) = ⊥ := by
  rw [zero_pow (by omega), Submodule.map_zero]

/-- For `T = 0` on `ℂ` at level `α = 0` and `W = ⊤`, the projection gap is `1` for every `k ≥ 1`. -/
theorem projectionGap_map_zero_pow_top {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : Submodule ℂ ℂ).map ((0 : End ℂ ℂ) ^ k)).projectionGap
        ((0 : End ℂ ℂ).dominantSubspace 0) = 1 := by
  have key : ∀ (A B : Submodule ℂ ℂ), A = ⊥ → B = ⊤ → A.projectionGap B = 1 := by
    rintro A B rfl rfl
    rw [Submodule.projectionGap_def, Submodule.starProjection_bot, Submodule.starProjection_top',
      zero_sub, norm_neg, norm_one]
  exact key _ _ (map_zero_pow_top hk) dominantSubspace_zero_zero

/-- At `α = 0`, `T = 0` on `ℂ` with `W = ⊤` satisfies every hypothesis of
`Module.End.exists_projectionGap_map_pow_dominantSubspace_le` except `0 < α` (for every `r`),
yet no signed geometric bound `projectionGap ≤ C * r ^ k` holds for all `k` when `r < 1`. -/
theorem not_exists_projectionGap_map_zero_pow_le {r : ℝ} (hr : r < 1) :
    (∀ μ, (0 : End ℂ ℂ).HasEigenvalue μ → ‖μ‖ < 0 → ‖μ‖ < r * 0) ∧
      ¬ ∃ C : ℝ, ∀ k : ℕ,
        ((⊤ : Submodule ℂ ℂ).map ((0 : End ℂ ℂ) ^ k)).projectionGap
          ((0 : End ℂ ℂ).dominantSubspace 0) ≤ C * r ^ k := by
  refine ⟨fun μ _ hμ ↦ (not_lt_of_ge (norm_nonneg μ) hμ).elim, fun ⟨C, hC⟩ ↦
    not_exists_one_le_mul_pow hr ⟨C, fun k hk ↦ by
      simpa only [projectionGap_map_zero_pow_top hk] using hC k⟩⟩

/-! ### Diagonal `3 × 3` example: `diag(3, 2, 1)` at level `2` -/

/-- The dominant subspace of `diag(3, 2, 1)` at level `2` is the plane `ℂ ∙ e₀ ⊔ ℂ ∙ e₁`. -/
theorem dominantSubspace_diagThreeTwoOne_two :
    dominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 2 =
      ℂ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℂ) ⊔
        ℂ ∙ EuclideanSpace.single (1 : Fin 3) (1 : ℂ) := by
  rw [dominantSubspace_toEuclideanLin_diagonal, OrthonormalBasis.spanIndices_eq_span,
    ← Submodule.span_union, Set.singleton_union]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    EuclideanSpace.basisFun_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · norm_num at hi
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩

/-- The subdominant subspace of `diag(3, 2, 1)` at level `2` is the line `ℂ ∙ e₂`. -/
theorem subdominantSubspace_diagThreeTwoOne_two :
    subdominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 2 =
      ℂ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
  rw [subdominantSubspace_toEuclideanLin_diagonal, OrthonormalBasis.spanIndices_eq_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    EuclideanSpace.basisFun_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    fin_cases i
    · norm_num at hi
    · norm_num at hi
    · rfl
  · rintro rfl
    exact ⟨2, by norm_num, rfl⟩

/-- The dominant subspace of `diag(3, 2, 1)` at level `2` has dimension `2`. -/
theorem finrank_dominantSubspace_diagThreeTwoOne_two :
    finrank ℂ (dominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 2) = 2 := by
  set T : End ℂ (EuclideanSpace ℂ (Fin 3)) := (Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin
  have hsum :=
    Submodule.finrank_add_eq_of_isCompl (T.isCompl_dominantSubspace_subdominantSubspace 2)
  have hsub : finrank ℂ (T.subdominantSubspace 2) = 1 := by
    rw [subdominantSubspace_diagThreeTwoOne_two,
      finrank_span_singleton fun h ↦ by simpa using congrArg (· 2) h]
  have htot : finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3 := by simp
  rw [hsub, htot] at hsum
  exact Nat.add_right_cancel hsum

/-- The orthogonal complement of the dominant subspace of `diag(3, 2, 1)` at level `2` is its
subdominant subspace `ℂ ∙ e₂`. -/
theorem orthogonal_dominantSubspace_diagThreeTwoOne_two :
    (dominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 2)ᗮ =
      subdominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 2 := by
  rw [dominantSubspace_toEuclideanLin_diagonal, subdominantSubspace_toEuclideanLin_diagonal,
    OrthonormalBasis.orthogonal_spanIndices]
  congr 1
  ext i
  simp

/-- For `T = diag(3, 2, 1)` at level `2`, the ratio condition `‖μ‖ < r * 2` for subdominant
eigenvalues holds exactly when `1 / 2 < r`. -/
theorem forall_hasEigenvalue_lt_two_diagThreeTwoOne_iff (r : ℝ) :
    (∀ μ, HasEigenvalue ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) μ →
      ‖μ‖ < 2 → ‖μ‖ < r * 2) ↔ 1 / 2 < r := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, hasEigenvalue_toLin_diagonal_iff]
  constructor
  · intro h
    have h1 := h 1 ⟨2, rfl⟩ (by norm_num)
    norm_num at h1
    linarith
  · rintro hr μ ⟨i, rfl⟩ hlt
    fin_cases i
    · norm_num at hlt
    · norm_num at hlt
    · norm_num
      linarith

/-- A subspace `W` of `ℂ³` is disjoint from the subdominant subspace of `diag(3, 2, 1)` at level
`2` if and only if `e₂ ∉ W` (equivalently, `W` contains no nonzero multiple of `e₂`). -/
theorem disjoint_subdominantSubspace_diagThreeTwoOne_two_iff
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) :
    Disjoint W (subdominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
        End ℂ (EuclideanSpace ℂ (Fin 3))) 2) ↔
      EuclideanSpace.single (2 : Fin 3) (1 : ℂ) ∉ W := by
  rw [subdominantSubspace_diagThreeTwoOne_two,
    Submodule.disjoint_span_singleton' fun h ↦ by simpa using congrArg (· 2) h]

/-- Subspace iteration for `diag(3, 2, 1)` on `ℂ³` at level `2` gives an `O(rᵏ)` projection gap
to the dominant plane for every plane `W` with `e₂ ∉ W` and every `r ≥ 1 / 2`. For `r > 1 / 2`
this is an instance of `Module.End.exists_projectionGap_map_pow_dominantSubspace_le`. -/
theorem exists_projectionGap_map_pow_diagThreeTwoOne_le {r : ℝ} (hr : 1 / 2 ≤ r)
    {W : Submodule ℂ (EuclideanSpace ℂ (Fin 3))} (hdim : finrank ℂ W = 2)
    (hW : EuclideanSpace.single (2 : Fin 3) (1 : ℂ) ∉ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (W.map ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin ^ k)).projectionGap
          (dominantSubspace ((Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin :
            End ℂ (EuclideanSpace ℂ (Fin 3))) 2) ≤ C * r ^ k := by
  set T : End ℂ (EuclideanSpace ℂ (Fin 3)) :=
    (Matrix.diagonal ![(3 : ℂ), 2, 1]).toEuclideanLin with hT
  have hdisj : Disjoint W (T.subdominantSubspace 2) :=
    (disjoint_subdominantSubspace_diagThreeTwoOne_two_iff W).2 hW
  rcases hr.lt_or_eq with hrlt | rfl
  · exact T.exists_projectionGap_map_pow_dominantSubspace_le (α := 2) (r := r) (by norm_num)
      ((forall_hasEigenvalue_lt_two_diagThreeTwoOne_iff r).2 hrlt) W
      (hdim.trans finrank_dominantSubspace_diagThreeTwoOne_two.symm) hdisj
  · set U := T.dominantSubspace 2
    have hs_lt : W.directedProjectionGap U < 1 :=
      (Submodule.directedProjectionGap_lt_one_iff W U).2
        (orthogonal_dominantSubspace_diagThreeTwoOne_two ▸ hdisj)
    have hs0 : 0 ≤ W.directedProjectionGap U := W.directedProjectionGap_nonneg U
    have hden : 0 < √(1 - W.directedProjectionGap U ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      ext i
      have hi := congrArg (· i) (LinearMap.mem_ker.1 hx)
      fin_cases i <;> simpa [hT, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using hi
    refine ⟨W.directedProjectionGap U / √(1 - W.directedProjectionGap U ^ 2), by positivity,
      fun k ↦ ?_⟩
    have hdimk : finrank ℂ (W.map (T ^ k)) = finrank ℂ U := by
      have hinjk : Function.Injective (T ^ k) := fun a b hab ↦
        hTinj.iterate k (by simpa only [pow_apply_eq_iterate] using hab)
      rw [← (W.equivMapOfInjective (T ^ k) hinjk).finrank_eq, hdim,
        finrank_dominantSubspace_diagThreeTwoOne_two]
    rw [Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _ hdimk]
    have htan := T.directedProjectionGap_map_pow_mul_sqrt_le (EuclideanSpace.basisFun (Fin 3) ℂ)
      (toEuclideanLin_diagonal_basisFun ![(3 : ℂ), 2, 1]) (α := 2) (ρ := 1 / 2) (fun i hi ↦ by
        fin_cases i
        · norm_num at hi
        · norm_num at hi
        · norm_num) W k
    dsimp only at htan
    have hsq1 : √(1 - (W.map (T ^ k)).directedProjectionGap U ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ((W.map (T ^ k)).directedProjectionGap U)])
    have hmul := htan.trans (mul_le_of_le_one_right (by positivity) hsq1)
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    linarith

end TauCeti.Examples.SubspaceIteration
