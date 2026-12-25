/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Operator.TraceInner
public import TauCeti.Analysis.InnerProductSpace.Polar.Norm
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic

import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Singular values, norms and trace pairing of a function of the modulus behind the polar factor

Let `X : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces, with
canonical polar factor `U`, modulus `|X|`, singular values `σᵢ` and rank `r`. For a real function
`f`, the map `U f(|X|)` sends the `i`-th right singular vector `vᵢ` of `X` to `f(σᵢ) uᵢ`, where
`uᵢ` is the `i`-th left singular vector; the polar factor itself sends `vᵢ` to `uᵢ`. Since `U`
vanishes on `ker X`, the map `U f(|X|)` depends only on the values of `f` at the nonzero singular
values `σ₀, …, σ_{r-1}`, and the left singular vectors `u₀, …, u_{r-1}` are orthonormal. So

* `‖U f(|X|)‖_op = maxᵢ<r |f(σᵢ)|`,
* `‖U f(|X|)‖_F² = ∑ᵢ<r f(σᵢ)²`,
* `⟪U f(|X|), X⟫ = ∑ᵢ<r σᵢ f(σᵢ)` for the real trace pairing `LinearMap.traceInner`.

No hypothesis on `f` is needed for these, not even `f 0 = 0`. When `f 0 = 0`, the modulus of
`U f(|X|)` is `|f|(|X|)`, so the singular values of `U f(|X|)` are the values `|f(σᵢ)|`, sorted in
decreasing order. Odd polynomial iterations of Newton–Schulz type have the form `U p(|X|)` with
`p 0 = 0`, and their deviation from `U` is `U (p - 1)(|X|)`; these formulas turn their singular
values, their operator-norm and Frobenius errors, and their alignment with `X`, into finite
computations on the singular values of `X`.

## Main statements

* `LinearMap.polarFactor_rightSingularBasis`: `U vᵢ = uᵢ`.
* `LinearMap.polarFactor_eq_sum_rankOne`: `U = ∑ᵢ uᵢ ⊗ vᵢ`, the compact singular value
  decomposition of `X` with every nonzero singular value replaced by `1`.
* `LinearMap.polarFactor_comp_cfc_congr`: `U f(|X|)` only depends on `f` at the nonzero
  singular values of `X`.
* `LinearMap.opNorm_polarFactor_comp_cfc_le_iff`, `LinearMap.opNorm_polarFactor_comp_cfc`: the
  operator norm of `U f(|X|)` is the largest `|f(σᵢ)|` over the nonzero singular values.
* `LinearMap.sq_frobenius_polarFactor_comp_cfc`: `‖U f(|X|)‖_F² = ∑ᵢ<r f(σᵢ)²`.
* `LinearMap.singularValues_polarFactor_comp_cfc`: if `f 0 = 0`, the singular values of
  `U f(|X|)` are the values `|f(σᵢ)|`, sorted in decreasing order.
* `LinearMap.traceInner_polarFactor_comp_cfc`: `⟪U f(|X|), X⟫ = ∑ᵢ<r σᵢ f(σᵢ)`.
* `LinearMap.mul_nuclear_le_traceInner_polarFactor_comp_cfc`: if `κ ≤ f(σᵢ)` for `i < r`, then
  `κ ‖X‖₁ ≤ ⟪U f(|X|), X⟫`.
-/

public section

open Module TauCeti.UnitarilyInvariantSeminorm

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (X : E →ₗ[𝕜] F) (f : ℝ → ℝ)

/-- The polar factor sends each right singular vector `vᵢ` to the corresponding left singular
vector `uᵢ`; both sides vanish when `σᵢ = 0`. -/
@[simp]
theorem polarFactor_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    X.polarFactor (X.rightSingularBasis i) = X.leftSingularVector i := by
  by_cases hσ : X.singularValues i = 0
  · rw [X.polarFactor_apply_of_mem_ker ((X.apply_rightSingularBasis_eq_zero_iff).2 hσ),
      (X.leftSingularVector_eq_zero_iff).2 hσ]
  · exact (X.comp_operatorAbs_eq_iff_apply_rightSingularBasis _).1 X.polarFactor_comp_operatorAbs
      i hσ

/-- **The polar factor in singular vectors**: `U = ∑ᵢ uᵢ ⊗ vᵢ`, where `u ⊗ v` is the rank-one map
`x ↦ ⟪v, x⟫ u`. The terms with `σᵢ = 0` vanish, because then `uᵢ = 0`, so this is the compact
singular value decomposition `X = ∑ᵢ σᵢ uᵢ ⊗ vᵢ` (`LinearMap.eq_sum_singularValues_smul_rankOne`)
with every nonzero `σᵢ` replaced by `1`. -/
theorem polarFactor_eq_sum_rankOne :
    X.polarFactor = ∑ i : Fin (finrank 𝕜 E),
      (InnerProductSpace.rankOne 𝕜 (X.leftSingularVector i)
        (X.rightSingularBasis i)).toLinearMap := by
  refine X.rightSingularBasis.toBasis.ext fun j ↦ ?_
  simp [orthonormal_iff_ite.mp X.rightSingularBasis.orthonormal]

/-- `U f(|X|)` sends the right singular vector `vᵢ` to `f(σᵢ) uᵢ`. -/
theorem polarFactor_comp_cfc_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) (X.rightSingularBasis i) =
      (f (X.singularValues i) : 𝕜) • X.leftSingularVector i := by
  rw [comp_apply, X.isSymmetric_operatorAbs.cfc_apply_of_apply_eq_smul f
    (X.operatorAbs_rightSingularBasis i), map_smul, polarFactor_rightSingularBasis]

/-- Subtracting the polar factor from `U f(|X|)` subtracts one from the scalar function. -/
theorem polarFactor_comp_cfc_sub_polarFactor :
    X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f - X.polarFactor =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (fun t ↦ f t - 1) := by
  have h := X.isSymmetric_operatorAbs.cfc_add (f - 1) 1
  rw [sub_add_cancel, IsSymmetric.cfc_one, Pi.sub_def, Pi.one_def] at h
  rw [sub_eq_iff_eq_add, h, comp_add, Module.End.one_eq_id, comp_id]

/-- The error relative to the polar factor is `U (|X| - 1)`. Its Frobenius and operator
norms thus depend only on the deviations of the nonzero singular values from one. -/
theorem sub_polarFactor_eq_polarFactor_comp_cfc :
    X - X.polarFactor = X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (· - 1) := by
  simpa only [IsSymmetric.cfc_id', polarFactor_comp_operatorAbs] using
    X.polarFactor_comp_cfc_sub_polarFactor (fun t ↦ t)

/-- The map `U f(|X|)` only depends on the values of `f` at the nonzero singular values of `X`:
the polar factor vanishes on `ker X`, where `|X|` vanishes. -/
theorem polarFactor_comp_cfc_congr {f g : ℝ → ℝ}
    (h : ∀ i, X.singularValues i ≠ 0 → f (X.singularValues i) = g (X.singularValues i)) :
    X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc g := by
  refine X.rightSingularBasis.toBasis.ext fun i ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, polarFactor_comp_cfc_rightSingularBasis,
    polarFactor_comp_cfc_rightSingularBasis]
  by_cases hσ : X.singularValues i = 0
  · simp [(X.leftSingularVector_eq_zero_iff).2 hσ]
  · rw [h i hσ]

/-- `U f(|X|)` stretches a right singular vector of nonzero singular value `σᵢ` by `|f(σᵢ)|`. -/
theorem norm_polarFactor_comp_cfc_rightSingularBasis {i : Fin (finrank 𝕜 E)}
    (hi : X.singularValues i ≠ 0) :
    ‖(X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) (X.rightSingularBasis i)‖ =
      |f (X.singularValues i)| := by
  rw [polarFactor_comp_cfc_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
    X.norm_leftSingularVector hi, mul_one]

/-- **The singular values of `U f(|X|)`.** If `f 0 = 0`, they are the values `|f(σⱼ)|` for
`j < dim E`, sorted in decreasing order by `Tuple.sortDesc`; the singular values with index
`≥ dim E` vanish for every map. Without `f 0 = 0` this fails: for `X = 0` and `f = 1`, the map
`U f(|X|)` is `0`, while `|f(σ₀)| = 1`. -/
theorem singularValues_polarFactor_comp_cfc (hf : f 0 = 0) (i : Fin (finrank 𝕜 E)) :
    (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f).singularValues i =
      |f (X.singularValues
        (Tuple.sortDesc (fun j : Fin (finrank 𝕜 E) ↦ |f (X.singularValues j)|) i))| := by
  set d : Fin (finrank 𝕜 E) → ℝ := fun j ↦ |f (X.singularValues j)|
  -- The modulus `|f|(|X|)` of `U f(|X|)` is diagonal in the right singular basis of `X`.
  have hD : X.isSymmetric_operatorAbs.cfc (fun t ↦ |f t|) =
      Matrix.toLin X.rightSingularBasis.toBasis X.rightSingularBasis.toBasis
        (Matrix.diagonal fun j ↦ (d j : 𝕜)) := by
    refine X.rightSingularBasis.toBasis.ext fun j ↦ ?_
    rw [OrthonormalBasis.coe_toBasis, Matrix.toLin_diagonal_apply_self]
    simpa [d] using
      X.isSymmetric_operatorAbs.cfc_apply_of_apply_eq_smul _ (X.operatorAbs_rightSingularBasis j)
  rw [← singularValues_operatorAbs, X.operatorAbs_polarFactor_comp_cfc hf, hD,
    Matrix.singularValues_toLin_diagonal _ _ (Tuple.sortDesc d)
      (by simpa [d, Function.comp_def] using Tuple.antitone_sortDesc d)]
  simp [d]

/-- Replacing the value of `f` at `0` by `0` does not change `U f(|X|)`. -/
private theorem polarFactor_comp_cfc_eq_ite :
    X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f =
      X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc (fun t ↦ if t = 0 then 0 else f t) :=
  X.polarFactor_comp_cfc_congr fun _ hi ↦ by simp [hi]

/-- **Operator-norm bound.** If `|f(σ)| ≤ C` at every nonzero singular value `σ` of `X`, then
`‖U f(|X|) x‖ ≤ C ‖x‖`. -/
theorem norm_polarFactor_comp_cfc_apply_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, X.singularValues i ≠ 0 → |f (X.singularValues i)| ≤ C) (x : E) :
    ‖(X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) x‖ ≤ C * ‖x‖ := by
  rw [X.polarFactor_comp_cfc_eq_ite f, comp_apply]
  refine (X.norm_polarFactor_apply_le _).trans
    (X.isSymmetric_operatorAbs.norm_cfc_apply_le _ (fun μ hμ ↦ ?_) x)
  obtain ⟨i, rfl⟩ := X.exists_singularValues_eq_of_hasEigenvalue_operatorAbs hμ
  split_ifs with h0
  · simpa using hC
  · exact h i h0

/-- **The operator norm of `U f(|X|)`**: for `C ≥ 0`, `‖U f(|X|)‖ ≤ C` exactly when
`|f(σ)| ≤ C` at every nonzero singular value `σ` of `X`. -/
theorem opNorm_polarFactor_comp_cfc_le_iff {C : ℝ} (hC : 0 ≤ C) :
    opNorm 𝕜 E F (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) ≤ C ↔
      ∀ i, X.singularValues i ≠ 0 → |f (X.singularValues i)| ≤ C := by
  refine ⟨fun hle i hi ↦ ?_, fun h ↦ ?_⟩
  · have hiE : i < finrank 𝕜 E :=
      (X.singularValues_ne_zero_iff_lt_finrank_range.1 hi).trans_le X.finrank_range_le
    have hv := X.norm_polarFactor_comp_cfc_rightSingularBasis f (i := ⟨i, hiE⟩) hi
    rw [← hv]
    refine (norm_apply_le_opNorm_mul _ _).trans ?_
    rw [OrthonormalBasis.norm_eq_one, mul_one]
    exact hle
  · exact opNorm_le_bound _ hC (X.norm_polarFactor_comp_cfc_apply_le f hC h)

/-- **The operator norm of `U f(|X|)`** is the largest value of `|f(σᵢ)|` over the nonzero
singular values `σ₀, …, σ_{r-1}` of `X`, and `0` when `X = 0`. -/
theorem opNorm_polarFactor_comp_cfc :
    opNorm 𝕜 E F (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) =
      ⨆ i : Fin (finrank 𝕜 (range X)), |f (X.singularValues i)| := by
  have hσ (i : Fin (finrank 𝕜 (range X))) : X.singularValues i ≠ 0 :=
    X.singularValues_ne_zero_iff_lt_finrank_range.2 i.isLt
  refine le_antisymm ((X.opNorm_polarFactor_comp_cfc_le_iff f
    (Real.iSup_nonneg fun _ ↦ abs_nonneg _)).2 fun i hi ↦ ?_)
    (Real.iSup_le (fun i ↦ ?_) (apply_nonneg _ _))
  · exact le_ciSup (f := fun j : Fin (finrank 𝕜 (range X)) ↦ |f (X.singularValues j)|)
      (Finite.bddAbove_range _)
      (⟨i, X.singularValues_ne_zero_iff_lt_finrank_range.1 hi⟩ : Fin _)
  · exact (X.opNorm_polarFactor_comp_cfc_le_iff f (apply_nonneg _ _)).1 le_rfl i (hσ i)

/-- **The Frobenius seminorm of `U f(|X|)`**: `‖U f(|X|)‖_F² = ∑ᵢ<r f(σᵢ)²`, the sum over the
nonzero singular values `σ₀, …, σ_{r-1}` of `X`. -/
theorem sq_frobenius_polarFactor_comp_cfc :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E F
        (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) ^ 2 =
      ∑ i ∈ Finset.range (finrank 𝕜 (range X)), f (X.singularValues i) ^ 2 := by
  rw [X.polarFactor_comp_cfc_eq_ite f, sq_frobenius_apply X.rightSingularBasis]
  set g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else f t with hg
  have hterm (i : Fin (finrank 𝕜 E)) :
      ‖(X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc g) (X.rightSingularBasis i)‖ ^ 2 =
        g (X.singularValues i) ^ 2 := by
    by_cases hσ : X.singularValues i = 0
    · simp [polarFactor_comp_cfc_rightSingularBasis, hσ, hg]
    · rw [X.norm_polarFactor_comp_cfc_rightSingularBasis g hσ, sq_abs]
  simp_rw [hterm]
  rw [X.sum_fin_singularValues (fun t ↦ g t ^ 2) (by simp [hg]), Finsupp.sum,
    support_singularValues]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hσ : X.singularValues i ≠ 0 :=
    X.singularValues_ne_zero_iff_lt_finrank_range.2 (Finset.mem_range.1 hi)
  simp [hg, hσ]

open scoped InnerProductSpace in
/-- **The alignment of `U f(|X|)` with `X`**: the real trace pairing is
`⟪U f(|X|), X⟫ = ∑ᵢ<r σᵢ f(σᵢ)`, the sum over the nonzero singular values `σ₀, …, σ_{r-1}`
of `X`. -/
theorem traceInner_polarFactor_comp_cfc :
    traceInner (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) X =
      ∑ i ∈ Finset.range (finrank 𝕜 (range X)), X.singularValues i * f (X.singularValues i) := by
  have hterm (i : Fin (finrank 𝕜 E)) :
      RCLike.re ⟪(X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) (X.rightSingularBasis i),
        X (X.rightSingularBasis i)⟫_𝕜 = X.singularValues i * f (X.singularValues i) := by
    rw [polarFactor_comp_cfc_rightSingularBasis, X.apply_rightSingularBasis, inner_smul_left,
      inner_smul_right, RCLike.conj_ofReal]
    by_cases hσ : X.singularValues i = 0
    · simp [hσ]
    · rw [inner_self_eq_norm_sq_to_K, X.norm_leftSingularVector hσ]
      simp only [RCLike.ofReal_one, one_pow, mul_one, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      ring
  rw [traceInner_def, trace_adjoint_comp_eq_sum_inner X.rightSingularBasis, map_sum]
  simp_rw [hterm]
  rw [X.sum_fin_singularValues (fun t ↦ t * f t) (zero_mul _), Finsupp.sum,
    support_singularValues]

/-- **Lower bound for the alignment of `U f(|X|)` with `X`.** If `κ ≤ f(σ)` at every nonzero
singular value `σ` of `X`, then `κ ‖X‖₁ ≤ ⟪U f(|X|), X⟫`, where `‖X‖₁` is the nuclear
seminorm. -/
theorem mul_nuclear_le_traceInner_polarFactor_comp_cfc {κ : ℝ}
    (h : ∀ i, X.singularValues i ≠ 0 → κ ≤ f (X.singularValues i)) :
    κ * nuclear 𝕜 E F X ≤ traceInner (X.polarFactor ∘ₗ X.isSymmetric_operatorAbs.cfc f) X := by
  rw [traceInner_polarFactor_comp_cfc, nuclear_apply, Finsupp.sum, support_singularValues,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (h i (X.singularValues_ne_zero_iff_lt_finrank_range.2 (Finset.mem_range.1 hi)))
    (X.singularValues_nonneg i)

end LinearMap
