/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Topology.Order.DecreasingRearrangement.Basic
import TauCeti.Topology.Order.OrderClosed

/-!
# Eigen-expansions of compact positive operators

Let `T` be a bounded operator on an inner product space `E` over `𝕜 = ℝ` or `ℂ`. An
*eigen-expansion* of `T` is a nonincreasing sequence `λ : ℕ → ℝ` of nonnegative numbers tending to
`0` and a sequence `φ : ℕ → E`, orthonormal on the indices with `0 < λ j`, such that
`T x = ∑ⱼ λⱼ ⟪φⱼ, x⟫ φⱼ` for every `x`. At an index with `λ j = 0` nothing is required of `φ j`,
which may be `0`; so operators of finite rank, spaces of finite dimension and the zero operator are
included, and the kernel of `T` does not enter.

Every compact positive operator has an eigen-expansion, and on a Hilbert space these are the only
operators that have one. The
eigenvalues `λ j` are determined by `T`: they are its approximation numbers. Hence Ky Fan's maximum
principle takes the form `∑ᵢ ⟪T vᵢ, vᵢ⟫ ≤ λ₀ + ⋯ + λₖ₋₁` for orthonormal `v₀, …, vₖ₋₁`, with
equality for `vᵢ = φᵢ` if the first `k` eigenvalues are positive, and the trace norm of `T` is the
sum of the `λ j`.

The unordered analogue for a general compact operator is `TauCeti.IsSingularSystem`.

## Main definitions

* `ContinuousLinearMap.IsEigenExpansion T lam φ`: `(lam, φ)` is an eigen-expansion of `T`.

## Main results

* `ContinuousLinearMap.IsPositive.exists_isEigenExpansion`: a compact positive operator has
  an eigen-expansion, with its approximation numbers as eigenvalues.
* `ContinuousLinearMap.exists_isEigenExpansion_iff`: on a Hilbert space the operators with an
  eigen-expansion are the compact positive ones.
* `ContinuousLinearMap.IsEigenExpansion.eq_singularValue`: the eigenvalues of an eigen-expansion are
  the approximation numbers.
* `ContinuousLinearMap.IsEigenExpansion.sum_inner_le`,
  `ContinuousLinearMap.IsEigenExpansion.sum_inner_eq`: Ky Fan's maximum principle.
* `ContinuousLinearMap.IsEigenExpansion.nuclearENorm_eq_tsum`: the trace norm is the sum of the
  eigenvalues.

## References

* T. Hsing, R. Eubank, *Theoretical Foundations of Functional Data Analysis, with an Introduction
  to Linear Operators*, Wiley, 2015, Theorem 4.2.4, p. 98, and Theorem 4.2.7, p. 100.
-/

public section

open Filter Topology UniformSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An **eigen-expansion** `T x = ∑ⱼ λⱼ ⟪φⱼ, x⟫ φⱼ` of a bounded operator `T`, with nonincreasing
nonnegative eigenvalues `λⱼ` tending to `0` and vectors `φⱼ` that are orthonormal on the indices
with positive eigenvalue and unconstrained at the others. -/
structure IsEigenExpansion (T : E →L[𝕜] E) (lam : ℕ → ℝ) (φ : ℕ → E) : Prop where
  /-- The eigenvalues are nonincreasing. -/
  antitone : Antitone lam
  /-- The eigenvalues are nonnegative. -/
  nonneg : ∀ j, 0 ≤ lam j
  /-- The eigenvalues tend to `0`. -/
  tendsto : Tendsto lam atTop (𝓝 0)
  /-- The vectors at positive eigenvalues are orthonormal. -/
  orthonormal : Orthonormal 𝕜 fun j : {j // 0 < lam j} ↦ φ j
  /-- The expansion converges to `T x`. -/
  hasSum : ∀ x, HasSum (fun j ↦ (lam j : 𝕜) • ⟪φ j, x⟫_𝕜 • φ j) (T x)

/-- Over the real numbers the expansion is `T x = ∑ⱼ λⱼ ⟪x, φⱼ⟫ φⱼ`. -/
theorem IsEigenExpansion.hasSum_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {lam : ℕ → ℝ} {φ : ℕ → H} (he : IsEigenExpansion T lam φ) (x : H) :
    HasSum (fun j ↦ lam j • ⟪x, φ j⟫_ℝ • φ j) (T x) := by
  simpa only [real_inner_comm x, RCLike.ofReal_real_eq_id, id_eq] using he.hasSum x

/-- Over the real numbers an eigen-expansion may be given with the inner products `⟪x, φ j⟫`. -/
theorem isEigenExpansion_real_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {lam : ℕ → ℝ} {φ : ℕ → H} :
    IsEigenExpansion T lam φ ↔ Antitone lam ∧ (∀ j, 0 ≤ lam j) ∧ Tendsto lam atTop (𝓝 0) ∧
      (Orthonormal ℝ fun j : {j // 0 < lam j} ↦ φ j) ∧
      ∀ x, HasSum (fun j ↦ lam j • ⟪x, φ j⟫_ℝ • φ j) (T x) := by
  refine ⟨fun h ↦ ⟨h.antitone, h.nonneg, h.tendsto, h.orthonormal, h.hasSum_real⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun x ↦ ?_⟩⟩
  simpa only [real_inner_comm (φ _), RCLike.ofReal_real_eq_id, id_eq] using h5 x

/-- The zero operator has the eigenvalues `0`, with any vectors. -/
theorem isEigenExpansion_zero (φ : ℕ → E) : IsEigenExpansion (0 : E →L[𝕜] E) 0 φ where
  antitone := antitone_const
  nonneg _ := le_rfl
  tendsto := tendsto_const_nhds
  orthonormal := by
    have : IsEmpty {j : ℕ // 0 < (0 : ℕ → ℝ) j} := ⟨fun j ↦ lt_irrefl _ j.property⟩
    exact ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩
  hasSum x := by simp

namespace IsEigenExpansion

variable {T : E →L[𝕜] E} {lam : ℕ → ℝ} {φ : ℕ → E}

/-- Along any vector `y`, the coefficient of `T x` is `∑ⱼ λⱼ ⟪φⱼ, x⟫ ⟪y, φⱼ⟫`. -/
theorem hasSum_inner_apply (he : IsEigenExpansion T lam φ) (y x : E) :
    HasSum (fun j ↦ (lam j : 𝕜) * (⟪φ j, x⟫_𝕜 * ⟪y, φ j⟫_𝕜)) ⟪y, T x⟫_𝕜 := by
  simpa only [innerSL_apply_apply, inner_smul_right] using (he.hasSum x).mapL (innerSL 𝕜 y)

/-- A vector at a positive eigenvalue has norm one. -/
theorem norm_eq_one (he : IsEigenExpansion T lam φ) {k : ℕ} (hk : 0 < lam k) :
    ‖φ k‖ = 1 :=
  he.orthonormal.1 ⟨k, hk⟩

/-- Vectors at distinct indices with positive eigenvalues are orthogonal. -/
theorem inner_eq_zero (he : IsEigenExpansion T lam φ) {i j : ℕ}
    (hi : 0 < lam i) (hj : 0 < lam j) (hij : i ≠ j) : ⟪φ i, φ j⟫_𝕜 = 0 :=
  he.orthonormal.2 (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) fun h ↦ hij (congrArg Subtype.val h)

/-- `φ k` is an eigenvector with eigenvalue `λ k`, if `λ k` is positive. -/
theorem apply_eq_smul (he : IsEigenExpansion T lam φ) {k : ℕ} (hk : 0 < lam k) :
    T (φ k) = (lam k : 𝕜) • φ k := by
  refine (he.hasSum (φ k)).unique ?_
  convert hasSum_single k fun j hj ↦ ?_ using 1
  · rw [inner_self_eq_one_of_norm_eq_one (he.norm_eq_one hk), one_smul]
  · rcases (he.nonneg j).eq_or_lt with h0 | h0
    · simp [← h0]
    · simp [he.inner_eq_zero h0 hk hj]

/-- An operator with an eigen-expansion is positive. -/
theorem isPositive (he : IsEigenExpansion T lam φ) : T.IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h := (RCLike.hasSum_conj' 𝕜).2 (he.hasSum_inner_apply y x)
    simp only [map_mul, RCLike.conj_ofReal, inner_conj_symm] at h
    refine h.unique ?_
    simpa only [mul_comm ⟪x, φ _⟫_𝕜, coe_coe] using he.hasSum_inner_apply x y
  · rw [reApplyInnerSelf_apply, inner_re_symm]
    refine (RCLike.hasSum_re 𝕜 (he.hasSum_inner_apply x x)).nonneg fun j ↦ ?_
    rw [RCLike.re_ofReal_mul, inner_mul_symm_re_eq_norm]
    exact mul_nonneg (he.nonneg j) (norm_nonneg _)

/-- The diagonal entry of `T` at an eigenvector with positive eigenvalue is the eigenvalue. -/
theorem inner_apply_self (he : IsEigenExpansion T lam φ) {k : ℕ} (hk : 0 < lam k) :
    ⟪T (φ k), φ k⟫_𝕜 = lam k := by
  rw [he.apply_eq_smul hk, inner_smul_left, RCLike.conj_ofReal,
    inner_self_eq_one_of_norm_eq_one (he.norm_eq_one hk), mul_one]

/-- If the first `k` eigenvalues are positive, the first `k` vectors are orthonormal. -/
theorem orthonormal_fin (he : IsEigenExpansion T lam φ) {k : ℕ} (hk : ∀ j < k, 0 < lam j) :
    Orthonormal 𝕜 fun i : Fin k ↦ φ i :=
  he.orthonormal.comp (fun i : Fin k ↦ ⟨i, hk i i.isLt⟩) fun _ _ h ↦
    Fin.ext (congrArg Subtype.val h)

/-- **Equality in Ky Fan's maximum principle**: if the first `k` eigenvalues are positive, the
diagonal entries of `T` at the first `k` eigenvectors sum to `λ₀ + ⋯ + λₖ₋₁`. -/
theorem sum_inner_eq (he : IsEigenExpansion T lam φ) {k : ℕ} (hk : ∀ j < k, 0 < lam j) :
    ∑ i : Fin k, ⟪T (φ i), φ i⟫_𝕜 = ((∑ j ∈ Finset.range k, lam j : ℝ) : 𝕜) := by
  rw [← Fin.sum_univ_eq_sum_range, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ he.inner_apply_self (hk i i.isLt)

/-- The terms of an eigen-expansion are pairwise orthogonal. -/
private theorem pairwise_inner_eq_zero (he : IsEigenExpansion T lam φ) (x : E) :
    Pairwise fun i j ↦
      ⟪(lam i : 𝕜) • ⟪φ i, x⟫_𝕜 • φ i, (lam j : 𝕜) • ⟪φ j, x⟫_𝕜 • φ j⟫_𝕜 = 0 := fun i j hij ↦ by
  beta_reduce
  rcases (he.nonneg i).eq_or_lt with hi | hi
  · simp [← hi]
  rcases (he.nonneg j).eq_or_lt with hj | hj
  · simp [← hj]
  simp [inner_smul_left, inner_smul_right, he.inner_eq_zero hi hj hij]

/-- **The norm in an eigen-expansion**: `‖T x‖² = ∑ⱼ λⱼ² |⟪φⱼ, x⟫|²`. -/
theorem hasSum_norm_apply_sq (he : IsEigenExpansion T lam φ) (x : E) :
    HasSum (fun j ↦ lam j ^ 2 * ‖⟪φ j, x⟫_𝕜‖ ^ 2) (‖T x‖ ^ 2) := by
  convert TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (he.pairwise_inner_eq_zero x)
    (he.hasSum x) using 2 with j
  rcases (he.nonneg j).eq_or_lt with hj | hj
  · simp [← hj]
  · simp [norm_smul, he.norm_eq_one hj, mul_pow]

/-- On vectors orthogonal to the first `n` eigenvectors, `T` is bounded by `λ n`. -/
private theorem norm_apply_le (he : IsEigenExpansion T lam φ) {n : ℕ} {x : E}
    (hx : ∀ j < n, ⟪φ j, x⟫_𝕜 = 0) : ‖T x‖ ≤ lam n * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (he.nonneg n) (norm_nonneg x))
  refine hasSum_le_of_sum_le (he.hasSum_norm_apply_sq x) fun s ↦ ?_
  have hle (j : ℕ) : lam j ^ 2 * ‖⟪φ j, x⟫_𝕜‖ ^ 2 ≤
      lam n ^ 2 * if 0 < lam j then ‖⟪φ j, x⟫_𝕜‖ ^ 2 else 0 := by
    rcases (he.nonneg j).eq_or_lt with hj | hj
    · simp [← hj]
    simp only [hj, ↓reduceIte]
    rcases lt_or_ge j n with hjn | hjn
    · simp [hx j hjn]
    · have := he.antitone hjn
      gcongr
  calc ∑ j ∈ s, lam j ^ 2 * ‖⟪φ j, x⟫_𝕜‖ ^ 2
      ≤ ∑ j ∈ s, lam n ^ 2 * if 0 < lam j then ‖⟪φ j, x⟫_𝕜‖ ^ 2 else 0 :=
        Finset.sum_le_sum fun j _ ↦ hle j
    _ = lam n ^ 2 * ∑ j ∈ s.subtype fun j ↦ 0 < lam j, ‖⟪φ j, x⟫_𝕜‖ ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.sum_filter,
          Finset.sum_subtype_eq_sum_filter fun j ↦ ‖⟪φ j, x⟫_𝕜‖ ^ 2]
    _ ≤ (lam n * ‖x‖) ^ 2 := by
        rw [mul_pow]
        gcongr
        exact he.orthonormal.sum_inner_products_le x

/-- On the span of the first `n + 1` eigenvectors, `T` is bounded below by `λ n`. -/
private theorem mul_norm_le_norm_apply (he : IsEigenExpansion T lam φ) {n : ℕ}
    {x : E} (hx : x ∈ Submodule.span 𝕜 (Set.range fun i : Fin (n + 1) ↦ φ i)) :
    lam n * ‖x‖ ≤ ‖T x‖ := by
  rcases (he.nonneg n).eq_or_lt with h0 | hn
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  have hle (i : Fin (n + 1)) : lam n ≤ lam i := he.antitone (Nat.lt_succ_iff.1 i.isLt)
  have ho := he.orthonormal_fin (k := n + 1) fun j hj ↦
    hn.trans_le (he.antitone (Nat.lt_succ_iff.1 hj))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hx
  have hT : T (∑ i, c i • φ i) = ∑ i, (c i * lam i : 𝕜) • φ i := by
    simp only [map_sum, map_smul, he.apply_eq_smul (hn.trans_le (hle _)), smul_smul]
  have hnorm (d : Fin (n + 1) → 𝕜) : ‖∑ i, d i • φ i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
      fun i _ j _ hij ↦ by simp [inner_smul_left, inner_smul_right, ho.2 hij]]
    simp only [norm_smul, ho.1, mul_one]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hT, mul_pow, hnorm, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs, mul_comm]
  have := hle i
  gcongr

/-- **The eigenvalues are the approximation numbers.** In particular they are determined by the
operator. -/
theorem eq_singularValue (he : IsEigenExpansion T lam φ) (n : ℕ) :
    lam n = T.singularValue n := by
  classical
  refine le_antisymm ?_ ?_
  · rcases (he.nonneg n).eq_or_lt with h0 | h0
    · exact h0 ▸ NNReal.coe_nonneg _
    · exact T.le_singularValue_of_linearIndependent
        (he.orthonormal_fin fun j hj ↦ h0.trans_le (he.antitone (Nat.lt_succ_iff.1 hj))
          ).linearIndependent fun x hx ↦ he.mul_norm_le_norm_apply hx
  · set s := (Finset.range n).image φ
    have hV : Module.rank 𝕜 (Submodule.span 𝕜 (s : Set E)) ≤ n := (rank_span_finset_le s).trans
      (by exact_mod_cast Finset.card_image_le.trans (Finset.card_range n).le)
    refine (NNReal.coe_le_coe.2 (T.singularValue_le_nnnorm_comp_orthogonal hV)).trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (he.nonneg n) fun x ↦ ?_
    exact he.norm_apply_le fun j hj ↦ (Submodule.mem_orthogonal _ _).1 x.property _
      (Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image_of_mem φ (Finset.mem_range.2 hj))))

/-- The eigenvalues of two eigen-expansions of the same operator agree. -/
theorem eigenvalue_unique {lam' : ℕ → ℝ} {φ' : ℕ → E} (he : IsEigenExpansion T lam φ)
    (he' : IsEigenExpansion T lam' φ') : lam = lam' :=
  funext fun n ↦ (he.eq_singularValue n).trans (he'.eq_singularValue n).symm

/-- An operator on a Hilbert space with an eigen-expansion is compact. -/
theorem isCompactOperator [CompleteSpace E] (he : IsEigenExpansion T lam φ) :
    IsCompactOperator T := by
  rw [isCompactOperator_iff_tendsto_singularValue, ← NNReal.tendsto_coe, NNReal.coe_zero]
  exact he.tendsto.congr he.eq_singularValue

/-- **Ky Fan's maximum principle**: for an orthonormal family `v` of `k` vectors,
`∑ᵢ re ⟪T vᵢ, vᵢ⟫ ≤ λ₀ + ⋯ + λₖ₋₁`. -/
theorem sum_inner_le (he : IsEigenExpansion T lam φ) {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal 𝕜 v) :
    ∑ i, RCLike.re ⟪T (v i), v i⟫_𝕜 ≤ ∑ j ∈ Finset.range (Fintype.card ι), lam j := by
  calc ∑ i, RCLike.re ⟪T (v i), v i⟫_𝕜 = RCLike.re (∑ i, ⟪v i, T (v i)⟫_𝕜) := by
        simp only [map_sum, inner_re_symm]
    _ ≤ ‖∑ i, ⟪v i, T (v i)⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ T.kyFanGauge (Fintype.card ι) := T.norm_sum_inner_le_kyFanGauge hv hv
    _ = ∑ j ∈ Finset.range (Fintype.card ι), lam j := by
        simp only [kyFanGauge_def, NNReal.coe_sum, he.eq_singularValue]

/-- The trace norm of an operator with an eigen-expansion is the sum of its eigenvalues. -/
theorem nuclearENorm_eq_tsum (he : IsEigenExpansion T lam φ) :
    T.nuclearENorm = ∑' j, ENNReal.ofReal (lam j) := by
  simp only [nuclearENorm_def, he.eq_singularValue, ENNReal.ofReal_coe_nnreal]

end IsEigenExpansion

variable {T : E →L[𝕜] E}

/-- Existence of eigen-expansions on a Hilbert space, from an orthonormal basis of eigenvectors. -/
private theorem exists_isEigenExpansion_of_completeSpace [CompleteSpace E] (hpos : T.IsPositive)
    (hT : IsCompactOperator T) : ∃ lam φ, IsEigenExpansion T lam φ := by
  classical
  obtain ⟨s, b, nu, hbs, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hT hpos.isSymmetric
  set r : s → ℝ := fun i ↦ ‖T (b i)‖
  -- The eigenvalues are nonnegative, so they are the norms `r i = ‖T (b i)‖`.
  have hb (i : s) : T (b i) = (r i : 𝕜) • b i := by
    have h1 : T (b i) = nu i • b i := by
      rw [hbs]
      exact Module.End.mem_eigenspace_iff.1 (hev i).1
    have h2 : ⟪b i, T (b i)⟫_𝕜 = nu i := by
      rw [h1, inner_smul_right, inner_self_eq_one_of_norm_eq_one (b.orthonormal.1 i), mul_one]
    have h3 : (‖nu i‖ : 𝕜) = nu i := RCLike.norm_of_nonneg' (h2 ▸ hpos.inner_nonneg_right (b i))
    simp only [r, h1, norm_smul, b.orthonormal.1 i, mul_one, h3]
  have hr0 : Tendsto r cofinite (𝓝 0) := b.orthonormal.tendsto_norm_apply_cofinite hT
  -- List the basis vectors with positive eigenvalue in decreasing order, padded by `0`.
  let P : Set s := {i | 0 < r i}
  obtain ⟨c, hc, hanti⟩ := TauCeti.exists_antitone_enumeration (fun i : P ↦ r i)
    (fun i ↦ i.property) fun _ ↦
      (hr0.comp Subtype.val_injective.tendsto_cofinite).finite_setOf_le
  let lam : ℕ → ℝ := Sum.elim (fun i : P ↦ r i) (fun _ ↦ 0) ∘ c
  let φ : ℕ → E := Sum.elim (fun i : P ↦ b i) (fun _ ↦ 0) ∘ c
  have hleft (n : {n // 0 < lam n}) : ∃ i, c n = Sum.inl i := by
    cases h : c n with
    | inl i => exact ⟨i, rfl⟩
    | inr i => simpa [lam, h] using n.property
  choose g hg using hleft
  have hnonneg (n : ℕ) : 0 ≤ lam n := by cases h : c n <;> simp [lam, r, h]
  refine ⟨lam, φ, hanti, hnonneg, ?_, ?_, fun x ↦ ?_⟩
  · -- Above a positive level there are finitely many `r i`, hence finitely many terms of `lam`.
    rw [← Nat.cofinite_eq_atTop]
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (hnonneg n), fun a ha ↦ ?_⟩
    refine eventually_cofinite.2 (((((hr0.finite_setOf_le ha).preimage
      Subtype.val_injective.injOn).image Sum.inl).preimage c.injective.injOn).subset fun n hn ↦ ?_)
    have hn' : a ≤ lam n := not_lt.1 hn
    exact ⟨g ⟨n, ha.trans_le hn'⟩, by simpa [lam, hg ⟨n, ha.trans_le hn'⟩] using hn',
      (hg ⟨n, ha.trans_le hn'⟩).symm⟩
  · convert b.orthonormal.comp (fun n ↦ (g n : s)) (Subtype.val_injective.comp fun m n h ↦
      Subtype.ext (c.injective ((hg m).trans ((congrArg Sum.inl h).trans (hg n).symm)))) using 1
    ext1 n
    simp [φ, hg n]
  · have hsum : HasSum (fun i ↦ (r i : 𝕜) • ⟪b i, x⟫_𝕜 • b i) (T x) := by
      simpa only [b.repr_apply_apply] using T.hasSum_smul_repr_of_apply_eq_smul b _ hb x
    refine (TauCeti.hasSum_sumElim_zero_comp_subtype c.injective hc (fun i hi ↦ ?_) hsum).congr_fun
      fun n ↦ ?_
    · simp [((norm_nonneg _).eq_of_not_lt hi).symm, r]
    · cases h : c n <;> simp [lam, φ, h]

/-- **Existence of eigen-expansions.** A compact positive operator has an eigen-expansion whose
eigenvalues are its approximation numbers. The space need not be complete. -/
theorem IsPositive.exists_isEigenExpansion (hpos : T.IsPositive) (hT : IsCompactOperator T) :
    ∃ φ : ℕ → E, IsEigenExpansion T (fun j ↦ (T.singularValue j : ℝ)) φ := by
  suffices h : ∃ lam φ, IsEigenExpansion T lam φ by
    obtain ⟨lam, φ, h⟩ := h
    exact ⟨φ, (funext h.eq_singularValue : lam = _) ▸ h⟩
  have hcpt : IsCompactOperator T.completion := by
    rw [← fromCompletion_unique ((Completion.toComplL : E →L[𝕜] Completion E) ∘L T) T.completion
      fun e ↦ (T.completion_apply_coe e).symm]
    exact (hT.clm_comp (Completion.toComplL : E →L[𝕜] Completion E)).fromCompletion
  obtain ⟨lam, ψ, h⟩ := exists_isEigenExpansion_of_completeSpace hpos.completion hcpt
  -- The extension takes values in `E`, so its eigenvectors with positive eigenvalue lie in `E`.
  have hψ (j : ℕ) : ∃ y : E, 0 < lam j → (y : Completion E) = ψ j := by
    rcases (h.nonneg j).eq_or_lt with hj | hj
    · exact ⟨0, fun h0 ↦ (h0.ne hj).elim⟩
    obtain ⟨y, hy⟩ := hT.exists_coe_eq_completion_apply (ψ j)
    refine ⟨(lam j : 𝕜)⁻¹ • y, fun _ ↦ ?_⟩
    rw [Completion.coe_smul, hy, h.apply_eq_smul hj,
      inv_smul_smul₀ (RCLike.ofReal_ne_zero.2 hj.ne')]
  choose φ hφ using hψ
  refine ⟨lam, φ, h.antitone, h.nonneg, h.tendsto, ?_, fun x ↦ ?_⟩
  · rw [← (Completion.toComplₗᵢ : E →ₗᵢ[𝕜] Completion E).orthonormal_comp_iff]
    convert h.orthonormal using 1
    ext1 j
    exact hφ j j.property
  · have hx : HasSum (fun j ↦ (((lam j : 𝕜) • ⟪φ j, x⟫_𝕜 • φ j : E) : Completion E))
        (T x : Completion E) := by
      rw [← T.completion_apply_coe]
      convert h.hasSum x using 1
      ext1 j
      rcases (h.nonneg j).eq_or_lt with hj | hj
      · simp [← hj]
      · rw [← hφ j hj, Completion.inner_coe, Completion.coe_smul, Completion.coe_smul]
    exact (Topology.IsInducing.hasSum_iff (g := (Completion.toComplL : E →L[𝕜] Completion E))
      (Completion.isUniformInducing_coe E).isInducing _ _).1 hx

/-- On a Hilbert space, the operators with an eigen-expansion are the compact positive ones. -/
theorem exists_isEigenExpansion_iff [CompleteSpace E] :
    (∃ lam φ, IsEigenExpansion T lam φ) ↔ IsCompactOperator T ∧ T.IsPositive :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨h.isCompactOperator, h.isPositive⟩,
    fun ⟨hT, hpos⟩ ↦ ⟨_, hpos.exists_isEigenExpansion hT⟩⟩

end ContinuousLinearMap
