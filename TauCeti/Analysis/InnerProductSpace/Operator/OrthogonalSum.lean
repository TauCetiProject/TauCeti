/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Range

/-!
# Sums of operators with orthogonal ranges

Pythagoras bounds the norm of a finite sum of operators with pairwise orthogonal ranges
by the square root of the sum of their squared operator norms. In particular, a sum of
`N` such operators of norm at most `C` has norm at most `√N * C`. Dually, an operator that
preserves each subspace of an orthogonal family with dense algebraic sum is bounded by any
nonnegative common bound on its blocks (`ContinuousLinearMap.opNorm_le_of_orthogonalFamily`),
and its operator norm is the supremum of the norms of its blocks
(`ContinuousLinearMap.opNorm_eq_iSup_restrict_of_orthogonalFamily`).

These estimates apply to the orthogonal-range pieces in projection averaging arguments.
Neither the source nor the target needs to be complete.

On a Hilbert space, star-orthogonal operators `S ⋆⟂ T` have orthogonal ranges
(`IsStarOrtho.inner_apply_apply_eq_zero`). For pairwise star-orthogonal
star projections `Pᵢ` this gives Bessel's inequality `∑ᵢ ‖Pᵢ x‖² ≤ ‖x‖²`
(`ContinuousLinearMap.sum_norm_apply_sq_le_of_isStarProjection`). Hence a combination
`∑ᵢ cᵢ • Pᵢ` with `‖cᵢ‖ ≤ M` has norm at most `M`
(`ContinuousLinearMap.norm_sum_smul_le_of_isStarProjection`, with the extended-norm form
`ContinuousLinearMap.eNorm_sum_smul_le_of_isStarProjection`), over either scalar field, and the
series `∑ᵢ Pᵢ x` converges unconditionally for an arbitrary index type
(`ContinuousLinearMap.summable_apply_of_isStarProjection`). The combination acts as
multiplication by `cᵢ` on the range of each `Pᵢ` and vanishes on the orthogonal complement of
their sum; with unimodular coefficients it is a partial isometry. The rank-one projections onto
the vectors of an orthonormal family are pairwise star-orthogonal
(`Orthonormal.pairwise_isStarOrtho_rankOne`).

For pairwise orthogonal projections `Pᵢ` on `H` and `Qⱼ` on `K`, compressing an operator
`X : K → H` to `(∑_{k ∈ s} Pₖ) X (∑_{l ∈ t} Qₗ)` before taking its blocks `Pᵢ · Qⱼ` over larger
index sets `u ⊇ s` and `v ⊇ t` keeps exactly the blocks of `X` over `s` and `t`
(`ContinuousLinearMap.sum_sum_smul_comp_sum_comp_comp_sum_comp`). Applying the weights `wᵢⱼ` and
then `vᵢⱼ` to the blocks applies `vᵢⱼ wᵢⱼ`
(`ContinuousLinearMap.sum_sum_smul_comp_sum_sum_smul_comp_comp_comp`), since `Pᵢ Pₖ = 0` for
`i ≠ k`.
-/

public section

open scoped Function InnerProductSpace NNReal StarRing

namespace ContinuousLinearMap

variable {𝕜 E F ι : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The norm of a sum of operators with orthogonal ranges is bounded by the square root
of the sum of their squared norms. Only indices in `s` need have orthogonal ranges. -/
theorem norm_sum_le_sqrt_sum_norm_sq_of_orthogonal (T : ι → E →L[𝕜] F) (s : Finset ι)
    (hT : (s : Set ι).Pairwise fun i j ↦ ∀ x y, ⟪T i x, T j y⟫_𝕜 = 0) :
    ‖∑ i ∈ s, T i‖ ≤ Real.sqrt (∑ i ∈ s, ‖T i‖ ^ 2) := by
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖∑ i ∈ s, T i x‖ ^ 2 ≤ (∑ i ∈ s, ‖T i‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (fun i hi j hj hij ↦ hT hi hj hij x x), Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((T i).le_opNorm x) 2
  have hs : 0 ≤ ∑ i ∈ s, ‖T i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sum_apply]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  simpa [mul_pow, Real.sq_sqrt hs] using hsq

/-- A sum of `N` operators with pairwise orthogonal ranges and norms at most `C` has
norm at most `√N * C`, including the empty sum. -/
theorem norm_sum_le_sqrt_card_mul_of_orthogonal (T : ι → E →L[𝕜] F) (s : Finset ι)
    (hT : (s : Set ι).Pairwise fun i j ↦ ∀ x y, ⟪T i x, T j y⟫_𝕜 = 0)
    {C : ℝ} (hbound : ∀ i ∈ s, ‖T i‖ ≤ C) :
    ‖∑ i ∈ s, T i‖ ≤ Real.sqrt s.card * C := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hC : 0 ≤ C := (norm_nonneg (T i)).trans (hbound i hi)
  refine (norm_sum_le_sqrt_sum_norm_sq_of_orthogonal T s hT).trans ?_
  have hsum : ∑ i ∈ s, ‖T i‖ ^ 2 ≤ (s.card : ℝ) * C ^ 2 := by
    simpa using Finset.sum_le_sum (s := s) fun i hi ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound i hi) 2
  calc Real.sqrt (∑ i ∈ s, ‖T i‖ ^ 2)
      ≤ Real.sqrt ((s.card : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt s.card * C := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC]

section InvariantDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Operators preserving an orthogonal decomposition.** Let `W i` be an orthogonal family of
subspaces of `H` with dense algebraic sum, each invariant under `T`, and let `0 ≤ M`. If
`‖T v‖ ≤ M * ‖v‖` for every vector `v` of every `W i`, then `‖T‖ ≤ M`: a block-diagonal operator is
bounded by any nonnegative common bound on its blocks. The family may be infinite, as for the
coordinate lines of `ℓ²`, and `H` need not be complete. -/
theorem opNorm_le_of_orthogonalFamily {W : ι → Submodule 𝕜 H}
    (hW : OrthogonalFamily 𝕜 (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ)
    (hdense : (⨆ i, W i).topologicalClosure = ⊤)
    {T : H →L[𝕜] H} (hT : ∀ i, ∀ v ∈ W i, T v ∈ W i) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i, ∀ v ∈ W i, ‖T v‖ ≤ M * ‖v‖) : ‖T‖ ≤ M := by
  refine T.opNorm_le_of_denseRange
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hdense).denseRange_subtypeVal hM ?_
  rintro ⟨x, hx⟩
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W x).1 hs
  have hT' := hW.norm_sum (fun i ↦ (⟨T (μ i), hT i _ (μ i).property⟩ : W i)) s
  have hx' := hW.norm_sum μ s
  simp only [Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply] at hT' hx'
  have hsq : ‖T (∑ i ∈ s, (μ i : H))‖ ^ 2 ≤ (M * ‖∑ i ∈ s, (μ i : H)‖) ^ 2 := by
    rw [map_sum, hT', mul_pow, hx', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hbound i _ (μ i).property) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **The norm of a block-diagonal operator.** If an operator `T` maps each subspace `U i` of an
orthogonal family with dense algebraic sum in `H` into itself, then its operator norm is the
supremum of the operator norms of its restrictions to the blocks. The family may be infinite; over
an empty family `H = 0`, and both sides vanish. -/
theorem opNorm_eq_iSup_restrict_of_orthogonalFamily (T : H →L[𝕜] H) {U : ι → Submodule 𝕜 H}
    (hU : OrthogonalFamily 𝕜 (fun i ↦ U i) fun i ↦ (U i).subtypeₗᵢ)
    (hdense : (⨆ i, U i).topologicalClosure = ⊤) (hT : ∀ i, ∀ v ∈ U i, T v ∈ U i) :
    ‖T‖ = ⨆ i, ‖T.restrict (hT i)‖ := by
  have hres (i : ι) : ‖T.restrict (hT i)‖ ≤ ‖T‖ :=
    opNorm_le_bound _ (norm_nonneg T) fun v ↦ by simpa using T.le_opNorm v
  refine le_antisymm (opNorm_le_of_orthogonalFamily hU hdense hT
    (Real.iSup_nonneg fun _ ↦ norm_nonneg _) fun i v hv ↦ ?_) (Real.iSup_le hres (norm_nonneg T))
  calc ‖T v‖ = ‖T.restrict (hT i) ⟨v, hv⟩‖ := by
        rw [← Submodule.norm_coe, ContinuousLinearMap.coe_restrict_apply]
    _ ≤ ‖T.restrict (hT i)‖ * ‖v‖ := le_opNorm _ _
    _ ≤ (⨆ i, ‖T.restrict (hT i)‖) * ‖v‖ := by
      gcongr
      exact le_ciSup (f := fun i ↦ ‖T.restrict (hT i)‖) ⟨‖T‖, Set.forall_mem_range.2 hres⟩ i

end InvariantDecomposition

section StarProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Star-orthogonal operators on a Hilbert space have orthogonal ranges: if `S ⋆⟂ T`, then
`⟪S x, T y⟫ = 0`. -/
theorem _root_.IsStarOrtho.inner_apply_apply_eq_zero {S T : H →L[𝕜] H} (h : S ⋆⟂ T) (x y : H) :
    ⟪S x, T y⟫_𝕜 = 0 := by
  have h0 : (star S) (T y) = 0 := by simpa using congr($(h.symm.star_mul_eq_zero) y)
  rw [← adjoint_inner_right, ← star_eq_adjoint, h0, inner_zero_right]

/-- **Bessel's inequality for orthogonal projections.** If the `P i`, `i ∈ s`, are pairwise
star-orthogonal star projections, then `∑ i ∈ s, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem sum_norm_apply_sq_le_of_isStarProjection {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (x : H) : ∑ i ∈ s, ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
    (v := fun i ↦ P i x) fun i hi j hj hij ↦
      (hPo hi hj hij).inner_apply_apply_eq_zero x x, ← sum_apply]
  have hle := (le_opNorm (∑ i ∈ s, P i) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (IsStarProjection.sum hP hPo).norm_le)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Combinations of orthogonal projections.** If the `P i`, `i ∈ s`, are pairwise
star-orthogonal star projections on a Hilbert space and every coefficient satisfies
`‖c i‖ ≤ M`, then `‖∑ i ∈ s, c i • P i‖ ≤ M`. -/
theorem norm_sum_smul_le_of_isStarProjection {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    {c : ι → 𝕜} {M : ℝ} (hM : 0 ≤ M) (hc : ∀ i ∈ s, ‖c i‖ ≤ M) :
    ‖∑ i ∈ s, c i • P i‖ ≤ M := by
  refine opNorm_le_bound _ hM fun x ↦ ?_
  have horth : (s : Set ι).Pairwise fun i j ↦ ⟪(c i • P i) x, (c j • P j) x⟫_𝕜 = 0 :=
    fun i hi j hj hij ↦ by
      simp [inner_smul_left, inner_smul_right,
        (hPo hi hj hij).inner_apply_apply_eq_zero]
  have hsq : ‖(∑ i ∈ s, c i • P i) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [sum_apply, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero horth, mul_pow]
    calc ∑ i ∈ s, ‖(c i • P i) x‖ ^ 2 ≤ ∑ i ∈ s, M ^ 2 * ‖P i x‖ ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [smul_apply, norm_smul, mul_pow]
            gcongr
            exact hc i hi
      _ ≤ M ^ 2 * ‖x‖ ^ 2 := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_norm_apply_sq_le_of_isStarProjection hP hPo x
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The extended-norm form of `ContinuousLinearMap.norm_sum_smul_le_of_isStarProjection`: a
combination `∑ i ∈ s, c i • P i` of pairwise star-orthogonal star projections with `‖c i‖ ≤ M`
satisfies `‖∑ i ∈ s, c i • P i‖ₑ ≤ M`. -/
theorem eNorm_sum_smul_le_of_isStarProjection {s : Finset ι} {P : ι → H →L[𝕜] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    {c : ι → 𝕜} {M : ℝ≥0} (hc : ∀ i ∈ s, ‖c i‖ ≤ M) : ‖∑ i ∈ s, c i • P i‖ₑ ≤ M := by
  rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
  exact norm_sum_smul_le_of_isStarProjection hP hPo M.coe_nonneg hc

/-- **Orthogonal projections are summable.** If the `P i` are pairwise star-orthogonal star
projections on a Hilbert space, then for every `x` the series `∑ i, P i x` converges
unconditionally. No countability of the index type is needed. -/
theorem summable_apply_of_isStarProjection {P : ι → H →L[𝕜] H}
    (hP : ∀ i, IsStarProjection (P i)) (hPo : Pairwise ((· ⋆⟂ ·) on P)) (x : H) :
    Summable fun i ↦ P i x :=
  (TauCeti.summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero (𝕜 := 𝕜)
    fun _ _ hij ↦ (hPo hij).inner_apply_apply_eq_zero x x).2 <|
      summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦
        sum_norm_apply_sq_le_of_isStarProjection (fun i _ ↦ hP i) (hPo.set_pairwise s) x

/-- **Blocks of a compression.** Let the `P i`, `i ∈ u`, and the `Q j`, `j ∈ v`, be pairwise
star-orthogonal star projections, and let `s ⊆ u` and `t ⊆ v`. Compressing `X` by `∑_{k ∈ s} Pₖ`
and `∑_{l ∈ t} Qₗ` before taking its weighted blocks over `u` and `v` gives the weighted blocks of
`X` over `s` and `t`. -/
theorem sum_sum_smul_comp_sum_comp_comp_sum_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {ι' : Type*} {P : ι → H →L[𝕜] H}
    {Q : ι' → K →L[𝕜] K} {s u : Finset ι} {t v : Finset ι'} (hsu : s ⊆ u) (htv : t ⊆ v)
    (hP : ∀ i ∈ u, IsStarProjection (P i)) (hPo : (u : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j ∈ v, IsStarProjection (Q j)) (hQo : (v : Set ι').Pairwise ((· ⋆⟂ ·) on Q))
    (g : ι → ι' → 𝕜) (X : K →L[𝕜] H) :
    ∑ i ∈ u, ∑ j ∈ v, g i j • P i ∘L ((∑ k ∈ s, P k) ∘L X ∘L ∑ l ∈ t, Q l) ∘L Q j =
      ∑ i ∈ s, ∑ j ∈ t, g i j • P i ∘L X ∘L Q j := by
  classical
  have hPs : ∑ k ∈ s, P k = ∑ k ∈ u, (if k ∈ s then (1 : 𝕜) else 0) • P k := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsu]
  have hQt : ∑ l ∈ t, Q l = ∑ l ∈ v, (if l ∈ t then (1 : 𝕜) else 0) • Q l := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 htv]
  have hl (i : ι) (hi : i ∈ u) : P i ∘L ∑ k ∈ s, P k = (if i ∈ s then (1 : 𝕜) else 0) • P i := by
    rw [hPs, ← mul_def]
    exact TauCeti.mul_sum_smul_eq_smul_of_pairwise_mul_eq_zero
      (fun k hk l hl hkl ↦ (hPo hk hl hkl).mul_eq_zero' (hP l hl).isSelfAdjoint)
      (hP i hi).isIdempotentElem _ hi
  have hr (j : ι') (hj : j ∈ v) :
      (∑ l ∈ t, Q l) ∘L Q j = (if j ∈ t then (1 : 𝕜) else 0) • Q j := by
    rw [hQt, ← mul_def]
    exact TauCeti.sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero
      (fun k hk l hl hkl ↦ (hQo hk hl hkl).mul_eq_zero' (hQ l hl).isSelfAdjoint)
      (hQ j hj).isIdempotentElem _ hj
  have hassoc (i : ι) (j : ι') : P i ∘L ((∑ k ∈ s, P k) ∘L X ∘L ∑ l ∈ t, Q l) ∘L Q j =
      (P i ∘L ∑ k ∈ s, P k) ∘L X ∘L ((∑ l ∈ t, Q l) ∘L Q j) := by
    simp only [comp_assoc]
  calc _ = ∑ i ∈ u, if i ∈ s then
        ∑ j ∈ v, (if j ∈ t then g i j • P i ∘L X ∘L Q j else 0) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        split_ifs with his
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hassoc, hl i hi, hr j hj]
          split_ifs <;> simp_all
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [hassoc, hl i hi]
          simp [his]
    _ = _ := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hsu]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 htv]

/-- **Composition of block Schur multipliers.** Let the `P i`, `i ∈ s`, and the `Q j`, `j ∈ t`, be
pairwise star-orthogonal star projections. Applying the weights `wᵢⱼ` and then the weights `vᵢⱼ`
to the blocks `Pᵢ A Qⱼ` applies the weights `vᵢⱼ wᵢⱼ`. -/
theorem sum_sum_smul_comp_sum_sum_smul_comp_comp_comp {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {κ : Type*} {P : ι → H →L[𝕜] H}
    {Q : κ → K →L[𝕜] K} {s : Finset ι} {t : Finset κ}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPo : (s : Set ι).Pairwise ((· ⋆⟂ ·) on P))
    (hQ : ∀ j ∈ t, IsStarProjection (Q j)) (hQo : (t : Set κ).Pairwise ((· ⋆⟂ ·) on Q))
    (v w : ι → κ → 𝕜) (A : K →L[𝕜] H) :
    ∑ i ∈ s, ∑ j ∈ t, v i j • P i ∘L (∑ k ∈ s, ∑ l ∈ t, w k l • P k ∘L A ∘L Q l) ∘L Q j =
      ∑ i ∈ s, ∑ j ∈ t, (v i j * w i j) • P i ∘L A ∘L Q j := by
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hPP (k : ι) (hk : k ∈ s) (hki : k ≠ i) (X : K →L[𝕜] H) : P i ∘L (P k ∘L X) = 0 := by
    rw [← comp_assoc, ← mul_def, (hPo hi hk hki.symm).mul_eq_zero' (hP k hk).isSelfAdjoint,
      zero_comp]
  have hQQ (l : κ) (hl : l ∈ t) (hlj : l ≠ j) : Q l ∘L Q j = 0 :=
    (hQo hl hj hlj).mul_eq_zero' (hQ j hj).isSelfAdjoint
  -- Only the block `k = i`, `l = j` survives the compression by `Pᵢ` and `Qⱼ`.
  have hblock : P i ∘L (∑ k ∈ s, ∑ l ∈ t, w k l • P k ∘L A ∘L Q l) ∘L Q j =
      w i j • P i ∘L A ∘L Q j := by
    simp only [comp_finsetSum, finsetSum_comp, comp_smul, smul_comp, comp_assoc]
    rw [Finset.sum_eq_single_of_mem i hi fun k hk hki ↦ Finset.sum_eq_zero fun l _ ↦ by
      rw [hPP k hk hki, smul_zero],
      Finset.sum_eq_single_of_mem j hj fun l hl hlj ↦ by rw [hQQ l hl hlj, comp_zero, comp_zero,
        comp_zero, smul_zero], ← comp_assoc (P i), ← mul_def, (hP i hi).isIdempotentElem.eq,
      ← mul_def (Q j), (hQ j hj).isIdempotentElem.eq]
  rw [hblock, smul_smul]

end StarProjection

end ContinuousLinearMap

/-- The rank-one projections onto the vectors of an orthonormal family are pairwise
star-orthogonal. -/
theorem Orthonormal.pairwise_isStarOrtho_rankOne {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {e : ι → E}
    (he : Orthonormal 𝕜 e) :
    Pairwise ((· ⋆⟂ ·) on fun i ↦ InnerProductSpace.rankOne 𝕜 (e i) (e i)) := by
  intro i j hij
  refine (InnerProductSpace.isStarProjection_rankOne_self
    (he.1 i)).isSelfAdjoint.isStarOrtho_iff.2 ⟨?_, ?_⟩ <;>
    ext x <;> simp [he.2 hij, he.2 hij.symm]
