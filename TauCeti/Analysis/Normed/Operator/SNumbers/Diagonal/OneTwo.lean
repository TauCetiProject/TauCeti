/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.InnerProductSpace.Projection.Hypersimplex
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.SNumbers.Lifting

/-!
# Diagonal maps from `ℓ₁` to `ℓ₂`

Let `D_σ : ℓ₁ → ℓ₂`, `(D_σ x)ₖ = σₖ xₖ`, be the diagonal map on a finite index type `ι`, over `ℝ`
or `ℂ`. Its Kolmogorov numbers (widths) and its approximation numbers (linear widths) are

`dₙ(D_σ) = aₙ(D_σ) = max_S ((#S - n) / ∑_{k ∈ S} |σₖ|⁻²)^(1/2)`,

where `S` runs over the sets of indices with `σₖ ≠ 0` for `k ∈ S` and `#S > n`. If
`|σ₀| ≥ |σ₁| ≥ … ≥ |σ_{M-1}| > 0`, then the sets `S = {0, …, r - 1}` suffice, and

`dₙ(D_σ) = aₙ(D_σ) = max_{n < r ≤ M} ((r - n) / ∑_{k < r} |σₖ|⁻²)^(1/2)`.

Empty maxima are zero. For the identity on an `N`-element index type the value is
`((N - n) / N)^(1/2)` for `n < N` and zero for `n ≥ N`.

The unit ball of `ℓ₁` is the absolutely convex hull of the basis vectors `eₖ`, so the deviation of
its image from a subspace `V` is `maxₖ dist(σₖ eₖ, V)`. The squared distance is `|σₖ|² (1 - λₖ)`,
where `λ` is the diagonal of the orthogonal projector onto `V`; here `0 ≤ λₖ ≤ 1` and
`∑ₖ λₖ = dim V`. This gives the lower bound. For the upper bound, let `t` be the stated maximum and
set `λₖ = 1 - t² / |σₖ|²` when `|σₖ| > t` and `λₖ = 0` otherwise. The sum of `λ` is at most `n`,
so by Horn's lemma
(`Submodule.exists_finrank_le_le_projectorDiagonal`) `λ` is dominated by the diagonal of the
projector onto a subspace of dimension at most `n`, and this subspace has deviation at most `t`.

The equality of the approximation numbers and the Kolmogorov numbers is the lifting identity
`TauCeti.singularValue_matrixCLM_one_eq_kolmogorovNumber` for maps from `ℓ₁`.

## Main results

* `TauCeti.kolmogorovNumber_matrixCLM_diagonal_one_two`,
  `TauCeti.singularValue_matrixCLM_diagonal_one_two`: the Kolmogorov and approximation numbers
  of `D_σ` for arbitrary coefficients, as a maximum over sets of indices.
* `TauCeti.kolmogorovNumber_matrixCLM_diagonal_one_two_of_antitone`,
  `TauCeti.singularValue_matrixCLM_diagonal_one_two_of_antitone`: the Kolmogorov and the
  approximation numbers of `D_σ` for nonzero coefficients with nonincreasing absolute values.
* `TauCeti.kolmogorovNumber_matrixCLM_one_one_two`,
  `TauCeti.singularValue_matrixCLM_one_one_two`: the numbers of the identity from `ℓ₁` to `ℓ₂`.

## References

* A. Pinkus, *n-Widths in Approximation Theory*, Springer (1985), Chapter VI, Theorem 2.7,
  Lemma 2.8 and Corollary 2.11.
-/

public section

open Finset Module
open scoped NNReal ENNReal

namespace TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The norm of `Q ∘ D_σ` on `ℓ₁` is the maximum of the norms of the images of the basis
vectors. -/
private theorem nnnorm_comp_matrixCLM_diagonal_le_iff {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (Q : EuclideanSpace 𝕜 ι →L[𝕜] F) (σ : ι → 𝕜) {c : ℝ≥0} :
    ‖Q ∘L matrixCLM 1 2 (Matrix.diagonal σ)‖₊ ≤ c ↔
      ∀ i, ‖Q (EuclideanSpace.single i (σ i))‖ ≤ c := by
  let e := lpPiLpₗᵢ (p := 1) (fun _ : ι ↦ 𝕜) 𝕜
  let T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] F := Q ∘L matrixCLM 1 2 (Matrix.diagonal σ)
  have hi (i : ι) : T (PiLp.single 1 i 1) = Q (EuclideanSpace.single i (σ i)) := by
    simp only [T, ContinuousLinearMap.comp_apply, matrixCLM_apply, PiLp.ofLp_single,
      Matrix.diagonal_mulVec_single, mul_one, PiLp.toLp_single]
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  constructor
  · intro h i
    simpa only [hi, PiLp.norm_single, norm_one, mul_one] using
      T.le_of_opNorm_le h (PiLp.single 1 i 1)
  · intro h
    let L := T ∘L (e : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] _)
    have hL : ‖L‖ ≤ c := by
      refine L.opNorm_lpOne_le c.coe_nonneg fun i ↦ ?_
      have he : e (lp.single 1 i 1) = PiLp.single 1 i (1 : 𝕜) :=
        e.eq_symm_apply.mp (by simp [e])
      simpa only [L, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', he, hi] using
        h i
    refine T.opNorm_le_bound c.coe_nonneg fun x ↦ ?_
    simpa only [L, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using
      L.le_of_opNorm_le hL (e.symm x)

/-- The deviation from a subspace of the image of the unit ball under a diagonal map, in terms of
the projector diagonal. -/
private theorem nnnorm_mkQL_comp_matrixCLM_diagonal_le_iff
    (V : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (σ : ι → 𝕜) {c : ℝ≥0} :
    ‖V.mkQL ∘L matrixCLM 1 2 (Matrix.diagonal σ)‖₊ ≤ c ↔
      ∀ i, ‖σ i‖ ^ 2 * (1 - V.projectorDiagonal i) ≤ c ^ 2 := by
  rw [nnnorm_comp_matrixCLM_diagonal_le_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← V.norm_mkQL_single_sq]
  exact (sq_le_sq₀ (norm_nonneg _) c.coe_nonneg).symm

/-- The upper bound in `kolmogorovNumber_matrixCLM_diagonal_one_two`: if `t²` bounds the quotients
of the sets `S`, then some subspace of dimension at most `n` has deviation at most `t`. -/
private theorem kolmogorovNumber_matrixCLM_diagonal_one_two_le (σ : ι → 𝕜) (n : ℕ) {t : ℝ≥0}
    (ht : ∀ S : Finset ι, (∀ k ∈ S, σ k ≠ 0) →
      (#S : ℝ) - n ≤ t ^ 2 * ∑ k ∈ S, ‖σ k‖⁻¹ ^ 2) :
    (matrixCLM 1 2 (Matrix.diagonal σ)).kolmogorovNumber n ≤ t := by
  let d : ι → ℝ := fun k ↦ if (t : ℝ) < ‖σ k‖ then 1 - t ^ 2 * ‖σ k‖⁻¹ ^ 2 else 0
  have hmul {k : ι} (hk : (t : ℝ) < ‖σ k‖) : ‖σ k‖ ^ 2 * (t ^ 2 * ‖σ k‖⁻¹ ^ 2) = t ^ 2 := by
    have := (t.coe_nonneg.trans_lt hk).ne'
    field_simp
  have hd0 : 0 ≤ d := fun k ↦ by
    dsimp only [d, Pi.zero_apply]
    split_ifs with hk
    · rw [sub_nonneg, ← mul_pow, ← div_eq_mul_inv]
      exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hk.le (norm_nonneg _))
    · exact le_rfl
  have hd1 : d ≤ 1 := fun k ↦ by
    dsimp only [d, Pi.one_apply]
    split_ifs
    · exact sub_le_self _ (by positivity)
    · exact zero_le_one
  have hsum : ∑ k, d k ≤ n := by
    have h := ht {k | (t : ℝ) < ‖σ k‖} fun k hk ↦
      norm_pos_iff.1 (t.coe_nonneg.trans_lt (mem_filter.1 hk).2)
    rw [← sum_filter, sum_sub_distrib, ← mul_sum, sum_const, nsmul_one]
    linarith
  obtain ⟨V, hV, hdV⟩ := Submodule.exists_finrank_le_le_projectorDiagonal (𝕜 := 𝕜) hd0 hd1 hsum
  refine (ContinuousLinearMap.kolmogorovNumber_le _ (V := V) ?_).trans
    ((nnnorm_mkQL_comp_matrixCLM_diagonal_le_iff V σ).2 fun k ↦ ?_)
  · rw [← finrank_eq_rank]
    exact_mod_cast hV
  · refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (hdV k) 1) (sq_nonneg _)).trans ?_
    dsimp only [d]
    split_ifs with hk
    · rw [sub_sub_cancel, hmul hk]
    · rw [sub_zero, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hk) 2

/-- **Kolmogorov numbers of a diagonal map from `ℓ₁` to `ℓ₂`.** The `n`-th Kolmogorov number of
`x ↦ (σₖ xₖ)ₖ` is the maximum of `((#S - n) / ∑_{k ∈ S} |σₖ|⁻²)^(1/2)` over the sets `S` of indices
with nonzero coefficients. The difference is truncated, so only sets with `#S > n` contribute. -/
theorem kolmogorovNumber_matrixCLM_diagonal_one_two (σ : ι → 𝕜) (n : ℕ) :
    (matrixCLM 1 2 (Matrix.diagonal σ)).kolmogorovNumber n =
      ({k | σ k ≠ 0} : Finset ι).powerset.sup fun S ↦
        NNReal.sqrt ((#S - n) / ∑ k ∈ S, ‖σ k‖₊⁻¹ ^ 2) := by
  refine le_antisymm (kolmogorovNumber_matrixCLM_diagonal_one_two_le σ n fun S hS ↦ ?_)
    (Finset.sup_le fun S hS ↦ ContinuousLinearMap.le_kolmogorovNumber_iff.2 fun V hV ↦ ?_)
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have h := Finset.le_sup (f := fun S : Finset ι ↦
      NNReal.sqrt ((#S - n) / ∑ k ∈ S, ‖σ k‖₊⁻¹ ^ 2)) (mem_powerset.2 fun k hk ↦
        mem_filter.2 ⟨mem_univ k, hS k hk⟩)
    have hpos : 0 < ∑ k ∈ S, ‖σ k‖₊⁻¹ ^ 2 :=
      sum_pos (fun k hk ↦ pow_pos (inv_pos.2 (nnNorm_pos.2 (hS k hk))) 2) hne
    rw [NNReal.sqrt_le_iff_le_sq, div_le_iff₀ hpos, tsub_le_iff_right] at h
    rw [← NNReal.coe_le_coe] at h
    rw [sub_le_iff_le_add]
    push_cast at h ⊢
    exact h
  · -- Sum the bound `1 - λₖ ≤ c² |σₖ|⁻²` over `S`.
    set c := ‖V.mkQL ∘L matrixCLM 1 2 (Matrix.diagonal σ)‖₊
    have hc := (nnnorm_mkQL_comp_matrixCLM_diagonal_le_iff V σ (c := c)).1 le_rfl
    have hV' : (finrank 𝕜 V : ℝ) ≤ n := by exact_mod_cast finrank_le_of_rank_le hV
    have hS' : ∑ k ∈ S, (1 - V.projectorDiagonal k) ≤ ∑ k ∈ S, (c : ℝ) ^ 2 * ‖σ k‖⁻¹ ^ 2 := by
      refine sum_le_sum fun k hk ↦ ?_
      have hk : 0 < ‖σ k‖ := norm_pos_iff.2 (mem_filter.1 (mem_powerset.1 hS hk)).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact hc k
    have hsum := (sum_le_univ_sum_of_nonneg (s := S) V.projectorDiagonal_nonneg).trans_eq
      V.sum_projectorDiagonal
    rw [sum_sub_distrib, sum_const, nsmul_one, ← mul_sum] at hS'
    rw [NNReal.sqrt_le_iff_le_sq]
    refine div_le_of_le_mul₀ zero_le zero_le (tsub_le_iff_right.2 ?_)
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith

/-- The approximation numbers of a diagonal map from `ℓ₁` to `ℓ₂` for arbitrary coefficients,
as a maximum over subsets of the support. Only sets with more than `n` elements contribute. -/
theorem singularValue_matrixCLM_diagonal_one_two (σ : ι → 𝕜) (n : ℕ) :
    (matrixCLM 1 2 (Matrix.diagonal σ)).singularValue n =
      ({k | σ k ≠ 0} : Finset ι).powerset.sup fun S ↦
        NNReal.sqrt ((#S - n) / ∑ k ∈ S, ‖σ k‖₊⁻¹ ^ 2) := by
  rw [singularValue_matrixCLM_one_eq_kolmogorovNumber, kolmogorovNumber_matrixCLM_diagonal_one_two]

/-- **Kolmogorov numbers of a diagonal map from `ℓ₁` to `ℓ₂`, ordered coefficients.** For nonzero
coefficients with `|σ₀| ≥ |σ₁| ≥ … ≥ |σ_{M-1}|`, the `n`-th Kolmogorov number is the maximum of
`((r - n) / ∑_{k < r} |σₖ|⁻²)^(1/2)` over `n < r ≤ M`; for `n ≥ M` both sides are zero. -/
theorem kolmogorovNumber_matrixCLM_diagonal_one_two_of_antitone {M : ℕ} {σ : Fin M → 𝕜}
    (hσ : Antitone fun k ↦ ‖σ k‖) (h0 : ∀ k, σ k ≠ 0) (n : ℕ) :
    ((matrixCLM 1 2 (Matrix.diagonal σ)).kolmogorovNumber n : ℝ) =
      ⨆ r : {r : ℕ // n < r ∧ r ≤ M},
        √(((r : ℕ) - n : ℝ) / ∑ k : Fin M with k.val < (r : ℕ), ‖σ k‖⁻¹ ^ 2) := by
  set F : {r : ℕ // n < r ∧ r ≤ M} → ℝ := fun r ↦
    √(((r : ℕ) - n : ℝ) / ∑ k : Fin M with k.val < (r : ℕ), ‖σ k‖⁻¹ ^ 2)
  have : Finite {r : ℕ // n < r ∧ r ≤ M} :=
    (Set.finite_Ioc n M).to_subtype
  have hF0 : 0 ≤ ⨆ r, F r := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
  refine le_antisymm ?_ (Real.iSup_le (fun ⟨r, hnr, hrM⟩ ↦ ?_) NNReal.zero_le_coe)
  · refine kolmogorovNumber_matrixCLM_diagonal_one_two_le σ n (t := ⟨⨆ r, F r, hF0⟩) fun S _ ↦ ?_
    rcases le_or_gt #S n with hSn | hSn
    · exact (sub_nonpos.2 (by exact_mod_cast hSn)).trans (by positivity)
    have hSM : #S ≤ M := by simpa using S.card_le_univ
    have hanti : Antitone fun k ↦ -‖σ k‖⁻¹ ^ 2 := fun i j hij ↦ neg_le_neg <|
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (norm_pos_iff.2 (h0 j)) (hσ hij)) 2
    -- Among the sets with `#S` elements, the initial one has the smallest sum.
    have hS := hanti.sum_le_prefixSum S
    rw [prefixSum_def, sum_neg_distrib, sum_neg_distrib, neg_le_neg_iff] at hS
    have hpos : 0 < ∑ k : Fin M with k.val < #S, ‖σ k‖⁻¹ ^ 2 :=
      sum_pos (fun k _ ↦ by have := norm_pos_iff.2 (h0 k); positivity)
        ⟨⟨0, by omega⟩, mem_filter.2 ⟨mem_univ _, Nat.zero_lt_of_lt hSn⟩⟩
    have h := le_ciSup (Set.finite_range F).bddAbove ⟨#S, hSn, hSM⟩
    rw [Real.sqrt_le_left hF0, div_le_iff₀ hpos] at h
    exact h.trans (mul_le_mul_of_nonneg_left hS (sq_nonneg _))
  · rw [kolmogorovNumber_matrixCLM_diagonal_one_two]
    have h := Finset.le_sup (s := ({k | σ k ≠ 0} : Finset (Fin M)).powerset)
      (f := fun S ↦ NNReal.sqrt ((#S - n) / ∑ k ∈ S, ‖σ k‖₊⁻¹ ^ 2))
      (b := ({k | k.val < r} : Finset (Fin M))) (mem_powerset.2 fun k _ ↦ by simp [h0 k])
    rw [← NNReal.coe_le_coe, Fin.card_filter_val_lt, min_eq_right hrM] at h
    refine le_of_eq_of_le ?_ h
    rw [Real.coe_sqrt, NNReal.coe_div, NNReal.coe_sub (by exact_mod_cast hnr.le)]
    push_cast
    rfl

/-- **Approximation numbers of a diagonal map from `ℓ₁` to `ℓ₂`.** For nonzero coefficients with
`|σ₀| ≥ |σ₁| ≥ … ≥ |σ_{M-1}|`, the `n`-th approximation number is the maximum of
`((r - n) / ∑_{k < r} |σₖ|⁻²)^(1/2)` over `n < r ≤ M`, with value zero for `n ≥ M`. -/
theorem singularValue_matrixCLM_diagonal_one_two_of_antitone {M : ℕ} {σ : Fin M → 𝕜}
    (hσ : Antitone fun k ↦ ‖σ k‖) (h0 : ∀ k, σ k ≠ 0) (n : ℕ) :
    ((matrixCLM 1 2 (Matrix.diagonal σ)).singularValue n : ℝ) =
      ⨆ r : {r : ℕ // n < r ∧ r ≤ M},
        √(((r : ℕ) - n : ℝ) / ∑ k : Fin M with k.val < (r : ℕ), ‖σ k‖⁻¹ ^ 2) := by
  rw [singularValue_matrixCLM_one_eq_kolmogorovNumber,
    kolmogorovNumber_matrixCLM_diagonal_one_two_of_antitone hσ h0]

/-- The Kolmogorov numbers of the identity from `ℓ₁` to `ℓ₂` on an `N`-element index type are
`((N - n) / N)^(1/2)`; they vanish for `n ≥ N`, where the difference is truncated. -/
theorem kolmogorovNumber_matrixCLM_one_one_two (n : ℕ) :
    (matrixCLM 1 2 (1 : Matrix ι ι 𝕜)).kolmogorovNumber n =
      NNReal.sqrt ((Fintype.card ι - n) / Fintype.card ι) := by
  rw [← Matrix.diagonal_one]
  refine le_antisymm (kolmogorovNumber_matrixCLM_diagonal_one_two_le 1 n fun S _ ↦ ?_) ?_
  · have hS : (#S : ℝ) ≤ Fintype.card ι := by exact_mod_cast S.card_le_univ
    simp only [Pi.one_apply, norm_one, inv_one, one_pow, sum_const, nsmul_one]
    rcases le_total (Fintype.card ι) n with hn | hn
    · have hn' : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
      exact (sub_nonpos.2 (hS.trans hn')).trans (by positivity)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hpos : (0 : ℝ) < Fintype.card ι :=
      (Nat.cast_pos.2 hne.card_pos).trans_le hS
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, NNReal.coe_div, NNReal.coe_sub (by exact_mod_cast hn)]
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [kolmogorovNumber_matrixCLM_diagonal_one_two]
    have h := Finset.le_sup (s := ({k | (1 : ι → 𝕜) k ≠ 0} : Finset ι).powerset)
      (f := fun S ↦ NNReal.sqrt ((#S - n) / ∑ k ∈ S, ‖(1 : ι → 𝕜) k‖₊⁻¹ ^ 2))
      (b := univ) (mem_powerset.2 fun k _ ↦ by simp)
    simpa using h

/-- The approximation numbers of the identity from `ℓ₁` to `ℓ₂` on an `N`-element index type are
`((N - n) / N)^(1/2)`; they vanish for `n ≥ N`, where the difference is truncated. -/
theorem singularValue_matrixCLM_one_one_two (n : ℕ) :
    (matrixCLM 1 2 (1 : Matrix ι ι 𝕜)).singularValue n =
      NNReal.sqrt ((Fintype.card ι - n) / Fintype.card ι) := by
  rw [singularValue_matrixCLM_one_eq_kolmogorovNumber, kolmogorovNumber_matrixCLM_one_one_two]

end TauCeti
