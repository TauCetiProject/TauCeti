/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
public import TauCeti.Analysis.Normed.Operator.SNumbers.Approximation
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
import Mathlib.Analysis.Normed.Lp.LpEquiv
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Indicator
import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.Diagonal
import TauCeti.Analysis.Normed.Module.Submodule.FlatVector
import TauCeti.Data.ENNReal.Holder

/-!
# s-numbers of diagonal operators between finite `ℓ^p` spaces

For a finite family `σ` of scalars let `D_σ x = (σᵢ xᵢ)ᵢ` be the diagonal operator from `ℓ^q(ι)` to
`ℓ^p(ι)`; it is `TauCeti.matrixCLM q p (Matrix.diagonal σ)`.

Suppose first that `p ≤ q`, and let `1/p = 1/r + 1/q`. Then the approximation number `aₙ(D_σ)` is
the smallest `ℓ^r` norm of `σ` after the deletion of at most `n` entries. When `|σ₀| ≥ |σ₁| ≥ ⋯`
this is Pietsch's formula

`aₙ(D_σ) = (∑_{k ≥ n} |σₖ|^r)^(1/r)`,

which for `n = 0` is the formula `‖D_σ‖ = ‖σ‖_r` of `TauCeti.norm_matrixCLM_diagonal`. For `σ = 1`
it gives `aₙ(id) = (m - n)^(1/p - 1/q)` for the identity from `ℓ^q` to `ℓ^p` in dimension `m > n`.
The infinite exponents `q = ∞`, with `r = p`, and `r = ∞`, with `p = q`, are included. The Gelfand
numbers of `D_σ` have the same values.

The upper bound deletes entries of `σ` and applies Hölder's inequality. For the lower bound, let `M`
be a subspace of codimension at most `n`. The families `e` with `(|σᵢ|^(r/q) eᵢ)ᵢ ∈ M` also form a
subspace of codimension at most `n`, so one of them satisfies `|eᵢ| ≤ 1` for all `i`, with equality
off a set `s` of at most `n` indices. For `S = ∑ᵢ |σᵢ|^r |eᵢ|^p` the vector `x = (|σᵢ|^(r/q) eᵢ)ᵢ`
satisfies `‖D_σ x‖ = S^(1/p)` and `‖x‖ ≤ S^(1/q)`. Hence `‖D_σ|_M‖ ≥ S^(1/r)`, which is at least the
`ℓ^r` norm of `σ` off `s`. For `r = ∞` the scalars may form any nontrivially normed field: if
`|σᵢ| ≥ c > 0` for more than `n` indices, then `D_σ` has a left inverse of norm at most `c⁻¹` on the
span of the corresponding coordinate vectors, so `cₙ(D_σ) ≥ c`.

If `q ≤ p`, then `‖D_σ‖ = max |σᵢ|`, and every s-number sequence satisfies `sₙ(D_σ) ≤ |σₙ|` when
`|σ|` is nonincreasing. Equality fails in general for `q < p`.

## Main declarations

* `TauCeti.isLeast_singularValue_matrixCLM_diagonal`: `aₙ(D_σ)` for `p ≤ q` and coefficients in any
  order.
* `TauCeti.le_gelfandNumber_matrixCLM_diagonal`: `cₙ(D_σ) ≥ c` on `ℓ^p` when `|σᵢ| ≥ c` for more
  than `n` indices, over any nontrivially normed field.
* `TauCeti.gelfandNumber_matrixCLM_diagonal`: `cₙ(D_σ) = aₙ(D_σ)` for `p ≤ q`.
* `TauCeti.singularValue_matrixCLM_diagonal_fin`,
  `TauCeti.singularValue_matrixCLM_diagonal_fin_eq_sum`: Pietsch's formula for nonincreasing `|σ|`.
* `TauCeti.singularValue_id_piLp`: the approximation numbers of the identity from `ℓ^q` to `ℓ^p`.
* `TauCeti.SNumbers.IsSNumberSequence.apply_matrixCLM_diagonal_le_of_card`,
  `TauCeti.SNumbers.IsSNumberSequence.apply_matrixCLM_diagonal_fin_le`: the upper bound for `q ≤ p`.

The s-numbers of diagonal operators on one space `ℓ^p`, finite or infinite, are treated in
`TauCeti.Analysis.Normed.Operator.SNumbers.Diagonal`.

## References

* A. Pietsch, *s-Numbers of operators in Banach spaces*, Studia Math. 51 (1974), Lemma 7.1 and
  Theorem 7.2.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press (1987), Chapter 2.
* M. Ullrich, Lean-SNumbers (Apache-2.0), <https://github.com/mario-ullrich/Lean-SNumbers>,
  blueprint, Theorem 8.6, for the bound when `q ≤ p`.
-/

public section

open Finset
open scoped ENNReal NNReal
open WithLp (toLp ofLp)

universe u v

namespace TauCeti

section NontriviallyNormedField

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Deleting at most `n` entries of the diagonal bounds the approximation number at index `n`. -/
private theorem singularValue_matrixCLM_diagonal_le_norm_compl (σ : ι → 𝕜) {n : ℕ} {s : Finset ι}
    (hs : #s ≤ n) : ((matrixCLM q p (Matrix.diagonal σ)).singularValue n : ℝ) ≤
      ‖matrixCLM q p (Matrix.diagonal ((s : Set ι)ᶜ.indicator σ))‖ := by
  have h : matrixCLM q p (Matrix.diagonal σ) -
      matrixCLM q p (Matrix.diagonal ((s : Set ι).indicator σ)) =
      matrixCLM q p (Matrix.diagonal ((s : Set ι)ᶜ.indicator σ)) := by
    rw [← matrixCLM_sub, Matrix.diagonal_sub, Set.indicator_compl, Pi.sub_def]
  have hrank :
      (matrixCLM q p (Matrix.diagonal ((s : Set ι).indicator σ))).rank ≤ (n : Cardinal) := by
    classical
    rw [rank_matrixCLM_diagonal, Fintype.card_subtype]
    exact_mod_cast (card_le_card fun i hi ↦ by simp_all).trans hs
  rw [← h, ← coe_nnNorm]
  exact NNReal.coe_le_coe.2 (ContinuousLinearMap.singularValue_le_nnnorm_sub _ hrank)

/-- For `1/p = 1/r + 1/q`, the approximation number at index `n` of a diagonal operator from `ℓ^q`
to `ℓ^p` is at most the `ℓ^r` norm of the diagonal after the deletion of at most `n` entries. -/
theorem singularValue_matrixCLM_diagonal_le (r : ℝ≥0∞) [r.HolderTriple q p] (σ : ι → 𝕜) {n : ℕ}
    {s : Finset ι} (hs : #s ≤ n) : ((matrixCLM q p (Matrix.diagonal σ)).singularValue n : ℝ) ≤
      ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ :=
  (singularValue_matrixCLM_diagonal_le_norm_compl σ hs).trans (norm_matrixCLM_diagonal_le r _)

/-- The Gelfand number at index `n` of a diagonal operator on `ℓ^p` is at least any lower bound on
the moduli of the coefficients over a set of more than `n` indices. -/
theorem le_gelfandNumber_matrixCLM_diagonal (σ : ι → 𝕜) {n : ℕ} {t : Finset ι} (ht : n < #t)
    {c : ℝ≥0} (hc : ∀ i ∈ t, c ≤ ‖σ i‖₊) :
    c ≤ (matrixCLM p p (Matrix.diagonal σ)).gelfandNumber n := by
  rcases eq_zero_or_pos c with rfl | h0
  · exact zero_le
  -- Transport to `lp`, where `D_σ` has a left inverse `B` on a subspace `M` of dimension `#t`.
  let e := lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜 (p := p)
  let d : lp (fun _ : ι ↦ 𝕜) ∞ := (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm (toLp ∞ σ)
  have hd : ⇑d = σ := coe_lpPiLpₗᵢ_symm _
  have hD (x : lp (fun _ : ι ↦ 𝕜) p) :
      e.symm (matrixCLM p p (Matrix.diagonal σ) (e x)) = lp.diagonalCLM d x := by
    ext i
    simp [e, hd, coe_lpPiLpₗᵢ, coe_lpPiLpₗᵢ_symm]
  obtain ⟨M, B, hM, hB, hBDA⟩ := lp.exists_comp_diagonalCLM_comp_subtypeL_eq_id (p := p) d t h0
    (by simpa only [hd] using hc)
  -- So the identity of `M`, whose Gelfand number at index `n < #t` is `1`, factors through `D_σ`.
  have hid : (B ∘L (e.symm : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : ι ↦ 𝕜) p)) ∘L
      matrixCLM p p (Matrix.diagonal σ) ∘L
        ((e : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜)) ∘L M.subtypeL) =
      ContinuousLinearMap.id 𝕜 M := by
    rw [← hBDA]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', hD]
  have hn : (n : Cardinal) < Module.rank 𝕜 M := by simpa [hM] using ht
  have h1 := ContinuousLinearMap.gelfandNumber_comp_comp_le
    (B ∘L (e.symm : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : ι ↦ 𝕜) p))
    (matrixCLM p p (Matrix.diagonal σ))
    ((e : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜)) ∘L M.subtypeL) n
  rw [hid, ContinuousLinearMap.gelfandNumber_id hn,
    ContinuousLinearMap.opNNNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.opNNNorm_linearIsometryEquiv_comp] at h1
  have hcB : c * ‖B‖₊ * ‖M.subtypeL‖₊ ≤ 1 :=
    (mul_le_of_le_one_right' (by exact_mod_cast Submodule.norm_subtypeL_le M)).trans hB
  calc c = c * 1 := (mul_one c).symm
    _ ≤ c * (‖B‖₊ * (matrixCLM p p (Matrix.diagonal σ)).gelfandNumber n * ‖M.subtypeL‖₊) := by
      gcongr
    _ = c * ‖B‖₊ * ‖M.subtypeL‖₊ * (matrixCLM p p (Matrix.diagonal σ)).gelfandNumber n := by ring
    _ ≤ (matrixCLM p p (Matrix.diagonal σ)).gelfandNumber n := mul_le_of_le_one_left' hcB

/-- On one space `ℓ^p`, no subspace of codimension at most `n` does better than deleting the entries
of `σ` whose modulus exceeds the Gelfand number of `D_σ`. -/
private theorem exists_norm_toLp_top_indicator_compl_le (σ : ι → 𝕜) (n : ℕ) :
    ∃ s : Finset ι, #s ≤ n ∧ ‖toLp ∞ ((s : Set ι)ᶜ.indicator σ)‖ ≤
      (matrixCLM p p (Matrix.diagonal σ)).gelfandNumber n := by
  set c := (matrixCLM p p (Matrix.diagonal σ)).gelfandNumber n
  refine ⟨({i | c < ‖σ i‖₊} : Finset ι), ?_, ?_⟩
  · by_contra! hn
    obtain ⟨j, hj, hmin⟩ := exists_min_image ({i | c < ‖σ i‖₊} : Finset ι) (fun i ↦ ‖σ i‖₊)
      (card_pos.1 (n.zero_le.trans_lt hn))
    exact (mem_filter.1 hj).2.not_ge (le_gelfandNumber_matrixCLM_diagonal σ hn hmin)
  · refine (PiLp.norm_toLp _).trans_le ((pi_norm_le_iff_of_nonneg c.coe_nonneg).2 fun i ↦ ?_)
    by_cases hi : c < ‖σ i‖₊
    · simp [hi]
    · rw [Set.indicator_of_mem (by simpa using hi)]
      exact NNReal.coe_le_coe.2 (not_lt.1 hi)

end NontriviallyNormedField

section RCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The lower bound for the restriction of `D_σ` to a subspace of codimension at most `n`, when
`r < ∞`. -/
private theorem exists_norm_toLp_indicator_compl_le_of_ne_top {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [r.HolderTriple q p] (hr : r ≠ ∞) (σ : ι → 𝕜) {n : ℕ}
    {M : Submodule 𝕜 (PiLp q fun _ : ι ↦ 𝕜)} (hM : Module.rank 𝕜 (_ ⧸ M) ≤ n) :
    ∃ s : Finset ι, #s ≤ n ∧ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ ≤
      ‖matrixCLM q p (Matrix.diagonal σ) ∘L M.subtypeL‖ := by
  have hp0 : p ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr0 : r ≠ 0 := (hp0.bot_lt.trans_le (ENNReal.HolderTriple.le r q p)).ne'
  have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  -- `f e` is the vector `(|σᵢ|^(r/q) eᵢ)ᵢ`.
  let f : (ι → 𝕜) →ₗ[𝕜] PiLp q fun _ : ι ↦ 𝕜 :=
    (WithLp.linearEquiv q 𝕜 (ι → 𝕜)).symm.toLinearMap ∘ₗ
      LinearMap.mulLeft 𝕜 (fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜))
  obtain ⟨e, he, hcard, heM⟩ :=
    Submodule.exists_forall_norm_le_one_and_card_le_of_rank_quotient_le hM f
  have hf : f e = toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i := by
    ext i
    simp [f]
  rw [hf] at heM
  set D := matrixCLM q p (Matrix.diagonal σ)
  refine ⟨({i | ‖e i‖ ≠ 1} : Finset ι), hcard, le_trans ?_
    (rpow_sum_le_of_norm_matrixCLM_diagonal_le hp0 hr σ he (norm_nonneg (D ∘L M.subtypeL))
      ((D ∘L M.subtypeL).le_opNorm ⟨_, heM⟩))⟩
  -- Where `‖e i‖ = 1`, the summand on the right is `‖σ i‖ ^ r`.
  classical
  rw [PiLp.norm_toLp_indicator_eq_sum hR, sum_filter]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_le_sum fun i _ ↦ ?_)
    (by positivity)
  by_cases hi : ‖e i‖ = 1
  · simp [hi]
  · have h0 : 0 ≤ ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal := by positivity
    simpa [hi] using h0

/-- For `p ≤ q`, no subspace of codimension at most `n` does better than deleting entries. -/
private theorem exists_norm_toLp_indicator_compl_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (r : ℝ≥0∞) [hr : r.HolderTriple q p] (σ : ι → 𝕜) (n : ℕ) :
    ∃ s : Finset ι, #s ≤ n ∧ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ ≤
      (matrixCLM q p (Matrix.diagonal σ)).gelfandNumber n := by
  rcases eq_or_ne r ∞ with rfl | hr'
  · obtain rfl : p = q := by simpa using hr.inv_eq
    exact exists_norm_toLp_top_indicator_compl_le σ n
  -- The least of the finitely many truncated norms bounds every restriction from below.
  obtain ⟨s, hs, hmin⟩ := ({s | #s ≤ n} : Finset (Finset ι)).exists_min_image
    (fun s ↦ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖) ⟨∅, by simp⟩
  refine ⟨s, by simpa using hs, ?_⟩
  have h0 : 0 ≤ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ := PiLp.norm_nonneg' _
  lift ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ to ℝ≥0 using h0 with c
  refine NNReal.coe_le_coe.2 (ContinuousLinearMap.le_gelfandNumber_iff.2 fun M _ hM ↦ ?_)
  obtain ⟨t, ht, hle⟩ := exists_norm_toLp_indicator_compl_le_of_ne_top (p := p) hr' σ hM
  exact_mod_cast (hmin t (by simpa using ht)).trans hle

section HolderTriple

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (r : ℝ≥0∞) [r.HolderTriple q p]

/-- **Approximation numbers of a diagonal operator from `ℓ^q` to `ℓ^p`, for `p ≤ q`.** With
`1/p = 1/r + 1/q`, the number `aₙ(D_σ)` is the least `ℓ^r` norm of `σ` after the deletion of at most
`n` entries. -/
theorem isLeast_singularValue_matrixCLM_diagonal (σ : ι → 𝕜) (n : ℕ) :
    IsLeast ((fun s : Finset ι ↦ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖) '' {s | #s ≤ n})
      ((matrixCLM q p (Matrix.diagonal σ)).singularValue n) := by
  refine ⟨?_, Set.forall_mem_image.2 fun s hs ↦ singularValue_matrixCLM_diagonal_le r σ hs⟩
  obtain ⟨s, hs, hle⟩ := exists_norm_toLp_indicator_compl_le (p := p) (q := q) r σ n
  exact ⟨s, hs, (hle.trans <| NNReal.coe_le_coe.2 <|
    ContinuousLinearMap.gelfandNumber_le_singularValue _ n).antisymm
      (singularValue_matrixCLM_diagonal_le r σ hs)⟩

/-- **Pietsch's formula.** Let `1/p = 1/r + 1/q` and let `σ₀, …, σ_{m-1}` have nonincreasing moduli.
The approximation number at index `n` of the diagonal operator from `ℓ^q` to `ℓ^p` is the `ℓ^r` norm
of `σ` without its first `n` entries. -/
theorem singularValue_matrixCLM_diagonal_fin {m : ℕ} {σ : Fin m → 𝕜} (hσ : Antitone fun k ↦ ‖σ k‖)
    (n : ℕ) : ((matrixCLM q p (Matrix.diagonal σ)).singularValue n : ℝ) =
      ‖toLp r ({k : Fin m | n ≤ k}.indicator σ)‖ := by
  obtain ⟨⟨s, hs, h⟩, -⟩ := isLeast_singularValue_matrixCLM_diagonal (p := p) (q := q) r σ n
  refine le_antisymm ?_ (h ▸ PiLp.norm_toLp_indicator_le_of_antitone r hσ hs)
  have hcard : #{k : Fin m | k.val < n} ≤ n := by simp [Fin.card_filter_val_lt]
  have hset : {k : Fin m | n ≤ k} = ((({k | k.val < n} : Finset (Fin m)) : Set (Fin m))ᶜ) := by
    ext; simp
  exact hset ▸ singularValue_matrixCLM_diagonal_le r σ hcard

/-- **Pietsch's formula, as a sum.** For `r < ∞`, `1/p = 1/r + 1/q` and coefficients
`σ₀, …, σ_{m-1}` with nonincreasing moduli, the approximation number at index `n` of the diagonal
operator from `ℓ^q` to `ℓ^p` is `(∑_{k ≥ n} |σₖ|^r)^(1/r)`. -/
theorem singularValue_matrixCLM_diagonal_fin_eq_sum (hr : r ≠ ∞) {m : ℕ} {σ : Fin m → 𝕜}
    (hσ : Antitone fun k ↦ ‖σ k‖) (n : ℕ) :
    ((matrixCLM q p (Matrix.diagonal σ)).singularValue n : ℝ) =
      (∑ k : Fin m with n ≤ k.val, ‖σ k‖ ^ r.toReal) ^ (1 / r.toReal) := by
  have hr0 : r ≠ 0 := ((one_pos.trans_le Fact.out).trans_le (ENNReal.HolderTriple.le r q p)).ne'
  rw [singularValue_matrixCLM_diagonal_fin r hσ,
    PiLp.norm_toLp_indicator_eq_sum (ENNReal.toReal_pos hr0 hr)]
  simp only [Set.mem_ofPred_eq]

end HolderTriple

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- For `p ≤ q`, the Gelfand numbers of a diagonal operator from `ℓ^q` to `ℓ^p` are its
approximation numbers. -/
theorem gelfandNumber_matrixCLM_diagonal (hpq : p ≤ q) (σ : ι → 𝕜) (n : ℕ) :
    (matrixCLM q p (Matrix.diagonal σ)).gelfandNumber n =
      (matrixCLM q p (Matrix.diagonal σ)).singularValue n := by
  have := ENNReal.HolderTriple.of_le hpq
  obtain ⟨s, hs, hle⟩ :=
    exists_norm_toLp_indicator_compl_le (p := p) (q := q) (p⁻¹ - q⁻¹)⁻¹ σ n
  exact (ContinuousLinearMap.gelfandNumber_le_singularValue _ n).antisymm
    (by exact_mod_cast (singularValue_matrixCLM_diagonal_le _ σ hs).trans hle)

omit [DecidableEq ι] in
/-- **Approximation numbers of the identity.** For `p ≤ q` and `n < m`, the approximation number at
index `n` of the coordinate identity from `ℓ^q` to `ℓ^p` in dimension `m` is `(m - n)^(1/p - 1/q)`.
The reciprocal is zero for the exponent `∞`. -/
theorem singularValue_id_piLp (hpq : p ≤ q) {n : ℕ} (hn : n < Fintype.card ι) :
    (((PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).trans
      (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap.singularValue n :
        ℝ) = ((Fintype.card ι : ℝ) - n) ^ (1 / p.toReal - 1 / q.toReal) := by
  classical
  have := ENNReal.HolderTriple.of_le hpq
  set r := (p⁻¹ - q⁻¹)⁻¹
  have hr : r ≠ 0 := ((one_pos.trans_le Fact.out).trans_le (ENNReal.HolderTriple.le r q p)).ne'
  have hexp : 1 / r.toReal = 1 / p.toReal - 1 / q.toReal := by
    have hp0 : p ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
    simpa only [one_div] using eq_sub_of_add_eq
      (ENNReal.toReal_inv_add_inv_eq_inv hp0 (ENNReal.HolderTriple.inv_add_inv_eq_inv r q p))
  have hid : ((PiLp.continuousLinearEquiv q 𝕜 (fun _ : ι ↦ 𝕜)).trans
      (PiLp.continuousLinearEquiv p 𝕜 (fun _ : ι ↦ 𝕜)).symm).toContinuousLinearMap =
      matrixCLM q p (Matrix.diagonal fun _ ↦ 1) := by
    ext; simp
  -- Deleting `#s` entries of the constant family `1` leaves `m - #s` of them.
  have hnorm (s : Finset ι) (hs : #s ≤ n) : ‖toLp r ((s : Set ι)ᶜ.indicator fun _ ↦ (1 : 𝕜))‖ =
      ((Fintype.card ι : ℝ) - #s) ^ (1 / r.toReal) := by
    have hcard : #sᶜ = Fintype.card ι - #s := card_compl s
    rw [← coe_compl, PiLp.norm_toLp_indicator_const hr (card_pos.1 (by omega)), norm_one, mul_one,
      hcard, Nat.cast_sub (hs.trans hn.le)]
  rw [hid, ← hexp]
  refine (isLeast_singularValue_matrixCLM_diagonal r (fun _ ↦ (1 : 𝕜)) n).unique
    ⟨?_, Set.forall_mem_image.2 fun s hs ↦ ?_⟩
  · obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) hn.le
    exact ⟨s, hs.le, by simpa only [hs] using hnorm s hs.le⟩
  · rw [hnorm s hs]
    have h1 : (n : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn.le
    have h2 : (#s : ℝ) ≤ n := by exact_mod_cast hs
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)

end RCLike

namespace SNumbers.IsSNumberSequence

section General

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {𝕜 : Type (max u v)} [NontriviallyNormedField 𝕜]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {s : SNumberFamily 𝕜}

/-- For `q ≤ p`, every s-number sequence of a diagonal operator from `ℓ^q` to `ℓ^p` is bounded at
index `n` by any bound on the coefficients outside a set of at most `n` indices. -/
theorem apply_matrixCLM_diagonal_le_of_card (hs : IsSNumberSequence s) (hqp : q ≤ p) (σ : ι → 𝕜)
    {n : ℕ} {t : Finset ι} (ht : #t ≤ n) {C : ℝ≥0} (hC : ∀ i ∉ t, ‖σ i‖₊ ≤ C) :
    s (matrixCLM q p (Matrix.diagonal σ)) n ≤ C := by
  refine (hs.le_singularValue _ n).trans (NNReal.coe_le_coe.1 ?_)
  refine (singularValue_matrixCLM_diagonal_le_norm_compl σ ht).trans ?_
  rw [norm_matrixCLM_diagonal_of_le hqp]
  refine (pi_norm_le_iff_of_nonneg C.coe_nonneg).2 fun i ↦ ?_
  by_cases hi : i ∈ t
  · simp [hi]
  · simpa [hi] using NNReal.coe_le_coe.2 (hC i hi)

end General

/-- For `q ≤ p`, every s-number sequence of a diagonal operator from `ℓ^q` to `ℓ^p` whose
coefficients `σ₀, …, σ_{m-1}` have nonincreasing moduli is bounded by the modulus of the coefficient
of the same index. -/
theorem apply_matrixCLM_diagonal_fin_le {𝕜 : Type u} [NontriviallyNormedField 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {s : SNumberFamily 𝕜} (hs : IsSNumberSequence s) (hqp : q ≤ p)
    {m : ℕ} {σ : Fin m → 𝕜} (hσ : Antitone fun k ↦ ‖σ k‖) (k : Fin m) :
    s (matrixCLM q p (Matrix.diagonal σ)) k ≤ ‖σ k‖₊ :=
  hs.apply_matrixCLM_diagonal_le_of_card hqp σ (Fin.card_Iio k).le fun i hi ↦
    NNReal.coe_le_coe.1 (by simpa using hσ (show k ≤ i by simpa using hi))

end SNumbers.IsSNumberSequence

end TauCeti
