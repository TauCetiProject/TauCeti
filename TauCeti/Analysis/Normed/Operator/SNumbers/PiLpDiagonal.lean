/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.CLM
public import TauCeti.Analysis.Normed.Operator.SNumbers.Approximation
public import TauCeti.Analysis.Normed.Operator.SNumbers.Gelfand
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Indicator
import TauCeti.Analysis.Normed.Lp.PiLp.Matrix.Diagonal
import TauCeti.Analysis.Normed.Module.Submodule.FlatVector
import TauCeti.Data.ENNReal.Holder
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# s-numbers of diagonal operators between finite `ℓ^p` spaces

For a finite family `σ` of scalars let `D_σ x = (σᵢ xᵢ)ᵢ` be the diagonal operator from `ℓ^q(ι)` to
`ℓ^p(ι)`; it is `TauCeti.matrixCLM q p (Matrix.diagonal σ)`.

Suppose first that `p ≤ q`, and let `1/p = 1/r + 1/q`. Then the approximation number `aₙ(D_σ)` is
the smallest `ℓ^r` norm of `σ` after the deletion of at most `n` entries. When `|σ₀| ≥ |σ₁| ≥ ⋯`
this is Pietsch's formula

`aₙ(D_σ) = (∑_{k ≥ n} |σₖ|^r)^(1/r)`,

and in particular `‖D_σ‖ = ‖σ‖_r`. For `σ = 1` it gives `aₙ(id) = (m - n)^(1/p - 1/q)` for the
identity from `ℓ^q` to `ℓ^p` in dimension `m > n`. The infinite exponents `q = ∞`, with `r = p`, and
`r = ∞`, with `p = q`, are included. The Gelfand numbers of `D_σ` have the same values.

The upper bound deletes entries of `σ` and applies Hölder's inequality. For the lower bound, let `M`
be a subspace of codimension at most `n`. The families `e` with `(|σᵢ|^(r/q) eᵢ)ᵢ ∈ M` also form a
subspace of codimension at most `n`, so one of them satisfies `|eᵢ| ≤ 1` for all `i`, with equality
off a set `s` of at most `n` indices. For `S = ∑ᵢ |σᵢ|^r |eᵢ|^p` the vector `x = (|σᵢ|^(r/q) eᵢ)ᵢ`
satisfies `‖D_σ x‖ = S^(1/p)` and `‖x‖ ≤ S^(1/q)`. Hence `‖D_σ|_M‖ ≥ S^(1/r)`, which is at least the
`ℓ^r` norm of `σ` off `s`. For `r = ∞` the weights are instead the inverses of the coefficients that
exceed `‖D_σ|_M‖`.

If `q ≤ p`, then `‖D_σ‖ = max |σᵢ|`, and every s-number sequence satisfies `sₙ(D_σ) ≤ |σₙ|` when
`|σ|` is nonincreasing. Equality fails in general for `q < p`.

## Main declarations

* `TauCeti.isLeast_singularValue_matrixCLM_diagonal`: `aₙ(D_σ)` for `p ≤ q` and coefficients in any
  order.
* `TauCeti.gelfandNumber_matrixCLM_diagonal`: `cₙ(D_σ) = aₙ(D_σ)` for `p ≤ q`.
* `TauCeti.singularValue_matrixCLM_diagonal_fin`,
  `TauCeti.singularValue_matrixCLM_diagonal_fin_eq_sum`: Pietsch's formula for nonincreasing `|σ|`.
* `TauCeti.norm_matrixCLM_diagonal`: `‖D_σ‖ = ‖σ‖_r`.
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

open Finset Module
open scoped ENNReal NNReal
open WithLp (toLp ofLp)

universe u v

namespace TauCeti

section Upper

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

end Upper

section RCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- A subspace `M` of codimension at most `n` contains a vector `(wᵢ eᵢ)ᵢ` with `|eᵢ| ≤ 1` for all
`i` and `|eᵢ| = 1` for all but at most `n` indices. -/
private theorem exists_weighted_flat_mem {q : ℝ≥0∞} {n : ℕ}
    {M : Submodule 𝕜 (PiLp q fun _ : ι ↦ 𝕜)} (hM : Module.rank 𝕜 (_ ⧸ M) ≤ n) (w : ι → 𝕜) :
    ∃ e : ι → 𝕜, (∀ i, ‖e i‖ ≤ 1) ∧ #{i | ‖e i‖ ≠ 1} ≤ n ∧ toLp q (fun i ↦ w i * e i) ∈ M := by
  let f : (ι → 𝕜) →ₗ[𝕜] PiLp q fun _ : ι ↦ 𝕜 :=
    (WithLp.linearEquiv q 𝕜 (ι → 𝕜)).symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ w i • LinearMap.proj i
  obtain ⟨e, heM, he, hcard⟩ := (M.comap f).exists_mem_forall_norm_le_one_and_finrank_le_card
  refine ⟨e, he, ?_, heM⟩
  have hquot : finrank 𝕜 ((ι → 𝕜) ⧸ M.comap f) ≤ n :=
    finrank_le_of_rank_le (Submodule.rank_quotient_comap_le_of_le hM f)
  have h1 := (M.comap f).finrank_quotient_add_finrank
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ ‖e i‖ = 1)
  simp only [ne_eq]
  rw [finrank_fintype_fun_eq_card] at h1
  rw [card_univ] at h2
  omega

/-- The identity of exponents behind `norm_toLp_mul_weight_mul`. -/
private theorem mul_rpow_mul_rpow_eq {P R t a b : ℝ} (hP : 0 < P) (hR : 0 < R)
    (h : P⁻¹ = R⁻¹ + t) (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * (a ^ (R * t) * b)) ^ P = a ^ R * b ^ P := by
  have hexp : (1 + R * t) * P = R := by
    have : 1 + R * t = R * P⁻¹ := by rw [h, mul_add, mul_inv_cancel₀ hR.ne']
    rw [this, inv_mul_cancel_right₀ hP.ne']
  rw [← mul_assoc, Real.mul_rpow (by positivity) hb]
  nth_rewrite 1 [← Real.rpow_one a]
  rw [← Real.rpow_add_of_nonneg ha zero_le_one (by positivity), ← Real.rpow_mul ha, hexp]

/-- The norm of `(σᵢ |σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^p`, for `1/p = 1/r + 1/q`. -/
private theorem norm_toLp_mul_weight_mul {p q r : ℝ≥0∞} (hP : 0 < p.toReal) (hR : 0 < r.toReal)
    (hinv : p.toReal⁻¹ = r.toReal⁻¹ + q.toReal⁻¹) (σ e : ι → 𝕜) :
    ‖toLp p fun i ↦ σ i * (((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i)‖ =
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [PiLp.norm_eq_sum hP, one_div]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_rpow_mul_rpow_eq hP hR hinv (by positivity) (norm_nonneg _) (norm_nonneg _),
    norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]

/-- The norm of `(|σᵢ|^(r/q) eᵢ)ᵢ` in `ℓ^q`, for `|eᵢ| ≤ 1` and `p ≤ q`. -/
private theorem norm_toLp_weight_mul_le {p q r : ℝ≥0∞} (hP : 0 < p.toReal) (hpq : p ≤ q)
    (σ : ι → 𝕜) {e : ι → 𝕜} (he : ∀ i, ‖e i‖ ≤ 1) :
    ‖toLp q fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜) * e i‖ ≤
      (∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal) ^ q.toReal⁻¹ := by
  rcases eq_or_ne q ∞ with rfl | hq
  · simpa [PiLp.norm_eq_ciSup] using Real.iSup_le he zero_le_one
  have hpq' := ENNReal.toReal_mono hq hpq
  have hQ : 0 < q.toReal := hP.trans_le hpq'
  rw [PiLp.norm_eq_sum hQ, one_div]
  refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_le_sum fun i _ ↦ ?_)
    (by positivity)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    inv_mul_cancel_right₀ hQ.ne']
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (he i) hP.le hpq'

variable [DecidableEq ι]

/-- The lower bound for the restriction of `D_σ` to a subspace of codimension at most `n`, when
`r < ∞`. -/
private theorem exists_norm_toLp_indicator_compl_le_of_ne_top {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [r.HolderTriple q p] (hr : r ≠ ∞) (σ : ι → 𝕜) {n : ℕ}
    {M : Submodule 𝕜 (PiLp q fun _ : ι ↦ 𝕜)} (hM : Module.rank 𝕜 (_ ⧸ M) ≤ n) :
    ∃ s : Finset ι, #s ≤ n ∧ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ ≤
      ‖matrixCLM q p (Matrix.diagonal σ) ∘L M.subtypeL‖ := by
  have hp0 : p ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ q)).ne'
  have hpr : p ≤ r := ENNReal.HolderTriple.le r q p
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top hr hpr)
  have hR : 0 < r.toReal := hP.trans_le (ENNReal.toReal_mono hr hpr)
  have hinv : p.toReal⁻¹ = r.toReal⁻¹ + q.toReal⁻¹ := by
    simp only [← ENNReal.toReal_inv]
    rw [ENNReal.HolderTriple.inv_eq r q p, ENNReal.toReal_add
      (by simpa using (hp0.bot_lt.trans_le hpr).ne') (by simpa using hq0)]
  obtain ⟨e, he, hcard, heM⟩ := exists_weighted_flat_mem hM
    fun i ↦ ((‖σ i‖ ^ (r.toReal * q.toReal⁻¹) : ℝ) : 𝕜)
  refine ⟨({i | ‖e i‖ ≠ 1} : Finset ι), hcard, ?_⟩
  set D := matrixCLM q p (Matrix.diagonal σ)
  have hDx := norm_toLp_mul_weight_mul hP hR hinv σ e
  have hx := norm_toLp_weight_mul_le (r := r) hP (ENNReal.HolderTriple.le q r p) σ he
  set S : ℝ := ∑ i, ‖σ i‖ ^ r.toReal * ‖e i‖ ^ p.toReal
  have hS : 0 ≤ S := sum_nonneg fun i _ ↦ by positivity
  -- Where `‖e i‖ = 1`, the summand of `S` is `‖σ i‖ ^ r`.
  have htail : ‖toLp r (((({i | ‖e i‖ ≠ 1} : Finset ι) : Set ι)ᶜ).indicator σ)‖ ≤
      S ^ r.toReal⁻¹ := by
    classical
    rw [PiLp.norm_toLp_indicator_eq_sum hR, one_div, sum_filter]
    refine Real.rpow_le_rpow (sum_nonneg fun i _ ↦ by positivity) (sum_le_sum fun i _ ↦ ?_)
      (by positivity)
    by_cases hi : ‖e i‖ = 1
    · simp [hi]
    · simpa [hi] using by positivity
  refine htail.trans ?_
  rcases hS.eq_or_lt with hS0 | hS0
  · rw [← hS0, Real.zero_rpow (inv_pos.2 hR).ne']
    exact norm_nonneg (D ∘L M.subtypeL)
  have hle := ((D ∘L M.subtypeL).le_opNorm ⟨_, heM⟩).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg (D ∘L M.subtypeL)))
  refine le_of_mul_le_mul_right (Eq.trans_le ?_ hle) (Real.rpow_pos_of_pos hS0 q.toReal⁻¹)
  rw [← Real.rpow_add hS0, ← hinv, ← hDx]
  congr 1
  ext i
  simp [D, Matrix.mulVec_diagonal]

/-- The lower bound for the restriction of `D_σ` to a subspace of codimension at most `n`, when
`p = q` and hence `r = ∞`. -/
private theorem exists_norm_toLp_top_indicator_compl_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (σ : ι → 𝕜) {n : ℕ} {M : Submodule 𝕜 (PiLp p fun _ : ι ↦ 𝕜)}
    (hM : Module.rank 𝕜 (_ ⧸ M) ≤ n) :
    ∃ s : Finset ι, #s ≤ n ∧ ‖toLp ∞ ((s : Set ι)ᶜ.indicator σ)‖ ≤
      ‖matrixCLM p p (Matrix.diagonal σ) ∘L M.subtypeL‖ := by
  set D := matrixCLM p p (Matrix.diagonal σ)
  set c := ‖D ∘L M.subtypeL‖
  set s : Finset ι := {i | c < ‖σ i‖} with hs
  refine ⟨s, ?_, ?_⟩
  · by_contra! hn
    obtain ⟨e, -, hcard, heM⟩ := exists_weighted_flat_mem hM ((s : Set ι).indicator σ⁻¹)
    -- Some coordinate of `e` in `s` has modulus one; take `j` in `s` with `‖σ j‖` least.
    obtain ⟨i, his, hi⟩ : ∃ i ∈ s, ‖e i‖ = 1 := by
      by_contra! h
      exact (hn.trans_le (card_le_card fun i hi ↦ by simpa using h i hi)).not_ge hcard
    obtain ⟨j, hjs, hj⟩ := s.exists_min_image (fun i ↦ ‖σ i‖) ⟨i, his⟩
    set x : PiLp p fun _ : ι ↦ 𝕜 := toLp p _ with hx
    have hcj : c < ‖σ j‖ := by simpa [hs] using hjs
    have hσ (k : ι) (hk : k ∈ s) : σ k ≠ 0 :=
      norm_pos_iff.1 (((norm_nonneg (D ∘L M.subtypeL)).trans_lt hcj).trans_le (hj k hk))
    have hDx : ‖σ j‖ * ‖x‖ ≤ ‖D x‖ := by
      rw [← norm_norm (σ j), ← norm_smul]
      refine PiLp.norm_mono fun k ↦ ?_
      by_cases hk : k ∈ s
      · simp only [D, ofLp_matrixCLM, Matrix.mulVec_diagonal, PiLp.smul_apply, norm_smul,
          norm_norm, norm_mul]
        exact mul_le_mul_of_nonneg_right (hj k hk) (norm_nonneg _)
      · simp [hx, hk]
    have hx0 : 0 < ‖x‖ := PiLp.norm_pos_of_norm_apply_pos (i := i) <| by
      simp [hx, his, hi, hσ i his]
    exact ((mul_lt_mul_of_pos_right hcj hx0).trans_le hDx).not_ge
      ((D ∘L M.subtypeL).le_opNorm ⟨x, heM⟩)
  · refine (PiLp.norm_toLp _).trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg (D ∘L M.subtypeL))).2
      fun i ↦ ?_)
    by_cases hi : c < ‖σ i‖
    · simp [hs, hi, c]
    · rw [Set.indicator_of_mem (by simpa [hs] using hi)]
      exact not_lt.1 hi

/-- For `p ≤ q`, no subspace of codimension at most `n` does better than deleting entries. -/
private theorem exists_norm_toLp_indicator_compl_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (r : ℝ≥0∞) [hr : r.HolderTriple q p] (σ : ι → 𝕜) (n : ℕ) :
    ∃ s : Finset ι, #s ≤ n ∧ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ ≤
      (matrixCLM q p (Matrix.diagonal σ)).gelfandNumber n := by
  -- The least of the finitely many truncated norms bounds every restriction from below.
  obtain ⟨s, hs, hmin⟩ := ({s | #s ≤ n} : Finset (Finset ι)).exists_min_image
    (fun s ↦ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖) ⟨∅, by simp⟩
  refine ⟨s, by simpa using hs, ?_⟩
  have h0 : 0 ≤ ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ := PiLp.norm_nonneg' _
  lift ‖toLp r ((s : Set ι)ᶜ.indicator σ)‖ to ℝ≥0 using h0 with c
  refine NNReal.coe_le_coe.2 (ContinuousLinearMap.le_gelfandNumber_iff.2 fun M _ hM ↦ ?_)
  obtain ⟨t, ht, hle⟩ : ∃ t : Finset ι, #t ≤ n ∧ ‖toLp r ((t : Set ι)ᶜ.indicator σ)‖ ≤
      ‖matrixCLM q p (Matrix.diagonal σ) ∘L M.subtypeL‖ := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · obtain rfl : p = q := by simpa using hr.inv_eq
      exact exists_norm_toLp_top_indicator_compl_le σ hM
    · exact exists_norm_toLp_indicator_compl_le_of_ne_top hr' σ hM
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

/-- For `1/p = 1/r + 1/q`, the norm of a diagonal operator from `ℓ^q` to `ℓ^p` is the `ℓ^r` norm of
its diagonal. -/
theorem norm_matrixCLM_diagonal (σ : ι → 𝕜) :
    ‖matrixCLM q p (Matrix.diagonal σ)‖ = ‖toLp r σ‖ := by
  obtain ⟨s, hs, h⟩ := (isLeast_singularValue_matrixCLM_diagonal (p := p) (q := q) r σ 0).1
  obtain rfl : s = ∅ := by simpa using hs
  simpa using h.symm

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
    have hp : p⁻¹ ≠ ∞ := by simpa using (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
    simp only [r, one_div, ← ENNReal.toReal_inv, inv_inv]
    exact ENNReal.toReal_sub_of_le (ENNReal.inv_le_inv.2 hpq) hp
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
    hσ (by simpa using hi)

end SNumbers.IsSNumberSequence

end TauCeti
