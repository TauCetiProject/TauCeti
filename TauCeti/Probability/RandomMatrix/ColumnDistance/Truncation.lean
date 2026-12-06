/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubspaceDistance.Truncation
public import TauCeti.Probability.RandomMatrix.ColumnDistance.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.SupSpan
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.HasLaw

/-!
# Row distances of shifted matrices with i.i.d. entries of an arbitrary law

Let the entries of a random matrix `X` be independent with a common law `μ` on `ℂ`, of which no
moment is assumed, and let `A = D + a • X` for a deterministic matrix `D` and a scalar `a`.
This file bounds the probability that some row of `A`, among `card r` distinct chosen rows, has
distance strictly less than `‖a‖ (1 - ε) σ √(d - (M + 1))` to the span of the other chosen rows,
where `d` is the number of columns minus the number of chosen rows. As in
`ProbabilityTheory.measure_pi_infDist_lt_le`, a measurable set `S` describes the truncation:
under `μ[|S]` deviations from the mean are bounded by `b` and have second moment at least
`σ ^ 2`. The bound is `card r * (β + γ)`: the number of chosen rows times the sum of the binomial
term `β = (card n).choose (M + 1) * μ Sᶜ ^ (M + 1)` and the exponential term
`γ = 2 exp (-c min (ε² d' / K²) (ε d' / K))`, with `d' = d - (M + 1)`, `K = (b / σ) ^ 2` and
`c = 1 / 150528`. Both `d` and `d'` use natural subtraction, so they are zero when the subtracted
count is at least the dimension.

For square matrices of size `N + 1`, these finite-dimensional bounds, with a truncation level
growing with the dimension, are only the input to a summability (Borel–Cantelli) argument over
`N`. That argument is what gives, for almost every realization, the row-distance hypothesis of
`Matrix.log_tail_zero_of_row_distances`: for all large `N` and every number `k` of deleted rows
with `k₀ N ≤ k ≤ N / 2`, for a cutoff function `k₀ : ℕ → ℕ`, one family of all but `k` rows,
with all columns kept, whose distances to the spans of the other rows of the family are at least
`c₀ √((k + 1) / (N + 1))` for a constant `c₀ > 0`. That theorem turns these distances into lower
bounds on the intermediate singular values through
`Matrix.le_singularValues_rev_of_le_infDist_row_span`. When, in addition, the cutoff satisfies
`k₀ N log (N + 1) / (N + 1) → 0` and the least singular value is eventually at least
`(N + 1) ^ (-B)` for some `B`, it shows that the logarithmic tails of the singular-value measures
vanish at zero, as needed in Girko's hermitization.

The rows of `X` are independent, so given the other chosen rows of `A`, the row `Y` of `X` behind
a chosen row still has i.i.d. coordinates of law `μ`; that row of `A` is `u + a • Y`, where `u` is
the corresponding deterministic row of `D`.
`ProbabilityTheory.HasLaw.measureReal_infDist_add_smul_lt_le_of_pi` applies to it; absorbing the
shift costs at most one dimension.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_exists_infDist_row_span_add_smul_lt_le_of_pi`: an upper
  bound on the probability that some row of `D + a • X`, among an injective family of chosen
  rows, has distance strictly less than the threshold to the span of the other chosen rows.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Communications in Contemporary
  Mathematics 10 (2008), Proposition 5.1.
* C. Bordenave and D. Chafaï, *Around the circular law*, Probability Surveys 9 (2012),
  Lemma 4.13 and §4.2.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Submodule WithLp
open scoped ENNReal NNReal

namespace ProbabilityTheory.HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℂ} [IsProbabilityMeasure μ]
  {S : Set ℂ} {b σ : ℝ≥0}

/-- **Row distances of a shifted matrix with i.i.d. entries.** Let `X` have i.i.d. entries of
law `μ`, let `S`, `b` and `σ` describe the truncation as in
`ProbabilityTheory.HasLaw.measureReal_infDist_add_smul_lt_le_of_pi`, and let `A = D + a • X`
for a deterministic matrix `D` and a scalar `a`. For an injective family `e` of rows, the
probability that some row `e j` has distance strictly less than `‖a‖ (1 - ε) σ √(d - (M + 1))` to
the span of the other rows of the family, where `d = card n - card r`, is at most
`card r * (β + γ)`, with the binomial term `β = (card n).choose (M + 1) * μ Sᶜ ^ (M + 1)`, the
exponential term `γ = 2 exp (-c min (ε² d' / K²) (ε d' / K))`, `d' = d - (M + 1)`,
`K = (b / σ) ^ 2` and `c = 1 / 150528`. Both `d` and `d'` use natural subtraction. -/
theorem measureReal_exists_infDist_row_span_add_smul_lt_le_of_pi {m n r : Type*} [Fintype m]
    [Fintype n] [Fintype r] {X : Ω → m × n → ℂ} (hX : HasLaw X (Measure.pi fun _ ↦ μ) P)
    (hS : MeasurableSet S) (hb : ∀ᵐ w ∂μ[|S], ‖w - ∫ v, v ∂μ[|S]‖ ≤ b)
    (hvar : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ v, v ∂μ[|S]‖ ^ 2 ∂μ[|S])
    (D : Matrix m n ℂ) (a : ℂ) (e : r ↪ m) (M : ℕ) (ε : ℝ) :
    let A (ω : Ω) : Matrix m n ℂ := D + a • Matrix.of fun i k ↦ X ω (i, k)
    P.real {ω | ∃ j : r, infDist (toLp 2 (A ω (e j)))
      (span ℂ ((fun l ↦ toLp 2 (A ω (e l))) '' {j}ᶜ) : Set (EuclideanSpace ℂ n)) <
        ‖a‖ * ((1 - ε) * σ * √(Fintype.card n - Fintype.card r - (M + 1) : ℕ))} ≤
      Fintype.card r * ((Fintype.card n).choose (M + 1) * μ.real Sᶜ ^ (M + 1) +
        2 * Real.exp (-(1 / 150528) *
          min (ε ^ 2 * (Fintype.card n - Fintype.card r - (M + 1) : ℕ) /
              (((b : ℝ) / σ) ^ 2) ^ 2)
            (ε * (Fintype.card n - Fintype.card r - (M + 1) : ℕ) / ((b : ℝ) / σ) ^ 2))) := by
  intro A
  classical
  have := hX.isProbabilityMeasure
  obtain ⟨hind, hentry⟩ := TauCeti.Probability.hasLaw_pi_iff.1 hX
  set t := ‖a‖ * ((1 - ε) * σ * √(Fintype.card n - Fintype.card r - (M + 1) : ℕ))
  -- The chosen rows are the columns of an `n × r` matrix with independent entries.
  let B (ω : Ω) : Matrix n r ℂ := fun k l ↦ A ω (e l) k
  have hB (ω : Ω) (k : n) (l : r) : B ω k l = D (e l) k + a * X ω (e l, k) := by
    simp [B, A]
  have hBind : iIndepFun (fun kl : n × r ↦ fun ω ↦ B ω kl.1 kl.2) P := by
    have h := hind.precomp (g := fun kl : n × r ↦ (e kl.2, kl.1)) fun x y hxy ↦ by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hxy
      exact Prod.ext hxy.2 hxy.1
    simpa only [hB, Function.comp_def] using
      h.comp (fun kl : n × r ↦ fun z : ℂ ↦ D (e kl.2) kl.1 + a * z) fun _ ↦ by fun_prop
  have hBm : AEMeasurable B P := by
    refine AEMeasurable.of_eval fun k ↦ AEMeasurable.of_eval fun l ↦ ?_
    simp only [hB]
    exact (by fun_prop : Measurable fun x : m × n → ℂ ↦ D (e l) k + a * x (e l, k))
      |>.comp_aemeasurable hX.aemeasurable
  have hrange (ω : Ω) (j : r) :
      range (fun l : {l // l ≠ j} ↦ toLp 2 fun k ↦ B ω k l) =
        (fun l ↦ toLp 2 (A ω (e l))) '' {j}ᶜ := by
    ext x
    simp [B]
  refine (measureReal_mono (s₂ := ⋃ j : r, {ω | infDist (toLp 2 fun k ↦ B ω k j)
    (span ℂ (range fun l : {l // l ≠ j} ↦ toLp 2 fun k ↦ B ω k l) :
      Set (EuclideanSpace ℂ n)) < t}) ?_).trans
    (P.measureReal_iUnion_fintype_le_card_mul fun j ↦ ?_)
  · rintro ω ⟨j, hj⟩
    refine mem_iUnion.2 ⟨j, ?_⟩
    rw [mem_ofPred_eq, hrange]
    exact hj
  refine hBind.measureReal_infDist_col_span_lt_le_of_forall hBm j fun v ↦ ?_
  -- Given the other rows, row `e j` of `X` has i.i.d. coordinates of law `μ`.
  have hY : HasLaw (fun ω k ↦ X ω (e j, k)) (Measure.pi fun _ ↦ μ) P :=
    TauCeti.Probability.hasLaw_pi_iff.2 ⟨hind.precomp (g := fun k ↦ (e j, k))
      fun _ _ h ↦ congrArg Prod.snd h, fun k ↦ hentry (e j, k)⟩
  have hcol (ω : Ω) : (fun k ↦ B ω k j) = D (e j) + a • fun k ↦ X ω (e j, k) := by
    funext k
    simp [hB]
  have hd : Fintype.card n - Fintype.card r ≤ finrank ℂ (span ℂ (range v))ᗮ - 1 := by
    have h := finrank_orthogonal_sub_card_le_finrank_orthogonal_sup_span (𝕜 := ℂ) ⊥ v
    rw [bot_orthogonal_eq_top, finrank_top, bot_sup_eq, finrank_euclideanSpace] at h
    have hcard : Fintype.card {l // l ≠ j} = Fintype.card r - 1 := by
      simp [Fintype.card_subtype_compl]
    have hr := Fintype.card_pos_iff.2 ⟨j⟩
    omega
  simpa only [hcol] using
    hY.measureReal_infDist_add_smul_lt_le_of_pi hS hb hvar _ (D (e j)) a hd M ε

end ProbabilityTheory.HasLaw
