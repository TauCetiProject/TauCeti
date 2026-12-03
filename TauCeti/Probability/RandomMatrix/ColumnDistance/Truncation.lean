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
This file bounds the probability that some row of `A`, among a chosen family of rows, lies
within `‖a‖ (1 - ε) σ √(d - (M + 1))` of the span of the other chosen rows, where `d` is the
number of columns minus the number of chosen rows. As in
`ProbabilityTheory.measure_pi_infDist_lt_le`, a measurable set `S` describes the truncation:
under `μ[|S]` deviations from the mean are bounded by `b` and have second moment at least
`σ ^ 2`. The bound is the number of chosen rows times the binomial bound
`(card n).choose (M + 1) * μ Sᶜ ^ (M + 1)` plus `2 exp (-c min (ε² d' / K²) (ε d' / K))`, with
`d' = d - (M + 1)`, `K = (b / σ) ^ 2` and `c = 1 / 150528`.

Lower bounds on these distances for square matrices, with the rows of all large minors and a
truncation level growing with the dimension, bound the intermediate singular values from below
through `Matrix.le_singularValues_rev_of_le_infDist_row_span`. This is the input that
`Matrix.log_tail_zero_of_row_distances` needs from the entries to control the logarithmic tails
of singular-value measures at zero in Girko's hermitization.

The deterministic shift costs one dimension: the distance from `u + a • x` to a subspace `U` is
`‖a‖` times the distance from `x + a⁻¹ • u` to `U`, which is at least `‖a‖` times the distance
from `x` to the span of `U` and `a⁻¹ • u`.

## Main results

* `ProbabilityTheory.HasLaw.measureReal_infDist_add_smul_lt_le_of_pi`: the distance of a
  shifted and rescaled random vector with i.i.d. coordinates to a fixed subspace.
* `ProbabilityTheory.HasLaw.measureReal_exists_infDist_row_span_add_smul_lt_le_of_pi`: some
  chosen row of `D + a • X` is close to the span of the other chosen rows.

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

/-- **Distance of a shifted vector with i.i.d. coordinates to a subspace.** Let `Y` have i.i.d.
coordinates of law `μ`, and let `S` be a measurable set such that, under `μ[|S]`, deviations from
the mean are almost surely bounded by `b` and have second moment at least `σ ^ 2`. For a fixed
subspace `U`, a shift `u` and a scalar `a`, and any `d` at most `codim U - 1`, the distance from
`u + a • Y` to `U` falls below `‖a‖ (1 - ε) σ √(d - (M + 1))` with probability at most
`(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1) + 2 exp (-c min (ε² d' / K²) (ε d' / K))`, where
`d' = d - (M + 1)`, `K = (b / σ) ^ 2` and `c = 1 / 150528`. -/
theorem measureReal_infDist_add_smul_lt_le_of_pi {ι : Type*} [Fintype ι] {Y : Ω → ι → ℂ}
    (hY : HasLaw Y (Measure.pi fun _ ↦ μ) P) (hS : MeasurableSet S)
    (hb : ∀ᵐ w ∂μ[|S], ‖w - ∫ v, v ∂μ[|S]‖ ≤ b)
    (hvar : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ v, v ∂μ[|S]‖ ^ 2 ∂μ[|S])
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (u : ι → ℂ) (a : ℂ) {d : ℕ}
    (hd : d ≤ finrank ℂ Uᗮ - 1) (M : ℕ) (ε : ℝ) :
    P.real {ω | infDist (toLp 2 (u + a • Y ω)) (U : Set _) <
        ‖a‖ * ((1 - ε) * σ * √(d - (M + 1) : ℕ))} ≤
      (Fintype.card ι).choose (M + 1) * μ.real Sᶜ ^ (M + 1) +
        2 * Real.exp (-(1 / 150528) *
          min (ε ^ 2 * (d - (M + 1) : ℕ) / (((b : ℝ) / σ) ^ 2) ^ 2)
            (ε * (d - (M + 1) : ℕ) / ((b : ℝ) / σ) ^ 2)) := by
  have := hY.isProbabilityMeasure
  rcases lt_or_ge ε 0 with hε | hε
  · -- For `ε < 0` the exponential term is at least `2`.
    refine measureReal_le_one.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    have hmin : min (ε ^ 2 * (d - (M + 1) : ℕ) / (((b : ℝ) / σ) ^ 2) ^ 2)
        (ε * (d - (M + 1) : ℕ) / ((b : ℝ) / σ) ^ 2) ≤ 0 :=
      (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hε.le (Nat.cast_nonneg _)) (sq_nonneg _))
    have h1 := Real.one_le_exp (x := -(1 / 150528) * min
      (ε ^ 2 * (d - (M + 1) : ℕ) / (((b : ℝ) / σ) ^ 2) ^ 2)
      (ε * (d - (M + 1) : ℕ) / ((b : ℝ) / σ) ^ 2)) (by nlinarith)
    linarith
  -- Enlarge `U` by the rescaled shift; this costs at most one dimension.
  let H := U ⊔ span ℂ {a⁻¹ • toLp 2 u}
  have hH : d - (M + 1) ≤ finrank ℂ Hᗮ - (M + 1) := by
    have h := U.finrank_orthogonal_sub_card_le_finrank_orthogonal_sup_span
      fun _ : Unit ↦ a⁻¹ • toLp 2 u
    rw [range_const, Fintype.card_unit] at h
    -- `H` is the enlarged subspace of `h`.
    have h' : finrank ℂ Uᗮ - 1 ≤ finrank ℂ Hᗮ := h
    omega
  let T : Set (ι → ℂ) := {x | infDist (toLp 2 x) (H : Set _) <
    (1 - ε) * σ * √(finrank ℂ Hᗮ - (M + 1) : ℕ)}
  have hT : MeasurableSet T :=
    measurableSet_lt ((continuous_infDist_pt _).measurable.comp (by fun_prop)) measurable_const
  have hsub : {ω | infDist (toLp 2 (u + a • Y ω)) (U : Set _) <
      ‖a‖ * ((1 - ε) * σ * √(d - (M + 1) : ℕ))} ⊆ Y ⁻¹' T := by
    intro ω hω
    have h := U.norm_mul_infDist_sup_span_singleton_le_infDist_add_smul (toLp 2 u)
      (toLp 2 (Y ω)) a
    rw [← toLp_smul, ← toLp_add] at h
    have hlt := lt_of_mul_lt_mul_left (h.trans_lt hω) (norm_nonneg a)
    -- The threshold is positive, so `1 - ε > 0` and it grows with the dimension.
    have hpos : 0 < (1 - ε) * σ * √(d - (M + 1) : ℕ) := infDist_nonneg.trans_lt hlt
    have hε₁ : 0 < 1 - ε := pos_of_mul_pos_left (pos_of_mul_pos_left hpos
      (Real.sqrt_nonneg _)) σ.coe_nonneg
    refine hlt.trans_le ?_
    gcongr
  refine ((measureReal_mono hsub).trans_eq (hY.measureReal_eq hT)).trans ?_
  have hbound := measure_pi_infDist_lt_le hS hb hvar H M ε
  rw [← ofReal_measureReal (μ := μ) (s := Sᶜ), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow measureReal_nonneg,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity)
    (by positivity)] at hbound
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound).trans ?_
  simp only [neg_mul]
  gcongr

/-- **Row distances of a shifted matrix with i.i.d. entries.** Let `X` have i.i.d. entries of
law `μ`, let `S`, `b` and `σ` describe the truncation as in
`ProbabilityTheory.HasLaw.measureReal_infDist_add_smul_lt_le_of_pi`, and let `A = D + a • X`
for a deterministic matrix `D` and a scalar `a`. For a family `e` of rows, the probability that
some row `e j` lies within `‖a‖ (1 - ε) σ √(d - (M + 1))` of the span of the other rows of the
family, where `d = card n - card r`, is at most `card r` times
`(card n).choose (M + 1) * μ Sᶜ ^ (M + 1) + 2 exp (-c min (ε² d' / K²) (ε d' / K))`, with
`d' = d - (M + 1)`, `K = (b / σ) ^ 2` and `c = 1 / 150528`. -/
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
        (fun l ↦ toLp 2 (A ω (e l))) '' {j}ᶜ :=
    (Set.image_eq_range (fun l ↦ toLp 2 (A ω (e l))) ({j}ᶜ : Set r)).symm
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
