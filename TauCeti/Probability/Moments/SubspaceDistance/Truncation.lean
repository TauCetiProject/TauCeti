/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubspaceDistance
import TauCeti.Analysis.InnerProductSpace.Projection.SupSpan
import TauCeti.Analysis.Normed.Module.SupSpan
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.Topology.MetricSpace.HausdorffDistance.IsometricMul

/-!
# Distances of random vectors to subspaces by truncation

Let `μ` be a law on `ℂ` and `S` a measurable set such that, under the conditional law `μ[|S]`,
deviations from the mean are almost surely bounded by `b` and have second moment at least
`σ ^ 2`; no moment of `μ` itself is assumed. For a random vector with i.i.d. coordinates of law
`μ`, the distance to a fixed subspace `H` is at least `(1 - ε) σ √d`, where
`d = codim H - (M + 1)` with natural subtraction, outside an event of probability at most
`(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1)`, the binomial bound on the probability that more than
`M` coordinates lie outside `S`, plus `2 exp (-c min (ε² d / K²) (ε d / K))`, with
`K = (b / σ) ^ 2` and `c = 1 / 150528`. For fixed `0 < ε < 1` and fixed `b / σ` the second term
is exponentially small in `d`. When `d` is at least a fixed positive fraction of `codim H`, the
threshold is a fixed fraction of `σ √(codim H)`. For coordinates with finite variance one takes
for `S` a large ball, so that `μ Sᶜ` is small and the conditional variance is close to the
variance.

The argument conditions on the set `T` of coordinates outside `S`: given `T`, the other
coordinates are i.i.d. with the conditional law `μ[|S]`, and the distance to `H` is at least the
distance to the larger subspace spanned by `H`, the coordinate vectors in `T` and the constant
vector of the conditional mean. The sub-Gaussian concentration of distances to subspaces,
in the form `ProbabilityTheory.measureReal_pi_infDist_sub_const_lt_le` for bounded i.i.d.
coordinates, applies to the centred coordinates.

A deterministic shift costs at most one dimension. For `a ≠ 0` the distance from `u + a • x` to a
subspace `U` is `‖a‖` times the distance from `x + a⁻¹ • u` to `U`, which is at least `‖a‖`
times the distance from `x` to the span of `U` and `a⁻¹ • u`. For every `a`, `‖a‖` times this
last distance is at most the distance from `u + a • x` to `U`
(`Submodule.norm_mul_infDist_sup_span_singleton_le_infDist_add_smul`).

## Main results

* `ProbabilityTheory.measure_pi_infDist_lt_le`: for i.i.d. coordinates of an arbitrary law `μ`,
  the distance to `H` falls below `(1 - ε) σ √d`, with `d = codim H - (M + 1)`, with
  probability at most the binomial bound `(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1)` for more
  than `M` coordinates outside `S` plus `2 exp (-c min (ε² d / K²) (ε d / K))`, where `b` and
  `σ` describe the conditional law `μ[|S]`. For fixed `0 < ε < 1` and fixed `b / σ` the second
  term is exponentially small in `d`.
* `ProbabilityTheory.measureReal_pi_infDist_lt_le`: the same bound for the real-valued measure.
* `ProbabilityTheory.HasLaw.measureReal_infDist_add_smul_lt_le_of_pi`: for a fixed subspace `U`
  and any `d' ≤ codim U - 1`, the probability that the distance from `u + a • Y` to `U` is
  strictly less than `‖a‖ (1 - ε) σ √(d' - (M + 1))` is at most the bound above with
  `d' - (M + 1)` in place of `d`. Here `Y` has i.i.d. coordinates of law `μ`, the shift `u` and
  the scalar `a` are deterministic, and both subtractions are natural subtractions.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Communications in Contemporary
  Mathematics 10 (2008), Proposition 5.1.
* C. Bordenave and D. Chafaï, *Around the circular law*, Probability Surveys 9 (2012),
  Lemma 4.13.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- **Distance of a vector with i.i.d. coordinates to a subspace, by truncation.** Let `μ` be a
law on `ℂ` and `S` a measurable set such that, under the conditional law `μ[|S]`, deviations from
the mean are almost surely bounded by `b` and have second moment at least `σ ^ 2`. For a vector
with i.i.d. coordinates of law `μ`, the distance to a subspace `H` falls below `(1 - ε) σ √d`,
where `d = codim H - (M + 1)`, with probability at most
`(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1)`, which bounds the probability that more than `M`
coordinates lie outside `S`, plus `2 exp (-c min (ε² d / K²) (ε d / K))`, where
`K = (b / σ) ^ 2` and `c = 1 / 150528`. -/
theorem measure_pi_infDist_lt_le {μ : Measure ℂ} [IsProbabilityMeasure μ] {S : Set ℂ}
    (hS : MeasurableSet S) {b σ : ℝ≥0} (hb : ∀ᵐ w ∂μ[|S], ‖w - ∫ v, v ∂μ[|S]‖ ≤ b)
    (hvar : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ v, v ∂μ[|S]‖ ^ 2 ∂μ[|S])
    (H : Submodule ℂ (EuclideanSpace ℂ ι)) (M : ℕ) (ε : ℝ) :
    Measure.pi (fun _ : ι ↦ μ) {x | infDist (WithLp.toLp 2 x) (H : Set _) <
        (1 - ε) * σ * √(finrank ℂ Hᗮ - (M + 1) : ℕ)} ≤
      ((Fintype.card ι).choose (M + 1) : ℝ≥0∞) * μ Sᶜ ^ (M + 1) +
        ENNReal.ofReal (2 * Real.exp (-(1 / 150528) *
          min (ε ^ 2 * (finrank ℂ Hᗮ - (M + 1) : ℕ) / (((b : ℝ) / σ) ^ 2) ^ 2)
            (ε * (finrank ℂ Hᗮ - (M + 1) : ℕ) / ((b : ℝ) / σ) ^ 2))) := by
  rcases eq_zero_or_pos σ with rfl | hσ
  · -- For `σ = 0` the event is empty.
    exact le_of_eq_of_le (measure_mono_null (t := ∅) (fun x hx ↦ (lt_irrefl 0
      (infDist_nonneg.trans_lt (hx.trans_eq (by simp)))).elim) measure_empty) zero_le
  -- A positive conditional variance forces `μ S ≠ 0`.
  have hμS : μ S ≠ 0 := fun h ↦ by
    rw [cond_eq_zero_of_meas_eq_zero h, integral_zero_measure] at hvar
    exact (pow_pos (NNReal.coe_pos.2 hσ) 2).not_ge hvar
  classical
  have := cond_isProbabilityMeasure (μ := μ) hμS
  set m := ∫ v, v ∂μ[|S]
  set d := finrank ℂ Hᗮ - (M + 1)
  let e := EuclideanSpace.basisFun ι ℂ
  let c : EuclideanSpace ℂ ι := WithLp.toLp 2 fun _ ↦ m
  -- Enlarge `H` by the coordinate vectors of the large coordinates and the constant mean vector.
  let v (T : Finset ι) (o : Option T) : EuclideanSpace ℂ ι := o.elim c (e ·)
  let W (T : Finset ι) : Submodule ℂ (EuclideanSpace ℂ ι) := H ⊔ Submodule.span ℂ (range (v T))
  let A (T : Finset ι) : Set (ι → ℂ) :=
    {x | infDist (WithLp.toLp 2 fun i ↦ x i - m) (W T : Set _) < (1 - ε) * σ * √d}
  have hsub (T : Finset ι) {v : EuclideanSpace ℂ ι} (hv : v ∈ W T) (x : EuclideanSpace ℂ ι) :
      infDist (x + v) (W T : Set _) ≤ infDist x (W T : Set _) := by
    simpa [infDist_zero_of_mem hv] using AddMemClass.infDist_add_le (W T) x v
  -- Changing the coordinates in `T` moves the vector within `W T`.
  have hAT (T : Finset ι) (x y : ι → ℂ) (hxy : ∀ j ∉ T, x j = y j) (hx : x ∈ A T) : y ∈ A T := by
    have hmem : (WithLp.toLp 2 fun i ↦ y i - m) - (WithLp.toLp 2 fun i ↦ x i - m) ∈ W T := by
      refine Submodule.mem_sup_right (Submodule.span_mono (s := e '' T) (t := range (v T))
        (by rintro _ ⟨j, hj, rfl⟩; exact ⟨some ⟨j, hj⟩, rfl⟩) ?_)
      rw [← OrthonormalBasis.coe_toBasis, Basis.mem_span_image]
      exact fun j hj ↦ by_contra fun hjT ↦ by simp [e, hxy j hjT] at hj
    simpa only [A, mem_ofPred_eq, add_sub_cancel] using
      (hsub T hmem (WithLp.toLp 2 fun i ↦ x i - m)).trans_lt hx
  refine Measure.pi_le_choose_mul_pow_add_of_forall_card_le μ hS hμS M A
    (fun T _ ↦ measurableSet_lt (by fun_prop) measurable_const)
    (fun T _ x y hxy ↦ propext ⟨hAT T x y hxy, hAT T y x fun j hj ↦ (hxy j hj).symm⟩)
    (fun x hx _ ↦ ?_) (fun T hT ↦ ?_)
  · -- The distance to `W T` is at most the distance to `H`.
    have hmem : -c ∈ W (Finset.univ.filter fun j ↦ x j ∉ S) :=
      neg_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨none, rfl⟩))
    have h := hsub _ hmem (WithLp.toLp 2 x)
    rw [← sub_eq_add_neg, ← WithLp.toLp_sub] at h
    exact h.trans_lt (lt_of_le_of_lt (infDist_le_infDist_of_subset
      (SetLike.coe_mono le_sup_left) ⟨0, H.zero_mem⟩) hx)
  · -- Given the large coordinates, the others are bounded with conditional law `μ[|S]`.
    have hd : d ≤ finrank ℂ (W T)ᗮ := by
      have h : _ ≤ finrank ℂ (W T)ᗮ :=
        H.finrank_orthogonal_sub_card_le_finrank_orthogonal_sup_span (v T)
      rw [Fintype.card_option, Fintype.card_coe] at h
      omega
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_pi_infDist_sub_const_lt_le hb hvar (W T) hd ε)

/-- **Distance of a vector with i.i.d. coordinates to a subspace, by truncation**, for the
real-valued measure. This is `ProbabilityTheory.measure_pi_infDist_lt_le` with both sides
converted to real numbers. -/
theorem measureReal_pi_infDist_lt_le {μ : Measure ℂ} [IsProbabilityMeasure μ] {S : Set ℂ}
    (hS : MeasurableSet S) {b σ : ℝ≥0} (hb : ∀ᵐ w ∂μ[|S], ‖w - ∫ v, v ∂μ[|S]‖ ≤ b)
    (hvar : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ v, v ∂μ[|S]‖ ^ 2 ∂μ[|S])
    (H : Submodule ℂ (EuclideanSpace ℂ ι)) (M : ℕ) (ε : ℝ) :
    (Measure.pi fun _ : ι ↦ μ).real {x | infDist (WithLp.toLp 2 x) (H : Set _) <
        (1 - ε) * σ * √(finrank ℂ Hᗮ - (M + 1) : ℕ)} ≤
      (Fintype.card ι).choose (M + 1) * μ.real Sᶜ ^ (M + 1) +
        2 * Real.exp (-(1 / 150528) *
          min (ε ^ 2 * (finrank ℂ Hᗮ - (M + 1) : ℕ) / (((b : ℝ) / σ) ^ 2) ^ 2)
            (ε * (finrank ℂ Hᗮ - (M + 1) : ℕ) / ((b : ℝ) / σ) ^ 2)) := by
  refine (ENNReal.toReal_mono (by finiteness)
    (measure_pi_infDist_lt_le hS hb hvar H M ε)).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp [measureReal_def]

namespace HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℂ} [IsProbabilityMeasure μ]
  {S : Set ℂ} {b σ : ℝ≥0}

open Submodule WithLp in
/-- **Distance of a shifted vector with i.i.d. coordinates to a subspace.** Let `Y` have i.i.d.
coordinates of law `μ`, and let `S` be a measurable set such that, under `μ[|S]`, deviations from
the mean are almost surely bounded by `b` and have second moment at least `σ ^ 2`. For a fixed
subspace `U`, a shift `u` and a scalar `a`, and any `d` at most `codim U - 1`, the distance from
`u + a • Y` to `U` falls below `‖a‖ (1 - ε) σ √(d - (M + 1))` with probability at most
`(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1) + 2 exp (-c min (ε² d' / K²) (ε d' / K))`, where
`d' = d - (M + 1)`, `K = (b / σ) ^ 2` and `c = 1 / 150528`. Both `codim U - 1` and `d'` use
natural subtraction. -/
theorem measureReal_infDist_add_smul_lt_le_of_pi {Y : Ω → ι → ℂ}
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
  refine ((measureReal_mono hsub).trans_eq (hY.measureReal_eq hT)).trans
    ((measureReal_pi_infDist_lt_le hS hb hvar H M ε).trans ?_)
  simp only [neg_mul]
  gcongr

end HasLaw

end ProbabilityTheory
