/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubspaceDistance
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments

/-!
# Distances of random vectors to subspaces by truncation

For a complex random vector with i.i.d. coordinates, the distance to a fixed subspace `H` is at
least a fixed fraction of `σ √(codim H)` with probability exponentially close to one, up to the
probability that many coordinates are large. Here `σ ^ 2` bounds below the variance of the
coordinate law conditioned on a set `S` on which it is bounded; no moment of the law itself is
assumed. For coordinates with finite variance one takes for `S` a large ball, so that `μ Sᶜ` is
small and the conditional variance is close to the variance.

The argument conditions on the set `T` of coordinates outside `S`: given `T`, the other
coordinates are i.i.d. with the conditional law `μ[|S]`, and the distance to `H` is at least the
distance to the larger subspace spanned by `H`, the coordinate vectors in `T` and the constant
vector of the conditional mean. The sub-Gaussian concentration of distances to subspaces applies
to the centred bounded coordinates.

## Main results

* `ProbabilityTheory.measureReal_pi_infDist_sub_const_lt_le`: for i.i.d. coordinates whose
  deviations from their mean are bounded by `b` and have second moment at least `σ ^ 2`, the
  distance from the centred vector to a subspace falls below `(1 - ε) σ √d`, with `d` at most
  the codimension, with probability exponentially small in `d`.
* `ProbabilityTheory.measure_pi_infDist_lt_le`: for i.i.d. coordinates of an arbitrary law `μ`,
  the distance to `H` falls below `(1 - ε) σ √(codim H - M - 1)` with probability at most the
  binomial bound for more than `M` coordinates outside `S` plus the same exponential bound,
  where now `b` and `σ` describe the conditional law `μ[|S]`.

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

/-- **Distance concentration for bounded i.i.d. coordinates.** Let `ν` be a law on `ℂ` with mean
`m`, whose deviations from `m` are bounded by `b` and have second moment at least `σ ^ 2`. For a
vector with i.i.d. coordinates of law `ν`, the distance from the centred vector to a subspace `U`
falls below `(1 - ε) σ √d`, for any `d` at most the codimension of `U`, with probability at most
`2 exp (-c min (ε² d / K²) (ε d / K))`, where `K = (b / σ) ^ 2` and `c = 1 / 150528`. -/
theorem measureReal_pi_infDist_sub_const_lt_le {ν : Measure ℂ} [IsProbabilityMeasure ν]
    {b σ : ℝ≥0} (hb : ∀ᵐ w ∂ν, ‖w - ∫ v, v ∂ν‖ ≤ b)
    (hvar : (σ : ℝ) ^ 2 ≤ ∫ w, ‖w - ∫ v, v ∂ν‖ ^ 2 ∂ν)
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) {d : ℕ} (hd : d ≤ finrank ℂ Uᗮ) (ε : ℝ) :
    (Measure.pi fun _ : ι ↦ ν).real
        {x | infDist (WithLp.toLp 2 fun i ↦ x i - ∫ v, v ∂ν) (U : Set _) < (1 - ε) * σ * √d} ≤
      2 * Real.exp (-(1 / 150528) *
        min (ε ^ 2 * d / (((b : ℝ) / σ) ^ 2) ^ 2) (ε * d / ((b : ℝ) / σ) ^ 2)) := by
  set m := ∫ v, v ∂ν
  rcases eq_zero_or_pos σ with rfl | hσ
  · -- For `σ = 0` the event is empty.
    refine (measureReal_mono (s₂ := ∅) fun x hx ↦ ?_).trans
      (by simp only [measureReal_empty]; positivity)
    exact lt_irrefl 0 (infDist_nonneg.trans_lt (hx.trans_eq (by simp)))
  have hσ' : (0 : ℝ) < σ := hσ
  let P := Measure.pi fun _ : ι ↦ ν
  let Z (i : ι) (x : ι → ℂ) : ℂ := (σ : ℝ)⁻¹ • (x i - m)
  have hindep : iIndepFun Z P :=
    iIndepFun_pi (X := fun _ w ↦ (σ : ℝ)⁻¹ • (w - m)) fun _ ↦ by fun_prop
  have hint : Integrable (fun w : ℂ ↦ w) ν := by
    refine (Integrable.of_bound (C := b) (by fun_prop) hb).add (integrable_const m) |>.congr ?_
    exact .of_forall fun w ↦ by simp
  have hZ (i : ι) (u : ℂ) :
      HasSubgaussianMGF (fun x ↦ (star u * Z i x).re) (‖u‖₊ ^ 2 * (b / σ) ^ 2) P := by
    refine hasSubgaussianMGF_re_star_mul_of_norm_le (by fun_prop) ?_ ?_ u
    · filter_upwards [(Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ ν) i).ae hb] with x hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ'.le), NNReal.coe_div,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hx hσ'.le
    · rw [integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i)
        (f := fun w : ℂ ↦ (σ : ℝ)⁻¹ • (w - m)) (by fun_prop), integral_smul,
        integral_sub hint (integrable_const m)]
      simp [m]
  have hvar' (i : ι) : 1 ≤ ∫ x, ‖Z i x‖ ^ 2 ∂P := by
    rw [integral_comp_eval (μ := fun _ : ι ↦ ν) (i := i)
      (f := fun w : ℂ ↦ ‖(σ : ℝ)⁻¹ • (w - m)‖ ^ 2) (by fun_prop)]
    simp only [norm_smul, mul_pow, integral_const_mul, Real.norm_of_nonneg
      (inv_nonneg.2 hσ'.le), inv_pow]
    rwa [le_inv_mul_iff₀ (by positivity), mul_one]
  have h := hindep.measureReal_infDist_lt_one_sub_mul_sqrt_le_of_indepFun_complex hZ hvar'
    (fun _ ↦ U) aemeasurable_const (indepFun_const_left _ _) (.of_forall fun _ ↦ hd) ε
  refine (measureReal_mono fun x hx ↦ ?_).trans (h.trans_eq (by norm_cast))
  have hscale : infDist (WithLp.toLp 2 fun i ↦ Z i x) (U : Set _) =
      (σ : ℝ)⁻¹ * infDist (WithLp.toLp 2 fun i ↦ x i - m) (U : Set _) := by
    rw [← infDist_smul_of_smul_mem (fun t _ ξ hξ ↦ U.smul_of_tower_mem t hξ)
      (inv_pos.2 hσ'), ← WithLp.toLp_smul]
    simp only [Z, Pi.smul_def]
  simp only [mem_ofPred_eq] at hx ⊢
  rw [hscale, inv_mul_lt_iff₀ hσ']
  linarith

/-- **Distance of a vector with i.i.d. coordinates to a subspace, by truncation.** Let `μ` be a
law on `ℂ` and `S` a measurable set on which the conditional law `μ[|S]` has deviations from its
mean bounded by `b`, with second moment at least `σ ^ 2`. For a vector with i.i.d. coordinates of
law `μ`, the distance to a subspace `H` falls below `(1 - ε) σ √d`, where
`d = codim H - (M + 1)`, with probability at most `(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1)`,
which bounds the probability that more than `M` coordinates lie outside `S`, plus
`2 exp (-c min (ε² d / K²) (ε d / K))`, where `K = (b / σ) ^ 2` and `c = 1 / 150528`. -/
theorem measure_pi_infDist_lt_le {μ : Measure ℂ} [IsProbabilityMeasure μ] {S : Set ℂ}
    (hS : MeasurableSet S) {b σ : ℝ≥0} (hb : ∀ w ∈ S, ‖w - ∫ v, v ∂μ[|S]‖ ≤ b)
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
    simpa [infDist_zero_of_mem hv] using AddSubmonoidClass.infDist_add_le (W T) x v
  refine Measure.pi_le_choose_mul_pow_add_of_forall_card_le μ hS hμS M A
    (fun T ↦ measurableSet_lt (by fun_prop) measurable_const) (fun T x y hxy hx ↦ ?_)
    (fun x hx _ ↦ ?_) (fun T hT ↦ ?_)
  · -- Changing the coordinates in `T` moves the vector within `W T`.
    have hmem : (WithLp.toLp 2 fun i ↦ y i - m) - (WithLp.toLp 2 fun i ↦ x i - m) ∈ W T := by
      refine Submodule.mem_sup_right (Submodule.span_mono (s := e '' T) (t := range (v T))
        (by rintro _ ⟨j, hj, rfl⟩; exact ⟨some ⟨j, hj⟩, rfl⟩) ?_)
      rw [← OrthonormalBasis.coe_toBasis, Basis.mem_span_image]
      exact fun j hj ↦ by_contra fun hjT ↦ by simp [e, hxy j hjT] at hj
    simpa only [A, mem_ofPred_eq, add_sub_cancel] using
      (hsub T hmem (WithLp.toLp 2 fun i ↦ x i - m)).trans_lt hx
  · -- The distance to `W T` is at most the distance to `H`.
    have hmem : -c ∈ W (Finset.univ.filter fun j ↦ x j ∉ S) :=
      neg_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨none, rfl⟩))
    have h := hsub _ hmem (WithLp.toLp 2 x)
    rw [← sub_eq_add_neg, ← WithLp.toLp_sub] at h
    exact h.trans_lt (lt_of_le_of_lt (infDist_le_infDist_of_subset
      (SetLike.coe_mono le_sup_left) ⟨0, H.zero_mem⟩) hx)
  · -- Given the large coordinates, the others are bounded with conditional law `μ[|S]`.
    have hd : d ≤ finrank ℂ (W T)ᗮ := by
      have h₁ : finrank ℂ (W T) ≤ finrank ℂ H + finrank ℂ (Submodule.span ℂ (range (v T))) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
      have h₂ := finrank_range_le_card (R := ℂ) (v T)
      rw [Set.finrank, Fintype.card_option, Fintype.card_coe] at h₂
      have h₃ := (W T).finrank_add_finrank_orthogonal
      have h₄ := H.finrank_add_finrank_orthogonal
      omega
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_pi_infDist_sub_const_lt_le ((ae_cond_mem hS).mono hb) hvar (W T) hd ε)

end ProbabilityTheory
