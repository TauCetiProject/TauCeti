/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.CubicalGrid.SkeletonRetraction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Averaging the retraction onto a skeleton over the translates of a grid

The retraction `ψ = TauCeti.gridRetraction ε j` onto the `j`-skeleton of the cubical grid of side
`ε` in `ℝⁿ` has differential at most `√n ε / ρ(x)`, where `ρ(x) = TauCeti.gridDualDist ε j x` is the
distance of `x` to the dual skeleton, along which `ψ` is singular. A single measure may well
charge the dual skeleton or concentrate near it. This file proves the averaging argument of Federer
and Fleming: it is harmless for most translates of the grid.

The dual skeleton has codimension `j + 1`, so for `0 ≤ p < j + 1` the function `(ε / ρ)ᵖ` is
integrable over a cube of the grid, and by periodicity its average over the translations
`a ∈ (0, ε]ⁿ` satisfies, uniformly in `x` and `ε`,

`⨍ (ε / ρ(x - a))ᵖ da ≤ C(n, j, p)`, `C(n, j, p) = (n choose j + 1) (2^q / (1 - q))^(j + 1)`,
`q = p / (j + 1)`

(`TauCeti.setLIntegral_div_gridDualDist_rpow_le`). By Tonelli's theorem, for finitely many finite
measures `μ₁, …, μ_N` on `ℝⁿ` there is one translation `a` with

`∫ (ε / ρ(x - a))ᵖ dμᵢ(x) ≤ N C(n, j, p) μᵢ(ℝⁿ)` for all `i`,

such that moreover no `μᵢ` charges the translated dual skeleton
(`TauCeti.exists_translate_lintegral_div_gridDualDist_rpow_le`). Hence
`∫ ‖Dψ(x - a)‖ᵖ dμᵢ(x) ≤ n^(p / 2) N C(n, j, p) μᵢ(ℝⁿ)`
(`TauCeti.exists_translate_lintegral_norm_fderiv_gridRetraction_rpow_le`).
In the deformation theorem `j = p = k`, and the measures are the mass measures of a `k`-current and
of its boundary. The constants do not depend on the side `ε`.

## The proof of the average

At least `j + 1` coordinates `i` of `x` satisfy `d(xᵢ) ≤ ρ(x)`, where `d` is the distance to the
nearest midpoint. So `(ε / ρ(x))ᵖ` is at most `∏ i ∈ S, (ε / d(xᵢ))^q` for some set `S` of `j + 1`
coordinates. Such a product integrates coordinate by coordinate, and
`∫ t in (0, ε], (ε / d(t))^q = ε 2^q / (1 - q)` is finite because `q < 1`.

## References

* H. Federer, *Geometric Measure Theory*, 4.2.6–4.2.9 (the deformation theorem).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §4 (the deformation theorem).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ε p q : ℝ} {n : ℕ} {j : Fin n}

/-! ### The average on the line -/

/-- The kernel `(ε / ‖b‖) ^ q` on the circle of length `ε`. -/
private theorem lintegral_addCircle_div_norm_rpow (hε : 0 < ε) (hq1 : q < 1) :
    haveI : Fact (0 < ε) := ⟨hε⟩
    ∫⁻ b : AddCircle ε, (ENNReal.ofReal ε / ENNReal.ofReal ‖b‖) ^ q =
      ENNReal.ofReal ε * ENNReal.ofReal (2 ^ q / (1 - q)) := by
  have : Fact (0 < ε) := ⟨hε⟩
  have hs : -(Module.finrank ℝ ℝ : ℝ) < -q := by simpa using hq1
  have hint := integral_norm_rpow_ball (E := ℝ) (mu := volume) hs (half_pos hε).le
  have hball : Ioc (-(ε / 2)) (-(ε / 2) + ε) =ᵐ[volume] Metric.ball (0 : ℝ) (ε / 2) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add, show -(ε / 2) + ε = ε / 2 by ring]
    exact Ioo_ae_eq_Ioc.symm
  rw [← AddCircle.lintegral_preimage ε (-(ε / 2)), setLIntegral_congr hball]
  have hcongr : ∀ᵐ a : ℝ ∂volume.restrict (Metric.ball (0 : ℝ) (ε / 2)),
      (ENNReal.ofReal ε / ENNReal.ofReal ‖(a : AddCircle ε)‖) ^ q =
        ENNReal.ofReal (ε ^ q * ‖a‖ ^ (-q)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with a ha ha0
    have ha' : |a| ≤ |ε| / 2 := by
      rw [abs_of_pos hε]; simpa using (mem_ball_zero_iff.1 ha).le
    have hpos : 0 < |a| := abs_pos.2 ha0
    rw [(AddCircle.norm_coe_eq_abs_iff ε hε.ne').2 ha', ← ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_rpow_of_pos (by positivity), Real.div_rpow hε.le hpos.le,
      Real.norm_eq_abs, Real.rpow_neg hpos.le, div_eq_mul_inv]
  rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_norm_rpow_ball hs).const_mul _) (ae_of_all _ fun a ↦ by positivity),
    integral_const_mul, hint, ← ENNReal.ofReal_mul hε.le]
  congr 1
  have h2 : (volume : Measure ℝ).real (Metric.ball 0 1) = 2 := by
    simp [Measure.real, Real.volume_ball]
  have : 0 < 1 - q := by linarith
  rw [h2, Module.finrank_self, Nat.cast_one, one_mul, ← sub_eq_add_neg,
    Real.div_rpow hε.le zero_le_two, Real.rpow_sub hε, Real.rpow_sub two_pos, Real.rpow_one,
    Real.rpow_one]
  have := Real.rpow_pos_of_pos hε q
  have := Real.rpow_pos_of_pos two_pos q
  field

/-- The average over the translations of the grid of the line of `(ε / d) ^ q`, with `d` the
distance to the midpoints, does not depend on the point. -/
theorem setLIntegral_div_gridMidpointDist_rpow (hq1 : q < 1) (ε t : ℝ) :
    ∫⁻ a in Ioc 0 ε, (ENNReal.ofReal ε / ENNReal.ofReal (gridMidpointDist ε (t - a))) ^ q =
      ENNReal.ofReal ε * ENNReal.ofReal (2 ^ q / (1 - q)) := by
  rcases le_or_gt ε 0 with hε | hε
  · simp [Ioc_eq_empty_of_le hε, ENNReal.ofReal_of_nonpos hε]
  have : Fact (0 < ε) := ⟨hε⟩
  have h := AddCircle.lintegral_preimage ε 0 fun b ↦
    (ENNReal.ofReal ε / ENNReal.ofReal ‖((t - ε / 2 : ℝ) : AddCircle ε) - b‖) ^ q
  rw [lintegral_sub_left_eq_self
    (fun b : AddCircle ε ↦ (ENNReal.ofReal ε / ENNReal.ofReal ‖b‖) ^ q),
    lintegral_addCircle_div_norm_rpow hε hq1, zero_add] at h
  rw [← h]
  refine lintegral_congr fun a ↦ ?_
  rw [gridMidpointDist_def, ← AddCircle.coe_sub, sub_right_comm]

/-! ### The average over the translations of a cubical grid -/

/-- The cube `(0, ε]ⁿ` of translations of the cubical grid of side `ε`. -/
def gridTranslations (ε : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {a | ∀ i, a i ∈ Ioc 0 ε}

@[simp]
theorem mem_gridTranslations {a : EuclideanSpace ℝ (Fin n)} :
    a ∈ gridTranslations ε n ↔ ∀ i, a i ∈ Ioc 0 ε :=
  Iff.rfl

private theorem gridTranslations_eq_preimage (ε : ℝ) (n : ℕ) :
    gridTranslations ε n = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin n ↦ Ioc 0 ε) := by
  ext a
  simp

/-- The cube of translations is measurable. -/
theorem measurableSet_gridTranslations (ε : ℝ) (n : ℕ) : MeasurableSet (gridTranslations ε n) := by
  rw [gridTranslations_eq_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin n)).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)

private theorem setLIntegral_gridTranslations {f : Fin n → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ a in gridTranslations ε n, ∏ i, f i (a i) = ∏ i, ∫⁻ t in Ioc 0 ε, f i t := by
  rw [gridTranslations_eq_preimage, (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage
    (f := fun a ↦ ∏ i, f i (a i)) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    (Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)), volume_pi,
    Measure.restrict_pi_pi, lintegral_fintype_prod_eq_prod _ hf]

/-- The cube of translations of the grid of side `ε` has volume `εⁿ`. -/
@[simp]
theorem volume_gridTranslations (ε : ℝ) (n : ℕ) :
    volume (gridTranslations ε n) = ENNReal.ofReal ε ^ n := by
  have h := setLIntegral_gridTranslations (ε := ε) (n := n) (f := fun _ _ ↦ 1)
    fun _ ↦ measurable_const
  simpa using h

private theorem volume_gridTranslations_ne_top (ε : ℝ) (n : ℕ) :
    volume (gridTranslations ε n) ≠ ∞ := by
  rw [volume_gridTranslations]
  finiteness

/-- The constant `(n choose j + 1) (2^q / (1 - q))^(j + 1)`, `q = p / (j + 1)`, bounding the average
of the `p`-th power of `ε / ρ` over the translations of a cubical grid, where `ρ` is the distance to
the dual skeleton of codimension `j + 1`. -/
noncomputable def gridAverageConst (n j : ℕ) (p : ℝ) : ℝ :=
  n.choose (j + 1) * (2 ^ (p / (j + 1)) / (1 - p / (j + 1))) ^ (j + 1)

theorem gridAverageConst_def (n j : ℕ) (p : ℝ) : gridAverageConst n j p =
    n.choose (j + 1) * (2 ^ (p / (j + 1)) / (1 - p / (j + 1))) ^ (j + 1) := (rfl)

/-- Pointwise, `(ε / ρ(x)) ^ p` is at most a sum of products over `j + 1` coordinates. -/
private theorem div_gridDualDist_rpow_le (hp : 0 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j x)) ^ p ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∏ i ∈ S,
        (ENNReal.ofReal ε / ENNReal.ofReal (gridMidpointDist ε (x i))) ^ (p / (j + 1)) := by
  have hj : (j : ℕ) < (Finset.univ.filter fun i ↦
      gridMidpointDist ε (x i) ≤ gridDualDist ε j x).card := by
    rw [← orderStatistic_le_iff, ← gridDualDist_def]
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hj)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ S, hcard⟩))
  have hj0 : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  calc (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j x)) ^ p
      = ∏ _i ∈ S, (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j x)) ^ (p / (j + 1)) := by
        rw [Finset.prod_const, hcard, ← ENNReal.rpow_mul_natCast]
        congr 1
        push_cast
        field
    _ ≤ _ := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have := (Finset.mem_filter.1 (hS hi)).2
        gcongr

/-- **The average over the translates of a grid**: for `0 ≤ p < j + 1` the average of
`(ε / ρ(x - a)) ^ p` over the translations `a ∈ (0, ε]ⁿ`, where `ρ` is the distance to the dual
skeleton of codimension `j + 1`, is at most `TauCeti.gridAverageConst n j p`, uniformly in `x`
and `ε`. -/
theorem setLIntegral_div_gridDualDist_rpow_le (hp : 0 ≤ p) (hpj : p < j + 1) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ a in gridTranslations ε n,
        (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a))) ^ p ≤
      ENNReal.ofReal (gridAverageConst n j p) * volume (gridTranslations ε n) := by
  classical
  set q := p / (j + 1) with hq
  have hq1 : q < 1 := (div_lt_one (by positivity)).2 hpj
  set K := ENNReal.ofReal (2 ^ q / (1 - q))
  let g (i : Fin n) (t : ℝ) : ℝ≥0∞ :=
    (ENNReal.ofReal ε / ENNReal.ofReal (gridMidpointDist ε (x i - t))) ^ q
  have hg (i : Fin n) : Measurable (g i) := by fun_prop
  have hS {S : Finset (Fin n)} (hcard : S.card = j + 1) :
      ∫⁻ a in gridTranslations ε n, ∏ i ∈ S, g i (a i) =
        K ^ (j + 1 : ℕ) * ENNReal.ofReal ε ^ n := by
    have h := setLIntegral_gridTranslations (ε := ε) (f := fun i ↦ if i ∈ S then g i else 1)
      fun i ↦ by split_ifs; exacts [hg i, measurable_const]
    have h1 (a : EuclideanSpace ℝ (Fin n)) :
        ∏ i, (if i ∈ S then g i else 1) (a i) = ∏ i ∈ S, g i (a i) := by
      rw [← Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hi]]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have h2 (i : Fin n) : ∫⁻ t in Ioc 0 ε, (if i ∈ S then g i else 1) t =
        (if i ∈ S then K else 1) * ENNReal.ofReal ε := by
      split_ifs
      · rw [setLIntegral_div_gridMidpointDist_rpow hq1, mul_comm]
      · simp
    simp only [h1, h2] at h
    rw [h, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.prod_const, hcard, Finset.card_univ, Fintype.card_fin]
  calc _ ≤ ∫⁻ a in gridTranslations ε n,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), ∏ i ∈ S, g i (a i) :=
        lintegral_mono fun a ↦ div_gridDualDist_rpow_le hp (x - a)
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1),
          K ^ (j + 1 : ℕ) * ENNReal.ofReal ε ^ n := by
        rw [lintegral_finsetSum _ fun _ _ ↦ Finset.measurable_prod _ fun i _ ↦ by fun_prop]
        exact Finset.sum_congr rfl fun _ h ↦ hS (Finset.mem_powersetCard.1 h).2
    _ = _ := by
        have h1 : 0 ≤ 2 ^ q / (1 - q) := div_nonneg (by positivity) (by linarith)
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          volume_gridTranslations, gridAverageConst_def, ← hq,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow h1,
          nsmul_eq_mul, mul_assoc]

/-! ### A good translation of the grid -/

private theorem measurable_div_gridDualDist_rpow (ε p : ℝ) (j : Fin n) :
    Measurable fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (z.2 - z.1))) ^ p := by
  fun_prop

/-- Tonelli's theorem for the average of `TauCeti.setLIntegral_div_gridDualDist_rpow_le`. -/
private theorem setLIntegral_lintegral_div_gridDualDist_rpow_le (hp : 0 ≤ p)
    (hpj : p < j + 1) (ε : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    ∫⁻ a in gridTranslations ε n,
        ∫⁻ x, (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a))) ^ p ∂μ ≤
      ENNReal.ofReal (gridAverageConst n j p) * volume (gridTranslations ε n) * μ univ := by
  rw [lintegral_lintegral_swap (measurable_div_gridDualDist_rpow ε p j).aemeasurable]
  exact (lintegral_mono fun x ↦ setLIntegral_div_gridDualDist_rpow_le hp hpj ε x).trans_eq
    (lintegral_const _)

/-- **Almost every translate of the dual skeleton is null** for a given s-finite measure. -/
theorem ae_ae_gridDualDist_sub_pos (ε : ℝ) (j : Fin n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ] :
    ∀ᵐ a ∂volume.restrict (gridTranslations ε n), ∀ᵐ x ∂μ, 0 < gridDualDist ε j (x - a) := by
  rcases le_or_gt ε 0 with hε | hε
  · have h : gridTranslations ε n = ∅ :=
      eq_empty_of_forall_notMem fun a ha ↦ (((ha j).1.trans_le (ha j).2).trans_le hε).false
    simp [h]
  wlog hμ : IsFiniteMeasure μ generalizing μ
  · simpa only [ae_toFinite] using this μ.toFinite inferInstance
  have hhalf : (1 / 2 : ℝ) < j + 1 := by linarith [(j : ℕ).cast_nonneg (α := ℝ)]
  have hmeas := measurable_div_gridDualDist_rpow ε (1 / 2) j
  have hV := volume_gridTranslations_ne_top ε n
  have h := ae_lt_top hmeas.lintegral_prod_right' (ne_top_of_le_ne_top (by finiteness)
    (setLIntegral_lintegral_div_gridDualDist_rpow_le one_half_pos.le hhalf ε μ))
  filter_upwards [h] with a ha
  filter_upwards [ae_lt_top (hmeas.comp measurable_prodMk_left) ha.ne] with x hx
  refine (gridDualDist_nonneg ε j _).lt_of_ne' fun h0 ↦ hx.ne ?_
  simp [h0, ENNReal.div_zero, hε]

/-- **A good translation of the grid**: let `μᵢ`, `i ∈ ι`, be finitely many finite measures on `ℝⁿ`
and `0 ≤ p < j + 1`. There is a translation `a ∈ (0, ε]ⁿ` such that no `μᵢ` charges the translate by
`a` of the dual skeleton of codimension `j + 1` of the grid of side `ε`, and such that the integral
of `(ε / ρ(x - a)) ^ p` against each `μᵢ`, where `ρ` is the distance to the dual skeleton, is at
most `#ι * TauCeti.gridAverageConst n j p` times the total mass of `μᵢ`. -/
theorem exists_translate_lintegral_div_gridDualDist_rpow_le {ι : Type*} [Fintype ι] (hε : 0 < ε)
    (hp : 0 ≤ p) (hpj : p < j + 1) (μ : ι → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ a ∈ gridTranslations ε n, ∀ i, (∀ᵐ x ∂μ i, 0 < gridDualDist ε j (x - a)) ∧
      ∫⁻ x, (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a))) ^ p ∂μ i ≤
        Fintype.card ι * ENNReal.ofReal (gridAverageConst n j p) * μ i univ := by
  let F (i : ι) (a : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    ∫⁻ x, (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a))) ^ p ∂μ i
  have hF (i : ι) : Measurable (F i) :=
    (measurable_div_gridDualDist_rpow ε p j).lintegral_prod_right'
  set V := volume (gridTranslations ε n) with hV
  set C := ENNReal.ofReal (gridAverageConst n j p)
  have hV0 : V ≠ 0 := by simp [hV, hε]
  have : IsFiniteMeasure (volume.restrict (gridTranslations ε n)) :=
    isFiniteMeasure_restrict.2 (volume_gridTranslations_ne_top ε n)
  -- Average the sum of the normalized integrals.
  have hsum : ∫⁻ a in gridTranslations ε n, ∑ i, F i a / μ i univ ≤ Fintype.card ι * C * V := by
    rw [lintegral_finsetSum _ fun i _ ↦ (hF i).div_const _]
    refine (Finset.sum_le_card_nsmul _ _ (C * V) fun i _ ↦ ?_).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul, mul_assoc])
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hF i)]
    calc _ ≤ C * V * μ i univ * (μ i univ)⁻¹ := by
          gcongr
          exact setLIntegral_lintegral_div_gridDualDist_rpow_le hp hpj ε (μ i)
      _ ≤ C * V := by
          rw [mul_assoc]
          exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
  have hae := (ae_restrict_mem (μ := volume) (measurableSet_gridTranslations ε n)).and
    (ae_all_iff.2 fun i ↦ ae_ae_gridDualDist_sub_pos ε j (μ i))
  obtain ⟨a, haN, haG⟩ := exists_notMem_null_le_laverage (Measure.restrict_eq_zero.not.2 hV0)
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ((hF i).div_const (μ i univ)).aemeasurable)
    hae
  obtain ⟨ha, hpos⟩ := not_not.1 haN
  refine ⟨a, ha, fun i ↦ ⟨hpos i, ?_⟩⟩
  have hle : F i a / μ i univ ≤ Fintype.card ι * C := by
    refine (Finset.single_le_sum (f := fun i ↦ F i a / μ i univ) (fun _ _ ↦ zero_le)
      (Finset.mem_univ i)).trans (haG.trans ?_)
    rw [setLAverage_eq]
    exact ENNReal.div_le_of_le_mul hsum
  rcases eq_or_ne (μ i univ) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.1 h0]
  · exact (ENNReal.div_le_iff h0 (measure_ne_top _ _)).1 hle

/-- **A good centre for the deformation**: let `μᵢ`, `i ∈ ι`, be finitely many finite measures on
`ℝⁿ` and `0 ≤ p < j + 1`. There is a translation `a ∈ (0, ε]ⁿ` such that, for the retraction `ψ`
onto the `j`-skeleton of the cubical grid of side `ε`, no `μᵢ` charges the translate by `a` of the
singular set of `ψ`, and the integral of `‖Dψ(x - a)‖ ^ p` against each `μᵢ` is at most
`n ^ (p / 2) * #ι * TauCeti.gridAverageConst n j p` times the total mass of `μᵢ`. The bound does not
depend on `ε`. -/
theorem exists_translate_lintegral_norm_fderiv_gridRetraction_rpow_le {ι : Type*} [Fintype ι]
    (hε : 0 < ε) (hp : 0 ≤ p) (hpj : p < j + 1) (μ : ι → Measure (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsFiniteMeasure (μ i)] :
    ∃ a ∈ gridTranslations ε n, ∀ i, (∀ᵐ x ∂μ i, 0 < gridDualDist ε j (x - a)) ∧
      ∫⁻ x, ‖fderiv ℝ (gridRetraction ε j) (x - a)‖ₑ ^ p ∂μ i ≤
        ENNReal.ofReal (√n ^ p) *
          (Fintype.card ι * ENNReal.ofReal (gridAverageConst n j p) * μ i univ) := by
  obtain ⟨a, ha, h⟩ := exists_translate_lintegral_div_gridDualDist_rpow_le (j := j) hε hp hpj μ
  refine ⟨a, ha, fun i ↦ ⟨(h i).1, ?_⟩⟩
  calc ∫⁻ x, ‖fderiv ℝ (gridRetraction ε j) (x - a)‖ₑ ^ p ∂μ i
      ≤ ∫⁻ x, ENNReal.ofReal (√n ^ p) *
          (ENNReal.ofReal ε / ENNReal.ofReal (gridDualDist ε j (x - a))) ^ p ∂μ i := by
        refine lintegral_mono_ae ((h i).1.mono fun x hx ↦ ?_)
        rw [← ENNReal.ofReal_div_of_pos hx, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
          ← ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.ofReal_mul (by positivity),
          ← ofReal_norm]
        gcongr
        exact norm_fderiv_gridRetraction_le hε hx
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact (h i).2

end TauCeti
