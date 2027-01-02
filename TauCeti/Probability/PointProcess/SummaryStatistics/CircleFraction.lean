/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# The circle fraction of a planar window and Ripley's threshold for the unit square

For a set `W ⊆ ℝ²`, a point `x` and a radius `r`, the *circle fraction* `circleFraction W x r` is
the proportion of the angles `θ ∈ [0, 2π)` for which the point `x + r (cos θ, sin θ)` of the circle
of radius `r` about `x` lies in `W`. It is the edge correction of Ripley's isotropic estimator of
the `K`-function, which weights a pair of points at distance `r` by the reciprocal of the circle
fraction; the correction is usable up to the radius `t` for which every circle of radius less than
`t` about a point of `W` meets `W` in a set of angles of positive measure.

For the closed unit square `[0, 1]²` this threshold is `√2/2`: about a point of the square, every
circle of radius `r` with `|r| < √2/2` meets it in a set of angles of positive measure, since the
point of the circle in the diagonal direction towards the farthest corner lies in the open square;
about the centre `(1/2, 1/2)`, the circle fraction is `0` for every radius `r > √2/2`.

## Main definitions

* `TauCeti.circleFraction W x r`: the fraction of the circle of radius `r` about `x` that lies in
  `W`, as an element of `ℝ≥0∞`.
* `TauCeti.unitSquare`: the closed unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)`.

## Main statements

* `TauCeti.circleFraction_eq_uniformSphereMeasure`: the circle fraction is the probability that
  `x + r u ∈ W` for a uniform unit vector `u`; in particular it is at most `1`
  (`TauCeti.circleFraction_le_one`).
* `TauCeti.measurable_circleFraction`: for measurable `W`, the circle fraction is a measurable
  function of `(x, r)`.
* `TauCeti.circleFraction_unitSquare_pos`: for `x ∈ [0, 1]²` and `|r| < √2/2`,
  `0 < circleFraction unitSquare x r`.
* `TauCeti.circleFraction_unitSquare_center_eq_zero`: for `r > √2/2`, the circle fraction
  of radius `r` about the centre of the square is `0`.
* `TauCeti.circleFraction_unitSquare`: the two statements together, for `r ∈ (0, √2/2)`.

## References

* B. D. Ripley, *Modelling spatial patterns*, J. Roy. Statist. Soc. Ser. B 39 (1977), 172-212,
  §6, p. 180.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, p. 149.
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti

/-- The fraction of the circle of radius `r` about `x` that lies in `W ⊆ ℝ²`: the Lebesgue measure
of the set of angles `θ ∈ [0, 2π)` with `x + r (cos θ, sin θ) ∈ W`, divided by `2π`. -/
def circleFraction (W : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ℝ≥0∞ :=
  volume {θ ∈ Ico 0 (2 * π) | x + WithLp.toLp 2 ![r * cos θ, r * sin θ] ∈ W} /
    ENNReal.ofReal (2 * π)

theorem circleFraction_def (W : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) :
    circleFraction W x r =
      volume {θ ∈ Ico 0 (2 * π) | x + WithLp.toLp 2 ![r * cos θ, r * sin θ] ∈ W} /
        ENNReal.ofReal (2 * π) := (rfl)

/-- The circle fraction is the probability that `x + r u` lies in `W` for a uniform random unit
vector `u`. -/
theorem circleFraction_eq_uniformSphereMeasure (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    circleFraction W x r = Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      {u | x + r • (u : EuclideanSpace ℝ (Fin 2)) ∈ W} := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  set S : Set (AddCircle (2 * π)) :=
    {θ | x + r • (circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)) ∈ W}
  have hS : {θ ∈ Ico 0 (2 * π) | x + WithLp.toLp 2 ![r * cos θ, r * sin θ] ∈ W} =
      ((↑) : ℝ → AddCircle (2 * π)) ⁻¹' S ∩ Ico 0 (0 + 2 * π) := by
    ext θ
    simp [S, and_comm, ← WithLp.toLp_smul]
  have hemb : MeasurableEmbedding fun θ : AddCircle (2 * π) ↦
      (AddCircle.equivIco (2 * π) 0 θ : ℝ) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ico).comp
      (AddCircle.measurableEquivIco (2 * π) 0).measurableEmbedding
  rw [circleFraction_def, hS, ← Measure.restrict_apply' measurableSet_Ico,
    ← AddCircle.map_coe_equivIco_volume, hemb.map_apply, ← preimage_comp,
    ← Probability.map_circleSphereHomeomorph_haarAddCircle,
    circleSphereHomeomorph.measurableEmbedding.map_apply, AddCircle.volume_eq_smul_haarAddCircle,
    _root_.smul_apply, smul_eq_mul, ENNReal.mul_div_right_comm,
    ENNReal.div_self (by simp [pi_pos]) ENNReal.ofReal_ne_top, one_mul]
  congr 1
  ext θ
  simp [S, AddCircle.coe_equivIco]

/-- The circle fraction is at most `1`. -/
theorem circleFraction_le_one (W : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : circleFraction W x r ≤ 1 := by
  rw [circleFraction_eq_uniformSphereMeasure]
  exact prob_le_one

/-- The circle fraction is finite. -/
@[simp]
theorem circleFraction_ne_top (W : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : circleFraction W x r ≠ ∞ :=
  ((circleFraction_le_one W x r).trans_lt ENNReal.one_lt_top).ne

/-- For a measurable set `W`, the circle fraction is a measurable function of the centre and the
radius. -/
theorem measurable_circleFraction {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : MeasurableSet W) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ circleFraction W p.1 p.2 := by
  simp only [circleFraction_eq_uniformSphereMeasure]
  exact measurable_measure_prodMk_left (s := {q : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 | q.1.1 + q.1.2 • (q.2 : _) ∈ W})
    (hW.preimage (by fun_prop))

/-- The closed unit square `[0, 1]²`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

@[simp]
theorem mem_unitSquare {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ ∀ i, x i ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- A circle of radius `0` about a point of `W` lies in `W`. -/
theorem circleFraction_zero_right {W : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ W) : circleFraction W x 0 = 1 := by
  have hset : {θ ∈ Ico 0 (2 * π) | x + WithLp.toLp 2 ![0 * cos θ, 0 * sin θ] ∈ W} =
      Ico 0 (2 * π) := by
    have h0 : WithLp.toLp 2 ![(0 : ℝ), 0] = 0 := by
      ext i
      fin_cases i <;> simp
    ext θ
    simp [h0, hx]
  rw [circleFraction_def, hset, Real.volume_Ico, sub_zero]
  exact ENNReal.div_self (by simp [pi_pos]) ENNReal.ofReal_ne_top

/-- For `t ∈ [0, 1]` and `0 < |r| < √2/2`, a move by `± r √2/2` keeps `t` in the open interval
`(0, 1)` for one of the two signs. -/
private theorem exists_sign_add_mem_Ioo {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr₀ : r ≠ 0)
    (hr : |r| < √2 / 2) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ t + r * (ε * (√2 / 2)) ∈ Ioo (0 : ℝ) 1 := by
  have hc : 0 < √2 / 2 := by positivity
  have hcc : √2 / 2 * (√2 / 2) = 2⁻¹ := by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hrc : |r| * (√2 / 2) < 2⁻¹ := hcc ▸ mul_lt_mul_of_pos_right hr hc
  have hrc₀ : 0 < |r| * (√2 / 2) := mul_pos (abs_pos.2 hr₀) hc
  obtain ⟨ht₀, ht₁⟩ := ht
  rcases lt_or_gt_of_ne hr₀ with hr' | hr' <;> rcases le_or_gt t 2⁻¹ with htc | htc
  · refine ⟨-1, .inr rfl, ?_, ?_⟩ <;> rw [abs_of_neg hr'] at hrc hrc₀ <;> linarith
  · refine ⟨1, .inl rfl, ?_, ?_⟩ <;> rw [abs_of_neg hr'] at hrc hrc₀ <;> linarith
  · refine ⟨1, .inl rfl, ?_, ?_⟩ <;> rw [abs_of_pos hr'] at hrc hrc₀ <;> linarith
  · refine ⟨-1, .inr rfl, ?_, ?_⟩ <;> rw [abs_of_pos hr'] at hrc hrc₀ <;> linarith

/-- Each of the four diagonal directions `(±√2/2, ±√2/2)` is `(cos θ, sin θ)` for some
`θ ∈ (0, 2π)`. -/
private theorem exists_cos_sin_diagonal {ε₁ ε₂ : ℝ} (h₁ : ε₁ = 1 ∨ ε₁ = -1)
    (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ∃ θ ∈ Ioo 0 (2 * π), cos θ = ε₁ * (√2 / 2) ∧ sin θ = ε₂ * (√2 / 2) := by
  have hπ := pi_pos
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact ⟨π / 4, ⟨by positivity, by linarith⟩, by simp, by simp⟩
  · exact ⟨2 * π - π / 4, ⟨by linarith, by linarith⟩, by simp [cos_two_pi_sub],
      by simp [sin_two_pi_sub]⟩
  · exact ⟨π - π / 4, ⟨by linarith, by linarith⟩, by simp [cos_pi_sub], by simp [sin_pi_sub]⟩
  · exact ⟨π / 4 + π, ⟨by positivity, by linarith⟩, by simp [cos_add_pi],
      by simp [sin_add_pi]⟩

/-- **Ripley's correction is usable on the unit square up to `√2/2`.** About a point of the
closed unit square, every circle of radius `r` with `|r| < √2/2` meets the square in a set of
angles of positive measure. -/
theorem circleFraction_unitSquare_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare)
    {r : ℝ} (hr : |r| < √2 / 2) : 0 < circleFraction unitSquare x r := by
  rcases eq_or_ne r 0 with rfl | hr₀
  · rw [circleFraction_zero_right hx]
    exact one_pos
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_sign_add_mem_Ioo (mem_unitSquare.1 hx 0) hr₀ hr
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_sign_add_mem_Ioo (mem_unitSquare.1 hx 1) hr₀ hr
  obtain ⟨θ₀, hθ₀, hcos, hsin⟩ := exists_cos_sin_diagonal hε₁ hε₂
  -- The open set of angles in `(0, 2π)` whose point lies in the open square.
  set V := Ioo 0 (2 * π) ∩ {θ | x 0 + r * cos θ ∈ Ioo (0 : ℝ) 1 ∧ x 1 + r * sin θ ∈ Ioo (0 : ℝ) 1}
  have hV : IsOpen V := isOpen_Ioo.inter <|
    (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hVS : V ⊆ {θ ∈ Ico 0 (2 * π) |
      x + WithLp.toLp 2 ![r * cos θ, r * sin θ] ∈ unitSquare} := by
    rintro θ ⟨hθ, h0, h1⟩
    refine ⟨Ioo_subset_Ico_self hθ, mem_unitSquare.2 fun i ↦ ?_⟩
    fin_cases i
    · simpa using Ioo_subset_Icc_self h0
    · simpa using Ioo_subset_Icc_self h1
  have hpos : volume V ≠ 0 :=
    (hV.measure_pos volume ⟨θ₀, hθ₀, by rwa [hcos], by rwa [hsin]⟩).ne'
  rw [circleFraction_def]
  exact ENNReal.div_pos (fun h ↦ hpos (measure_mono_null hVS h)) ENNReal.ofReal_ne_top

/-- **Beyond `√2/2` the circle fraction about the centre vanishes.** About the centre `(1/2, 1/2)`
of the unit square, the circle fraction of the square is `0` for every radius `r > √2/2`. -/
theorem circleFraction_unitSquare_center_eq_zero {r : ℝ} (hr : √2 / 2 < r) :
    circleFraction unitSquare (WithLp.toLp 2 ![1 / 2, 1 / 2]) r = 0 := by
  have hr2 : 2⁻¹ < r ^ 2 := by
    have h := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  have hempty : {θ ∈ Ico 0 (2 * π) | WithLp.toLp 2 ![1 / 2, 1 / 2] +
      WithLp.toLp 2 ![r * cos θ, r * sin θ] ∈ unitSquare} = ∅ := by
    refine eq_empty_of_forall_notMem fun θ ⟨_, hθ⟩ ↦ ?_
    have h0 := mem_unitSquare.1 hθ 0
    have h1 := mem_unitSquare.1 hθ 1
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_Icc] at h0 h1
    nlinarith [sin_sq_add_cos_sq θ]
  rw [circleFraction_def, hempty, measure_empty, ENNReal.zero_div]

/-- **Ripley's threshold for the unit square is `√2/2`**: circles of radius `r ∈ (0, √2/2)` about
points of the square meet it in a set of angles of positive measure, and the circle fraction about
its centre is `0` for every radius `r > √2/2`. -/
theorem circleFraction_unitSquare :
    (∀ x ∈ unitSquare, ∀ r ∈ Ioo 0 (√2 / 2), 0 < circleFraction unitSquare x r) ∧
      ∀ r, √2 / 2 < r → circleFraction unitSquare (WithLp.toLp 2 ![1 / 2, 1 / 2]) r = 0 :=
  ⟨fun _ hx _ hr ↦ circleFraction_unitSquare_pos hx ((abs_of_pos hr.1).symm ▸ hr.2),
    fun _ hr ↦ circleFraction_unitSquare_center_eq_zero hr⟩

end TauCeti
