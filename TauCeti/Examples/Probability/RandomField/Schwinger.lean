/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.RandomField.Schwinger

/-!
# Schwinger functions of deterministic fields, and the decay condition

* For a continuous function `h` on `ℝ^d`, the deterministic field `T_f = ∫ f h` has the `n`-point
  Schwinger function `(x₁, …, x_n) ↦ ∏ i, h (x_i)`.
* For `h(x) = exp (-‖x‖²)` the two-point function decays away from the diagonal, although the field
  is not centred. For `h = 1` it is the constant `1`, which does not decay in positive dimension.
* The uniformity in the decay condition matters: the function that is `1` for
  `dist x₀ x₁ ≤ 1 + ‖x₀‖` and `0` otherwise tends to `0` as `x₁ → ∞` for every fixed `x₀`, but does
  not decay away from the diagonal in positive dimension.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped CompactlySupported Topology

namespace TauCeti.Examples.Schwinger

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Schwinger functions of the deterministic field `T_f = ∫ f h`. -/
theorem isSchwingerFunction_prod [IsProbabilityMeasure P] {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : Continuous h) :
    IsSchwingerFunction (fun (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (_ : Ω) ↦ ∫ x, f x * h x) P
      fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∏ i, h (x i) where
  locallyIntegrable := Continuous.locallyIntegrable (by fun_prop)
  integrable_prod _ := integrable_const _
  momentFunctional_eq f := by
    simp_rw [momentFunctional_def, integral_const, probReal_univ, one_smul,
      ← Finset.prod_mul_distrib, mul_comm (h _)]
    exact (integral_fintype_prod_volume_eq_prod fun i x ↦ f i x * h x).symm

/-- The two-point function `exp (-‖x₀‖²) * exp (-‖x₁‖²)` decays away from the diagonal. -/
theorem hasOffDiagonalDecay_gaussian :
    HasOffDiagonalDecay fun x : Fin 2 → EuclideanSpace ℝ (Fin d) ↦
      ∏ i, Real.exp (-‖x i‖ ^ 2) := by
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  refine hasOffDiagonalDecay_iff.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hlim.eventually_le_const hε)
  refine ⟨r, ae_of_all _ fun x hx ↦ (le_trans ?_ (hr _ hx))⟩
  rw [Fin.prod_univ_two, ← Real.exp_add, Real.abs_exp, Real.exp_le_exp]
  have h : dist (x 0) (x 1) ≤ ‖x 0‖ + ‖x 1‖ := dist_le_norm_add_norm _ _
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖), dist_nonneg (x := x 0) (y := x 1), norm_nonneg (x 0),
    norm_nonneg (x 1)]

/-- A function of two points that is `1` on a set meeting `{r < dist x₀ x₁}` in a nonempty open set
for every `r` does not decay away from the diagonal. -/
private theorem not_hasOffDiagonalDecay {S : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ}
    {U : Set (Fin 2 → EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hS : ∀ x ∈ U, S x = 1)
    (hne : ∀ r : ℝ, ∃ x ∈ U, r < dist (x 0) (x 1)) : ¬ HasOffDiagonalDecay S := by
  intro h
  obtain ⟨r, hr⟩ := hasOffDiagonalDecay_iff.mp h (1 / 2) one_half_pos
  have hopen : IsOpen (U ∩ {x | r < dist (x 0) (x 1)}) :=
    hU.inter (isOpen_lt continuous_const (by fun_prop))
  refine (hopen.measure_pos volume ((hne r).imp fun x hx ↦ hx)).ne'
    (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hr))
  intro hx'
  have := hx' hx.2.le
  rw [hS x hx.1] at this
  norm_num at this

/-- In positive dimension, for every `r` there is a pair of points `(x, 2 x)` with `‖x‖ > r`, whose
distance is `‖x‖`. -/
private theorem exists_dist_eq_norm (r : ℝ) :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin (d + 1)), r < dist (x 0) (x 1) ∧
      dist (x 0) (x 1) = ‖x 0‖ := by
  obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin (d + 1))) r
  refine ⟨![v, (2 : ℝ) • v], ?_, ?_⟩ <;>
    simp [dist_eq_norm, two_smul, hv]

/-- The two-point function of the constant field does not decay in positive dimension. -/
theorem not_hasOffDiagonalDecay_one :
    ¬ HasOffDiagonalDecay fun _ : Fin 2 → EuclideanSpace ℝ (Fin (d + 1)) ↦ 1 :=
  not_hasOffDiagonalDecay isOpen_univ (fun _ _ ↦ rfl) fun r ↦
    (exists_dist_eq_norm r).imp fun _ hx ↦ ⟨trivial, hx.1⟩

/-- The function of two points that is `1` for `dist x₀ x₁ ≤ 1 + ‖x₀‖` and `0` otherwise. -/
def spreadingFunction (x : Fin 2 → EuclideanSpace ℝ (Fin d)) : ℝ :=
  {x : Fin 2 → EuclideanSpace ℝ (Fin d) | dist (x 0) (x 1) ≤ 1 + ‖x 0‖}.indicator 1 x

/-- For every fixed first point, `spreadingFunction` tends to zero in the second point. -/
theorem tendsto_spreadingFunction (a : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun b ↦ spreadingFunction ![a, b]) (cocompact _) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_dist_left_cocompact_atTop a).eventually_gt_atTop (1 + ‖a‖)] with b hb
  exact (Set.indicator_of_notMem (by simpa using hb) _).symm

/-- `spreadingFunction` does not decay away from the diagonal in positive dimension. -/
theorem not_hasOffDiagonalDecay_spreadingFunction :
    ¬ HasOffDiagonalDecay (spreadingFunction (d := d + 1)) := by
  refine not_hasOffDiagonalDecay
    (U := {x | dist (x 0) (x 1) < 1 + ‖x 0‖}) (isOpen_lt (by fun_prop) (by fun_prop))
    (fun x hx ↦ Set.indicator_of_mem (Set.mem_ofPred_eq ▸ (Set.mem_ofPred_eq ▸ hx).le) _) fun r ↦ ?_
  obtain ⟨x, hr, hx⟩ := exists_dist_eq_norm (d := d) r
  exact ⟨x, by simp [hx], hr⟩

end TauCeti.Examples.Schwinger
