/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Bochner.StrictMono
import TauCeti.MeasureTheory.Integral.Selberg.Exponential

/-!
# The normalization of the Laguerre beta ensemble

For `β > 0` and `α > -1` the partition function of the Laguerre beta ensemble, the integral of
`∏ᵢ xᵢ ^ α exp (-(β / 2) xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β` over the positive orthant of `ℝⁿ`, is the
Laguerre–Selberg integral

`(β / 2) ^ (-n (α + 1 + (n - 1) β / 2)) ·
  ∏_{j<n} Γ(α + 1 + j β / 2) Γ(1 + (j + 1) β / 2) / Γ(1 + β / 2)`.

At `β = 1` and `α = (ν - p - 1) / 2` this is the normalization of the eigenvalue density of a real
Wishart matrix.

The integral is first evaluated with the factor `exp (-r xᵢ)` in place of `exp (-(β / 2) xᵢ)`, for
any rate `r > 0` and also for `β = 0`. For `r ≤ 0` and at least one particle the weight is not
integrable, and the beta ensemble with the one-particle weight `1_{t > 0} t ^ α exp (-r t)` is the
zero measure.

## Main results

* `TauCeti.Probability.oneBodyBetaPartition_laguerre`: the partition function for the one-particle
  weight `1_{t > 0} t ^ α exp (-r t)`.
* `TauCeti.Probability.oneBodyBetaPartition_laguerre_pos`,
  `TauCeti.Probability.isProbabilityMeasure_oneBodyBetaEnsemble_laguerre`: it is positive for
  `r > 0`, and the ensemble is a probability measure.
* `TauCeti.Probability.oneBodyBetaPartition_laguerre_eq_rpow_mul`: the dependence on the rate.
* `TauCeti.Probability.oneBodyBetaEnsemble_laguerre_of_nonpos`: the ensemble of at least one
  particle is zero for `r ≤ 0`.
* `TauCeti.Probability.laguerreBetaPartition_eq_prod_Gamma`: the partition function.
* `TauCeti.Probability.laguerreBetaPartition_beta_one_eq_prod_Gamma`: the case `β = 1` in the
  parametrization by the dimension and the degree of a Wishart matrix.
* `TauCeti.Probability.laguerreBetaPartition_beta_two_eq_prod_factorial`: the case `β = 2` in the
  parametrization by the two dimensions of a complex Gaussian matrix.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Proposition 4.7.3.
-/

public section

open MeasureTheory Set
open scoped Nat

namespace TauCeti.Probability

variable {β α r : ℝ}

/-! ### One-particle weights with an arbitrary rate -/

/-- **The Laguerre–Selberg integral** as a partition function: for `β ≥ 0`, `α > -1` and `r > 0` the
partition function of the beta ensemble of `n` particles with the one-particle weight
`1_{t > 0} t ^ α exp (-r t)` is `r ^ (-n (α + 1 + (n - 1) β / 2))` times
`∏_{j<n} Γ(α + 1 + j β / 2) Γ(1 + (j + 1) β / 2) / Γ(1 + β / 2)`. -/
theorem oneBodyBetaPartition_laguerre (hβ : 0 ≤ β) (hα : -1 < α) (hr : 0 < r) (n : ℕ) :
    oneBodyBetaPartition β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n =
      r ^ (-(n * (α + 1 + (n - 1) * (β / 2)))) * ∏ j ∈ Finset.range n,
        Real.Gamma (α + 1 + j * (β / 2)) * Real.Gamma (1 + (j + 1) * (β / 2)) /
          Real.Gamma (1 + β / 2) := by
  have hs : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [← integral_laguerre_selberg hr (neg_lt_iff_pos_add.1 hα) (div_nonneg hβ zero_le_two) n,
    oneBodyBetaPartition_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) fun x hx ↦ ?_]
  · refine setIntegral_congr_fun hs fun x hx ↦ ?_
    simp only [oneBodyBetaWeight_def, indicator_of_mem (hx _ trivial), add_sub_cancel_right,
      neg_mul, mul_div_cancel₀ β two_ne_zero]
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ Ioi (0 : ℝ) := by simpa [Set.mem_univ_pi] using hx
    rw [oneBodyBetaWeight_def, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _),
      zero_mul]

/-- For `β ≥ 0`, `α > -1` and `r > 0`, the partition function of the beta ensemble with the
one-particle weight `1_{t > 0} t ^ α exp (-r t)` is positive. -/
theorem oneBodyBetaPartition_laguerre_pos (hβ : 0 ≤ β) (hα : -1 < α) (hr : 0 < r) (n : ℕ) :
    0 < oneBodyBetaPartition β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n := by
  rw [oneBodyBetaPartition_laguerre hβ hα hr]
  have (j : ℕ) : 0 < α + 1 + j * (β / 2) := by
    have : 0 ≤ j * (β / 2) := by positivity
    linarith
  exact mul_pos (Real.rpow_pos_of_pos hr _) (Finset.prod_pos fun j _ ↦ div_pos
    (mul_pos (Real.Gamma_pos_of_pos (this j)) (Real.Gamma_pos_of_pos (by positivity)))
      (Real.Gamma_pos_of_pos (by positivity)))

/-- For `β ≥ 0`, `α > -1` and `r > 0`, the beta ensemble with the one-particle weight
`1_{t > 0} t ^ α exp (-r t)` is a probability measure. -/
theorem isProbabilityMeasure_oneBodyBetaEnsemble_laguerre (hβ : 0 ≤ β) (hα : -1 < α) (hr : 0 < r)
    (n : ℕ) : IsProbabilityMeasure
      (oneBodyBetaEnsemble β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-r * t)) n) :=
  isProbabilityMeasure_oneBodyBetaEnsemble
    (indicator_nonneg fun t (ht : 0 < t) ↦ by positivity)
    (oneBodyBetaPartition_laguerre_pos hβ hα hr n)

/-- **Scaling of the rate.** Rescaling the particles expresses the partition function at the rate
`c > 0` as a power of `c` times the partition function at the rate one, for all real `β` and `α`,
whether or not the weight is integrable. -/
theorem oneBodyBetaPartition_laguerre_eq_rpow_mul (β α : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    oneBodyBetaPartition β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-c * t)) n =
      c ^ (-(n * (α + 1 + (n - 1) * (β / 2)))) *
        oneBodyBetaPartition β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-1 * t)) n := by
  have hw : (fun t ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * Real.exp (-1 * t)) (c * t)) =
      fun t ↦ c ^ α * (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * Real.exp (-c * t)) t := by
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.2 (mul_pos hc ht)), indicator_of_mem (mem_Ioi.2 ht),
        Real.mul_rpow hc.le ht.le]
      ring_nf
    · rw [indicator_of_notMem (by simpa [hc] using ht), indicator_of_notMem (by simpa using ht),
        mul_zero]
  -- The powers of `c` cancel.
  have hpow : c ^ (-(n * (α + 1 + (n - 1) * (β / 2)))) *
      (c ^ (n + β * (n * (n - 1) / 2)) * (c ^ α) ^ n) = 1 := by
    have hp : -(n * (α + 1 + (n - 1) * (β / 2))) + (n + β * (n * (n - 1) / 2) + α * n) = 0 := by
      ring
    rw [← Real.rpow_mul_natCast hc.le, ← Real.rpow_add hc, ← Real.rpow_add hc, hp, Real.rpow_zero]
  rw [oneBodyBetaPartition_eq_rpow_mul_comp_const_mul β ((Ioi (0 : ℝ)).indicator fun t ↦
    t ^ α * Real.exp (-1 * t)) hc.ne', hw, oneBodyBetaPartition_const_mul, abs_of_pos hc]
  linear_combination -oneBodyBetaPartition β
    ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-c * t)) n * hpow

/-- The weight decreases when the rate increases. -/
private theorem oneBodyBetaWeight_laguerre_anti (β α : ℝ) {b c : ℝ} (hbc : b ≤ c) {n : ℕ}
    (x : Fin n → ℝ) :
    oneBodyBetaWeight β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-c * t)) n x ≤
      oneBodyBetaWeight β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-b * t)) n x := by
  simp only [oneBodyBetaWeight_def]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun i _ ↦ indicator_nonneg (fun t (ht : 0 < t) ↦ by positivity) _) fun i _ ↦
      indicator_le_indicator' fun (hi : 0 < x i) ↦ ?_) (by positivity)
  gcongr

/-- At positive distinct particles the weight strictly decreases when the rate increases. -/
private theorem oneBodyBetaWeight_laguerre_lt (β α : ℝ) {b c : ℝ} (hbc : b < c) {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i) (hinj : Function.Injective x) :
    oneBodyBetaWeight β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-c * t)) (n + 1) x <
      oneBodyBetaWeight β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-b * t))
        (n + 1) x := by
  simp only [oneBodyBetaWeight_def, indicator_of_mem (mem_Ioi.2 (hx _))]
  refine mul_lt_mul_of_pos_right (Finset.prod_lt_prod_of_nonempty₀
    (fun i _ ↦ mul_pos (Real.rpow_pos_of_pos (hx i) _) (Real.exp_pos _)) (fun i _ ↦ ?_)
      Finset.univ_nonempty)
    (Real.rpow_pos_of_pos (abs_pos.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)) _)
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2
    (mul_lt_mul_of_pos_right (neg_lt_neg hbc) (hx i))) (Real.rpow_pos_of_pos (hx i) _)

/-- For `r ≤ 0` the beta ensemble of `n + 1` particles with the one-particle weight
`1_{t > 0} t ^ α exp (-r t)` is zero, for all real `β` and `α`, since the weight is not integrable.
The exponent is in the normal form of `simp`, which rewrites `-r * t` to it by `neg_mul`. -/
@[simp]
theorem oneBodyBetaEnsemble_laguerre_of_nonpos (β α : ℝ) (hr : r ≤ 0) (n : ℕ) :
    oneBodyBetaEnsemble β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-(r * t))) (n + 1) =
      0 := by
  simp only [← neg_mul]
  set W : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun c ↦
    oneBodyBetaWeight β ((Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * Real.exp (-c * t)) (n + 1)
  have hW₀ (c : ℝ) (x) : 0 ≤ W c x :=
    oneBodyBetaWeight_nonneg (indicator_nonneg fun t (ht : 0 < t) ↦ by positivity) x
  have hint : ¬Integrable (W r) := fun h ↦ by
    have hWi {c : ℝ} (hc : 0 < c) : Integrable (W c) :=
      h.mono' (measurable_oneBodyBetaWeight (Measurable.indicator (by fun_prop)
        measurableSet_Ioi)).aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hW₀ c x)]
          exact oneBodyBetaWeight_laguerre_anti β α (hr.trans hc.le) x)
    -- The weights with the rates `1 / 2` and `1` differ at the positive configurations without
    -- collisions. These are not negligible, as the partition function for `β = 1`, `α = 0` is
    -- positive, so the integrals differ.
    have hlt : ∫ x, W 1 x < ∫ x, W (1 / 2) x := by
      have hZ₁ := laguerreBetaPartition_pos one_pos neg_one_lt_zero (n + 1)
      rw [laguerreBetaPartition_def] at hZ₁
      refine integral_strict_mono_of_ae_le_of_frequently_ae_lt (hWi one_pos) (hWi one_half_pos)
        (.of_forall (oneBodyBetaWeight_laguerre_anti β α one_half_lt_one.le))
        ((frequently_ae_ne_zero_of_integral_ne_zero hZ₁.ne').mono fun x hx ↦ ?_)
      rw [ne_eq, laguerreBetaWeight_eq_zero_iff one_ne_zero, not_or, not_exists, not_not] at hx
      exact oneBodyBetaWeight_laguerre_lt β α one_half_lt_one (fun i ↦ not_le.1 (hx.1 i)) hx.2
    set p : ℝ := ((n + 1 : ℕ) : ℝ) * (α + 1 + (((n + 1 : ℕ) : ℝ) - 1) * (β / 2))
    have hZ {c : ℝ} (hc : 0 < c) : ∫ x, W c x = c ^ (-p) * ∫ x, W 1 x := by
      simpa only [oneBodyBetaPartition_def] using
        oneBodyBetaPartition_laguerre_eq_rpow_mul β α hc (n + 1)
    have h₁ : 0 < ∫ x, W 1 x := (integral_nonneg (hW₀ 1)).lt_of_ne' fun h₀ ↦ by
      rw [hZ one_half_pos, h₀, mul_zero] at hlt
      exact hlt.false
    have hp : 0 < p := by
      rw [hZ one_half_pos, lt_mul_iff_one_lt_left h₁,
        Real.one_lt_rpow_iff_of_pos one_half_pos] at hlt
      rcases hlt with h | h
      · linarith [h.1]
      · linarith [h.2]
    obtain ⟨c, hc, hc₀⟩ := ((((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hp)).atTop_mul_const h₁
      ).eventually_gt_atTop (∫ x, W r x)).and self_mem_nhdsWithin).exists
    exact (integral_mono (hWi hc₀) h (oneBodyBetaWeight_laguerre_anti β α
      (hr.trans (le_of_lt hc₀)))).not_gt (by rwa [hZ hc₀])
  rw [oneBodyBetaEnsemble_def, oneBodyBetaPartition_def, integral_undef hint]
  simp

/-! ### The Laguerre beta ensemble -/

/-- **The partition function of the Laguerre beta ensemble**: for `β > 0` and `α > -1` it is
`(β / 2) ^ (-n (α + 1 + (n - 1) β / 2))` times
`∏_{j<n} Γ(α + 1 + j β / 2) Γ(1 + (j + 1) β / 2) / Γ(1 + β / 2)`. -/
theorem laguerreBetaPartition_eq_prod_Gamma (hβ : 0 < β) (hα : -1 < α) (n : ℕ) :
    laguerreBetaPartition β α n =
      (β / 2) ^ (-(n * (α + 1 + (n - 1) * (β / 2)))) * ∏ j ∈ Finset.range n,
        Real.Gamma (α + 1 + j * (β / 2)) * Real.Gamma (1 + (j + 1) * (β / 2)) /
          Real.Gamma (1 + β / 2) := by
  rw [laguerreBetaPartition_eq_oneBodyBetaPartition,
    oneBodyBetaPartition_laguerre hβ.le hα (half_pos hβ)]

/-- The partition function of the Laguerre beta ensemble at `β = 1` in the parametrization
`α = (ν - p - 1) / 2` of the eigenvalues of a `p × p` Wishart matrix with `ν > p - 1` degrees of
freedom: it is `2 ^ (ν p / 2) ∏_{j<p} Γ((ν - j) / 2) Γ(1 + (j + 1) / 2) / Γ(3 / 2)`. -/
theorem laguerreBetaPartition_beta_one_eq_prod_Gamma {p : ℕ} {ν : ℝ} (hν : (p : ℝ) - 1 < ν) :
    laguerreBetaPartition 1 ((ν - p - 1) / 2) p =
      2 ^ (ν * p / 2) * ∏ j ∈ Finset.range p,
        Real.Gamma ((ν - j) / 2) * Real.Gamma (1 + (j + 1) / 2) / Real.Gamma (3 / 2) := by
  rw [laguerreBetaPartition_eq_prod_Gamma one_pos (by linarith)]
  simp only [mul_div_assoc, Finset.prod_mul_distrib]
  -- The factors `Γ(α + 1 + j / 2)` are the factors `Γ((ν - j) / 2)` in the opposite order.
  rw [← Finset.prod_range_reflect (fun j : ℕ ↦ Real.Gamma ((ν - j) / 2))]
  congr 1
  · rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
    congr 1
    ring
  · congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.sub_sub, Nat.cast_sub (by have := Finset.mem_range.1 hj; omega)]
      push_cast
      congr 1
      ring
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      norm_num [div_eq_mul_inv]

/-- For natural numbers `p ≤ ν` the partition function of the Laguerre ensemble at `β = 2` with
parameter `ν - p`, the normalization of the eigenvalue density of a complex Gaussian Gram matrix, is
`∏_{j<p} (ν - p + j)! (j + 1)!`. -/
theorem laguerreBetaPartition_beta_two_eq_prod_factorial {p ν : ℕ} (hp : p ≤ ν) :
    laguerreBetaPartition 2 (ν - p) p =
      ∏ j ∈ Finset.range p, ((ν - p + j) ! * (j + 1) ! : ℝ) := by
  have hpν : (p : ℝ) ≤ ν := by exact_mod_cast hp
  rw [laguerreBetaPartition_eq_prod_Gamma two_pos (by linarith), div_self two_ne_zero,
    Real.one_rpow, one_mul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : (ν : ℝ) - p + 1 + j * 1 = ((ν - p + j : ℕ) : ℝ) + 1 := by push_cast [hp]; ring
  have h2 : (1 : ℝ) + (j + 1) * 1 = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, one_add_one_eq_two,
    Real.Gamma_two, div_one]

end TauCeti.Probability
