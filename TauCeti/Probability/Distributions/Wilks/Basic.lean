/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Wilks' lambda law

Wilks' law `Λ(p, ν, q)` is the law of a product `B₀ B₁ ⋯ B_{p-1}` of `p` independent beta
variables, the `i`-th (counted from `0`) of shapes `(ν - i) / 2` and `q / 2`. The three
parameters are the dimension `p`, the error degrees of freedom `ν` and the hypothesis degrees of
freedom `q`. It is the null law of Wilks' likelihood-ratio statistic `det E / det (E + H)` in the
Gaussian multivariate linear model, for independent Wishart matrices `E` and `H` of degrees `ν`
and `q` and a common positive definite scale.

The law is defined for all natural parameters, through Mathlib's totalized `betaMeasure`.
For `p = 0` it is the Dirac mass at `1`; otherwise it is a probability measure exactly when
`p ≤ ν` and `1 ≤ q`, and the zero measure else, because the factor of index `i = ν` (when
`ν < p`) or every factor (when `q = 0`) has a zero shape.

This file computes the Mellin transform of the law: for `1 ≤ q` and `s > -(ν - p + 1) / 2`,
`E[Λ ^ s] = ∏ᵢ Γ(aᵢ + s) Γ(aᵢ + q / 2) / (Γ(aᵢ) Γ(aᵢ + q / 2 + s))` with `aᵢ = (ν - i) / 2`.
Since `E[Λ ^ s] = E[exp (s log Λ)]`, this is the moment generating function of `log Λ`, finite on
a neighbourhood of `0`; it is the tool for identifying Wilks' laws with one another and with
beta laws.

## Main definitions

* `TauCeti.Probability.wilksMeasure p ν q` — Wilks' law `Λ(p, ν, q)`.

## Main results

* `TauCeti.Probability.wilksMeasure_zero_left`, `TauCeti.Probability.wilksMeasure_one_left`, and
  `TauCeti.Probability.wilksMeasure_succ` — in dimension `0` the Dirac mass at `1`, in dimension
  `1` the law `Beta(ν / 2, q / 2)`, and the multiplicative dimension recursion from `k` to `k + 1`;
* `TauCeti.Probability.wilksMeasure_of_lt` and `TauCeti.Probability.wilksMeasure_zero_right` —
  the degenerate parameters `ν < p`, and `q = 0` in positive dimension, give the zero measure;
* `TauCeti.Probability.isProbabilityMeasure_wilksMeasure_iff` — the exact parameter range of a
  probability law;
* `TauCeti.Probability.ae_mem_Ioc_wilksMeasure` and `TauCeti.Probability.ae_mem_Ioo_wilksMeasure`
  — the law is carried by `(0, 1]`, and by `(0, 1)` in positive dimension;
* `TauCeti.Probability.integrable_rpow_wilksMeasure` and
  `TauCeti.Probability.integral_rpow_wilksMeasure` — the Mellin transform.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015, Section 7.2.4.
* V. Witkovský, *Exact distribution of selected multivariate test criteria by numerical inversion
  of their characteristic functions*, arXiv:1801.02248, Section 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- Wilks' law `Λ(p, ν, q)`: the law of the product of `p` independent beta variables, the
`i`-th (counted from `0`) with shapes `(ν - i) / 2` and `q / 2`. The parameters are the
dimension `p`, the error degrees of freedom `ν` and the hypothesis degrees of freedom `q`. -/
def wilksMeasure (p ν q : ℕ) : Measure ℝ :=
  (Measure.pi fun i : Fin p ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)).map
    fun x ↦ ∏ i, x i

/-- Unfolding `wilksMeasure`: the image of the product of the beta factors under the product
map. -/
theorem wilksMeasure_def (p ν q : ℕ) :
    wilksMeasure p ν q =
      (Measure.pi fun i : Fin p ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)).map
        fun x ↦ ∏ i, x i :=
  (rfl)

variable {p ν q : ℕ}

/-- Every first shape `(ν - i) / 2`, `i < p`, is at least `(ν - p + 1) / 2`. -/
private theorem wilks_shape_ge (i : Fin p) :
    ((ν : ℝ) - p + 1) / 2 ≤ ((ν : ℝ) - (i : ℕ)) / 2 := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  linarith

/-- For `p ≤ ν` the smallest first shape `(ν - p + 1) / 2` is positive. -/
private theorem wilks_threshold_pos (hp : p ≤ ν) : 0 < ((ν : ℝ) - p + 1) / 2 := by
  have : (p : ℝ) ≤ ν := by exact_mod_cast hp
  linarith

/-- For `1 ≤ q` the second shape `q / 2` is positive. -/
private theorem wilks_half_pos (hq : 1 ≤ q) : (0 : ℝ) < (q : ℝ) / 2 := by
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

/-- In dimension zero Wilks' law is the Dirac mass at `1`. -/
@[simp]
theorem wilksMeasure_zero_left (ν q : ℕ) : wilksMeasure 0 ν q = Measure.dirac 1 := by
  rw [wilksMeasure_def, Measure.pi_of_empty, Measure.map_dirac' (by fun_prop)]
  simp

/-- In dimension one Wilks' law is the beta law `Beta(ν / 2, q / 2)`. -/
@[simp]
theorem wilksMeasure_one_left (ν q : ℕ) :
    wilksMeasure 1 ν q = betaMeasure ((ν : ℝ) / 2) ((q : ℝ) / 2) := by
  have h := (measurePreserving_piUnique
    fun i : Fin 1 ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)).map_eq
  simp only [Fin.default_eq_zero, Fin.val_zero, Nat.cast_zero, sub_zero] at h
  rw [wilksMeasure_def, ← h]
  congr 1
  funext x
  simp [MeasurableEquiv.piUnique]

/-- If the dimension exceeds the error degrees of freedom, Wilks' law is the zero measure: the
factor of index `ν` has first shape `0`. -/
@[simp]
theorem wilksMeasure_of_lt (h : ν < p) : wilksMeasure p ν q = 0 := by
  rw [wilksMeasure_def]
  convert Measure.map_zero _
  rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
  exact Finset.prod_eq_zero (i := ⟨ν, h⟩) (Finset.mem_univ _) (by simp)

/-- With no hypothesis degrees of freedom and positive dimension, Wilks' law is the zero
measure: every factor has second shape `0`. -/
@[simp]
theorem wilksMeasure_zero_right (hp : 0 < p) : wilksMeasure p ν 0 = 0 := by
  rw [wilksMeasure_def]
  convert Measure.map_zero _
  rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
  exact Finset.prod_eq_zero (i := ⟨0, hp⟩) (Finset.mem_univ _) (by simp)

/-- Wilks' law in dimension `k + 1` is the multiplicative convolution of Wilks' law in dimension
`k` with the last beta factor `Beta((ν - k) / 2, q / 2)`. Outside the valid parameter range
(`k + 1 ≤ ν` and `1 ≤ q`) both sides are the zero measure. -/
theorem wilksMeasure_succ (k ν q : ℕ) :
    wilksMeasure (k + 1) ν q =
      ((wilksMeasure k ν q).prod (betaMeasure (((ν : ℝ) - k) / 2) ((q : ℝ) / 2))).map
        (fun p ↦ p.fst * p.snd) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [wilksMeasure_zero_right (Nat.succ_pos k), betaMeasure_zero_right]
  rcases lt_or_ge ν (k + 1) with hlt | hk
  · rw [wilksMeasure_of_lt hlt]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hlt) with hlt' | rfl
    · simp [wilksMeasure_of_lt hlt']
    · simp [betaMeasure_zero_left]
  have hq' := wilks_half_pos hq
  have (i : Fin (k + 1)) :
      IsProbabilityMeasure (betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)) :=
    isProbabilityMeasureBeta ((wilks_threshold_pos hk).trans_le (wilks_shape_ge i)) hq'
  have hmp := Measure.measurePreserving_finSnoc
    (fun i : Fin (k + 1) ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2))
  have hpi := hmp.map_eq
  simp only [Fin.val_castSucc, Fin.val_last] at hpi
  rw [wilksMeasure_def, wilksMeasure_def,
    ← Measure.map_id (μ := betaMeasure (((ν : ℝ) - k) / 2) ((q : ℝ) / 2)),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, ← hpi,
    Measure.map_map (by fun_prop) hmp.measurable,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp [Function.comp_apply, Fin.prod_univ_castSucc]

/-- For `p ≤ ν` and `1 ≤ q` Wilks' law is a probability measure. -/
theorem isProbabilityMeasure_wilksMeasure (hp : p ≤ ν) (hq : 1 ≤ q) :
    IsProbabilityMeasure (wilksMeasure p ν q) := by
  have hq' := wilks_half_pos hq
  have (i : Fin p) :
      IsProbabilityMeasure (betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)) :=
    isProbabilityMeasureBeta ((wilks_threshold_pos hp).trans_le (wilks_shape_ge i)) hq'
  rw [wilksMeasure_def]
  infer_instance

/-- Wilks' law is a probability measure exactly in dimension zero, or when `p ≤ ν` and
`1 ≤ q`. Outside this range it is the zero measure (`wilksMeasure_of_lt`,
`wilksMeasure_zero_right`). -/
@[simp]
theorem isProbabilityMeasure_wilksMeasure_iff :
    IsProbabilityMeasure (wilksMeasure p ν q) ↔ p = 0 ∨ p ≤ ν ∧ 1 ≤ q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · exact Or.inl hp
    refine Or.inr ⟨le_of_not_gt fun hνp ↦ ?_, Nat.one_le_iff_ne_zero.2 fun hq ↦ ?_⟩
    · simp [wilksMeasure_of_lt hνp] at h
    · subst hq
      simp [wilksMeasure_zero_right hp] at h
  · rintro (rfl | ⟨hp, hq⟩)
    · rw [wilksMeasure_zero_left]
      infer_instance
    · exact isProbabilityMeasure_wilksMeasure hp hq

/-- Almost every point of the product of the beta factors of `Λ(p, ν, q)` has all its
coordinates in the open unit interval. -/
private theorem ae_forall_mem_Ioo_pi_wilks (p ν q : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun i : Fin p ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)),
      ∀ i, x i ∈ Ioo (0 : ℝ) 1 :=
  Filter.eventually_all.2 fun i ↦
    (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_mem_Ioo_betaMeasure _ _)

/-- Wilks' law is carried by the half-open interval `(0, 1]`. -/
theorem ae_mem_Ioc_wilksMeasure (p ν q : ℕ) : ∀ᵐ x ∂wilksMeasure p ν q, x ∈ Ioc (0 : ℝ) 1 := by
  rw [wilksMeasure_def, ae_map_iff (p := fun y ↦ y ∈ Ioc (0 : ℝ) 1) (by fun_prop)
    measurableSet_Ioc]
  filter_upwards [ae_forall_mem_Ioo_pi_wilks p ν q] with x hx
  exact ⟨Finset.prod_pos fun i _ ↦ (hx i).1,
    Finset.prod_le_one₀ (fun i _ ↦ (hx i).1.le) fun i _ ↦ (hx i).2.le⟩

/-- In positive dimension Wilks' law is carried by the open unit interval. -/
theorem ae_mem_Ioo_wilksMeasure (hp : 0 < p) (ν q : ℕ) :
    ∀ᵐ x ∂wilksMeasure p ν q, x ∈ Ioo (0 : ℝ) 1 := by
  rw [wilksMeasure_def, ae_map_iff (p := fun y ↦ y ∈ Ioo (0 : ℝ) 1) (by fun_prop)
    measurableSet_Ioo]
  filter_upwards [ae_forall_mem_Ioo_pi_wilks p ν q] with x hx
  refine ⟨Finset.prod_pos fun i _ ↦ (hx i).1, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne'
  rw [Fin.prod_univ_succ]
  exact (mul_le_of_le_one_right (hx 0).1.le
    (Finset.prod_le_one₀ (fun i _ ↦ (hx _).1.le) fun i _ ↦ (hx _).2.le)).trans_lt (hx 0).2

/-- A real power of Wilks' variable is, under the product of its beta factors, the product of
the real powers of the factors. -/
private theorem rpow_prod_ae_eq_prod_rpow (p ν q : ℕ) (s : ℝ) :
    (fun x : Fin p → ℝ ↦ (∏ i, x i) ^ s) =ᵐ[
      Measure.pi fun i : Fin p ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)]
      fun x ↦ ∏ i, x i ^ s := by
  filter_upwards [ae_forall_mem_Ioo_pi_wilks p ν q] with x hx
  exact (Real.finsetProd_rpow _ _ (fun i _ ↦ (hx i).1.le) s).symm

/-- The real power `Λ ^ s` of Wilks' variable is integrable for `s > -(ν - p + 1) / 2`. When
`ν < p` the law is zero and the statement is trivial. -/
theorem integrable_rpow_wilksMeasure {s : ℝ} (hs : -(((ν : ℝ) - p + 1) / 2) < s) :
    Integrable (fun x : ℝ ↦ x ^ s) (wilksMeasure p ν q) := by
  rcases lt_or_ge ν p with hνp | hpν
  · rw [wilksMeasure_of_lt hνp]
    exact integrable_zero_measure
  rw [wilksMeasure_def, integrable_map_measure (by fun_prop)
    (Measurable.aemeasurable (by fun_prop)), Function.comp_def,
    integrable_congr (rpow_prod_ae_eq_prod_rpow p ν q s)]
  refine Integrable.fintype_prod (f := fun (_ : Fin p) (x : ℝ) ↦ x ^ s) fun i ↦ ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' := wilks_half_pos hq
  have ha := wilks_shape_ge (ν := ν) i
  exact (integrable_rpow_betaMeasure_iff ((wilks_threshold_pos hpν).trans_le ha) hq').2
    (by linarith)

/-- The Mellin transform of Wilks' law. For `1 ≤ q` and `s > -(ν - p + 1) / 2`,
`E[Λ ^ s] = ∏ᵢ Γ(aᵢ + s) Γ(aᵢ + q / 2) / (Γ(aᵢ) Γ(aᵢ + q / 2 + s))` with `aᵢ = (ν - i) / 2`.
For `ν < p` both sides are `0`: the law is the zero measure, and the factor with `aᵢ = 0`
vanishes because `Γ 0 = 0`. -/
theorem integral_rpow_wilksMeasure (hq : 1 ≤ q) {s : ℝ}
    (hs : -(((ν : ℝ) - p + 1) / 2) < s) :
    ∫ x, x ^ s ∂wilksMeasure p ν q =
      ∏ i : Fin p,
        Real.Gamma (((ν : ℝ) - (i : ℕ)) / 2 + s) *
            Real.Gamma (((ν : ℝ) - (i : ℕ)) / 2 + q / 2) /
          (Real.Gamma (((ν : ℝ) - (i : ℕ)) / 2) *
            Real.Gamma (((ν : ℝ) - (i : ℕ)) / 2 + q / 2 + s)) := by
  rcases lt_or_ge ν p with hνp | hpν
  · rw [wilksMeasure_of_lt hνp, integral_zero_measure]
    exact (Finset.prod_eq_zero (i := ⟨ν, hνp⟩) (Finset.mem_univ _) (by simp)).symm
  have hq' := wilks_half_pos hq
  rw [wilksMeasure_def, integral_map (Measurable.aemeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_congr_ae (rpow_prod_ae_eq_prod_rpow p ν q s),
    integral_fintype_prod_eq_prod (fun (_ : Fin p) (x : ℝ) ↦ x ^ s)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have ha := wilks_shape_ge (ν := ν) i
  exact integral_rpow_betaMeasure ((wilks_threshold_pos hpν).trans_le ha) hq' (by linarith)

end TauCeti.Probability
