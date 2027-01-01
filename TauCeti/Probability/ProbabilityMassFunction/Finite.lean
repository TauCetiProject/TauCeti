/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Finite sums for probability mass functions

This file records summation identities for probability mass functions: the total mass on a finite
type, the point masses on a type with at most one element, bounds on weighted sums, and the
finite-sum specializations of the marginal formulas of
`TauCeti.Probability.ProbabilityMassFunction.Marginal`.

## Main results

* `PMF.sum_toReal_eq_one`: the real values of a PMF on a finite type sum to one.
* `PMF.toReal_eq_one_of_subsingleton`: a PMF on a type with at most one element has the real value
  one at every point.
* `PMF.sum_toReal_mul_le`: a weighted sum over a finset of a function bounded above by `M ≥ 0`
  on that finset is at most `M`.
* `PMF.sum_toReal_mul_le_of_forall_le`, `PMF.abs_sum_toReal_mul_le`: on a finite type, a weighted
  sum of a function bounded above, or in absolute value, by `C` obeys the same bound.
* `PMF.sum_smul_comp_eq_sum_map_smul`: regrouping a `p`-weighted finite sum along a map `g`
  weights the groups by the pushforward `p.map g`.
* `PMF.map_fst_apply_fintype`, `PMF.map_snd_apply_fintype`: the two marginals of a product PMF are
  its row and column sums whenever the factor being summed over is finite.
* `PMF.map_fst_eq_iff_fintype`, `PMF.map_snd_eq_iff_fintype`: characterizations of prescribed
  marginals by those finite sums.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

universe u v

namespace PMF

variable {ι : Type u} {κ : Type v}

/-- The real values of a probability mass function on a finite type sum to one. -/
@[simp]
theorem sum_toReal_eq_one [Fintype ι] (μ : PMF ι) : ∑ i, (μ i).toReal = 1 := by
  have h : ∑ i, μ i = 1 := (tsum_fintype fun i ↦ μ i).symm.trans μ.tsum_coe
  rw [← ENNReal.toReal_sum fun i _ ↦ μ.apply_ne_top i, h, ENNReal.toReal_one]

/-- A probability mass function on a type with at most one element has the real value one at every
point. -/
@[simp]
theorem toReal_eq_one_of_subsingleton [Subsingleton ι] (p : PMF ι) (i : ι) :
    (p i).toReal = 1 := by
  have h : p i = 1 :=
    (tsum_eq_single i fun j hj ↦ (hj (Subsingleton.elim j i)).elim).symm.trans p.tsum_coe
  rw [h, ENNReal.toReal_one]

/-- A `p`-weighted sum over a finset `s` of a function bounded above by `M ≥ 0` on `s` is at
most `M`. -/
theorem sum_toReal_mul_le (p : PMF ι) (s : Finset ι) {ψ : ι → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hψ : ∀ y ∈ s, ψ y ≤ M) : ∑ y ∈ s, (p y).toReal * ψ y ≤ M := by
  have hs : ∑ y ∈ s, (p y).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum fun y _ ↦ p.apply_ne_top y, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (p.tsum_coe ▸ sum_le_tsum s)
  calc
    ∑ y ∈ s, (p y).toReal * ψ y ≤ ∑ y ∈ s, (p y).toReal * M :=
      Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hψ y hy) ENNReal.toReal_nonneg
    _ = (∑ y ∈ s, (p y).toReal) * M := by rw [Finset.sum_mul]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hs hM0
    _ = M := one_mul M

/-- On a finite type, a `p`-weighted sum of a function bounded above by `C` is at most `C`. -/
theorem sum_toReal_mul_le_of_forall_le [Fintype ι] (p : PMF ι) {ψ : ι → ℝ} {C : ℝ}
    (hψ : ∀ i, ψ i ≤ C) : ∑ i, (p i).toReal * ψ i ≤ C :=
  calc
    ∑ i, (p i).toReal * ψ i ≤ ∑ i, (p i).toReal * C :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hψ i) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]

/-- On a finite type, a `p`-weighted sum of a function bounded in absolute value by `C` is
bounded in absolute value by `C`. -/
theorem abs_sum_toReal_mul_le [Fintype ι] (p : PMF ι) {ψ : ι → ℝ} {C : ℝ}
    (hψ : ∀ i, |ψ i| ≤ C) : |∑ i, (p i).toReal * ψ i| ≤ C :=
  calc
    |∑ i, (p i).toReal * ψ i| ≤ ∑ i, (p i).toReal * |ψ i| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [abs_mul, ENNReal.abs_toReal]
    _ ≤ C := p.sum_toReal_mul_le_of_forall_le hψ

/-- Regrouping a sum weighted by a probability mass function along a map `g`: the weights of the
groups are those of the pushforward of the mass function. -/
theorem sum_smul_comp_eq_sum_map_smul {M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    [Module ℝ≥0∞ M] (p : PMF ι) (g : ι → κ) (f : κ → M) :
    ∑ a, p a • f (g a) = ∑ b, (p.map g) b • f b := by
  classical
  simp only [map_apply, tsum_fintype, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by simp

variable (π : PMF (ι × κ))

/-- The first marginal of a product PMF with finite second factor is obtained by summing each row
of its matrix of point masses. -/
theorem map_fst_apply_fintype [Fintype κ] (i : ι) : π.map Prod.fst i = ∑ j, π (i, j) := by
  rw [map_fst_apply, tsum_fintype]

/-- A product PMF with finite second factor has first marginal `μ` exactly when its row sums are
`μ`. -/
theorem map_fst_eq_iff_fintype [Fintype κ] (μ : PMF ι) :
    π.map Prod.fst = μ ↔ ∀ i, ∑ j, π (i, j) = μ i := by
  rw [map_fst_eq_iff]
  simp only [tsum_fintype]

/-- The second marginal of a product PMF with finite first factor is obtained by summing each
column of its matrix of point masses. -/
theorem map_snd_apply_fintype [Fintype ι] (j : κ) : π.map Prod.snd j = ∑ i, π (i, j) := by
  rw [map_snd_apply, tsum_fintype]

/-- A product PMF with finite first factor has second marginal `ν` exactly when its column sums are
`ν`. -/
theorem map_snd_eq_iff_fintype [Fintype ι] (ν : PMF κ) :
    π.map Prod.snd = ν ↔ ∀ j, ∑ i, π (i, j) = ν j := by
  rw [map_snd_eq_iff]
  simp only [tsum_fintype]

end PMF
