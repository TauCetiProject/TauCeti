/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Degree loss and recurrence of real polynomials

Pointwise convergence in a fixed degree bound gives coefficient convergence
by interpolation. If each polynomial has a root tending to infinity, dividing
the root equation by the highest allowed power shows that the limit loses
at least one degree. This step can be iterated when a family with a common
zero recurs under translation. The family then consists of zero polynomials.

This gives the polynomial step of the recurrence argument for algebraic support.
See G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Polynomial

variable {ι : Type*} {l : Filter ι} {d : ℕ} {p : ι → ℝ[X]} {q : ℝ[X]} {t : ι → ℝ}

private theorem coeff_interpolate_nat (hq : q.natDegree ≤ d) (k : ℕ) :
    q.coeff k = ∑ n ∈ Finset.range (d + 1), q.eval (n : ℝ) *
      (Lagrange.basis (Finset.range (d + 1)) (Nat.cast : ℕ → ℝ) n).coeff k := by
  have hd : q.degree < ↑(Finset.range (d + 1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hq)
  conv_lhs => rw [Lagrange.eq_interpolate (Nat.cast_injective (R := ℝ)).injOn hd,
    Lagrange.interpolate_apply, finsetSum_coeff]
  simp only [coeff_C_mul]

/-- A common degree bound turns pointwise convergence into convergence
of every coefficient. -/
theorem tendsto_coeff_of_tendsto_eval (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s))) (k : ℕ) :
    Tendsto (fun i ↦ (p i).coeff k) l (𝓝 (q.coeff k)) := by
  let D := max d q.natDegree
  rw [coeff_interpolate_nat (show q.natDegree ≤ D from le_max_right _ _)]
  refine (tendsto_finsetSum (Finset.range (D + 1)) (fun n _ ↦ (hc (n : ℝ)).mul_const
    ((Lagrange.basis (Finset.range (D + 1)) (Nat.cast : ℕ → ℝ) n).coeff k))).congr' ?_
  filter_upwards [hp] with i hi
  exact (coeff_interpolate_nat (hi.trans (le_max_left d q.natDegree)) k).symm

/-- At times tending to infinity the normalized samples approach the
coefficient of the highest allowed power. -/
theorem tendsto_eval_div_pow_of_tendsto_eval (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s)))
    (ht : Tendsto t l atTop) :
    Tendsto (fun i ↦ (p i).eval (t i) / t i ^ d) l (𝓝 (q.coeff d)) := by
  have hc' := tendsto_coeff_of_tendsto_eval hp hc
  have hs : Tendsto (fun i ↦ ∑ k ∈ Finset.range d,
      (p i).coeff k / t i ^ (d - k)) l (𝓝 (∑ _ ∈ Finset.range d, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    exact (hc' k).div_atTop ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hkd)).comp ht)
  simp only [Finset.sum_const_zero] at hs
  have h := hs.add (hc' d)
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 0, hp] with i hi hi'
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hi'), Finset.sum_range_succ,
    add_div, mul_div_cancel_right₀ _ (pow_ne_zero d hi.ne'), div_eq_mul_inv, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_sub₀ _ hi.ne' (Finset.mem_range.mp hk).le]
  field_simp

/-- If a root escapes to infinity, the limit has strictly smaller degree
than the common bound. This includes bound zero and the zero polynomial. -/
theorem degree_lt_of_tendsto_of_escaping_root [l.NeBot]
    (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s)))
    (ht : Tendsto t l atTop) (hz : ∀ᶠ i in l, (p i).eval (t i) = 0) :
    q.degree < (d : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero q d).mpr
  intro k hk
  rcases hk.eq_or_lt with rfl | h
  · have h := tendsto_eval_div_pow_of_tendsto_eval hp hc ht
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with i hi
    rw [hi, zero_div]
  apply tendsto_nhds_unique (tendsto_coeff_of_tendsto_eval hp hc k)
  exact tendsto_const_nhds.congr' (hp.mono fun _ hi ↦ (coeff_eq_zero_of_natDegree_lt
    (hi.trans_lt h)).symm)

variable {ι κ : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} {p : κ → ℝ[X]}

/-- A recurrent family of bounded degree with a common zero at time zero
consists entirely of zero polynomials. -/
theorem eq_zero_of_recurrent_polynomials (ht : Tendsto t l atTop)
    (hz : ∀ a, (p a).eval 0 = 0) {d : ℕ} (hd : ∀ a, (p a).natDegree ≤ d)
    (hr : ∀ a, ∃ σ : ι → κ, ∀ s, Tendsto (fun i ↦ (p (σ i)).eval (s - t i)) l
      (𝓝 ((p a).eval s))) : ∀ a, p a = 0 := by
  induction d with
  | zero =>
    intro a
    have ha := hz a
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd a))] at ha ⊢
    rw [eval_C] at ha
    rw [ha, map_zero]
  | succ d ih =>
    apply ih
    intro a
    obtain ⟨σ, hσ⟩ := hr a
    let q (i : ι) := (p (σ i)).comp (X - C (t i))
    have hq (i : ι) : (q i).natDegree ≤ d + 1 := by
      simpa [q, natDegree_comp] using hd (σ i)
    have hc (s : ℝ) : Tendsto (fun i ↦ (q i).eval s) l (𝓝 ((p a).eval s)) := by
      simpa [q, eval_comp] using hσ s
    have he (i : ι) : (q i).eval (t i) = 0 := by simp [q, eval_comp, hz]
    have hh := degree_lt_of_tendsto_of_escaping_root (.of_forall hq) hc ht (.of_forall he)
    by_cases ha : p a = 0
    · simp [ha]
    rw [degree_eq_natDegree ha, Nat.cast_lt] at hh
    exact Nat.le_of_lt_succ hh

end Polynomial
