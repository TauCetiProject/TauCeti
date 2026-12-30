/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.Order.Interval.Set.UnorderedInterval
import Mathlib.FieldTheory.Separable
import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
import TauCeti.Algebra.Polynomial.Coeff.IntervalSignVariations

/-!
# A divergent continued fraction in Vincent's method

The partial denominators of `[0; 1/2, 1/4, 1/8, …]` are strictly positive. Nevertheless the
even convergents stay below `0.29` and the odd ones above `1.51`. Every interval between
consecutive convergents contains both roots of the squarefree polynomial `(X - 1)(4X - 5)`,
and every corresponding transform has two sign variations.

Thus replacing the lower bound of one by strict positivity fails both for Vincent's theorem
(`Polynomial.eventually_signVariations_homogSubst_nums_dens_le_one`) and for isolation between
convergents (`Polynomial.countP_roots_between_convs_le_one`). All convergent denominators are
positive, so each substitution describes a nondegenerate interval. The proof uses
`TauCeti.contFrac` for the continued fraction and `Polynomial.signVariations_homogSubst_div`
to identify the variations with the Descartes bound on each interval.
-/

public section

open Filter GenContFract Polynomial Set
open scoped Topology

namespace TauCeti.Examples

/- For a test point x between 0.29 and 1.51, put dₙ = pₙ - x qₙ. The initial positive
errors d₁ and -d₂ range over [0.245, 0.855] and [0.07625, 1.44875]. Round these intervals
outwards so each lower bound covers the loss from the other error at the next step.
After a pair of steps the required lower bounds shrink by a factor of four. -/
private theorem dyadic_error_bounds {d : ℕ → ℝ}
    (h₁ : d 1 ∈ Icc (49 / 200) (6 / 7)) (h₂ : -d 2 ∈ Icc (1 / 14) (73 / 50))
    (hrec : ∀ n, d (n + 2) = (1 / 2) ^ (n + 2) * d (n + 1) + d n) (k : ℕ) :
    d (2 * k + 1) ∈ Icc (49 / 200 * (1 / 4) ^ k) (6 / 7) ∧
    -d (2 * k + 2) ∈ Icc (1 / 14 * (1 / 4) ^ k) (73 / 50) := by
  induction k with
  | zero => simpa using And.intro h₁ h₂
  | succ k ih =>
    obtain ⟨⟨hol, hou⟩, ⟨hel, heu⟩⟩ := ih
    have ht : 0 < (1 / 4 : ℝ) ^ k := by positivity
    have ho := hrec (2 * k + 1)
    have he := hrec (2 * k + 2)
    rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega, pow_add, pow_mul] at ho
    rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega, pow_add, pow_mul] at he
    norm_num at ho he
    rw [Nat.mul_succ, pow_succ, Nat.add_assoc, Nat.add_assoc]
    have hod : d (2 * k + 3) ∈ Icc (49 / 200 * ((1 / 4) ^ k * (1 / 4))) (6 / 7) := by
      constructor
      · linarith [mul_le_mul_of_nonneg_left heu ht.le]
      · linarith [mul_nonpos_of_nonneg_of_nonpos ht.le
          (show d (2 * k + 2) ≤ 0 by linarith)]
    refine ⟨hod, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hod.2 ht.le]
    · linarith [mul_nonneg ht.le (le_trans (by positivity) hod.1)]

variable {g : GenContFract ℝ}

private theorem dyadic_dens_pos
    (hs : ∀ n, g.s.get? n = some ⟨1, (1 / 2) ^ (n + 1)⟩) (n : ℕ) : 0 < g.dens n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [zeroth_den_eq_one]
  | one => rw [first_den_eq (hs 0)]; norm_num
  | more n ih₀ ih₁ =>
    rw [dens_recurrence (hs (n + 1)) rfl rfl]
    dsimp
    positivity

private theorem dyadic_convs_bounds (h₀ : g.h = 0)
    (hs : ∀ n, g.s.get? n = some ⟨1, (1 / 2) ^ (n + 1)⟩) (k : ℕ) :
    g.convs (2 * k) < 29 / 100 ∧ 151 / 100 < g.convs (2 * k + 1) := by
  have aux (x : ℝ) (hx : x ∈ Icc (29 / 100 : ℝ) (151 / 100)) (n : ℕ) :
      x < g.convs (2 * n + 1) ∧ g.convs (2 * n + 2) < x := by
    let d (m : ℕ) := g.nums m - x * g.dens m
    have hrec (m : ℕ) : d (m + 2) = (1 / 2) ^ (m + 2) * d (m + 1) + d m := by
      dsimp only [d]
      rw [nums_recurrence (hs (m + 1)) rfl rfl, dens_recurrence (hs (m + 1)) rfl rfl]
      ring
    have hd₀ : d 0 = -x := by simp [d, zeroth_num_eq_h, zeroth_den_eq_one, h₀]
    have hd₁ : d 1 = 1 - x / 2 := by
      simp [d, first_num_eq (hs 0), first_den_eq (hs 0), h₀]
      ring
    obtain ⟨hl, hu⟩ := hx
    have h₁ : d 1 ∈ Icc (49 / 200) (6 / 7) := by constructor <;> linarith
    have h₂ : -d 2 ∈ Icc (1 / 14) (73 / 50) := by
      rw [hrec 0, hd₀, hd₁]
      constructor <;> linarith
    obtain ⟨ho, he⟩ := dyadic_error_bounds h₁ h₂ hrec n
    rw [conv_eq_num_div_den, conv_eq_num_div_den, lt_div_iff₀ (dyadic_dens_pos hs _),
      div_lt_iff₀ (dyadic_dens_pos hs _)]
    exact ⟨sub_pos.mp (lt_of_lt_of_le (by positivity) ho.1),
      sub_neg.mp (neg_pos.mp (lt_of_lt_of_le (by positivity) he.1))⟩
  have h : (29 / 100 : ℝ) ≤ 151 / 100 := by norm_num
  refine ⟨?_, (aux _ (right_mem_Icc.mpr h) k).1⟩
  cases k with
  | zero => norm_num [zeroth_conv_eq_h, h₀]
  | succ k => rw [Nat.mul_succ]; exact (aux _ (left_mem_Icc.mpr h) k).2

private theorem quadratic_squarefree_roots :
    let f : ℝ[X] := (X - 1) * (4 * X - 5)
    Squarefree f ∧ f.roots = {1} + {(5 / 4 : ℝ)} := by
  have h : (X - 1) * (4 * X - 5 : ℝ[X]) = C 4 * ((X - C 1) * (X - C (5 / 4))) := by
    have he : (C 4 : ℝ[X]) * C (5 / 4) = 5 := by rw [← map_mul]; norm_num [map_ofNat]
    rw [mul_left_comm (C 4), mul_sub (C 4), he, C_1, map_ofNat]
  have hsep : ((X - C 1) * (X - C (5 / 4)) : ℝ[X]).Separable :=
    separable_X_sub_C.mul separable_X_sub_C
      (isCoprime_X_sub_C_of_isUnit_sub (by norm_num))
  dsimp only
  rw [h]
  constructor
  · rw [mul_comm]
    exact (hsep.mul_unit (isUnit_C.mpr (by norm_num))).squarefree
  · rw [roots_C_mul _ (by norm_num), roots_mul hsep.squarefree.ne_zero,
      roots_X_sub_C, roots_X_sub_C]

private theorem dyadic_root_count (h₀ : g.h = 0)
    (hs : ∀ n, g.s.get? n = some ⟨1, (1 / 2) ^ (n + 1)⟩) (m : ℕ) :
    let f : ℝ[X] := (X - 1) * (4 * X - 5)
    f.roots.countP (· ∈ uIoo (g.convs m) (g.convs (m + 1))) = 2 := by
  have hmem (x : ℝ) (hx : x ∈ Icc (29 / 100 : ℝ) (151 / 100)) :
      x ∈ uIoo (g.convs m) (g.convs (m + 1)) := by
    have hb := dyadic_convs_bounds h₀ hs
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      exact mem_uIoo_of_lt ((hb k).1.trans_le hx.1) (hx.2.trans_lt (hb k).2)
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact mem_uIoo_of_gt ((hb (k + 1)).1.trans_le hx.1) (hx.2.trans_lt (hb k).2)
  dsimp only
  rw [quadratic_squarefree_roots.2]
  refine (Multiset.countP_eq_card.mpr ?_).trans (by simp)
  intro x hx
  apply hmem
  simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num

/-- Strict positivity of the partial denominators does not suffice in Vincent's theorem.
For `[0; 1/2, 1/4, …]` the convergents diverge, and the squarefree quadratic
`(X - 1)(4X - 5)` has two roots between every consecutive pair and two sign variations
after every corresponding substitution. -/
theorem exists_divergent_simpContFract_signVariations_eq_two :
    let f : ℝ[X] := (X - 1) * (4 * X - 5)
    Squarefree f ∧ ∃ c : SimpContFract ℝ, let g : GenContFract ℝ := c
      g.h = 0 ∧ (∀ n, g.partDens.get? n = some ((1 / 2) ^ (n + 1))) ∧
      (∀ n, 0 < g.dens n) ∧
      (∀ n, g.convs (2 * n) < 29 / 100 ∧ 151 / 100 < g.convs (2 * n + 1)) ∧
      (∀ x, ¬ Tendsto g.convs atTop (𝓝 x)) ∧
      ∀ m, f.roots.countP (· ∈ uIoo (g.convs m) (g.convs (m + 1))) = 2 ∧
        (f.homogSubst f.natDegree
          !![g.nums (m + 1), g.nums m; g.dens (m + 1), g.dens m]).signVariations = 2 := by
  intro f
  let g := contFrac (fun _ ↦ (1 : ℝ)) (fun n ↦ (1 / 2) ^ n)
  have hg : g.IsSimpContFract := by
    intro n a ha
    simpa [g] using ha.symm
  have hs : ∀ n, g.s.get? n = some ⟨1, (1 / 2) ^ (n + 1)⟩ := contFrac_s_get? _ _
  have h₀ : g.h = 0 := contFrac_h _ _
  have hb := dyadic_convs_bounds h₀ hs
  refine ⟨quadratic_squarefree_roots.1, ⟨g, hg⟩, h₀, contFrac_partDens_get? _ _,
    dyadic_dens_pos hs, hb, ?_, ?_⟩
  · intro x hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (1 / 2) (by norm_num)
    have he := hN (2 * N) (by omega)
    have ho := hN (2 * N + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at he ho
    linarith [(hb N).1, (hb N).2, he.1, ho.2]
  · intro m
    have hc := dyadic_root_count h₀ hs m
    refine ⟨hc, le_antisymm ?_ ?_⟩
    · have hd : f.natDegree ≤ 2 := by unfold f; compute_degree
      have ht := (natDegree_homogSubst_le f f.natDegree
        !![g.nums (m + 1), g.nums m; g.dens (m + 1), g.dens m]).trans hd
      rw [signVariations_eq_signVariations_map_coeff_range ht]
      exact (List.signVariations_le_length_sub_one _).trans (by simp)
    · rw [← signVariations_homogSubst_div _ _ _ _ (dyadic_dens_pos hs _) (dyadic_dens_pos hs _),
        ← conv_eq_num_div_den, ← conv_eq_num_div_den, ← intervalSignVariations_def, ← hc]
      -- Order the endpoints only for the application of Descartes' inequality.
      let a := g.convs m
      let b := g.convs (m + 1)
      refine le_of_eq_of_le (Multiset.countP_congr rfl ?_)
        ((countP_roots_Ioo_le_intervalSignVariations f (min a b) (max a b)).trans_eq ?_)
      · intro x _
        rw [← Ioo_min_max, mem_Ioo]
      · rcases le_total a b with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, intervalSignVariations_comm]

end TauCeti.Examples
