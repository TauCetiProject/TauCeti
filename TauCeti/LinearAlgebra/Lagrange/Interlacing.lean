/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.FieldTheory.RealClosure.IVT
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.Order.Fin.Interlacing
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Interlacing points and positive Lagrange weights

For distinct nodes `x₀, …, xₙ` in a field and points `y₀, …, yₙ₋₁`, the *Lagrange weights* of the
points are the numbers

`wⱼ = ∏ᵢ (xⱼ - yᵢ) / ∏_{k ≠ j} (xⱼ - xₖ)`,

that is, `Lagrange.nodalWeight univ x j * (Lagrange.nodal univ y).eval (x j)`. They are the residues
of the rational function `∏ᵢ (X - yᵢ) / ∏ⱼ (X - xⱼ)` at the nodes, and they sum to `1`.

Over a real closed field, the points that strictly interlace the nodes correspond bijectively to the
positive weights of sum `1`. The weights determine the values of `∏ᵢ (X - yᵢ)` at the nodes, hence
this polynomial and the increasing tuple of its roots. Conversely, for positive weights of sum `1`
the polynomial of degree at most `n` with the prescribed values at the nodes is monic of degree `n`
and changes sign between consecutive nodes, so it has a root in each gap.

The Dixon–Anderson integral over interlacing configurations
(`TauCeti.MeasureTheory.Integral.Selberg.DixonAnderson`) uses the weights as coordinates.

## Main results

* `Lagrange.sum_nodalWeight_mul_eval_nodal`: the Lagrange weights of `n` points at `n + 1` distinct
  nodes sum to `1`.
* `Lagrange.nodalWeight_neg_mul_eval_nodal_neg`: negating the nodes and the points does not change
  the Lagrange weights.
* `Lagrange.injOn_nodalWeight_mul_eval_nodal`: over a field with a partial order, monotone tuples of
  points are determined by their Lagrange weights.
* `Lagrange.bijOn_nodalWeight_mul_eval_nodal_of_strictMono` and
  `Lagrange.bijOn_nodalWeight_mul_eval_nodal_of_strictAnti`: for strictly increasing or strictly
  decreasing nodes in a real closed field, the Lagrange weights map the points that strictly
  interlace the nodes bijectively onto the positive weights of sum `1`.

## References

* G. W. Anderson, *A short proof of Selberg's generalized beta formula*, Forum Math. 3 (1991),
  415–417.
* P. J. Forrester, S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer. Math. Soc.
  45 (2008), 489–534.
-/

public section

open Finset Polynomial

namespace Lagrange

section Field

variable {ι κ F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {t : Finset κ} {v : ι → F}

/-- The Lagrange weights of a family of points at distinct nodes, one more than the points, sum to
`1`, the leading coefficient of the nodal polynomial of the points. -/
theorem sum_nodalWeight_mul_eval_nodal (hv : Set.InjOn v s) (hst : #s = #t + 1) (w : κ → F) :
    ∑ i ∈ s, nodalWeight s v i * (nodal t w).eval (v i) = 1 := by
  have hdeg : (nodal t w).degree < #s := by
    rw [degree_nodal, hst]
    exact_mod_cast (#t).lt_succ_self
  have h := coeff_interpolate_card_sub_one (s := s) (v := v) fun i ↦ (nodal t w).eval (v i)
  rw [← eq_interpolate hv hdeg, hst, Nat.add_sub_cancel, ← natDegree_nodal (s := t) (v := w),
    nodal_monic.coeff_natDegree] at h
  simpa only [mul_comm] using h.symm

/-- Negating the nodes and the points does not change the Lagrange weights when there is one more
node than points. -/
theorem nodalWeight_neg_mul_eval_nodal_neg (hst : #s = #t + 1) (w : κ → F) {i : ι} (hi : i ∈ s) :
    nodalWeight s (fun j ↦ -v j) i * (nodal t fun k ↦ -w k).eval (-v i) =
      nodalWeight s v i * (nodal t w).eval (v i) := by
  have hcard : #(s.erase i) = #t := by rw [card_erase_of_mem hi, hst, Nat.add_sub_cancel]
  have hsign : (-1 : F) ^ #t * (-1) ^ #t = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hweight : nodalWeight s (fun j ↦ -v j) i = (-1) ^ #t * nodalWeight s v i := by
    simp only [nodalWeight, ← hcard, ← prod_neg, ← inv_neg, neg_sub, neg_sub_neg]
  have heval : (nodal t fun k ↦ -w k).eval (-v i) = (-1) ^ #t * (nodal t w).eval (v i) := by
    simp only [eval_nodal, ← prod_neg, neg_sub, neg_sub_neg]
  rw [hweight, heval, mul_mul_mul_comm, hsign, one_mul]

end Field

section Interlacing

variable {K : Type*} [Field K] {n : ℕ} {x : Fin (n + 1) → K}

/-- A monotone tuple of `n` points is determined by its Lagrange weights at `n + 1` distinct
nodes. -/
theorem injOn_nodalWeight_mul_eval_nodal [PartialOrder K] (hx : Function.Injective x) :
    Set.InjOn (fun (y : Fin n → K) j ↦ nodalWeight univ x j * (nodal univ y).eval (x j))
      {y | Monotone y} := by
  intro y hy z hz hyz
  have hdeg (u : Fin n → K) : (nodal univ u).degree < #(univ : Finset (Fin (n + 1))) := by
    rw [degree_nodal, Nat.cast_lt]
    simp
  have hpoly : nodal univ y = nodal univ z :=
    eq_of_degrees_lt_of_eval_index_eq univ hx.injOn (hdeg y) (hdeg z) fun j hj ↦
      mul_left_cancel₀ (nodalWeight_ne_zero hx.injOn hj) (congrFun hyz j)
  -- The roots agree up to a permutation, and both tuples are monotone.
  rw [nodal_eq, nodal_eq] at hpoly
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C hpoly
  obtain rfl : z = y ∘ σ := funext hσ
  simpa using Tuple.unique_monotone (f := y) (σ := 1) (by simpa using hy) hz

variable [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- **Interlacing points and positive Lagrange weights**, for increasing nodes. For strictly
increasing nodes `x₀ < ⋯ < xₙ` in a real closed field, the Lagrange weights map the points `y` with
`x₀ < y₀ < x₁ < ⋯ < yₙ₋₁ < xₙ` bijectively onto the positive weights of sum `1`. -/
theorem bijOn_nodalWeight_mul_eval_nodal_of_strictMono (hx : StrictMono x) :
    Set.BijOn (fun (y : Fin n → K) j ↦ nodalWeight univ x j * (nodal univ y).eval (x j))
      {y | ∀ i, x i.castSucc < y i ∧ y i < x i.succ} {w | (∀ j, 0 < w j) ∧ ∑ j, w j = 1} := by
  -- The negated points interlace the negated nodes, which are decreasing.
  have hneg {y : Fin n → K} (hy : ∀ i, x i.castSucc < y i ∧ y i < x i.succ) (i : Fin n) :
      -x i.succ < -y i ∧ -y i < -x i.castSucc :=
    ⟨neg_lt_neg (hy i).2, neg_lt_neg (hy i).1⟩
  have hmono {y : Fin n → K} (hy : ∀ i, x i.castSucc < y i ∧ y i < x i.succ) : StrictMono y := by
    simpa only [neg_neg] using (TauCeti.strictAnti_left_of_strictInterlacing
      (η := fun i ↦ -y i) (θ := fun j ↦ -x j) (hneg hy)).neg
  refine ⟨fun y hy ↦ ⟨fun j ↦ ?_, sum_nodalWeight_mul_eval_nodal hx.injective.injOn (by simp) y⟩,
    (injOn_nodalWeight_mul_eval_nodal hx.injective).mono fun y hy ↦ (hmono hy).monotone, ?_⟩
  · have h := nodalWeight_mul_eval_nodal_pos (x := fun j ↦ -x j) (y := fun i ↦ -y i) (hneg hy) j
    rwa [nodalWeight_neg_mul_eval_nodal_neg (by simp) y (mem_univ j)] at h
  rintro w ⟨hw, hsum⟩
  -- The polynomial `P` with values `wⱼ ∏_{k ≠ j} (xⱼ - xₖ)` at the nodes is monic of degree `n` and
  -- changes sign between consecutive nodes, so it is `∏ᵢ (X - yᵢ)` for an interlacing `y`.
  set D : Fin (n + 1) → K := fun j ↦ (derivative (nodal univ x)).eval (x j)
  have hD (j : Fin (n + 1)) : D j ≠ 0 :=
    eval_derivative_nodal_ne_zero (mem_univ j) fun _ _ h ↦ hx.injective.ne h.symm
  have hweight (j : Fin (n + 1)) : nodalWeight univ x j = (D j)⁻¹ :=
    nodalWeight_eq_eval_derivative_nodal (mem_univ j)
  set P : K[X] := interpolate univ x fun j ↦ w j * D j
  have hPeval (j : Fin (n + 1)) : P.eval (x j) = w j * D j :=
    eval_interpolate_at_node _ hx.injective.injOn (mem_univ j)
  have hPcoeff : P.coeff n = 1 := by
    have h := coeff_interpolate_card_sub_one (s := univ) (v := x) fun j ↦ w j * D j
    simpa only [hweight, mul_inv_cancel_right₀ (hD _), hsum, card_fin, Nat.add_sub_cancel] using h
  have hP : P.IsMonicOfDegree n := (isMonicOfDegree_iff P n).2 ⟨natDegree_le_of_degree_le
    ((degree_interpolate_le _ hx.injective.injOn).trans_eq (by simp)), hPcoeff⟩
  have hroot (i : Fin n) : ∃ t ∈ Set.Ioo (x i.castSucc) (x i.succ), P.eval t = 0 := by
    refine P.exists_root_Ioo_of_mul_neg (hx i.castSucc_lt_succ) ?_
    rw [hPeval, hPeval, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos (hw _) (hw _))
      (eval_derivative_nodal_castSucc_mul_eval_derivative_nodal_succ_neg hx i)
  choose y hy hy0 using hroot
  have hPy : P = nodal univ y := by
    rw [nodal_eq]
    exact eq_prod_X_sub_C_of_monic_of_isRoot hP.monic (by simp [hP.natDegree_eq])
      (hmono hy).injective.injOn fun i _ ↦ hy0 i
  refine ⟨y, hy, funext fun j ↦ ?_⟩
  simp only [hweight, ← hPy, hPeval, mul_comm (w j), inv_mul_cancel_left₀ (hD j)]

/-- **Interlacing points and positive Lagrange weights**, for decreasing nodes. For strictly
decreasing nodes `x₀ > ⋯ > xₙ` in a real closed field, the Lagrange weights map the points `y` with
`x₀ > y₀ > x₁ > ⋯ > yₙ₋₁ > xₙ` bijectively onto the positive weights of sum `1`. This is the order
convention of `TauCeti.Interlaces`. -/
theorem bijOn_nodalWeight_mul_eval_nodal_of_strictAnti (hx : StrictAnti x) :
    Set.BijOn (fun (y : Fin n → K) j ↦ nodalWeight univ x j * (nodal univ y).eval (x j))
      {y | ∀ i, x i.succ < y i ∧ y i < x i.castSucc} {w | (∀ j, 0 < w j) ∧ ∑ j, w j = 1} := by
  have hneg : Set.BijOn (Neg.neg : (Fin n → K) → Fin n → K)
      {y | ∀ i, x i.succ < y i ∧ y i < x i.castSucc}
      {y | ∀ i, -x i.castSucc < y i ∧ y i < -x i.succ} := by
    refine (Equiv.neg (Fin n → K)).bijOn fun y ↦ ?_
    simp [and_comm]
  refine ((bijOn_nodalWeight_mul_eval_nodal_of_strictMono hx.neg).comp hneg).congr fun y _ ↦ ?_
  funext j
  exact nodalWeight_neg_mul_eval_nodal_neg (by simp) y (mem_univ j)

end Interlacing

end Lagrange
