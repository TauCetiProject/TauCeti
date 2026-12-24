/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.Data.Fin.Tuple.Spacing
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Selberg.DixonAnderson
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono
import TauCeti.Order.Fin.Interlacing
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Selberg's integral

For `0 < α`, `0 < β` and `0 ≤ γ`, Selberg's integral is

`∫_{(0, 1)ⁿ} ∏ᵢ xᵢ ^ (α - 1) (1 - xᵢ) ^ (β - 1) · |∏_{i<j} (xⱼ - xᵢ)| ^ (2 γ) dx =
  ∏_{j<n} Γ(α + j γ) Γ(β + j γ) Γ(1 + (j + 1) γ) / (Γ(α + β + (n + j - 1) γ) Γ(1 + γ))`.

For `n = 1` it is Euler's Beta integral, and in general it is the normalization of the density of
the Jacobi beta ensemble. The file also gives its form over an arbitrary interval `(a, b)`.

The proof is Anderson's. For `0 < γ`, consider the pairs `(x, y)` of `n + 1` points and `n` points
of the unit interval that interlace, `0 < x₀ < y₀ < x₁ < ⋯ < yₙ₋₁ < xₙ < 1`. The integral over all
such pairs of

`∏ᵢ xᵢ ^ (α - 1) (1 - xᵢ) ^ (β - 1) · |∏_{i<j} (xⱼ - xᵢ)| |∏_{k<l} (yₗ - yₖ)| ·
  ∏ᵢ ∏ₗ |xᵢ - yₗ| ^ (γ - 1)`

can be computed in both orders. In each order the inner integral is a Dixon–Anderson integral
(`TauCeti.lintegral_dixonAnderson`), with nodes `x` for the integral over `y` and with nodes
`0, y₀, …, yₙ₋₁, 1` for the integral over `x`. Comparing the results expresses the integral with
`n + 1` variables and exponents `α, β` through the one with `n` variables and exponents
`α + γ, β + γ`, and the formula follows by induction. For `γ = 0` the integrand is a product.

## Main results

* `TauCeti.lintegral_selberg_Ioo`, `TauCeti.integrableOn_selberg_Ioo` and
  `TauCeti.integral_selberg_Ioo`: Selberg's integral over `(a, b)ⁿ`.
* `TauCeti.integral_selberg`: Selberg's integral over the unit cube.

## References

* A. Selberg, *Bemerkninger om et multipelt integral*, Norsk Mat. Tidsskr. 26 (1944), 71–78.
* G. W. Anderson, *A short proof of Selberg's generalized beta formula*, Forum Math. 3 (1991),
  415–417.
* P. J. Forrester, S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer. Math. Soc.
  45 (2008), 489–534.
-/

public section

noncomputable section

open Finset MeasureTheory Matrix Set
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {α β γ : ℝ}

/-- The Selberg weight. -/
private def selbergWeight (α β : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1)

/-- The strictly increasing configurations in the open unit cube. -/
private def selbergChamber (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}

/-- The strictly interlacing pairs in the unit interval. -/
private def interlacingPairs (n : ℕ) : Set ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) :=
  {p | (0 < p.1 0 ∧ p.1 (Fin.last n) < 1) ∧
    ∀ l : Fin n, p.1 l.castSucc < p.2 l ∧ p.2 l < p.1 l.succ}

private theorem measurableSet_interlacingPairs (n : ℕ) :
    MeasurableSet (interlacingPairs n) := by
  unfold interlacingPairs
  measurability

/-- An interlacing pair strictly interlaces in the reversed order of `ℝ`, the convention of
`TauCeti.Order.Fin.Interlacing`. -/
private theorem interlacing_toDual {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ interlacingPairs n) (l : Fin n) :
    OrderDual.toDual (p.1 l.succ) < OrderDual.toDual (p.2 l) ∧
      OrderDual.toDual (p.2 l) < OrderDual.toDual (p.1 l.castSucc) :=
  ⟨(hp.2 l).2, (hp.2 l).1⟩

private theorem strictMono_fst_of_mem {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ interlacingPairs n) : StrictMono p.1 :=
  strictAnti_toDual_comp_iff.1 (strictAnti_right_of_strictInterlacing (interlacing_toDual hp))

private theorem mem_interlacingPairs_iff_left {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ interlacingPairs n ↔ x ∈ selbergChamber (n + 1) ∧
      y ∈ Set.univ.pi fun i : Fin n ↦ Ioo (x i.castSucc) (x i.succ) := by
  refine ⟨fun h ↦ ⟨⟨strictMono_fst_of_mem h, fun i ↦ ⟨h.1.1.trans_le ?_, lt_of_le_of_lt ?_ h.1.2⟩⟩,
    fun i _ ↦ h.2 i⟩, fun h ↦ ⟨⟨(h.1.2 0).1, (h.1.2 _).2⟩, fun l ↦ h.2 l trivial⟩⟩
  · exact (strictMono_fst_of_mem h).monotone (Fin.zero_le i)
  · exact (strictMono_fst_of_mem h).monotone (Fin.le_last i)

/-- The nodes `0, y₀, …, yₙ₋₁, 1`. -/
private def unitNodes (y : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  Fin.cons 0 (Fin.snoc y 1 : Fin (n + 1) → ℝ)

private theorem mem_interlacingPairs_iff_right {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ interlacingPairs n ↔ y ∈ selbergChamber n ∧
      x ∈ Set.univ.pi fun i : Fin (n + 1) ↦ Ioo (unitNodes y i.castSucc) (unitNodes y i.succ) := by
  have hbox : (x ∈ Set.univ.pi fun i : Fin (n + 1) ↦
      Ioo (unitNodes y i.castSucc) (unitNodes y i.succ)) ↔ (x, y) ∈ interlacingPairs n := by
    simp only [Set.mem_univ_pi, Set.mem_Ioo, forall_and, interlacingPairs, Set.mem_ofPred_eq,
      unitNodes, Fin.cons_succ]
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ' (P := fun i ↦ x i < _)]
    simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ,
      Fin.snoc_castSucc, Fin.snoc_last]
    tauto
  rw [hbox]
  refine ⟨fun h ↦ ⟨⟨strictAnti_toDual_comp_iff.1
    (strictAnti_left_of_strictInterlacing (interlacing_toDual h)), fun i ↦ ?_⟩, h⟩, fun h ↦ h.2⟩
  have hx := (mem_interlacingPairs_iff_left.1 h).1.2
  exact ⟨(hx _).1.trans (h.2 i).1, (h.2 i).2.trans (hx _).2⟩

private theorem strictMono_unitNodes {y : Fin n → ℝ} (hy : y ∈ selbergChamber n) :
    StrictMono (unitNodes y) := by
  have h := (tupleSpacings_pos_iff 0 1 y).2
    ⟨hy.1, fun i ↦ (hy.2 i).1, fun i ↦ (hy.2 i).2, zero_lt_one⟩
  simpa only [unitNodes, tupleSpacings_apply, sub_pos, ← Fin.strictMono_iff_lt_succ] using h

/-- Integrating out the inner configuration of an interlacing pair. -/
private theorem setLIntegral_inner {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hγ : 0 < γ) :
    ∫⁻ y in Set.univ.pi fun i : Fin n ↦ Ioo (x i.castSucc) (x i.succ),
        ENNReal.ofReal (|(vandermonde y).det| * ∏ i, ∏ l, |x i - y l| ^ (γ - 1)) =
      ENNReal.ofReal (Real.Gamma γ ^ (n + 1) / Real.Gamma ((n + 1) * γ) *
        |(vandermonde x).det| ^ (2 * γ - 1)) := by
  have h := lintegral_dixonAnderson hx (s := fun _ ↦ γ) fun _ ↦ hγ
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← two_mul,
    ← abs_det_vandermonde_rpow_eq_prod] at h
  rw [← h]
  refine lintegral_congr fun y ↦ ?_
  rw [Finset.prod_comm]
  simp only [abs_sub_comm]

/-- The pair product of the nodes `0, y₀, …, yₙ₋₁, 1` with exponents `α, γ, …, γ, β`. -/
private theorem prod_prod_Ioi_unitNodes {y : Fin n → ℝ} (hy : y ∈ selbergChamber n) :
    ∏ i, ∏ j ∈ Finset.Ioi i, |unitNodes y i - unitNodes y j| ^
        ((Fin.cons α (Fin.snoc (fun _ ↦ γ) β : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) i +
          (Fin.cons α (Fin.snoc (fun _ ↦ γ) β : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) j - 1) =
      selbergWeight (α + γ) (β + γ) y * |(vandermonde y).det| ^ (2 * γ - 1) := by
  have hsnoc (i : Fin (n + 1)) : (Fin.snoc (fun l ↦ (y l, γ)) (1, β) : Fin (n + 1) → ℝ × ℝ) i =
      ((Fin.snoc y 1 : Fin (n + 1) → ℝ) i, (Fin.snoc (fun _ ↦ γ) β : Fin (n + 1) → ℝ) i) := by
    induction i using Fin.lastCases <;> simp
  have h := prod_prod_Ioi_snoc (fun p q : ℝ × ℝ ↦ |p.1 - q.1| ^ (p.2 + q.2 - 1))
    (fun l ↦ (y l, γ)) (1, β)
  simp only [hsnoc] at h
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.prod_Ioi_zero, Fin.prod_Ioi_succ, unitNodes,
    Fin.cons_zero, Fin.cons_succ]
  rw [h, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_sub, abs_neg, abs_one, Real.one_rpow, mul_one,
    ← two_mul, ← abs_det_vandermonde_rpow_eq_prod, selbergWeight, Finset.prod_mul_distrib]
  have hleft (l : Fin n) : |y l| = y l := abs_of_pos (hy.2 l).1
  have hright (l : Fin n) : |y l - 1| ^ (γ + β - 1) = (1 - y l) ^ (β + γ - 1) := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hy.2 l).2), add_comm γ]
  simp only [hleft, hright]
  ring

/-- Integrating out the outer configuration of an interlacing pair. -/
private theorem setLIntegral_outer {y : Fin n → ℝ} (hy : y ∈ selbergChamber n) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) :
    ∫⁻ x in Set.univ.pi fun i : Fin (n + 1) ↦ Ioo (unitNodes y i.castSucc) (unitNodes y i.succ),
        ENNReal.ofReal (selbergWeight α β x * |(vandermonde x).det| *
          ∏ i, ∏ l, |x i - y l| ^ (γ - 1)) =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β * Real.Gamma γ ^ n /
          Real.Gamma (α + β + n * γ) *
        (selbergWeight (α + γ) (β + γ) y * |(vandermonde y).det| ^ (2 * γ - 1))) := by
  have h := lintegral_dixonAnderson (strictMono_unitNodes hy)
    (s := Fin.cons α (Fin.snoc (fun _ ↦ γ) β : Fin (n + 1) → ℝ))
    (Fin.cases (by simpa using hα) (Fin.lastCases (by simpa using hβ) fun _ ↦ by simpa using hγ))
  rw [prod_prod_Ioi_unitNodes hy] at h
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1),
    Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, unitNodes] at h
  rw [show α + β + n * γ = α + (n * γ + β) by ring, mul_assoc, mul_comm (Real.Gamma β), ← h]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ ?_
  have hx01 := (mem_interlacingPairs_iff_left.1 (mem_interlacingPairs_iff_right.2 ⟨hy, hx⟩)).1.2
  have hprod (i : Fin (n + 1)) : |x i - 0| ^ (α - 1) *
      ((∏ l, |x i - y l| ^ (γ - 1)) * |x i - 1| ^ (β - 1)) =
      x i ^ (α - 1) * (1 - x i) ^ (β - 1) * ∏ l, |x i - y l| ^ (γ - 1) := by
    rw [sub_zero, abs_of_pos (hx01 i).1, abs_sub_comm (x i) 1,
      abs_of_pos (sub_pos.2 (hx01 i).2)]
    ring
  simp only [hprod, selbergWeight, Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
  congr 1
  ring

/-- The integral of the Selberg weight over the strictly increasing configurations. -/
private def selbergChamberIntegral (n : ℕ) (α β γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in selbergChamber n, ENNReal.ofReal (selbergWeight α β x * |(vandermonde x).det| ^ (2 * γ))

private theorem measurableSet_selbergChamber (n : ℕ) : MeasurableSet (selbergChamber n) :=
  measurableSet_setOf_strictMono_and_forall_mem measurableSet_Ioo

private theorem selbergWeight_nonneg {x : Fin n → ℝ} (hx : x ∈ selbergChamber n) :
    0 ≤ selbergWeight α β x :=
  Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx.2 i).1.le _)
    (Real.rpow_nonneg (sub_nonneg.2 (hx.2 i).2.le) _)

/-- The integrand of Anderson's double integral over the interlacing pairs. -/
private def pairWeight (α β γ : ℝ) (x : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  selbergWeight α β x * |(vandermonde x).det| *
    (|(vandermonde y).det| * ∏ i, ∏ l, |x i - y l| ^ (γ - 1))

private theorem rpow_two_mul_sub_one_mul_self {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    t ^ (2 * γ - 1) * t = t ^ (2 * γ) := by
  rw [← Real.rpow_add_one ht.ne', sub_add_cancel]

private theorem abs_det_vandermonde_pos {x : Fin n → ℝ} (hx : x ∈ selbergChamber n) :
    0 < |(vandermonde x).det| :=
  abs_pos.2 (det_vandermonde_ne_zero_iff.2 hx.1.injective)

/-- Integrating the pair weight over the inner configurations. -/
private theorem lintegral_pairWeight_left (hγ : 0 < γ) :
    ∫⁻ x, ∫⁻ y, (interlacingPairs n).indicator
        (fun p ↦ ENNReal.ofReal (pairWeight α β γ p.1 p.2)) (x, y) =
      ENNReal.ofReal (Real.Gamma γ ^ (n + 1) / Real.Gamma ((n + 1) * γ)) *
        selbergChamberIntegral (n + 1) α β γ := by
  classical
  have hΓ : 0 ≤ Real.Gamma γ ^ (n + 1) / Real.Gamma ((n + 1) * γ) :=
    div_nonneg (pow_nonneg (Real.Gamma_pos_of_pos hγ).le _)
      (Real.Gamma_pos_of_pos (by positivity)).le
  rw [selbergChamberIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_selbergChamber _)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ selbergChamber (n + 1)
  · have hV := abs_det_vandermonde_pos hx
    have hw : 0 ≤ selbergWeight α β x * |(vandermonde x).det| :=
      mul_nonneg (selbergWeight_nonneg hx) hV.le
    calc ∫⁻ y, (interlacingPairs n).indicator
          (fun p ↦ ENNReal.ofReal (pairWeight α β γ p.1 p.2)) (x, y)
        = ∫⁻ y in Set.univ.pi fun i : Fin n ↦ Ioo (x i.castSucc) (x i.succ),
            ENNReal.ofReal (pairWeight α β γ x y) := by
          rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
          refine lintegral_congr fun y ↦ ?_
          simp only [indicator_apply, mem_interlacingPairs_iff_left, hx, true_and]
      _ = _ := by
          simp only [pairWeight, ENNReal.ofReal_mul hw]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_inner hx.1 hγ,
            ← ENNReal.ofReal_mul hw, indicator_of_mem hx, ← ENNReal.ofReal_mul hΓ,
            ← rpow_two_mul_sub_one_mul_self hV]
          congr 1
          ring
  · rw [indicator_of_notMem hx]
    refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h ↦ hx (mem_interlacingPairs_iff_left.1 h).1) _

/-- Integrating the pair weight over the outer configurations. -/
private theorem lintegral_pairWeight_right (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∫⁻ y, ∫⁻ x, (interlacingPairs n).indicator
        (fun p ↦ ENNReal.ofReal (pairWeight α β γ p.1 p.2)) (x, y) =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β * Real.Gamma γ ^ n /
        Real.Gamma (α + β + n * γ)) * selbergChamberIntegral n (α + γ) (β + γ) γ := by
  classical
  have hΓ : 0 ≤ Real.Gamma α * Real.Gamma β * Real.Gamma γ ^ n / Real.Gamma (α + β + n * γ) :=
    div_nonneg (mul_nonneg (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ)).le
      (pow_nonneg (Real.Gamma_pos_of_pos hγ).le _)) (Real.Gamma_pos_of_pos (by positivity)).le
  rw [selbergChamberIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_selbergChamber _)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ selbergChamber n
  · have hV := abs_det_vandermonde_pos hy
    have hcomm (x : Fin (n + 1) → ℝ) : pairWeight α β γ x y = |(vandermonde y).det| *
        (selbergWeight α β x * |(vandermonde x).det| * ∏ i, ∏ l, |x i - y l| ^ (γ - 1)) := by
      rw [pairWeight]
      ring
    calc ∫⁻ x, (interlacingPairs n).indicator
          (fun p ↦ ENNReal.ofReal (pairWeight α β γ p.1 p.2)) (x, y)
        = ∫⁻ x in Set.univ.pi fun i : Fin (n + 1) ↦
            Ioo (unitNodes y i.castSucc) (unitNodes y i.succ),
            ENNReal.ofReal (pairWeight α β γ x y) := by
          rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
          refine lintegral_congr fun x ↦ ?_
          simp only [indicator_apply, mem_interlacingPairs_iff_right, hy, true_and]
      _ = _ := by
          simp only [hcomm, ENNReal.ofReal_mul hV.le]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_outer hy hα hβ hγ,
            ← ENNReal.ofReal_mul hV.le, indicator_of_mem hy, ← ENNReal.ofReal_mul hΓ,
            ← rpow_two_mul_sub_one_mul_self hV]
          congr 1
          ring
  · rw [indicator_of_notMem hy]
    refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h ↦ hy (mem_interlacingPairs_iff_right.1 h).1) _

/-- **Anderson's recursion**: the double integral over the interlacing pairs in both orders. -/
private theorem selbergChamberIntegral_succ (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (n : ℕ) :
    ENNReal.ofReal (Real.Gamma γ ^ (n + 1) / Real.Gamma ((n + 1) * γ)) *
        selbergChamberIntegral (n + 1) α β γ =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β * Real.Gamma γ ^ n /
        Real.Gamma (α + β + n * γ)) * selbergChamberIntegral n (α + γ) (β + γ) γ := by
  rw [← lintegral_pairWeight_left hγ, ← lintegral_pairWeight_right hα hβ hγ]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  refine Measurable.indicator ?_ (measurableSet_interlacingPairs n)
  simp only [pairWeight, selbergWeight, det_vandermonde]
  fun_prop

/-- The closed form of the integral over the strictly increasing configurations. -/
private theorem selbergChamberIntegral_eq (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (n : ℕ) :
    selbergChamberIntegral n α β γ = ENNReal.ofReal
      ((∏ j ∈ Finset.range n, Real.Gamma ((j + 1) * γ) / Real.Gamma γ) *
        ∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) /
          Real.Gamma (α + β + (n + j - 1) * γ)) := by
  have hΓγ := Real.Gamma_pos_of_pos hγ
  induction n generalizing α β with
  | zero =>
    have huniv : selbergChamber 0 = Set.univ :=
      eq_univ_of_forall fun x ↦ ⟨Subsingleton.strictMono x, fun i ↦ i.elim0⟩
    simp [selbergChamberIntegral, selbergWeight, huniv, volume_pi]
  | succ n ih =>
    have hΓs : 0 < Real.Gamma (α + β + n * γ) := Real.Gamma_pos_of_pos (by positivity)
    have hc : 0 < Real.Gamma γ ^ (n + 1) / Real.Gamma ((n + 1) * γ) :=
      div_pos (pow_pos hΓγ _) (Real.Gamma_pos_of_pos (by positivity))
    have hd : 0 ≤ Real.Gamma α * Real.Gamma β * Real.Gamma γ ^ n / Real.Gamma (α + β + n * γ) :=
      div_nonneg (mul_nonneg (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ)).le
        (pow_nonneg hΓγ.le _)) hΓs.le
    refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [selbergChamberIntegral_succ hα hβ hγ, ih (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul hc.le]
    congr 1
    have hshift (j : ℕ) : Real.Gamma (α + (j + 1 : ℕ) * γ) * Real.Gamma (β + (j + 1 : ℕ) * γ) /
        Real.Gamma (α + β + ((n + 1 : ℕ) + (j + 1 : ℕ) - 1) * γ) =
        Real.Gamma (α + γ + j * γ) * Real.Gamma (β + γ + j * γ) /
          Real.Gamma (α + γ + (β + γ) + (n + j - 1) * γ) := by
      push_cast
      refine congrArg₂ (· / ·) (congrArg₂ (· * ·) (congrArg _ ?_) (congrArg _ ?_))
        (congrArg _ ?_) <;> ring
    rw [Finset.prod_range_succ (fun j : ℕ ↦ Real.Gamma ((j + 1) * γ) / Real.Gamma γ),
      Finset.prod_range_succ' _ n]
    simp only [hshift]
    push_cast
    rw [show α + β + ((n : ℝ) + 1 + 0 - 1) * γ = α + β + n * γ by ring, zero_mul, add_zero,
      add_zero]
    field_simp
    ring

/-- Folding the cube onto the strictly increasing configurations. -/
private theorem setLIntegral_cube_eq_factorial_mul (α β γ : ℝ) (n : ℕ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (selbergWeight α β x * |(vandermonde x).det| ^ (2 * γ)) =
      n.factorial * selbergChamberIntegral n α β γ := by
  have hcube : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← lintegral_indicator hcube, volume_pi,
    Probability.lintegral_eq_factorial_mul_setLIntegral_setOf_strictMono_comp measurableSet_lt'
      (fun σ ↦ measurePreserving_pi_comp_equiv (fun _ ↦ volume) σ)
      (Probability.ae_injective_pi fun _ ↦ volume) (fun σ x ↦ ?_) 1,
    selbergChamberIntegral, setLIntegral_indicator hcube, volume_pi]
  · congr 3
    ext x
    simp [selbergChamber, and_comm]
  · have hmem : x ∘ σ ∈ (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) ↔
        x ∈ Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_univ_pi, Function.comp_apply]
      exact σ.forall_congr_right (q := fun i ↦ x i ∈ Ioo (0 : ℝ) 1)
    have hw : selbergWeight α β (x ∘ σ) = selbergWeight α β x :=
      Equiv.prod_comp σ fun i ↦ x i ^ (α - 1) * (1 - x i) ^ (β - 1)
    classical
    simp only [indicator_apply, hmem, hw, abs_det_vandermonde_comp_perm]

/-- The case `γ = 0` and the case of one variable: the weight is a product. -/
private theorem setLIntegral_cube_selbergWeight (α β : ℝ) (n : ℕ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1, ENNReal.ofReal (selbergWeight α β x) =
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1))) ^ n := by
  have h : ∀ x ∈ Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (selbergWeight α β x) =
        ∏ i, ENNReal.ofReal (x i ^ (α - 1) * (1 - x i) ^ (β - 1)) := fun x hx ↦
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg
      (Real.rpow_nonneg (hx i trivial).1.le _)
      (Real.rpow_nonneg (sub_nonneg.2 (hx i trivial).2.le) _)
  rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) h, volume_pi,
    Measure.restrict_pi_pi, lintegral_fintype_prod_eq_prod
      (f := fun _ t ↦ ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1))) _ (fun _ ↦ by fun_prop)]
  simp

/-- Selberg's integral for `0 < γ`. -/
private theorem setLIntegral_cube_of_pos (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (n : ℕ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (selbergWeight α β x * |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
        Real.Gamma (1 + (j + 1) * γ) /
          (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ))) := by
  rw [setLIntegral_cube_eq_factorial_mul, selbergChamberIntegral_eq hα hβ hγ,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 γ, Real.Gamma_add_one hγ.ne', add_comm 1 (((j : ℝ) + 1) * γ),
    Real.Gamma_add_one (by positivity)]
  push_cast
  field_simp

/-- Selberg's integral over the unit cube for `0 ≤ γ`. -/
private theorem setLIntegral_cube (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (selbergWeight α β x * |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal (∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
        Real.Gamma (1 + (j + 1) * γ) /
          (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ))) := by
  rcases hγ.eq_or_lt with rfl | hγ
  · have hpos : 0 ≤ Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) :=
      (div_pos (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))
        (Real.Gamma_pos_of_pos (add_pos hα hβ))).le
    -- The one-dimensional Beta integral is the case of one variable, where `γ` is immaterial.
    have hone : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * (1 - t) ^ (β - 1)) =
        ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
      have h := setLIntegral_cube_of_pos hα hβ one_pos 1
      simpa [setLIntegral_cube_selbergWeight, one_add_one_eq_two] using h
    have h := setLIntegral_cube_selbergWeight α β n
    rw [hone, ← ENNReal.ofReal_pow hpos] at h
    simpa [div_pow] using h
  · exact setLIntegral_cube_of_pos hα hβ hγ n

variable {a b : ℝ}

/-- The substitution `x = (b - a) y + a` pulls a power of `b - a` out of Selberg's integrand. -/
private theorem selberg_integrand_comp_affine (hab : a < b) (α β γ : ℝ) {y : Fin n → ℝ}
    (hy : y ∈ Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((∏ i, ((b - a) * y i + a - a) ^ (α - 1) *
        (b - ((b - a) * y i + a)) ^ (β - 1)) *
          |(vandermonde fun i ↦ (b - a) * y i + a).det| ^ (2 * γ)) =
      ENNReal.ofReal ((b - a) ^ (n * (α - 1 + (β - 1) + (n - 1) * γ))) *
        ENNReal.ofReal (selbergWeight α β y * |(vandermonde y).det| ^ (2 * γ)) := by
  have hr : 0 < b - a := sub_pos.2 hab
  have hfac (i : Fin n) : ((b - a) * y i + a - a) ^ (α - 1) *
      (b - ((b - a) * y i + a)) ^ (β - 1) =
      (b - a) ^ (α - 1 + (β - 1)) * (y i ^ (α - 1) * (1 - y i) ^ (β - 1)) := by
    rw [add_sub_cancel_right, show b - ((b - a) * y i + a) = (b - a) * (1 - y i) by ring,
      Real.mul_rpow hr.le (hy i trivial).1.le,
      Real.mul_rpow hr.le (sub_nonneg.2 (hy i trivial).2.le), Real.rpow_add hr]
    ring
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, abs_det_vandermonde_const_mul_add_rpow,
    abs_of_pos hr, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Finset.pow_card_mul_prod,
    Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hr.le,
    show (n : ℝ) * (α - 1 + (β - 1) + (n - 1) * γ) =
      (α - 1 + (β - 1)) * n + 2 * γ * (n * (n - 1) / 2) by ring, Real.rpow_add hr, selbergWeight]
  congr 1
  ring

/-- **Selberg's integral** over an interval, in the form of an extended nonnegative integral. For
`a < b`, `0 < α`, `0 < β` and `0 ≤ γ`, the integral over `(a, b)ⁿ` of
`∏ (xᵢ - a) ^ (α - 1) (b - xᵢ) ^ (β - 1) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`(b - a) ^ (n (α + β - 1 + (n - 1) γ))` times
`∏_{j < n} Γ(α + j γ) Γ(β + j γ) Γ(1 + (j + 1) γ) / (Γ(α + β + (n + j - 1) γ) Γ(1 + γ))`. -/
theorem lintegral_selberg_Ioo (hab : a < b) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫⁻ x in Set.univ.pi fun _ : Fin n ↦ Ioo a b,
        ENNReal.ofReal ((∏ i, (x i - a) ^ (α - 1) * (b - x i) ^ (β - 1)) *
          |(vandermonde x).det| ^ (2 * γ)) =
      ENNReal.ofReal ((b - a) ^ (n * (α + β - 1 + (n - 1) * γ)) *
        ∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
          Real.Gamma (1 + (j + 1) * γ) /
            (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ))) := by
  have hr : 0 < b - a := sub_pos.2 hab
  have haff (y : Fin n → ℝ) : (fun _ ↦ a) + (b - a) • y = fun i ↦ (b - a) * y i + a := by
    ext i
    simp [add_comm]
  have hpre : (fun y : Fin n → ℝ ↦ (fun _ ↦ a) + (b - a) • y) ⁻¹' (Set.univ.pi fun _ ↦ Ioo a b) =
      Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_Ioo, lt_add_iff_pos_right, mul_pos_iff_of_pos_left hr, ← lt_sub_iff_add_lt',
      mul_lt_iff_lt_one_right hr]
  have h := Measure.setLIntegral_comp_add_smul volume (fun x : Fin n → ℝ ↦
    ENNReal.ofReal ((∏ i, (x i - a) ^ (α - 1) * (b - x i) ^ (β - 1)) *
      |(vandermonde x).det| ^ (2 * γ))) (fun _ ↦ a) hr.ne' (Set.univ.pi fun _ ↦ Ioo a b)
  rw [hpre, Module.finrank_fin_fun, abs_of_pos (by positivity)] at h
  simp only [haff] at h
  rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      (fun y hy ↦ selberg_integrand_comp_affine hab α β γ hy),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_cube hα hβ hγ] at h
  have hn : ENNReal.ofReal ((b - a) ^ n) * ENNReal.ofReal ((b - a) ^ n)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [← one_mul (∫⁻ x in _, _), ← hn, mul_assoc, ← h, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_add hr]
  congr 3
  ring

private theorem selberg_integrand_nonneg (α β γ : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ Ioo a b) :
    0 ≤ (∏ i, (x i - a) ^ (α - 1) * (b - x i) ^ (β - 1)) * |(vandermonde x).det| ^ (2 * γ) :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (sub_nonneg.2 (hx i trivial).1.le) _)
    (Real.rpow_nonneg (sub_nonneg.2 (hx i trivial).2.le) _)) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem measurable_selberg_integrand (a b α β γ : ℝ) (n : ℕ) :
    Measurable fun x : Fin n → ℝ ↦
      (∏ i, (x i - a) ^ (α - 1) * (b - x i) ^ (β - 1)) * |(vandermonde x).det| ^ (2 * γ) := by
  simp only [det_vandermonde]
  fun_prop

/-- The integrand of Selberg's integral is integrable over `(a, b)ⁿ` for `0 < α`, `0 < β` and
`0 ≤ γ`. -/
theorem integrableOn_selberg_Ioo (a b : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (n : ℕ) :
    IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, (x i - a) ^ (α - 1) * (b - x i) ^ (β - 1)) *
      |(vandermonde x).det| ^ (2 * γ)) (Set.univ.pi fun _ ↦ Ioo a b) := by
  rcases lt_or_ge a b with hab | hab
  · rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
      (measurable_selberg_integrand a b α β γ n).aestronglyMeasurable,
      lintegral_selberg_Ioo hab hα hβ hγ]
    · exact ENNReal.ofReal_ne_top
    · exact ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
        fun x hx ↦ selberg_integrand_nonneg α β γ hx
  · rcases n with _ | n
    · simp [volume_pi]
    · simp [Ioo_eq_empty_of_le hab, Set.univ_pi_eq_empty (i := (0 : Fin (n + 1)))]

/-- **Selberg's integral** over an interval. For `a < b`, `0 < α`, `0 < β` and `0 ≤ γ`, the
integral over `(a, b)ⁿ` of
`∏ (xᵢ - a) ^ (α - 1) (b - xᵢ) ^ (β - 1) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`(b - a) ^ (n (α + β - 1 + (n - 1) γ))` times
`∏_{j < n} Γ(α + j γ) Γ(β + j γ) Γ(1 + (j + 1) γ) / (Γ(α + β + (n + j - 1) γ) Γ(1 + γ))`. -/
theorem integral_selberg_Ioo (hab : a < b) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo a b,
        (∏ i, (x i - a) ^ (α - 1) * (b - x i) ^ (β - 1)) * |(vandermonde x).det| ^ (2 * γ) =
      (b - a) ^ (n * (α + β - 1 + (n - 1) * γ)) *
        ∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
          Real.Gamma (1 + (j + 1) * γ) /
            (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ)) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ selberg_integrand_nonneg α β γ hx)
    (measurable_selberg_integrand a b α β γ n).aestronglyMeasurable,
    lintegral_selberg_Ioo hab hα hβ hγ, ENNReal.toReal_ofReal]
  refine mul_nonneg (Real.rpow_nonneg (sub_pos.2 hab).le _) <|
    Finset.prod_nonneg fun j hj ↦ div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_)
      (mul_nonneg ?_ ?_) <;> refine (Real.Gamma_pos_of_pos ?_).le
  any_goals positivity
  have hn : (1 : ℝ) ≤ n := mod_cast (Nat.zero_le j).trans_lt (Finset.mem_range.1 hj)
  have : 0 ≤ ((n : ℝ) + j - 1) * γ := mul_nonneg (by linarith [j.cast_nonneg (α := ℝ)]) hγ
  linarith

/-- **Selberg's integral**. For `0 < α`, `0 < β` and `0 ≤ γ`, the integral over the open unit cube
of `∏ xᵢ ^ (α - 1) (1 - xᵢ) ^ (β - 1) · |∏_{i < j} (xⱼ - xᵢ)| ^ (2 γ)` is
`∏_{j < n} Γ(α + j γ) Γ(β + j γ) Γ(1 + (j + 1) γ) / (Γ(α + β + (n + j - 1) γ) Γ(1 + γ))`. -/
theorem integral_selberg (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (n : ℕ) :
    ∫ x in Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1,
        (∏ i, x i ^ (α - 1) * (1 - x i) ^ (β - 1)) * |(vandermonde x).det| ^ (2 * γ) =
      ∏ j ∈ Finset.range n, Real.Gamma (α + j * γ) * Real.Gamma (β + j * γ) *
        Real.Gamma (1 + (j + 1) * γ) /
          (Real.Gamma (α + β + (n + j - 1) * γ) * Real.Gamma (1 + γ)) := by
  simpa only [sub_zero, Real.one_rpow, one_mul] using
    integral_selberg_Ioo zero_lt_one hα hβ hγ n

end TauCeti
