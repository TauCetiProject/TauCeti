/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CharPowerSeries.RowHodge
public import TauCeti.Topology.Order.DecreasingRearrangement.Degree
import TauCeti.RingTheory.Valuation.NormNormalization

/-!
# Fredholm bounds by total degree

In a finite product of Tate algebras, matrix rows are indexed by a block and a monomial.
A bound depending antitonically on total degree can be sorted without choosing an order
among monomials of equal degree. In `H` blocks with `d` variables there are
`H * (d + m).choose d` rows through degree `m`.

* `TauCeti.decreasingRearrangement_comp_degree` computes the sorted bounds.
* `Matrix.norm_charCoeff_le_mul_pow_sum_monomialDegreeAt` bounds principal-minor coefficients
  for geometric decay, retaining a uniform factor such as the norm of an invariant projector.
* `Matrix.sum_neg_logb_add_le_newtonPolygon_charPowerSeries` gives the resulting lower
  polygon, hence a bound on partial sums of slopes.

We use the principal-minor estimate of J.-P. Serre, *Endomorphismes complètement continus
des espaces de Banach p-adiques*, §5, via `Matrix.norm_charCoeff_le_prod_decreasingRearrangement`
and `Matrix.rowHodgePolygon_le_newtonPolygon_charPowerSeries`.
-/

public section

open Finset

namespace Matrix

open TauCeti

variable {J σ : Type*} [Finite J] [Finite σ] [Nonempty J] [Nonempty σ]
  {C s : ℝ}

private theorem geometric_degree_bounds {R : Type*} [SeminormedAddCommGroup R]
    {A : Matrix (J × (σ →₀ ℕ)) (J × (σ →₀ ℕ)) R} (hs : s ≤ 1)
    (hA : ∀ i j, ‖A i j‖ ≤ C * s ^ i.2.degree) :
    BddAbove (Set.range fun i : J × (σ →₀ ℕ) ↦ C * s ^ i.2.degree) ∧
    ∀ k, decreasingRearrangement (fun i : J × (σ →₀ ℕ) ↦ C * s ^ i.2.degree) k =
      C * s ^ monomialDegreeAt (Nat.card J) (Nat.card σ) k := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨x⟩ := ‹Nonempty σ›
  -- Every degree occurs, so the entry bound already forces nonnegative row bounds.
  have hnonneg (m : ℕ) : 0 ≤ C * s ^ m := by
    simpa only [Finsupp.degree_single] using
      (norm_nonneg _).trans (hA (j, Finsupp.single x m) (j, 0))
  have ha : Antitone (fun m : ℕ ↦ C * s ^ m) := by
    apply antitone_nat_of_succ_le
    intro m
    rw [pow_succ, ← mul_assoc]
    exact mul_le_of_le_one_right (hnonneg m) hs
  exact ⟨⟨C * s ^ 0, by rintro _ ⟨i, rfl⟩; exact ha (Nat.zero_le _)⟩,
    decreasingRearrangement_comp_degree ha hnonneg⟩

variable [DecidableEq (J × (σ →₀ ℕ))]

/-- If rows of total degree `m` have entries bounded by `C * s ^ m`, then the coefficient of
order `n` costs a factor `C ^ n` times the decay at the sum of the first `n` degrees. -/
theorem norm_charCoeff_le_mul_pow_sum_monomialDegreeAt {R : Type*}
    [SeminormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
    {A : Matrix (J × (σ →₀ ℕ)) (J × (σ →₀ ℕ)) R}
    (hs : s ≤ 1)
    (hA : ∀ i j, ‖A i j‖ ≤ C * s ^ i.2.degree) (n : ℕ) :
    ‖A.charCoeff n‖ ≤ C ^ n * s ^ ∑ k ∈ range n, monomialDegreeAt (Nat.card J) (Nat.card σ) k := by
  obtain ⟨hr, he⟩ := geometric_degree_bounds hs hA
  refine (norm_charCoeff_le_prod_decreasingRearrangement hr hA n).trans_eq ?_
  simp only [he, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]

/-- The Newton polygon lies above the sum of the sorted degree slopes, with a shift
`-logb b C` per row. This controls partial sums of slopes. Once a sorted bound vanishes,
the row Hodge polygon is infinite and the inequality holds even with `Real.logb b 0 = 0`. -/
theorem sum_neg_logb_add_le_newtonPolygon_charPowerSeries {K : Type*} [NormedField K]
    {v : AddValuation K (WithTop ℝ)} {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    {A : Matrix (J × (σ →₀ ℕ)) (J × (σ →₀ ℕ)) K}
    (hs : s ≤ 1)
    (hA : ∀ i j, ‖A i j‖ ≤ C * s ^ i.2.degree) (n : ℕ) :
    ((∑ k ∈ range n, -(Real.logb b C +
      monomialDegreeAt (Nat.card J) (Nat.card σ) k * Real.logb b s) : ℝ) : WithTop ℝ) ≤
      A.charPowerSeries.newtonPolygon v n := by
  let := v.isUltrametricDist hb.le hv
  obtain ⟨hr, he⟩ := geometric_degree_bounds hs hA
  refine le_trans ?_ (rowHodgePolygon_le_newtonPolygon_charPowerSeries hb hv hr hA n)
  by_cases h : ∀ k < n, 0 < decreasingRearrangement
      (fun i : J × (σ →₀ ℕ) ↦ C * s ^ i.2.degree) k
  · rw [rowHodgePolygon_of_forall_lt h]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    have hp := h k (mem_range.mp hk)
    rw [he] at hp ⊢
    obtain ⟨hc, hpow⟩ := mul_ne_zero_iff.mp hp.ne'
    rw [Real.logb_mul hc hpow, Real.logb_pow]
  · push Not at h
    rw [rowHodgePolygon_eq_top_iff.mpr h]
    exact le_top

end Matrix
