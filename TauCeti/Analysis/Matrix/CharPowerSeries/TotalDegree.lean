/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CharPowerSeries.RowHodge
public import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Nat.Choose.Monotone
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
* `Matrix.sum_monomialDegreeAt_le_newtonPolygon_charPowerSeries` gives the resulting lower
  polygon, hence a bound on partial sums of slopes.

We use the principal-minor estimate of J.-P. Serre, *Endomorphismes complètement continus
des espaces de Banach p-adiques*, §5, via `Matrix.norm_charCoeff_le_prod_decreasingRearrangement`
and `Matrix.rowHodgePolygon_le_newtonPolygon_charPowerSeries`.
-/

public section

open Finset

namespace TauCeti

private theorem exists_monomialDegreeAt {H d : ℕ} (hH : 0 < H) (hd : 0 < d) (k : ℕ) :
    ∃ m : ℕ, k < H * (d + m).choose d := by
  refine ⟨k, ?_⟩
  have h := Nat.choose_add_le_choose_add hd (le_refl k)
  rw [Nat.choose_one_right, add_comm 1] at h
  exact h.trans (Nat.le_mul_of_pos_left _ hH)

/-- Total degree at zero-based position `k` in `H` copies of the monomials in `d` variables,
sorted by increasing degree. The value is zero if there is no such position. -/
def monomialDegreeAt (H d k : ℕ) : ℕ :=
  if h : 0 < H ∧ 0 < d then Nat.find (exists_monomialDegreeAt h.1 h.2 k) else 0

@[simp] theorem monomialDegreeAt_zero_blocks (d k : ℕ) : monomialDegreeAt 0 d k = 0 := by
  simp [monomialDegreeAt]

@[simp] theorem monomialDegreeAt_zero (H k : ℕ) : monomialDegreeAt H 0 k = 0 := by
  simp [monomialDegreeAt]

/-- The cumulative binomial count characterizes each degree cutoff. -/
theorem monomialDegreeAt_le_iff {H d k m : ℕ} (hH : 0 < H) (hd : 0 < d) :
    monomialDegreeAt H d k ≤ m ↔ k < H * (d + m).choose d := by
  rw [monomialDegreeAt, dite_eq_left ⟨hH, hd⟩]
  have hex := exists_monomialDegreeAt hH hd k
  exact ⟨fun h ↦ (Nat.find_spec hex).trans_le (Nat.mul_le_mul_left H
    (Nat.choose_le_choose d (Nat.add_le_add_left h d))), Nat.find_min' hex⟩

/-- The first `H` rows have degree zero. -/
theorem monomialDegreeAt_eq_zero_iff {H d k : ℕ} (hH : 0 < H) (hd : 0 < d) :
    monomialDegreeAt H d k = 0 ↔ k < H := by
  simpa using (monomialDegreeAt_le_iff (k := k) (m := 0) hH hd)

/-- Exact interval for a positive degree. The width is the number of blocks times the
stars-and-bars count of monomials of degree `m + 1`. -/
theorem monomialDegreeAt_eq_succ_iff {H d k m : ℕ} (hH : 0 < H) (hd : 0 < d) :
    monomialDegreeAt H d k = m + 1 ↔
      H * (d + m).choose d ≤ k ∧ k < H * (d + (m + 1)).choose d := by
  rw [← not_lt (a := k), ← monomialDegreeAt_le_iff hH hd, ← monomialDegreeAt_le_iff hH hd]
  omega

/-- With one variable the degree increases after every block of `H` rows. -/
@[simp] theorem monomialDegreeAt_one (H k : ℕ) : monomialDegreeAt H 1 k = k / H := by
  by_cases h : H = 0
  · simp [h]
  apply eq_of_forall_ge_iff
  intro m
  rw [monomialDegreeAt_le_iff (Nat.pos_of_ne_zero h) zero_lt_one, Nat.choose_one_right,
    add_comm 1, mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h)]
  exact Nat.lt_succ_iff

variable {J σ : Type*} [Finite J] [Finite σ] [Nonempty J] [Nonempty σ]

/-- Sorting a nonnegative antitone function of total degree across finitely many copies of
the monomials. Plateaus and zero tails are allowed. -/
theorem decreasingRearrangement_comp_degree {f : ℕ → ℝ} (hf : Antitone f)
    (hf₀ : ∀ m, 0 ≤ f m) (k : ℕ) :
    decreasingRearrangement (fun i : J × (σ →₀ ℕ) ↦ f i.2.degree) k =
      f (monomialDegreeAt (Nat.card J) (Nat.card σ) k) := by
  classical
  let := Fintype.ofFinite J
  let := Fintype.ofFinite σ
  let rows (m : ℕ) := (univ : Finset J) ×ˢ
    ((univ : Finset {s : σ →₀ ℕ // s.degree ≤ m}).image Subtype.val)
  have mem (i : J × (σ →₀ ℕ)) (m : ℕ) : i ∈ rows m ↔ i.2.degree ≤ m := by
    simp [rows]
  let D := monomialDegreeAt (Nat.card J) (Nat.card σ) k
  have cutoff (m : ℕ) : D ≤ m ↔ k < (rows m).card := by
    rw [monomialDegreeAt_le_iff Nat.card_pos Nat.card_pos, card_product, card_univ,
      card_image_of_injective _ Subtype.val_injective, card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Finsupp.card_degree_le_eq_choose, Nat.card_eq_fintype_card (α := σ), add_comm m]
  refine le_antisymm ?_ ?_
  · suffices decreasingRearrangement (fun i : J × (σ →₀ ℕ) ↦ f i.2.degree) k ≤ f D from this
    cases hD : D with
    | zero =>
      exact decreasingRearrangement_le_of_card_le (hf₀ _) (s := ∅) (by simp)
        fun i _ ↦ hf (Nat.zero_le _)
    | succ m =>
      have h : (rows m).card ≤ k := not_lt.mp fun hk ↦ by
        have := (cutoff m).mpr hk
        omega
      refine decreasingRearrangement_le_of_card_le (hf₀ _) h fun i hi ↦ hf ?_
      exact Nat.lt_of_not_ge (mt (mem i m).mpr hi)
  · obtain ⟨t, ht, hcard⟩ :=
      exists_subset_card_eq (Nat.succ_le_of_lt ((cutoff D).mp le_rfl))
    exact le_decreasingRearrangement ⟨f 0, by rintro _ ⟨i, rfl⟩; exact hf (Nat.zero_le _)⟩
      hcard fun i hi ↦ hf ((mem i D).mp (ht hi))

end TauCeti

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
theorem sum_monomialDegreeAt_le_newtonPolygon_charPowerSeries {K : Type*} [NormedField K]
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
