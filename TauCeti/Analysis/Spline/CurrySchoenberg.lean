/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.Analysis.Spline.Space
import TauCeti.Analysis.Spline.BSpline.DeBoorFix
import TauCeti.Analysis.Spline.BSpline.PolynomialSmoothness

/-!
# The Curry–Schoenberg theorem

Let `x 0 < x 1 < ⋯ < x (K + 1)` be breakpoints, `n` a degree and `mult i ≤ n + 1` the
multiplicities of the interior breakpoints `x (i + 1)`. An extended partition is a nondecreasing
knot sequence `t` with `n + 1` knots `t 0, …, t n` at or left of `x 0`, followed by each interior
breakpoint `x (i + 1)` repeated `mult i` times, and then knots at or right of `x (K + 1)`
(`TauCeti.IsExtendedPartition`). The `j`-th piece `[x j, x (j + 1))` of the partition lies in the
knot interval `[t l, t (l + 1))` with `l = n + ∑_{i < j} mult i` (`TauCeti.pieceKnot`), and a
B-spline of degree `n` on the knots `t` gives a tuple of polynomial pieces, its pieces on these
knot intervals (`TauCeti.bSplinePieces`).

The Curry–Schoenberg theorem says that the `n + 1 + ∑ i, mult i` B-splines `N_{j,n}`,
`j < n + 1 + ∑ i, mult i`, form a basis of the spline space `TauCeti.splineSpace n K x mult`:

* their pieces lie in the spline space, by the smoothness of B-splines at multiple knots
  (`TauCeti.X_sub_C_pow_dvd_bSplinePoly_sub`); this holds for every B-spline of degree `n` on the
  knots `t`;
* they are linearly independent, by the de Boor–Fix dual functionals: the functional `λⱼ`,
  evaluated on a piece whose knot interval meets the support of `N_{j,n}`, extracts the
  coefficient of `N_{j,n}`;
* they span the spline space, since their number is its dimension
  (`TauCeti.finrank_splineSpace`).

## Main definitions

* `TauCeti.pieceKnot n K mult j`: the index of the knot interval carrying the `j`-th piece.
* `TauCeti.bSplinePieces t n K mult j`: the tuple of polynomial pieces of `bSpline t n j`.
* `TauCeti.IsExtendedPartition t n K x mult`: `t` is an extended partition for the breakpoints
  `x` with multiplicities `mult`.

## Main results

* `TauCeti.IsExtendedPartition.Ico_subset`: the `j`-th piece `[x j, x (j + 1))` lies in the knot
  interval of index `pieceKnot n K mult j`.
* `TauCeti.bSplinePieces_mem_splineSpace`: the pieces of a B-spline form a spline.
* `TauCeti.linearIndependent_bSplinePieces`: the pieces of the first `n + 1 + ∑ i, mult i`
  B-splines are linearly independent.
* `TauCeti.span_bSplinePieces`: they span the spline space.
* `TauCeti.curry_schoenberg`: the Curry–Schoenberg theorem, the three statements together.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Definition 4.8, Theorem 4.9 and Corollary 4.10.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  Theorem 3.1.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (2.4.4.6).
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

variable {n K : ℕ} {mult : Fin K → ℕ}

/-- The index of the knot interval `[t l, t (l + 1))` that carries the `j`-th piece of a spline of
degree `n` with interior multiplicities `mult`: `l = n + ∑_{i < j} mult i`. -/
def pieceKnot (n K : ℕ) (mult : Fin K → ℕ) (j : Fin (K + 1)) : ℕ :=
  n + ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val < j.val), mult i

/-- The defining formula of `pieceKnot`. -/
theorem pieceKnot_def (j : Fin (K + 1)) :
    pieceKnot n K mult j = n + ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val < j.val), mult i :=
  (rfl)

/-- The first piece is carried by the knot interval `[t n, t (n + 1))`. -/
@[simp] theorem pieceKnot_zero : pieceKnot n K mult 0 = n := by
  simp [pieceKnot_def]

/-- Passing the interior breakpoint `x (i + 1)` raises the knot index by its multiplicity. -/
theorem pieceKnot_succ (i : Fin K) :
    pieceKnot n K mult i.succ = pieceKnot n K mult i.castSucc + mult i := by
  have h : Finset.univ.filter (fun i' : Fin K => i'.val < i.succ.val) =
      insert i (Finset.univ.filter (fun i' : Fin K => i'.val < i.castSucc.val)) := by
    ext i'
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pieceKnot_def, pieceKnot_def, h, Finset.sum_insert (by simp), add_comm (mult i),
    add_assoc]

/-- The last piece is carried by the knot interval of index `n + ∑ i, mult i`. -/
@[simp] theorem pieceKnot_last : pieceKnot n K mult (Fin.last K) = n + ∑ i, mult i := by
  simp [pieceKnot_def, Fin.is_lt]

/-- The tuple of the polynomial pieces of the B-spline `bSpline t n j` on the knot intervals
`[t l, t (l + 1))`, `l = pieceKnot n K mult j'`, that carry the pieces of a spline. -/
def bSplinePieces (t : ℕ → ℝ) (n K : ℕ) (mult : Fin K → ℕ) (j : ℕ) : Fin (K + 1) → ℝ[X] :=
  fun j' => bSplinePoly t n j (pieceKnot n K mult j')

/-- The `j'`-th entry of `bSplinePieces` is a polynomial piece of the B-spline. -/
@[simp] theorem bSplinePieces_apply (t : ℕ → ℝ) (j : ℕ) (j' : Fin (K + 1)) :
    bSplinePieces t n K mult j j' = bSplinePoly t n j (pieceKnot n K mult j') :=
  (rfl)

/-- An extended partition for the breakpoints `x` and the interior multiplicities `mult`: a
nondecreasing knot sequence with `n + 1` knots `t 0, …, t n` at or left of `x 0`, each interior
breakpoint `x (i + 1)` repeated `mult i` times, then knots at or right of `x (K + 1)`, from the
index `n + 1 + ∑ i, mult i` on. -/
structure IsExtendedPartition (t : ℕ → ℝ) (n K : ℕ) (x : Fin (K + 2) → ℝ) (mult : Fin K → ℕ) :
    Prop where
  /-- The knot sequence is nondecreasing. -/
  monotone : Monotone t
  /-- The first `n + 1` knots lie at or left of the first breakpoint. -/
  left : t n ≤ x 0
  /-- The knots after the interior ones lie at or right of the last breakpoint. -/
  right : x (Fin.last (K + 1)) ≤ t (n + 1 + ∑ i, mult i)
  /-- The interior breakpoint `x (i + 1)` is repeated `mult i` times. -/
  interior : ∀ i : Fin K, ∀ r < mult i,
    t (pieceKnot n K mult i.castSucc + 1 + r) = x i.succ.castSucc

namespace IsExtendedPartition

variable {t : ℕ → ℝ} {x : Fin (K + 2) → ℝ}

/-- The knot interval carrying the `j`-th piece starts at or left of `x j`. -/
theorem apply_pieceKnot_le (ht : IsExtendedPartition t n K x mult) (hx : Monotone x)
    (j : Fin (K + 1)) : t (pieceKnot n K mult j) ≤ x j.castSucc := by
  induction j using Fin.induction with
  | zero => simpa using ht.left
  | succ i ih =>
    rw [pieceKnot_succ]
    rcases Nat.eq_zero_or_pos (mult i) with h | h
    · rw [h, add_zero]
      exact ih.trans (hx (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ i)))
    · rw [show pieceKnot n K mult i.castSucc + mult i =
        pieceKnot n K mult i.castSucc + 1 + (mult i - 1) by omega, ht.interior i _ (by omega)]

/-- The knot interval carrying the `j`-th piece ends at or right of `x (j + 1)`. -/
theorem le_apply_pieceKnot_add_one (ht : IsExtendedPartition t n K x mult) (hx : Monotone x)
    (j : Fin (K + 1)) : x j.succ ≤ t (pieceKnot n K mult j + 1) := by
  induction j using Fin.reverseInduction with
  | last => simpa only [pieceKnot_last, Fin.succ_last, Nat.add_right_comm n] using ht.right
  | cast i ih =>
    rw [Fin.succ_castSucc]
    rcases Nat.eq_zero_or_pos (mult i) with h | h
    · rw [pieceKnot_succ, h, add_zero] at ih
      exact (hx (Fin.castSucc_le_succ i.succ)).trans ih
    · exact (ht.interior i 0 h).ge

/-- The `j`-th piece `[x j, x (j + 1))` of the partition lies in the knot interval of index
`pieceKnot n K mult j`, on which the B-splines are the polynomials `bSplinePoly t n i l`. -/
theorem Ico_subset (ht : IsExtendedPartition t n K x mult) (hx : Monotone x) (j : Fin (K + 1)) :
    Ico (x j.castSucc) (x j.succ) ⊆ Ico (t (pieceKnot n K mult j)) (t (pieceKnot n K mult j + 1)) :=
  Ico_subset_Ico (ht.apply_pieceKnot_le hx j) (ht.le_apply_pieceKnot_add_one hx j)

/-- For strictly increasing breakpoints, the knot interval carrying each piece is nonempty. -/
theorem apply_pieceKnot_lt (ht : IsExtendedPartition t n K x mult) (hx : StrictMono x)
    (j : Fin (K + 1)) : t (pieceKnot n K mult j) < t (pieceKnot n K mult j + 1) :=
  ((ht.apply_pieceKnot_le hx.monotone j).trans_lt (hx (Fin.castSucc_lt_succ (i := j)))).trans_le
    (ht.le_apply_pieceKnot_add_one hx.monotone j)

end IsExtendedPartition

variable {t : ℕ → ℝ} {x : Fin (K + 2) → ℝ}

/-- **The B-splines are splines.** For strictly increasing breakpoints and an extended partition,
the polynomial pieces of every B-spline of degree `n` on the knots `t` form a spline of degree `n`
with the multiplicities `mult`. -/
theorem bSplinePieces_mem_splineSpace (hx : StrictMono x) (ht : IsExtendedPartition t n K x mult)
    (j : ℕ) : bSplinePieces t n K mult j ∈ splineSpace n K x mult := by
  refine mem_splineSpace.2 ⟨fun j' => degree_le_of_natDegree_le (natDegree_bSplinePoly_le ..),
    fun i => ?_⟩
  have hlm := ht.apply_pieceKnot_lt hx i.succ
  rw [pieceKnot_succ] at hlm
  rw [bSplinePieces_apply, bSplinePieces_apply, pieceKnot_succ]
  exact X_sub_C_pow_dvd_bSplinePoly_sub ht.monotone (ht.apply_pieceKnot_lt hx i.castSucc) hlm
    (ht.interior i) n j

/-- For multiplicities `mult i ≤ n + 1`, every index `i ≤ n + ∑ i, mult i` of a B-spline lies
within `n` of the knot index of some piece, at or below it. -/
private theorem exists_pieceKnot_mem_Icc (hmult : ∀ i, mult i ≤ n + 1) {i : ℕ}
    (hi : i ≤ n + ∑ i, mult i) :
    ∃ j, i ≤ pieceKnot n K mult j ∧ pieceKnot n K mult j ≤ i + n := by
  suffices h : ∀ j : Fin (K + 1), ∀ i ≤ pieceKnot n K mult j,
      ∃ j', i ≤ pieceKnot n K mult j' ∧ pieceKnot n K mult j' ≤ i + n from
    h (Fin.last K) i (by rwa [pieceKnot_last])
  intro j
  induction j using Fin.induction with
  | zero =>
    intro i hi
    rw [pieceKnot_zero] at hi
    exact ⟨0, by rw [pieceKnot_zero]; omega, by rw [pieceKnot_zero]; omega⟩
  | succ a ih =>
    intro i hi
    by_cases h : i ≤ pieceKnot n K mult a.castSucc
    · exact ih i h
    · rw [pieceKnot_succ] at hi
      have := hmult a
      exact ⟨a.succ, by rw [pieceKnot_succ]; omega, by rw [pieceKnot_succ]; omega⟩

/-- **The B-splines are linearly independent.** For strictly increasing breakpoints, multiplicities
`mult i ≤ n + 1` and an extended partition, the polynomial pieces of the
`n + 1 + ∑ i, mult i` B-splines `N_{j,n}`, `j < n + 1 + ∑ i, mult i`, are linearly independent. -/
theorem linearIndependent_bSplinePieces (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    LinearIndependent ℝ fun j : Fin (n + 1 + ∑ i, mult i) => bSplinePieces t n K mult j := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  obtain ⟨j', hij', hj'i⟩ := exists_pieceKnot_mem_Icc hmult (i := i) (by omega)
  -- The de Boor–Fix functional `λᵢ`, applied to the `j'`-th piece, extracts `g i`.
  have h := congrArg (fun s => deBoorFixPoly t n i 0 (s j')) hg
  simp only [Finset.sum_apply, Pi.smul_apply, bSplinePieces_apply, map_sum, map_smul,
    Pi.zero_apply, map_zero, smul_eq_mul, deBoorFixPoly_bSplinePoly ht.monotone n i _
      (ht.apply_pieceKnot_lt hx j') hij' hj'i, Fin.val_inj, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h

/-- **The B-splines span the spline space.** For strictly increasing breakpoints, multiplicities
`mult i ≤ n + 1` and an extended partition, the polynomial pieces of the `n + 1 + ∑ i, mult i`
B-splines `N_{j,n}`, `j < n + 1 + ∑ i, mult i`, span the spline space. -/
theorem span_bSplinePieces (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    Submodule.span ℝ (range fun j : Fin (n + 1 + ∑ i, mult i) => bSplinePieces t n K mult j) =
      splineSpace n K x mult := by
  have hfin := finrank_splineSpace n K x mult hmult
  have : FiniteDimensional ℝ (splineSpace n K x mult) :=
    Module.finite_of_finrank_pos (by omega)
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (range_subset_iff.2 fun j => bSplinePieces_mem_splineSpace hx ht j)) ?_
  rw [finrank_span_eq_card (linearIndependent_bSplinePieces hx hmult ht), Fintype.card_fin, hfin]

/-- **The Curry–Schoenberg theorem.** For strictly increasing breakpoints
`x 0 < ⋯ < x (K + 1)`, multiplicities `mult i ≤ n + 1` of the interior breakpoints and an extended
partition `t`, the polynomial pieces of the `n + 1 + ∑ i, mult i` B-splines `N_{j,n}`,
`j < n + 1 + ∑ i, mult i`, lie in the spline space `splineSpace n K x mult`, are linearly
independent and span it: they form a basis of the splines of degree `n` with these
multiplicities. -/
theorem curry_schoenberg (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    (∀ j : Fin (n + 1 + ∑ i, mult i), bSplinePieces t n K mult j ∈ splineSpace n K x mult) ∧
      LinearIndependent ℝ (fun j : Fin (n + 1 + ∑ i, mult i) => bSplinePieces t n K mult j) ∧
      Submodule.span ℝ (Set.range fun j : Fin (n + 1 + ∑ i, mult i) =>
        bSplinePieces t n K mult j) = splineSpace n K x mult :=
  ⟨fun j => bSplinePieces_mem_splineSpace hx ht j, linearIndependent_bSplinePieces hx hmult ht,
    span_bSplinePieces hx hmult ht⟩

end TauCeti
