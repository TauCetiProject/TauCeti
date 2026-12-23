/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.Analysis.Spline.Space
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Analysis.Spline.BSpline.DeBoorFix
import TauCeti.Analysis.Spline.BSpline.Smoothness
import TauCeti.Data.Fin.Crossing

/-!
# The Curry–Schoenberg theorem

Let `x 0 < x 1 < ⋯ < x (K + 1)` be breakpoints, `n` a degree and `mult i ≤ n + 1` multiplicities
of the interior breakpoints `x (i + 1)`. An *extended partition* is a nondecreasing knot sequence
`t` with `n + 1` knots `t 0, …, t n` at or left of `x 0`, followed by each interior breakpoint
`x (i + 1)` repeated `mult i` times, followed by knots at or right of `x (K + 1)`. The theorem of
Curry and Schoenberg says that the `n + 1 + ∑ i, mult i` B-splines of degree `n` on such a knot
sequence form a basis of the splines of degree `n` on the breakpoints `x` with the multiplicities
`mult`.

Splines are recorded by their tuples of polynomial pieces (`TauCeti.splineSpace`). The piece of a
B-spline on `[x j, x (j + 1)]` is its polynomial piece on the knot interval
`[t (pieceKnot j), t (pieceKnot j + 1))` that contains it, where `pieceKnot j` is `n` plus the
number of interior knots left of `x (j + 1)`.

## Main definitions

* `TauCeti.pieceKnot n K mult j`: the index of the knot interval that carries the piece `j`.
* `TauCeti.bSplinePieces t n K mult j`: the tuple of polynomial pieces of `bSpline t n j` on the
  intervals `[x j', x (j' + 1)]`.
* `TauCeti.IsExtendedPartition t n K x mult`: `t` is an extended partition for the breakpoints
  `x` with multiplicities `mult`.

## Main statements

* `TauCeti.bSplinePieces_mem_splineSpace`: the pieces of a B-spline on an extended partition form
  a spline with the prescribed multiplicities; this is the smoothness of the B-splines at
  multiple knots.
* `TauCeti.linearIndependent_bSplinePieces`: the `n + 1 + ∑ i, mult i` B-splines are linearly
  independent, by the de Boor–Fix dual functionals.
* `TauCeti.span_bSplinePieces`, `TauCeti.curry_schoenberg`: they span the spline space, since
  their number is its dimension (`TauCeti.finrank_splineSpace`).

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

open Finset Polynomial Filter Topology

namespace TauCeti

variable {n K : ℕ} {mult : Fin K → ℕ}

/-- The index of the knot interval that carries the piece `j` of a spline of degree `n` on an
extended partition with interior multiplicities `mult`: `n` plus the number `∑_{i < j} mult i` of
interior knots left of `x (j + 1)`. -/
def pieceKnot (n K : ℕ) (mult : Fin K → ℕ) (j : Fin (K + 1)) : ℕ :=
  n + ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val < j.val), mult i

/-- The defining formula of `pieceKnot`. -/
theorem pieceKnot_def (j : Fin (K + 1)) :
    pieceKnot n K mult j = n + ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val < j.val), mult i :=
  (rfl)

/-- The first piece is carried by the knot interval `[t n, t (n + 1))`. -/
@[simp]
theorem pieceKnot_zero : pieceKnot n K mult 0 = n := by
  simp [pieceKnot]

/-- Passing the interior breakpoint `x (i + 1)` moves the carrying knot interval by its
multiplicity `mult i`. -/
theorem pieceKnot_succ (i : Fin K) :
    pieceKnot n K mult i.succ = pieceKnot n K mult i.castSucc + mult i := by
  have hfilter : Finset.univ.filter (fun i' : Fin K => i'.val < i.succ.val) =
      insert i (Finset.univ.filter (fun i' : Fin K => i'.val < i.castSucc.val)) := by
    ext i'
    simp only [Fin.val_succ, Fin.val_castSucc, mem_filter, mem_univ, true_and, mem_insert,
      Fin.ext_iff]
    omega
  rw [pieceKnot, pieceKnot, hfilter, sum_insert (by simp), add_left_comm, add_comm (mult i)]

/-- The last piece is carried by the knot interval starting at `t (n + ∑ i, mult i)`. -/
@[simp]
theorem pieceKnot_last : pieceKnot n K mult (Fin.last K) = n + ∑ i, mult i := by
  simp [pieceKnot]

/-- The tuple of polynomial pieces of the B-spline `bSpline t n j` on the intervals between the
breakpoints of an extended partition: its piece on `[x j', x (j' + 1)]` is its polynomial piece on
the knot interval `[t (pieceKnot j'), t (pieceKnot j' + 1))`. -/
def bSplinePieces (t : ℕ → ℝ) (n K : ℕ) (mult : Fin K → ℕ) (j : ℕ) : Fin (K + 1) → ℝ[X] :=
  fun j' => bSplinePoly t n j (pieceKnot n K mult j')

@[simp]
theorem bSplinePieces_apply (t : ℕ → ℝ) (j : ℕ) (j' : Fin (K + 1)) :
    bSplinePieces t n K mult j j' = bSplinePoly t n j (pieceKnot n K mult j') := (rfl)

/-- An extended partition for the breakpoints `x 0, …, x (K + 1)`, the degree `n` and the
multiplicities `mult` of the interior breakpoints: a nondecreasing knot sequence with the `n + 1`
knots `t 0, …, t n` at or left of `x 0`, then each interior breakpoint `x (i + 1)` repeated
`mult i` times, at the indices `pieceKnot i + 1, …, pieceKnot i + mult i`, and then knots at or
right of `x (K + 1)` from the index `n + 1 + ∑ i, mult i` on. -/
structure IsExtendedPartition (t : ℕ → ℝ) (n K : ℕ) (x : Fin (K + 2) → ℝ) (mult : Fin K → ℕ) :
    Prop where
  monotone : Monotone t
  left : t n ≤ x 0
  right : x (Fin.last (K + 1)) ≤ t (n + 1 + ∑ i, mult i)
  interior : ∀ i : Fin K, ∀ r < mult i,
    t (pieceKnot n K mult i.castSucc + 1 + r) = x i.succ.castSucc

namespace IsExtendedPartition

variable {t : ℕ → ℝ} {x : Fin (K + 2) → ℝ}

/-- The last of the `mult i` knots at the interior breakpoint `x (i + 1)`, of index
`pieceKnot i + mult i`, is that breakpoint. -/
theorem knot_pieceKnot_add_mult (ht : IsExtendedPartition t n K x mult) {i : Fin K}
    (h : 0 < mult i) : t (pieceKnot n K mult i.castSucc + mult i) = x i.succ.castSucc := by
  rw [show pieceKnot n K mult i.castSucc + mult i =
    pieceKnot n K mult i.castSucc + 1 + (mult i - 1) by omega, ht.interior i _ (by omega)]

/-- The knot interval carrying the piece `j` starts at or left of `x j`. -/
theorem knot_pieceKnot_le (ht : IsExtendedPartition t n K x mult) (hx : Monotone x)
    (j : Fin (K + 1)) : t (pieceKnot n K mult j) ≤ x j.castSucc := by
  induction j using Fin.induction with
  | zero => simpa using ht.left
  | succ i ih =>
    rw [pieceKnot_succ]
    rcases Nat.eq_zero_or_pos (mult i) with h | h
    · rw [h, add_zero]
      exact ih.trans (hx (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ i)))
    · rw [ht.knot_pieceKnot_add_mult h]

/-- The knot interval carrying the piece `j` ends at or right of `x (j + 1)`. -/
theorem le_knot_pieceKnot_add_one (ht : IsExtendedPartition t n K x mult) (hx : Monotone x)
    (j : Fin (K + 1)) : x j.succ ≤ t (pieceKnot n K mult j + 1) := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [pieceKnot_last, Fin.succ_last, add_right_comm]
    exact ht.right
  | cast i ih =>
    rw [Fin.succ_castSucc]
    rcases Nat.eq_zero_or_pos (mult i) with h | h
    · rw [pieceKnot_succ, h, add_zero] at ih
      exact (hx (Fin.castSucc_le_succ i.succ)).trans ih
    · rw [← ht.interior i 0 h, add_zero]

/-- The knot interval left of the interior breakpoint `x (i + 1)` starts strictly left of it. -/
theorem knot_pieceKnot_lt (ht : IsExtendedPartition t n K x mult) (hx : StrictMono x)
    (i : Fin K) : t (pieceKnot n K mult i.castSucc) < x i.succ.castSucc :=
  (ht.knot_pieceKnot_le hx.monotone i.castSucc).trans_lt
    (hx (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_succ (i := i))))

/-- The knot interval right of the interior breakpoint `x (i + 1)` ends strictly right of it. -/
theorem lt_knot_pieceKnot_add_mult_add_one (ht : IsExtendedPartition t n K x mult)
    (hx : StrictMono x) (i : Fin K) :
    x i.succ.castSucc < t (pieceKnot n K mult i.castSucc + mult i + 1) := by
  rw [← pieceKnot_succ]
  exact (hx Fin.castSucc_lt_succ).trans_le (ht.le_knot_pieceKnot_add_one hx.monotone i.succ)

/-- A knot equal to the interior breakpoint `x (i + 1)` has an index between
`pieceKnot i + 1` and `pieceKnot i + mult i`. -/
theorem mem_Ioc_of_knot_eq (ht : IsExtendedPartition t n K x mult) (hx : StrictMono x)
    {i : Fin K} {a : ℕ} (ha : t a = x i.succ.castSucc) :
    a ∈ Ioc (pieceKnot n K mult i.castSucc) (pieceKnot n K mult i.castSucc + mult i) :=
  mem_Ioc.2 ⟨ht.monotone.reflect_lt (ha ▸ ht.knot_pieceKnot_lt hx i),
    Nat.lt_succ_iff.1 (ht.monotone.reflect_lt (ha ▸ ht.lt_knot_pieceKnot_add_mult_add_one hx i))⟩

/-- The `j`-th piece `[x j, x (j + 1))` of the partition lies in the knot interval of index
`pieceKnot n K mult j`, on which the B-splines are the polynomials `bSplinePoly t n i l`. -/
theorem Ico_subset (ht : IsExtendedPartition t n K x mult) (hx : Monotone x) (j : Fin (K + 1)) :
    Set.Ico (x j.castSucc) (x j.succ) ⊆
      Set.Ico (t (pieceKnot n K mult j)) (t (pieceKnot n K mult j + 1)) :=
  Set.Ico_subset_Ico (ht.knot_pieceKnot_le hx j) (ht.le_knot_pieceKnot_add_one hx j)

/-- For strictly increasing breakpoints, the knot interval carrying each piece is nonempty. -/
theorem apply_pieceKnot_lt (ht : IsExtendedPartition t n K x mult) (hx : StrictMono x)
    (j : Fin (K + 1)) : t (pieceKnot n K mult j) < t (pieceKnot n K mult j + 1) :=
  ((ht.knot_pieceKnot_le hx.monotone j).trans_lt (hx (Fin.castSucc_lt_succ (i := j)))).trans_le
    (ht.le_knot_pieceKnot_add_one hx.monotone j)

/-- On the interval `[x j', x (j' + 1))` between two breakpoints, the B-spline `bSpline t n j` is
the polynomial function of its piece `bSplinePieces t n K mult j j'`. -/
theorem bSpline_eq_eval_bSplinePieces (ht : IsExtendedPartition t n K x mult) (hx : Monotone x)
    (j : ℕ) {j' : Fin (K + 1)} {z : ℝ} (hz : z ∈ Set.Ico (x j'.castSucc) (x j'.succ)) :
    bSpline t n j z = (bSplinePieces t n K mult j j').eval z :=
  bSpline_eq_eval_bSplinePoly ht.monotone n j _ (ht.Ico_subset hx j' hz)

end IsExtendedPartition

variable {t : ℕ → ℝ} {x : Fin (K + 2) → ℝ}

/-- **Curry–Schoenberg, membership.** The polynomial pieces of a B-spline of degree `n` on an
extended partition form a spline of degree `n` with the prescribed multiplicities: at an interior
breakpoint `x (i + 1)` of multiplicity `mult i`, the jump of the pieces is divisible by
`(X - x (i + 1)) ^ (n + 1 - mult i)`, that is, they agree there to order `n - mult i`. -/
theorem bSplinePieces_mem_splineSpace (hx : StrictMono x) (ht : IsExtendedPartition t n K x mult)
    (j : ℕ) : bSplinePieces t n K mult j ∈ splineSpace n K x mult := by
  refine mem_splineSpace.2 ⟨fun j' => degree_le_of_natDegree_le (natDegree_bSplinePoly_le ..),
    fun i => ?_⟩
  simp only [bSplinePieces_apply, pieceKnot_succ]
  set l := pieceKnot n K mult i.castSucc
  rcases Nat.eq_zero_or_pos (mult i) with h | h
  · rw [h, add_zero, sub_self]
    exact dvd_zero _
  -- The knots `t (l + 1), …, t (l + mult i)` are the breakpoint `y = x (i + 1)`, and the
  -- knot intervals `[t l, t (l + 1))` and `[t (l + mult i), t (l + mult i + 1))` are nonempty.
  have hy : t (l + mult i) = x i.succ.castSucc := ht.knot_pieceKnot_add_mult h
  have hy₁ : t (l + 1) = x i.succ.castSucc := by simpa using ht.interior i 0 h
  have hdvd := X_sub_C_pow_dvd_bSplinePoly_sub ht.monotone n j (hy₁ ▸ ht.knot_pieceKnot_lt hx i)
    (hy ▸ ht.lt_knot_pieceKnot_add_mult_add_one hx i) (hy₁.trans hy.symm)
  rw [hy] at hdvd
  refine (pow_dvd_pow _ (Nat.sub_le_sub_left ?_ _)).trans hdvd
  -- The multiplicity of `y` among the knots of the B-spline is at most `mult i`.
  calc #{a ∈ range (n + 2) | t (j + a) = x i.succ.castSucc}
      ≤ #(Ioc l (l + mult i)) := card_le_card_of_injOn (j + ·)
        (fun a ha => ht.mem_Ioc_of_knot_eq hx (mem_filter.1 ha).2)
        (add_right_injective j).injOn
    _ = mult i := by simp

/-- For each index `j₀ < n + 1 + ∑ i, mult i`, some piece is carried by a knot interval among
`[t j₀, t (j₀ + 1)), …, [t (j₀ + n), t (j₀ + n + 1))`, the knot intervals of `bSpline t n j₀`. -/
private theorem exists_pieceKnot_mem_Icc (hmult : ∀ i, mult i ≤ n + 1) {j₀ : ℕ}
    (hj₀ : j₀ < n + 1 + ∑ i, mult i) :
    ∃ j : Fin (K + 1), pieceKnot n K mult j ∈ Icc j₀ (j₀ + n) := by
  by_contra! h
  have hlt (j : Fin (K + 1)) : pieceKnot n K mult j < j₀ := by
    induction j using Fin.induction with
    | zero =>
      have := h 0
      simp only [pieceKnot_zero, mem_Icc, not_and, not_le] at this ⊢
      omega
    | succ i ih =>
      have := h i.succ
      have hi := hmult i
      simp only [pieceKnot_succ, mem_Icc, not_and, not_le] at this ⊢
      omega
  have := hlt (Fin.last K)
  rw [pieceKnot_last] at this
  omega

/-- **Curry–Schoenberg, linear independence.** On an extended partition with multiplicities
`mult i ≤ n + 1`, the polynomial pieces of the `n + 1 + ∑ i, mult i` B-splines of degree `n` are
linearly independent. -/
theorem linearIndependent_bSplinePieces (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    LinearIndependent ℝ fun j : Fin (n + 1 + ∑ i, mult i) => bSplinePieces t n K mult j := by
  set N := n + 1 + ∑ i, mult i
  rw [Fintype.linearIndependent_iff]
  intro c hc j₀
  let c' : ℕ → ℝ := fun j => if h : j < N then c ⟨j, h⟩ else 0
  -- The combination `∑ c j N_{j,n}` vanishes on `[x 0, x (K + 1))`, piece by piece.
  have hzero (z : ℝ) (hz : z ∈ Set.Ico (x 0) (x (Fin.last (K + 1)))) :
      ∑ j ∈ range N, c' j * bSpline t n j z = 0 := by
    obtain ⟨j', hj'⟩ := Fin.exists_castSucc_le_and_lt_succ x hz.1 hz.2
    have hpiece := congrFun hc j'
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hpiece
    rw [← Fin.sum_univ_eq_sum_range (fun j => c' j * bSpline t n j z)]
    simp only [c', Fin.is_lt, ↓reduceDIte, Fin.eta,
      ht.bSpline_eq_eval_bSplinePieces hx.monotone _ hj']
    simpa [eval_finsetSum, eval_smul, smul_eq_mul] using congrArg (eval z) hpiece
  -- A point `ξ` inside the support of `N_{j₀,n}`, inside `(x 0, x (K + 1))`, and not a knot.
  obtain ⟨j', hj'⟩ := exists_pieceKnot_mem_Icc hmult j₀.is_lt
  set L := pieceKnot n K mult j'
  obtain ⟨ξ, hξ⟩ := exists_between (hx (Fin.castSucc_lt_succ (i := j')))
  have hLξ : t L < ξ := (ht.knot_pieceKnot_le hx.monotone j').trans_lt hξ.1
  have hξL : ξ < t (L + 1) := hξ.2.trans_le (ht.le_knot_pieceKnot_add_one hx.monotone j')
  have hξt (m : ℕ) : t m ≠ ξ := by
    rcases le_or_gt m L with hm | hm
    · exact ((ht.monotone hm).trans_lt hLξ).ne
    · exact (hξL.trans_le (ht.monotone hm)).ne'
  have hξj₀ : ξ ∈ Set.Ioo (t j₀) (t (j₀ + n + 1)) :=
    ⟨(ht.monotone (mem_Icc.1 hj').1).trans_lt hLξ,
      hξL.trans_le (ht.monotone (by have := (mem_Icc.1 hj').2; omega))⟩
  have hξx : Set.Ioo (x 0) (x (Fin.last (K + 1))) ∈ 𝓝 ξ :=
    isOpen_Ioo.mem_nhds ⟨(hx.monotone (Fin.zero_le _)).trans_lt hξ.1,
      hξ.2.trans_le (hx.monotone (Fin.le_last _))⟩
  -- The de Boor–Fix functional `λ_{j₀}` extracts `c j₀` from the vanishing combination.
  have hdual := deBoorFix_sum_mul_bSpline ht.monotone n j₀ hξj₀ hξt (range N) c'
  -- The functional vanishes on the zero function, which agrees with the combination near `ξ`.
  have h0 : deBoorFix t n j₀ ξ (fun _ => 0) = 0 := by simp [deBoorFix_def]
  rw [Filter.EventuallyEq.deBoorFix_eq (g := fun _ => 0)
    (eventually_of_mem hξx fun z hz => hzero z (Set.Ioo_subset_Ico_self hz)), h0] at hdual
  simpa [c'] using hdual.symm

/-- **Curry–Schoenberg, spanning.** On an extended partition with multiplicities
`mult i ≤ n + 1`, the polynomial pieces of the `n + 1 + ∑ i, mult i` B-splines of degree `n`
span the spline space. -/
theorem span_bSplinePieces (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    Submodule.span ℝ (Set.range fun j : Fin (n + 1 + ∑ i, mult i) =>
      bSplinePieces t n K mult j) = splineSpace n K x mult := by
  have hfin : Module.finrank ℝ (splineSpace n K x mult) = n + 1 + ∑ i, mult i :=
    finrank_splineSpace n K x mult hmult
  have : FiniteDimensional ℝ (splineSpace n K x mult) :=
    Module.finite_of_finrank_pos (by omega)
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => bSplinePieces_mem_splineSpace hx ht j))
    ?_
  rw [finrank_span_eq_card (linearIndependent_bSplinePieces hx hmult ht), Fintype.card_fin, hfin]

/-- **The Curry–Schoenberg theorem.** On an extended partition for strictly increasing breakpoints
`x` with multiplicities `mult i ≤ n + 1`, the polynomial pieces of the `n + 1 + ∑ i, mult i`
B-splines `N_{j,n}`, `j < n + 1 + ∑ i, mult i`, lie in the spline space, are linearly independent
and span it: the B-splines form a basis of the splines of degree `n` with these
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
