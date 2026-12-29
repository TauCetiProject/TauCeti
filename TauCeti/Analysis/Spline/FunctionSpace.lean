/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Spline.Space
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Calculus.ContDiff.PolynomialPieces
import TauCeti.Data.Fin.Crossing
import TauCeti.Order.Fin.Basic

/-!
# Splines as functions

`TauCeti.splineSpace n K x mult` records a spline of degree `n` on the breakpoints
`x 0 < x 1 < ⋯ < x (K + 1)` by its tuple of polynomial pieces. This file passes from the pieces to
the functions on the closed interval `[x 0, x (K + 1)]`. A tuple `s` of pieces gives the function
equal to the piece `s j` on `[x j, x (j + 1))`, and to the last piece also at the right end point
`x (K + 1)`. At an interior breakpoint of multiplicity `n + 1` the two adjacent pieces may have
different values, and the function takes the value from the right.

Over an integral domain with a dense order and for strictly increasing breakpoints, a tuple of
pieces is determined by its function, so the space of spline functions is linearly equivalent to
`splineSpace n K x mult`. For multiplicities `mult i ≤ n + 1` it therefore has dimension
`n + 1 + ∑ i, mult i`. Over `ℝ`, again for strictly increasing breakpoints, the spline functions
are described without reference to the divisibility condition on the jumps: they are the piecewise
polynomial functions of degree at most `n` that are of class `C^(n - mult i)` at each interior
breakpoint `x (i + 1)` with `mult i ≤ n`.

## Main definitions

* `TauCeti.splineEval x`: the linear map from tuples of polynomial pieces to functions on
  `[x 0, x (K + 1)]`.
* `TauCeti.splineFunctionSpace n K x mult`: the space of spline functions on `[x 0, x (K + 1)]`.
* `TauCeti.splineFunctionEquiv`: over an integral domain with a dense order and for strictly
  increasing breakpoints, the linear equivalence of `splineSpace n K x mult` with
  `splineFunctionSpace n K x mult`.

## Main statements

* `TauCeti.splineEval_injective`: over an integral domain with a dense order and for strictly
  increasing breakpoints, the function determines the pieces.
* `TauCeti.finrank_splineFunctionSpace`: the dimension of the space of spline functions, for
  multiplicities `mult i ≤ n + 1`.
* `TauCeti.domRestrict_mem_splineFunctionSpace_iff`: the description by smoothness over `ℝ`.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Definition 4.1 and Theorem 4.4.
-/

public section

open Polynomial Set
open scoped Topology

namespace TauCeti

open scoped Classical in
/-- The index of the piece used at `z`: the last `j` with `x j ≤ z`, and `0` if there is none. -/
private noncomputable def pieceIndex {α : Type*} [Preorder α] {K : ℕ} (x : Fin (K + 2) → α)
    (z : α) : Fin (K + 1) :=
  (Finset.univ.filter fun j : Fin (K + 1) => x j.castSucc ≤ z).sup id

private theorem pieceIndex_eq {α : Type*} [Preorder α] {K : ℕ} {x : Fin (K + 2) → α} {z : α}
    {j : Fin (K + 1)} (hj : IsGreatest {i : Fin (K + 1) | x i.castSucc ≤ z} j) :
    pieceIndex x z = j := by
  classical
  exact Finset.isLUB_sup_id.unique (by simpa using hj.isLUB)

variable {n K : ℕ} {mult : Fin K → ℕ}

section Semiring

variable {R : Type*} [Semiring R]

/-- The function on `[x 0, x (K + 1)]` with the polynomial pieces `s 0, …, s K`: its value at `z` is
that of `s j` for the greatest `j ≤ K` with `x j ≤ z` (`TauCeti.splineEval_apply_of_isGreatest`).
For nondecreasing breakpoints this is `s j` for `z ∈ [x j, x (j + 1))`
(`TauCeti.splineEval_apply_of_mem_Ico`), and it is the last piece `s K` for `x K ≤ z`
(`TauCeti.splineEval_apply_of_le`), in particular at the right end point `x (K + 1)`. -/
noncomputable def splineEval [Preorder R] (x : Fin (K + 2) → R) :
    (Fin (K + 1) → R[X]) →ₗ[R] (Icc (x 0) (x (Fin.last (K + 1))) → R) :=
  LinearMap.pi fun z => Polynomial.leval (z : R) ∘ₗ LinearMap.proj (pieceIndex x z)

/-- The function with the pieces `s` takes at `z` the value of `s j`, where `j` is the greatest
index with `x j ≤ z`. Such an index exists for every `z` in `[x 0, x (K + 1)]`, so this determines
the function for an arbitrary preorder, also at points not comparable with some breakpoints. -/
theorem splineEval_apply_of_isGreatest [Preorder R] {x : Fin (K + 2) → R} (s : Fin (K + 1) → R[X])
    {z : Icc (x 0) (x (Fin.last (K + 1)))} {j : Fin (K + 1)}
    (hj : IsGreatest {i : Fin (K + 1) | x i.castSucc ≤ z} j) :
    splineEval x s z = (s j).eval (z : R) := by
  simp [splineEval, pieceIndex_eq hj]

/-- On `[x j, x (j + 1))` the function with the pieces `s` is the polynomial function of `s j`. -/
theorem splineEval_apply_of_mem_Ico [Preorder R] {x : Fin (K + 2) → R} (hx : Monotone x)
    (s : Fin (K + 1) → R[X]) {j : Fin (K + 1)}
    {z : Icc (x 0) (x (Fin.last (K + 1)))} (hz : (z : R) ∈ Ico (x j.castSucc) (x j.succ)) :
    splineEval x s z = (s j).eval (z : R) :=
  splineEval_apply_of_isGreatest s
    ⟨hz.1, fun _ hi => Fin.castSucc_lt_succ_iff.1 (hx.reflect_lt (hi.trans_lt hz.2))⟩

/-- On `[x K, x (K + 1)]`, including the right end point, the function with the pieces `s` is the
polynomial function of the last piece. -/
theorem splineEval_apply_of_le [Preorder R] {x : Fin (K + 2) → R} (s : Fin (K + 1) → R[X])
    {z : Icc (x 0) (x (Fin.last (K + 1)))} (hz : x (Fin.last K).castSucc ≤ z) :
    splineEval x s z = (s (Fin.last K)).eval (z : R) :=
  splineEval_apply_of_isGreatest s ⟨hz, fun i _ => Fin.le_last i⟩

/-- A function on `[x 0, x (K + 1)]` has the polynomial pieces `s` if and only if it is given by
`s j` on `[x j, x (j + 1))` for every `j` and by the last piece at the right end point. -/
theorem splineEval_eq_iff [LinearOrder R] {x : Fin (K + 2) → R} (hx : Monotone x)
    {s : Fin (K + 1) → R[X]} {f : Icc (x 0) (x (Fin.last (K + 1))) → R} :
    splineEval x s = f ↔
      (∀ (j : Fin (K + 1)) (z : Icc (x 0) (x (Fin.last (K + 1)))),
        (z : R) ∈ Ico (x j.castSucc) (x j.succ) → f z = (s j).eval (z : R)) ∧
      f ⟨x (Fin.last (K + 1)), right_mem_Icc.2 (hx (Fin.zero_le _))⟩ =
        (s (Fin.last K)).eval (x (Fin.last (K + 1))) := by
  refine ⟨?_, fun ⟨h, hlast⟩ => funext fun z => ?_⟩
  · rintro rfl
    exact ⟨fun j z hz => splineEval_apply_of_mem_Ico hx s hz,
      splineEval_apply_of_le s (hx (Fin.le_last _))⟩
  · obtain hz | hz := z.property.2.lt_or_eq
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_le_and_lt_succ x z.property.1 hz
      rw [splineEval_apply_of_mem_Ico hx s hj, h j z hj]
    · obtain rfl : z = ⟨x (Fin.last (K + 1)), right_mem_Icc.2 (hx (Fin.zero_le _))⟩ :=
        Subtype.ext hz
      rw [splineEval_apply_of_le s (hx (Fin.le_last _)), hlast]

end Semiring

variable {R : Type*} [CommRing R] [Preorder R] {x : Fin (K + 2) → R}

/-- For strictly increasing breakpoints, the polynomial pieces are determined by the function. -/
theorem splineEval_injective [IsDomain R] [DenselyOrdered R] (hx : StrictMono x) :
    Function.Injective (splineEval x) := by
  intro s s' h
  ext1 j
  refine eq_of_infinite_eval_eq _ _ ((Ico_infinite (hx (Fin.castSucc_lt_succ (i := j)))).mono
    fun z hz => ?_)
  have hs := congrFun h ⟨z, hx.monotone.Icc_castSucc_succ_subset j (Ico_subset_Icc_self hz)⟩
  rwa [splineEval_apply_of_mem_Ico hx.monotone s hz,
    splineEval_apply_of_mem_Ico hx.monotone s' hz] at hs

/-- The spline functions of degree `n` on `[x 0, x (K + 1)]` with interior breakpoints
`x 1, …, x K` of multiplicities `mult`: the functions whose polynomial pieces form an element of
`TauCeti.splineSpace n K x mult`. Over `ℝ`, `TauCeti.domRestrict_mem_splineFunctionSpace_iff`
describes them by their smoothness. -/
noncomputable def splineFunctionSpace (n K : ℕ) (x : Fin (K + 2) → R) (mult : Fin K → ℕ) :
    Submodule R (Icc (x 0) (x (Fin.last (K + 1))) → R) :=
  (splineSpace n K x mult).map (splineEval x)

/-- A function is a spline function when it has a tuple of polynomial pieces in the spline
space. -/
theorem mem_splineFunctionSpace {f : Icc (x 0) (x (Fin.last (K + 1))) → R} :
    f ∈ splineFunctionSpace n K x mult ↔ ∃ s ∈ splineSpace n K x mult, splineEval x s = f :=
  Submodule.mem_map

/-- For strictly increasing breakpoints, the splines as tuples of polynomial pieces are linearly
equivalent to the splines as functions on `[x 0, x (K + 1)]`. -/
noncomputable def splineFunctionEquiv [IsDomain R] [DenselyOrdered R] (n : ℕ) (hx : StrictMono x)
    (mult : Fin K → ℕ) : splineSpace n K x mult ≃ₗ[R] splineFunctionSpace n K x mult :=
  Submodule.equivMapOfInjective _ (splineEval_injective hx) _

/-- `TauCeti.splineFunctionEquiv` sends a tuple of pieces to its function. -/
@[simp]
theorem coe_splineFunctionEquiv [IsDomain R] [DenselyOrdered R] (hx : StrictMono x)
    (s : splineSpace n K x mult) :
    (splineFunctionEquiv n hx mult s : Icc (x 0) (x (Fin.last (K + 1))) → R) =
      splineEval x (s : Fin (K + 1) → R[X]) :=
  Submodule.coe_equivMapOfInjective_apply ..

/-- The inverse of `TauCeti.splineFunctionEquiv` recovers the polynomial pieces: the function with
the pieces `(splineFunctionEquiv n hx mult).symm f` is `f`. -/
@[simp]
theorem splineEval_splineFunctionEquiv_symm [IsDomain R] [DenselyOrdered R] (hx : StrictMono x)
    (f : splineFunctionSpace n K x mult) :
    splineEval x ((splineFunctionEquiv n hx mult).symm f : Fin (K + 1) → R[X]) = f := by
  rw [← coe_splineFunctionEquiv hx, LinearEquiv.apply_symm_apply]

/-- **Dimension of the space of spline functions.** For strictly increasing breakpoints and
multiplicities `mult i ≤ n + 1`, the spline functions of degree `n` on `[x 0, x (K + 1)]` form a
space of dimension `n + 1 + ∑ i, mult i`. -/
theorem finrank_splineFunctionSpace [IsDomain R] [DenselyOrdered R] (hx : StrictMono x)
    (hmult : ∀ i, mult i ≤ n + 1) :
    Module.finrank R (splineFunctionSpace n K x mult) = n + 1 + ∑ i, mult i := by
  rw [← (splineFunctionEquiv n hx mult).finrank_eq, finrank_splineSpace n K x mult hmult]

/-- **Splines as piecewise polynomial functions with prescribed smoothness.** For strictly
increasing real breakpoints, a function `f` restricts to a spline function of degree `n` on
`[x 0, x (K + 1)]` with interior multiplicities `mult` if and only if it is a polynomial of degree
at most `n` on each `[x j, x (j + 1))`, the last one also giving its value at `x (K + 1)`, and it
is of class `C^(n - mult i)` at each interior breakpoint `x (i + 1)` with `mult i ≤ n`. -/
theorem domRestrict_mem_splineFunctionSpace_iff {x : Fin (K + 2) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} :
    (Icc (x 0) (x (Fin.last (K + 1)))).domRestrict f ∈ splineFunctionSpace n K x mult ↔
      (∃ s : Fin (K + 1) → ℝ[X], (∀ j, (s j).degree ≤ n) ∧
        (∀ j, EqOn f (fun z => (s j).eval z) (Ico (x j.castSucc) (x j.succ))) ∧
        f (x (Fin.last (K + 1))) = (s (Fin.last K)).eval (x (Fin.last (K + 1)))) ∧
      ∀ i, mult i ≤ n → ContDiffAt ℝ (n - mult i : ℕ) f (x i.succ.castSucc) := by
  -- At an interior breakpoint, smoothness is divisibility of the jump of the pieces.
  have hsmooth {s : Fin (K + 1) → ℝ[X]}
      (hs : ∀ j, EqOn f (fun z => (s j).eval z) (Ico (x j.castSucc) (x j.succ))) (i : Fin K)
      (hi : mult i ≤ n) : ContDiffAt ℝ (n - mult i : ℕ) f (x i.succ.castSucc) ↔
        (X - C (x i.succ.castSucc)) ^ (n + 1 - mult i) ∣ s i.succ - s i.castSucc := by
    rw [Nat.sub_add_comm hi]
    refine Filter.EventuallyEq.contDiffAt_iff_X_sub_C_pow_dvd_sub ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (hx (Fin.castSucc_lt_castSucc_iff.2
        (Fin.castSucc_lt_succ (i := i))))] with z hz
      exact hs i.castSucc ⟨hz.1.le, by rw [Fin.succ_castSucc]; exact hz.2⟩
    · filter_upwards [Ico_mem_nhdsGE (hx (Fin.castSucc_lt_succ (i := i.succ)))] with z hz
      exact hs i.succ hz
  simp only [mem_splineFunctionSpace, splineEval_eq_iff hx.monotone, mem_splineSpace,
    domRestrict_apply]
  constructor
  · rintro ⟨s, ⟨hdeg, hdvd⟩, hs, hlast⟩
    have hs' (j : Fin (K + 1)) :
        EqOn f (fun z => (s j).eval z) (Ico (x j.castSucc) (x j.succ)) :=
      fun z hz => hs j ⟨z, hx.monotone.Icc_castSucc_succ_subset j (Ico_subset_Icc_self hz)⟩ hz
    exact ⟨⟨s, hdeg, hs', hlast⟩, fun i hi => (hsmooth hs' i hi).2 (hdvd i)⟩
  · rintro ⟨⟨s, hdeg, hs, hlast⟩, hf⟩
    refine ⟨s, ⟨hdeg, fun i => ?_⟩, fun j z hz => hs j hz, hlast⟩
    by_cases hi : mult i ≤ n
    · exact (hsmooth hs i hi).1 (hf i hi)
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact one_dvd _

end TauCeti
