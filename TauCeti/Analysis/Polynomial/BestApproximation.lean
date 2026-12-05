/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Analysis.Normed.Module.FiniteDimension.InfDist
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# The error of best uniform approximation by polynomials

For real numbers `a`, `b` and a natural number `n`, `TauCeti.polyDegLE a b n` is the subspace of
`C(Set.Icc a b, ℝ)` formed by the real polynomials of degree at most `n`, restricted to `[a, b]`,
and `TauCeti.bestApproxError a b n f`, written `Eₙ(f)`, is the uniform distance from
`f ∈ C(Set.Icc a b, ℝ)` to this subspace: the error of best uniform approximation of `f` by
polynomials of degree at most `n`. The degree bound is on `natDegree`, so the zero polynomial
counts, `E₀(f)` is the distance to the constants, and `0 ≤ Eₙ(f) ≤ ‖f‖`. The subspace is
finite-dimensional, so the distance is attained by some polynomial of degree at most `n`.

The main result is de la Vallée-Poussin's lower bound `TauCeti.inf'_abs_le_bestApproxError`: if
`p` has degree at most `n` and `f - p` alternates strictly in sign at `n + 2` increasing points of
`[a, b]`, then the least of the values `|f(xᵢ) - p(xᵢ)|` is at most `Eₙ(f)`. Otherwise some `q` of
degree at most `n` would be closer to `f`, and `q - p` would have the sign of `f - p` at each of
the points, so `n + 1` zeros. The sufficiency half of Chebyshev's alternation theorem follows
from this bound.

## Main declarations

* `TauCeti.polyDegLE`: the polynomials of degree at most `n` in `C(Set.Icc a b, ℝ)`.
* `TauCeti.bestApproxError`: the error `Eₙ(f)` of best uniform approximation.
* `TauCeti.le_bestApproxError_iff`, `TauCeti.bestApproxError_lt_iff`: `Eₙ(f)` as an infimum of
  the errors `‖f - p‖` over the polynomials `p` of degree at most `n`.
* `TauCeti.exists_norm_sub_eq_bestApproxError`: a polynomial of best approximation exists.
* `TauCeti.inf'_abs_le_bestApproxError`: de la Vallée-Poussin's lower bound.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011): the proof of sufficiency in
  Theorem 3.5.1 (Section 3.5) is the argument of `TauCeti.inf'_abs_le_bestApproxError`, and
  Theorem 5.2.3 is the existence of a best approximation from a finite-dimensional subspace.
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

variable {a b : ℝ} {n : ℕ}

/-- The real polynomials of degree at most `n`, as continuous functions on `[a, b]`: the image of
`Polynomial.degreeLE ℝ n` in `C(Set.Icc a b, ℝ)`. The zero polynomial has degree at most `n` for
every `n`. -/
def polyDegLE (a b : ℝ) (n : ℕ) : Submodule ℝ C(Icc a b, ℝ) :=
  (degreeLE ℝ n).map (toContinuousMapOnAlgHom (Icc a b)).toLinearMap

@[simp]
theorem mem_polyDegLE {g : C(Icc a b, ℝ)} :
    g ∈ polyDegLE a b n ↔ ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.toContinuousMapOn (Icc a b) = g := by
  simp [polyDegLE, mem_degreeLE, natDegree_le_iff_degree_le]

theorem toContinuousMapOn_mem_polyDegLE {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p.toContinuousMapOn (Icc a b) ∈ polyDegLE a b n :=
  mem_polyDegLE.mpr ⟨p, hp, rfl⟩

theorem polyDegLE_monotone (a b : ℝ) : Monotone (polyDegLE a b) := fun _ _ hmn ↦
  Submodule.map_mono (degreeLE_mono (WithBot.coe_le_coe.mpr hmn))

/-- The error `Eₙ(f)` of best uniform approximation of `f` on `[a, b]` by polynomials of degree
at most `n`: the distance, in the supremum norm, from `f` to `polyDegLE a b n`. -/
def bestApproxError (a b : ℝ) (n : ℕ) (f : C(Icc a b, ℝ)) : ℝ :=
  Metric.infDist f (polyDegLE a b n)

theorem bestApproxError_def (f : C(Icc a b, ℝ)) :
    bestApproxError a b n f = Metric.infDist f (polyDegLE a b n) :=
  (rfl)

theorem bestApproxError_nonneg (f : C(Icc a b, ℝ)) : 0 ≤ bestApproxError a b n f :=
  Metric.infDist_nonneg

/-- Every polynomial of degree at most `n` bounds `Eₙ(f)` by its uniform distance to `f`. -/
theorem bestApproxError_le_norm_sub (f : C(Icc a b, ℝ)) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    bestApproxError a b n f ≤ ‖f - p.toContinuousMapOn (Icc a b)‖ :=
  (Metric.infDist_le_dist_of_mem (toContinuousMapOn_mem_polyDegLE hp)).trans_eq (dist_eq_norm _ _)

/-- The zero polynomial gives `Eₙ(f) ≤ ‖f‖`. -/
theorem bestApproxError_le_norm (f : C(Icc a b, ℝ)) : bestApproxError a b n f ≤ ‖f‖ :=
  (Metric.infDist_le_dist_of_mem (polyDegLE a b n).zero_mem).trans_eq (dist_zero_right f)

/-- `Eₙ(f)` is the greatest lower bound of the errors `‖f - p‖` of the polynomials `p` of degree
at most `n`. -/
theorem le_bestApproxError_iff {f : C(Icc a b, ℝ)} {r : ℝ} :
    r ≤ bestApproxError a b n f ↔
      ∀ p : ℝ[X], p.natDegree ≤ n → r ≤ ‖f - p.toContinuousMapOn (Icc a b)‖ := by
  rw [bestApproxError_def, Metric.le_infDist ⟨0, (polyDegLE a b n).zero_mem⟩]
  simp [dist_eq_norm]

/-- `Eₙ(f) < r` exactly when some polynomial of degree at most `n` is within `r` of `f`. -/
theorem bestApproxError_lt_iff {f : C(Icc a b, ℝ)} {r : ℝ} :
    bestApproxError a b n f < r ↔
      ∃ p : ℝ[X], p.natDegree ≤ n ∧ ‖f - p.toContinuousMapOn (Icc a b)‖ < r := by
  rw [← not_le, le_bestApproxError_iff]
  simp

/-- A polynomial of degree at most `n` is its own best approximation: `Eₙ(p) = 0`. -/
@[simp]
theorem bestApproxError_toContinuousMapOn {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    bestApproxError a b n (p.toContinuousMapOn (Icc a b)) = 0 :=
  Metric.infDist_zero_of_mem (toContinuousMapOn_mem_polyDegLE hp)

/-- Allowing a larger degree can only lower the error: `Eₘ(f) ≤ Eₙ(f)` for `n ≤ m`. -/
theorem bestApproxError_antitone (f : C(Icc a b, ℝ)) :
    Antitone fun n ↦ bestApproxError a b n f := fun _ _ hmn ↦
  Metric.infDist_le_infDist_of_subset (polyDegLE_monotone a b hmn) ⟨0, Submodule.zero_mem _⟩

/-- The polynomials of degree at most `n` form a finite-dimensional subspace of
`C(Set.Icc a b, ℝ)`. -/
instance (a b : ℝ) (n : ℕ) : FiniteDimensional ℝ (polyDegLE a b n) := by
  have : Module.Finite ℝ (degreeLE ℝ n) := by
    rw [← degreeLT_succ_eq_degreeLE]
    infer_instance
  exact Module.Finite.map _ _

/-- The error `Eₙ(f)` is attained: some polynomial of degree at most `n` is a best uniform
approximation of `f` on `[a, b]`. -/
theorem exists_norm_sub_eq_bestApproxError (f : C(Icc a b, ℝ)) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ‖f - p.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f := by
  obtain ⟨g, hg, hfg⟩ := (polyDegLE a b n).exists_infDist_eq_dist_of_finiteDimensional f
  obtain ⟨p, hp, rfl⟩ := mem_polyDegLE.mp hg
  exact ⟨p, hp, by rw [bestApproxError_def, hfg, dist_eq_norm]⟩

/-- If `‖f - q‖ < |f(x) - p(x)|`, then `q - p` has at `x` the sign of `f - p`. -/
private theorem mul_eval_sub_pos {f : C(Icc a b, ℝ)} {p q : ℝ[X]} {x : Icc a b}
    (h : ‖f - q.toContinuousMapOn (Icc a b)‖ < |f x - p.eval (x : ℝ)|) :
    0 < (q - p).eval (x : ℝ) * (f x - p.eval (x : ℝ)) := by
  have hx : |f x - p.eval (x : ℝ) - (q - p).eval (x : ℝ)| < |f x - p.eval (x : ℝ)| := by
    refine lt_of_le_of_lt ?_ h
    simpa [Real.norm_eq_abs, sub_sub_sub_cancel_right] using
      (f - q.toContinuousMapOn (Icc a b)).norm_coe_le_norm x
  nlinarith [sq_lt_sq.mpr hx, sq_nonneg ((q - p).eval (x : ℝ))]

/-- **de la Vallée-Poussin's lower bound.** Let `p` have degree at most `n`, and let
`x₀ < x₁ < ⋯ < x_{n+1}` be points of `[a, b]` at which the values `f(xᵢ) - p(xᵢ)` alternate
strictly in sign. Then the least of the `|f(xᵢ) - p(xᵢ)|` is at most `Eₙ(f)`. -/
theorem inf'_abs_le_bestApproxError (f : C(Icc a b, ℝ)) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) (x : Fin (n + 2) → Icc a b) (hx : StrictMono x)
    (hsign : ∀ i : Fin (n + 1),
      (f (x i.castSucc) - p.eval (x i.castSucc : ℝ)) * (f (x i.succ) - p.eval (x i.succ : ℝ)) < 0) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |f (x i) - p.eval (x i : ℝ)|) ≤
      bestApproxError a b n f := by
  refine le_bestApproxError_iff.mpr fun q hq ↦ le_of_not_gt fun hlt ↦ ?_
  -- If `‖f - q‖` is below every `|f(xᵢ) - p(xᵢ)|`, then `q - p` has the sign of `f - p` at
  -- each `xᵢ`, so it alternates in sign at the `n + 2` points and has degree at least `n + 1`.
  have hpos : ∀ i, 0 < (q - p).eval (x i : ℝ) * (f (x i) - p.eval (x i : ℝ)) := fun i ↦
    mul_eval_sub_pos (hlt.trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
  have halt : ∀ i : Fin (n + 1),
      (q - p).eval (x i.castSucc : ℝ) * (q - p).eval (x i.succ : ℝ) < 0 := fun i ↦ by
    have := mul_pos (hpos i.castSucc) (hpos i.succ)
    nlinarith [hsign i]
  have hdeg := (q - p).le_natDegree_of_eval_mul_eval_neg
    (Subtype.strictMono_coe _ |>.comp hx) halt
  have := natDegree_sub_le q p
  omega

end TauCeti
