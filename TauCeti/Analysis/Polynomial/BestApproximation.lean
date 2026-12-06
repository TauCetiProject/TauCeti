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
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Order.Compact
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Best uniform approximation by polynomials

For real numbers `a`, `b` and a natural number `n`, `TauCeti.polyDegLE a b n` is the subspace of
`C(Set.Icc a b, ℝ)` formed by the real polynomials of degree at most `n`, restricted to `[a, b]`,
and `TauCeti.bestApproxError a b n f`, written `Eₙ(f)`, is the uniform distance from
`f ∈ C(Set.Icc a b, ℝ)` to this subspace: the error of best uniform approximation of `f` by
polynomials of degree at most `n`. The degree bound is on `natDegree`, so the zero polynomial
counts, `E₀(f)` is the distance to the constants, and `0 ≤ Eₙ(f) ≤ ‖f‖`. The subspace is
finite-dimensional, so the distance is attained by some polynomial of degree at most `n`.

de la Vallée-Poussin's lower bound (`TauCeti.inf'_abs_le_bestApproxError`) bounds `Eₙ(f)` from
below whenever `f - p` alternates strictly in sign at `n + 2` increasing points of `[a, b]`.
Chebyshev's alternation theorem (`TauCeti.norm_sub_eq_bestApproxError_iff`) characterizes the
polynomials `p` of degree at most `n` attaining `‖f - p‖ = Eₙ(f)` on a nondegenerate interval
`[a, b]` (`a < b`) as those for which `f - p` attains its norm with alternating signs at `n + 2`
increasing points. Uniqueness of the best uniform approximation (`TauCeti.existsUnique_bestApprox`)
follows by averaging two best approximations and counting zeros at the alternation points.

## Main declarations

* `TauCeti.polyDegLE`: the polynomials of degree at most `n` in `C(Set.Icc a b, ℝ)`.
* `TauCeti.bestApproxError`: the error `Eₙ(f)` of best uniform approximation.
* `TauCeti.le_bestApproxError_iff`, `TauCeti.bestApproxError_lt_iff`: `Eₙ(f)` as an infimum of
  the errors `‖f - p‖` over the polynomials `p` of degree at most `n`.
* `TauCeti.exists_norm_sub_eq_bestApproxError`: a polynomial of best approximation exists.
* `TauCeti.inf'_abs_le_bestApproxError`: de la Vallée-Poussin's lower bound.
* `TauCeti.norm_sub_eq_bestApproxError_iff`: Chebyshev's alternation theorem.
* `TauCeti.existsUnique_bestApprox`: existence and uniqueness of best uniform approximation.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011): Theorem 3.5.1 (Section 3.5)
  for de la Vallée-Poussin's bound and Chebyshev's alternation theorem, Theorem 3.5.4 for
  uniqueness, and Theorem 5.2.3 for existence from a finite-dimensional subspace.
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 3, §4, for the
  alternating-extrema construction used in the necessity direction.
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

/-- A greedy alternating extremal chain of `k + 1` points of `[a, b]` for `e`: at each `y i`,
`e (y i) = σ * (-1) ^ i * ‖e‖`; before `y 0`, `|e x| < ‖e‖`; and on each `[y i, y (i + 1))`,
`e` never attains the next alternating extremal value `σ * (-1) ^ (i + 1) * ‖e‖`. -/
private def IsGreedyAltChain (e : C(Icc a b, ℝ)) (k : ℕ) : Prop :=
  ∃ (σ : ℝ) (y : Fin (k + 1) → Icc a b), (σ = 1 ∨ σ = -1) ∧ StrictMono y ∧
    (∀ i : Fin (k + 1), e (y i) = σ * (-1) ^ (i : ℕ) * ‖e‖) ∧
    (∀ x : Icc a b, x < y 0 → |e x| < ‖e‖) ∧
    (∀ (i : Fin k) (x : Icc a b), y i.castSucc ≤ x → x < y i.succ →
      e x ≠ σ * (-1) ^ (i.succ : ℕ) * ‖e‖)

/-- If `‖e‖ > 0`, the earliest point where `|e|` attains `‖e‖` forms a greedy chain of
length `1` (`k = 0`). -/
private theorem isGreedyAltChain_zero {e : C(Icc a b, ℝ)} (he : 0 < ‖e‖) :
    IsGreedyAltChain e 0 := by
  let S : Set (Icc a b) := {x | |e x| = ‖e‖}
  have hS_closed : IsClosed S := isClosed_eq (continuous_abs.comp e.continuous) continuous_const
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    have hlt : ∀ x : Icc a b, |e x| < ‖e‖ := fun x ↦
      (e.norm_coe_le_norm x).lt_of_ne fun hx ↦ hS_empty ⟨x, hx⟩
    exact ((e.norm_lt_iff he).mpr hlt).false
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_closed.isCompact.exists_isLeast hS_ne
  obtain ⟨σ, hσ, hy₀_eq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ e y₀ = σ * ‖e‖ := by
    rcases eq_or_eq_neg_of_abs_eq hy₀_mem with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  refine ⟨σ, fun _ ↦ y₀, hσ, fun _ _ h ↦ absurd h (by omega), fun _ ↦ by simpa using hy₀_eq,
    fun x hx ↦ (e.norm_coe_le_norm x).lt_of_ne fun hmem ↦ hx.not_ge (hy₀_min hmem),
    fun i ↦ Fin.elim0 i⟩

/-- Helper extending a greedy alternating chain by its least subsequent opposite extremal point. -/
private theorem isGreedyAltChain_snoc {e : C(Icc a b, ℝ)} {m : ℕ} {σ : ℝ}
    {y : Fin (m + 1) → Icc a b} (hσ : σ = 1 ∨ σ = -1) (hy_mono : StrictMono y)
    (hy_val : ∀ i : Fin (m + 1), e (y i) = σ * (-1) ^ (i : ℕ) * ‖e‖)
    (hy_left : ∀ x : Icc a b, x < y 0 → |e x| < ‖e‖)
    (hy_mid : ∀ (i : Fin m) (x : Icc a b), y i.castSucc ≤ x → x < y i.succ →
      e x ≠ σ * (-1) ^ (i.succ : ℕ) * ‖e‖)
    {y_next : Icc a b} (hy_lt : y (Fin.last m) < y_next)
    (hy_eq : e y_next = σ * (-1) ^ (m + 1) * ‖e‖)
    (hy_min : ∀ x : Icc a b, y (Fin.last m) ≤ x → e x = σ * (-1) ^ (m + 1) * ‖e‖ → y_next ≤ x) :
    IsGreedyAltChain e (m + 1) := by
  let y' : Fin (m + 2) → Icc a b := Fin.snoc y y_next
  have hy'_mono : StrictMono y' := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
      simp only [y', Fin.snoc_castSucc, Fin.snoc_last]
      exact (hy_mono.monotone (Fin.le_last i)).trans_lt hy_lt
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hij.trans_le (Fin.le_last j.castSucc)).ne
      simpa [y'] using hy_mono (by simpa using hij)
  refine ⟨σ, y', hσ, hy'_mono, Fin.lastCases (by simpa [y'] using hy_eq)
    (fun i ↦ by simpa [y'] using hy_val i), fun x hx ↦ hy_left x (by simpa [y'] using hx), ?_⟩
  refine Fin.lastCases ?_ ?_
  · intro x hx1 hx2 heq
    have hx1' : y (Fin.last m) ≤ x := by simpa [y'] using hx1
    have hx2' : x < y_next := by simpa [y'] using hx2
    exact hx2'.not_ge (hy_min x hx1' (by simpa using heq))
  · intro i x hx1 hx2
    have hidx : (i.castSucc.succ : ℕ) = i.succ := by simp
    rw [hidx]
    exact hy_mid i x (by simpa [y'] using hx1) (by simpa [y', ← Fin.castSucc_succ] using hx2)

/-- If `0 < ‖e‖` and `e` has no greedy alternating chain of length `n + 2`, then there is a
maximal greedy chain of length `m + 1` with `m ≤ n` that cannot be extended past
`y (Fin.last m)`. -/
private theorem exists_maximal_greedyAltChain {e : C(Icc a b, ℝ)} (he : 0 < ‖e‖)
    (hno : ¬ IsGreedyAltChain e (n + 1)) :
    ∃ m ≤ n, ∃ (σ : ℝ) (y : Fin (m + 1) → Icc a b), (σ = 1 ∨ σ = -1) ∧ StrictMono y ∧
      (∀ i : Fin (m + 1), e (y i) = σ * (-1) ^ (i : ℕ) * ‖e‖) ∧
      (∀ x : Icc a b, x < y 0 → |e x| < ‖e‖) ∧
      (∀ (i : Fin m) (x : Icc a b), y i.castSucc ≤ x → x < y i.succ →
        e x ≠ σ * (-1) ^ (i.succ : ℕ) * ‖e‖) ∧
      (∀ x : Icc a b, y (Fin.last m) ≤ x → e x ≠ σ * (-1) ^ (m + 1) * ‖e‖) := by
  have hex : ∀ k, ¬ IsGreedyAltChain e (k + 1) →
      ∃ m ≤ k, IsGreedyAltChain e m ∧ ¬ IsGreedyAltChain e (m + 1) := by
    intro k hk
    induction k with
    | zero => exact ⟨0, le_rfl, isGreedyAltChain_zero he, hk⟩
    | succ k ih =>
      by_cases h : IsGreedyAltChain e (k + 1)
      · exact ⟨k + 1, le_rfl, h, hk⟩
      · obtain ⟨m, hm, hm'⟩ := ih h
        exact ⟨m, hm.trans (Nat.le_succ k), hm'⟩
  obtain ⟨m, hm, ⟨σ, y, hσ, hy_mono, hy_val, hy_left, hy_mid⟩, hm_no⟩ := hex n hno
  refine ⟨m, hm, σ, y, hσ, hy_mono, hy_val, hy_left, hy_mid, fun x hx heq ↦ hm_no ?_⟩
  let Next : Set (Icc a b) := {x | y (Fin.last m) ≤ x ∧ e x = σ * (-1) ^ (m + 1) * ‖e‖}
  have hNext_closed : IsClosed Next :=
    isClosed_Ici.inter (isClosed_eq e.continuous continuous_const)
  obtain ⟨y_next, ⟨hy_le, hy_eq⟩, hy_min⟩ :=
    hNext_closed.isCompact.exists_isLeast ⟨x, hx, heq⟩
  have hy_lt : y (Fin.last m) < y_next := hy_le.lt_of_ne fun heql ↦ by
    have hval := hy_val (Fin.last m)
    rw [heql, hy_eq, Fin.val_last] at hval
    have hne : (-1 : ℝ) ^ (m + 1) ≠ (-1 : ℝ) ^ m := by
      rw [pow_succ]; rcases neg_one_pow_eq_or ℝ m with h | h <;> simp [h] <;> norm_num
    have hpow : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ m := by
      rcases hσ with rfl | rfl <;> exact mul_right_cancel₀ he.ne' (by linarith)
    exact hne hpow
  exact isGreedyAltChain_snoc hσ hy_mono hy_val hy_left hy_mid hy_lt hy_eq
    fun z hz1 hz2 ↦ hy_min ⟨hz1, hz2⟩

/-- Between consecutive points of a maximal greedy chain, the last point `u j` where `e` attains
`σ * (-1)^j * ‖e‖` lies strictly before `y (j + 1)`, so their midpoint `z j` avoids all extremal
points of `e`. -/
private theorem exists_separating_midpoints {e : C(Icc a b, ℝ)} (he : 0 < ‖e‖) {m : ℕ} {σ : ℝ}
    {y : Fin (m + 1) → Icc a b} (hσ : σ = 1 ∨ σ = -1) (hy_mono : StrictMono y)
    (hy_val : ∀ i : Fin (m + 1), e (y i) = σ * (-1) ^ (i : ℕ) * ‖e‖)
    (hy_mid : ∀ (i : Fin m) (x : Icc a b), y i.castSucc ≤ x → x < y i.succ →
      e x ≠ σ * (-1) ^ (i.succ : ℕ) * ‖e‖) :
    ∃ (u : Fin m → Icc a b) (z : Fin m → ℝ), StrictMono z ∧
      (∀ j : Fin m, y j.castSucc ≤ u j ∧ (u j : ℝ) < z j ∧ z j < (y j.succ : ℝ)) ∧
      (∀ (j : Fin m) (w : Icc a b), u j < w → w < y j.succ →
        e w ≠ σ * (-1) ^ (j : ℕ) * ‖e‖) ∧
      (∀ x : Icc a b, |e x| = ‖e‖ → ∀ j : Fin m, (x : ℝ) ≠ z j) := by
  have hK : ∀ j : Fin m, ∃ u : Icc a b, IsGreatest
      {x : Icc a b | x ∈ Icc (y j.castSucc) (y j.succ) ∧ e x = σ * (-1) ^ (j : ℕ) * ‖e‖} u :=
    fun j ↦ (isClosed_Icc.inter
      (isClosed_eq e.continuous continuous_const)).isCompact.exists_isGreatest
      ⟨y j.castSucc, ⟨le_rfl, hy_mono.monotone (Fin.castSucc_le_succ j)⟩, hy_val j.castSucc⟩
  choose u hu using hK
  have hu_lt : ∀ j : Fin m, u j < y j.succ := fun j ↦ (hu j).1.1.2.lt_of_ne fun heq ↦ by
    have h1 := (hu j).1.2
    have h2 := hy_val j.succ
    rw [heq] at h1
    have hne : (-1 : ℝ) ^ (j : ℕ) ≠ (-1 : ℝ) ^ (j.succ : ℕ) := by
      simp only [Fin.val_succ, pow_succ]
      rcases neg_one_pow_eq_or ℝ (j : ℕ) with h | h <;> simp [h] <;> norm_num
    have hpow : (-1 : ℝ) ^ (j : ℕ) = (-1 : ℝ) ^ (j.succ : ℕ) := by
      rcases hσ with rfl | rfl <;> exact mul_right_cancel₀ he.ne' (by linarith)
    exact hne hpow
  let z : Fin m → ℝ := fun j ↦ ((u j : ℝ) + (y j.succ : ℝ)) / 2
  have hz_bounds : ∀ j : Fin m, (u j : ℝ) < z j ∧ z j < (y j.succ : ℝ) := fun j ↦
    ⟨by dsimp [z]; linarith [show (u j : ℝ) < y j.succ from hu_lt j],
     by dsimp [z]; linarith [show (u j : ℝ) < y j.succ from hu_lt j]⟩
  have hz_mono : StrictMono z := fun i j hij ↦ by
    have hle : (y i.succ : ℝ) ≤ (u j : ℝ) :=
      (Subtype.mono_coe _ (hy_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
        (hu j).1.1.1
    exact (hz_bounds i).2.trans_le (hle.trans (hz_bounds j).1.le)
  have hdisj : ∀ (j : Fin m) (w : Icc a b), u j < w → w < y j.succ →
      e w ≠ σ * (-1) ^ (j : ℕ) * ‖e‖ := fun j w hwu hwy heq ↦
    hwu.not_ge ((hu j).2 ⟨⟨(hu j).1.1.1.trans hwu.le, hwy.le⟩, heq⟩)
  refine ⟨u, z, hz_mono, fun j ↦ ⟨(hu j).1.1.1, hz_bounds j⟩, hdisj, fun x hx j heq ↦ ?_⟩
  have h1 : u j < x := by simpa only [← Subtype.coe_lt_coe, heq] using (hz_bounds j).1
  have h2 : x < y j.succ := by simpa only [← Subtype.coe_lt_coe, heq] using (hz_bounds j).2
  have hcases : e x = σ * (-1) ^ (j : ℕ) * ‖e‖ ∨ e x = σ * (-1) ^ (j.succ : ℕ) * ‖e‖ := by
    rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> rcases hσ with rfl | rfl <;>
      rcases neg_one_pow_eq_or ℝ (j : ℕ) with hpow | hpow <;>
      simp [h, hpow, Fin.val_succ, pow_succ]
  rcases hcases with h | h
  · exact hdisj j x h1 h2 h
  · exact hy_mid j x ((hu j).1.1.1.trans h1.le) h2 h

/-- On `{x | |e x| = ‖e‖}`, the sign of `e x` is `σ * (-1) ^ k` where `k` is the number of
separating points `z j < x`. -/
private theorem eval_eq_of_separating_points {e : C(Icc a b, ℝ)} {m : ℕ} {σ : ℝ}
    {y : Fin (m + 1) → Icc a b} {u : Fin m → Icc a b} {z : Fin m → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hz_mono : StrictMono z)
    (huz : ∀ j : Fin m, y j.castSucc ≤ u j ∧ (u j : ℝ) < z j ∧ z j < (y j.succ : ℝ))
    (hdisj : ∀ (j : Fin m) (w : Icc a b), u j < w → w < y j.succ →
      e w ≠ σ * (-1) ^ (j : ℕ) * ‖e‖)
    (hy_left : ∀ x : Icc a b, x < y 0 → |e x| < ‖e‖)
    (hy_mid : ∀ (i : Fin m) (x : Icc a b), y i.castSucc ≤ x → x < y i.succ →
      e x ≠ σ * (-1) ^ (i.succ : ℕ) * ‖e‖)
    (hy_right : ∀ x : Icc a b, y (Fin.last m) ≤ x → e x ≠ σ * (-1) ^ (m + 1) * ‖e‖)
    {x : Icc a b} (hx : |e x| = ‖e‖) :
    e x = σ * (-1) ^ (Finset.univ.filter (fun j : Fin m ↦ z j < (x : ℝ))).card * ‖e‖ := by
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ z j < (x : ℝ)
  have hs_iff : ∀ j : Fin m, j ∈ s ↔ (j : ℕ) < s.card := fun j ↦ by
    refine ⟨fun hj ↦ ?_, fun hlt ↦ by_contra fun hj ↦ ?_⟩
    · have hsub : Finset.Iic j ⊆ s := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hz_mono.monotone (Finset.mem_Iic.mp hi)).trans_lt (Finset.mem_filter.mp hj).2⟩
      exact Nat.lt_iff_add_one_le.mpr
        (by simpa only [Fin.card_Iic] using Finset.card_le_card hsub)
    · have hsub : s ⊆ Finset.Iio j := fun i hi ↦ Finset.mem_Iio.mpr <| hz_mono.lt_iff_lt.mp <|
        (Finset.mem_filter.mp hi).2.trans_le
          (not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact hlt.not_ge ((Finset.card_le_card hsub).trans (by simp [Fin.card_Iio]))
  set k := s.card
  have hk : k ≤ m := (Finset.card_filter_le _ _).trans (by simp)
  have hnot_bad : e x ≠ σ * (-1) ^ (k + 1) * ‖e‖ := by
    rcases lt_or_ge x (y ⟨k, Nat.lt_succ_of_le hk⟩) with hxlt | hxge
    · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · exact fun _ ↦ (hy_left x (by simpa [hk0] using hxlt)).ne hx
      · let j : Fin m := ⟨k - 1, by omega⟩
        have hjs : j ∈ s := (hs_iff j).mpr (by simp [j]; omega)
        have hux : u j < x := by
          rw [← Subtype.coe_lt_coe]
          exact (huz j).2.1.trans (Finset.mem_filter.mp hjs).2
        have hxy : x < y j.succ := by
          have : j.succ = ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext (by simp [j]; omega)
          rwa [this]
        intro heq
        refine hdisj j x hux hxy ?_
        rw [heq]; have hk1 : k + 1 = (j : ℕ) + 2 := by simp [j]; omega
        rw [hk1, pow_add]; norm_num
    · rcases eq_or_lt_of_le hk with hk_eq | hklt
      · have hlast : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp [hk_eq])
        rw [hlast] at hxge
        have hkm : k = m := hk_eq
        simpa [hkm] using hy_right x hxge
      · let j : Fin m := ⟨k, hklt⟩
        have hjns : j ∉ s := fun h ↦ (lt_irrefl k) ((hs_iff j).mp h)
        have hxz : (x : ℝ) ≤ z j :=
          not_lt.mp fun h ↦ hjns (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hxy : x < y j.succ := by
          rw [← Subtype.coe_lt_coe]; exact hxz.trans_lt (huz j).2.2
        exact hy_mid j x hxge hxy
  have hcases : e x = σ * (-1) ^ k * ‖e‖ ∨ e x = σ * (-1) ^ (k + 1) * ‖e‖ := by
    rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> rcases hσ with rfl | rfl <;>
      rcases neg_one_pow_eq_or ℝ k with hpow | hpow <;> simp [h, hpow, pow_succ]
  exact hcases.resolve_right hnot_bad

/-- If `0 < ‖e‖` and `e` has no greedy alternating chain of length `n + 2`, then there exists a
polynomial `q` of degree at most `n` such that `0 < e x * q.eval x` wherever `|e x| = ‖e‖`. -/
private theorem exists_poly_pos_on_extremal {e : C(Icc a b, ℝ)} (he : 0 < ‖e‖)
    (hno : ¬ IsGreedyAltChain e (n + 1)) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ ∀ x : Icc a b, |e x| = ‖e‖ → 0 < e x * q.eval (x : ℝ) := by
  obtain ⟨m, hm, σ, y, hσ, hy_mono, hy_val, hy_left, hy_mid, hy_right⟩ :=
    exists_maximal_greedyAltChain he hno
  obtain ⟨u, z, hz_mono, huz, hdisj, hxne⟩ :=
    exists_separating_midpoints he hσ hy_mono hy_val hy_mid
  let q : ℝ[X] := C (σ * (-1) ^ m) * ∏ j : Fin m, (X - C (z j))
  have hq : q.natDegree ≤ n := by
    calc q.natDegree ≤ (∏ j : Fin m, (X - C (z j))).natDegree := natDegree_C_mul_le _ _
      _ ≤ ∑ j : Fin m, (X - C (z j)).natDegree := natDegree_prod_le _ _
      _ ≤ m := by simp
      _ ≤ n := hm
  refine ⟨q, hq, fun x hx ↦ ?_⟩
  have hex := eval_eq_of_separating_points hσ hz_mono huz hdisj hy_left hy_mid hy_right hx
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ z j < (x : ℝ)
  have hprod : (∏ j : Fin m, ((x : ℝ) - z j)) =
      (-1 : ℝ) ^ sᶜ.card * ((∏ j ∈ s, ((x : ℝ) - z j)) * ∏ j ∈ sᶜ, (z j - (x : ℝ))) := by
    rw [← Finset.prod_mul_prod_compl s]
    have hcompl : (∏ j ∈ sᶜ, ((x : ℝ) - z j)) = (-1 : ℝ) ^ sᶜ.card * ∏ j ∈ sᶜ, (z j - (x : ℝ)) := by
      have : ∀ j ∈ sᶜ, ((x : ℝ) - z j) = (-1) * (z j - (x : ℝ)) := fun j _ ↦ by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hcompl]; ring
  have hsign : σ * (-1 : ℝ) ^ s.card * (σ * (-1 : ℝ) ^ m * (-1 : ℝ) ^ sᶜ.card) = 1 := by
    have hcard : s.card + sᶜ.card + m = 2 * m := by
      have := Finset.card_add_card_compl s
      simp only [Fintype.card_fin] at this
      omega
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    calc σ * (-1 : ℝ) ^ s.card * (σ * (-1 : ℝ) ^ m * (-1 : ℝ) ^ sᶜ.card)
        = (σ * σ) * (-1 : ℝ) ^ (s.card + sᶜ.card + m) := by rw [pow_add, pow_add]; ring
      _ = 1 * (-1 : ℝ) ^ (2 * m) := by rw [hσσ, hcard]
      _ = 1 := by simp [pow_mul]
  have heval : q.eval (x : ℝ) = σ * (-1) ^ m * ∏ j : Fin m, ((x : ℝ) - z j) := by
    simp [q, eval_prod]
  have hcalc : e x * q.eval (x : ℝ) =
      ‖e‖ * ((∏ j ∈ s, ((x : ℝ) - z j)) * ∏ j ∈ sᶜ, (z j - (x : ℝ))) := by
    rw [hex, heval, hprod]
    calc σ * (-1 : ℝ) ^ s.card * ‖e‖ *
          (σ * (-1 : ℝ) ^ m * ((-1 : ℝ) ^ sᶜ.card *
            ((∏ j ∈ s, ((x : ℝ) - z j)) * ∏ j ∈ sᶜ, (z j - (x : ℝ)))))
        = (σ * (-1 : ℝ) ^ s.card * (σ * (-1 : ℝ) ^ m * (-1 : ℝ) ^ sᶜ.card)) *
            (‖e‖ * ((∏ j ∈ s, ((x : ℝ) - z j)) * ∏ j ∈ sᶜ, (z j - (x : ℝ)))) := by ring
      _ = _ := by rw [hsign, one_mul]
  rw [hcalc]
  refine mul_pos he (mul_pos (Finset.prod_pos fun j hj ↦ ?_) (Finset.prod_pos fun j hj ↦ ?_))
  · exact sub_pos.mpr (Finset.mem_filter.mp hj).2
  · have hle : (x : ℝ) ≤ z j :=
      not_lt.mp fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact sub_pos.mpr (hle.lt_of_ne (hxne x hx j))

/-- On `{x | e x * qC x ≤ c / 2}`, `|e x|` stays strictly below `‖e‖`, where `c > 0` is the
minimum of `e * qC` on `{x | |e x| = ‖e‖}`. -/
private theorem exists_pos_sublevel_bound {e qC : C(Icc a b, ℝ)} (he : 0 < ‖e‖)
    (hpos : ∀ x : Icc a b, |e x| = ‖e‖ → 0 < e x * qC x) :
    ∃ c > 0, ∃ M < ‖e‖, ∀ x : Icc a b, e x * qC x ≤ c / 2 → |e x| ≤ M := by
  let S : Set (Icc a b) := {x | |e x| = ‖e‖}
  have hS_closed : IsClosed S := isClosed_eq (continuous_abs.comp e.continuous) continuous_const
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    exact ((e.norm_lt_iff he).mpr fun x ↦
      (e.norm_coe_le_norm x).lt_of_ne fun hx ↦ hS_empty ⟨x, hx⟩).false
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    hS_closed.isCompact.exists_isMinOn hS_ne (e.continuous.mul qC.continuous).continuousOn
  let c : ℝ := e x₀ * qC x₀
  have hc : 0 < c := hpos x₀ hx₀_mem
  let K : Set (Icc a b) := {x | e x * qC x ≤ c / 2}
  have hK_closed : IsClosed K := isClosed_le (e.continuous.mul qC.continuous) continuous_const
  have hK_lt : ∀ x ∈ K, |e x| < ‖e‖ := fun x hxK ↦
    (e.norm_coe_le_norm x).lt_of_ne fun hxS ↦ by
      have : c ≤ e x * qC x := hx₀_min hxS
      linarith [show e x * qC x ≤ c / 2 from hxK]
  refine ⟨c, hc, ?_⟩
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · exact ⟨0, he, fun x hx ↦ absurd (show x ∈ K from hx) (by simp [hK_empty])⟩
  · obtain ⟨x₁, hx₁_mem, hx₁_max⟩ :=
      hK_closed.isCompact.exists_isMaxOn hK_ne (continuous_abs.comp e.continuous).continuousOn
    exact ⟨|e x₁|, hK_lt x₁ hx₁_mem, fun x hx ↦ hx₁_max hx⟩

/-- Perturbing `p` by a small positive multiple of `q` strictly lowers `‖f - p‖` whenever
`0 < (f - p) * q` on all extremal points of `f - p`. -/
private theorem bestApproxError_lt_of_pos_on_extremal {f : C(Icc a b, ℝ)} {p q : ℝ[X]}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (he : 0 < ‖f - p.toContinuousMapOn (Icc a b)‖)
    (hpos : ∀ x : Icc a b, |f x - p.eval (x : ℝ)| = ‖f - p.toContinuousMapOn (Icc a b)‖ →
      0 < (f x - p.eval (x : ℝ)) * q.eval (x : ℝ)) :
    bestApproxError a b n f < ‖f - p.toContinuousMapOn (Icc a b)‖ := by
  let e : C(Icc a b, ℝ) := f - p.toContinuousMapOn (Icc a b)
  let qC : C(Icc a b, ℝ) := q.toContinuousMapOn (Icc a b)
  obtain ⟨c, hc, M, hM_lt, hM_bound⟩ :=
    exists_pos_sublevel_bound he (qC := qC) fun x hx ↦ by simpa [e, qC] using hpos x hx
  let Q : ℝ := ‖qC‖ + 1
  have hQ_pos : 0 < Q := by positivity
  have hQ_bound : ∀ x : Icc a b, |qC x| ≤ Q := fun x ↦ (qC.norm_coe_le_norm x).trans (by linarith)
  let ε : ℝ := min ((‖e‖ - M) / (2 * Q)) (c / (2 * Q ^ 2))
  have hε_pos : 0 < ε := lt_min (div_pos (sub_pos.mpr hM_lt) (by positivity))
    (div_pos hc (by positivity))
  have hnorm_lt : ‖e - ε • qC‖ < ‖e‖ := ((e - ε • qC).norm_lt_iff he).mpr fun x ↦ by
    by_cases hcx : e x * qC x ≤ c / 2
    · have h1 : ε * Q ≤ (‖e‖ - M) / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ_pos.le).trans_eq (by field_simp)
      have h2 : |e x - ε * qC x| ≤ |e x| + ε * |qC x| := by
        simpa [abs_mul, abs_of_pos hε_pos] using abs_sub (e x) (ε * qC x)
      have h3 : |e x| + ε * |qC x| ≤ M + ε * Q :=
        add_le_add (hM_bound x hcx) (mul_le_mul_of_nonneg_left (hQ_bound x) hε_pos.le)
      have h4 : M + (‖e‖ - M) / 2 < ‖e‖ := by linarith
      simpa [Real.norm_eq_abs] using h2.trans_lt (h3.trans_lt ((add_le_add_right h1 M).trans_lt h4))
    · have hcx' : c / 2 < e x * qC x := not_le.mp hcx
      have hεQ : ε * Q ^ 2 ≤ c / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg Q)).trans_eq (by field_simp)
      have he2 : (e x) ^ 2 ≤ ‖e‖ ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos he]; exact e.norm_coe_le_norm x)
      have hq2 : (qC x) ^ 2 ≤ Q ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_pos hQ_pos]; exact hQ_bound x)
      have hsq : (e x - ε * qC x) ^ 2 < ‖e‖ ^ 2 := by
        have hmul : ε ^ 2 * (qC x) ^ 2 ≤ ε * (c / 2) := by
          calc ε ^ 2 * (qC x) ^ 2 = ε * (ε * (qC x) ^ 2) := by ring
            _ ≤ ε * (ε * Q ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 hε_pos.le) hε_pos.le
            _ ≤ ε * (c / 2) := mul_le_mul_of_nonneg_left hεQ hε_pos.le
        nlinarith [mul_lt_mul_of_pos_left hcx' hε_pos]
      simpa [Real.norm_eq_abs, abs_of_pos he] using sq_lt_sq.mp hsq
  have hdeg : (p + C ε * q).natDegree ≤ n := (natDegree_add_le _ _).trans
    (max_le hp ((natDegree_C_mul_le ε q).trans hq))
  have heq : f - (p + C ε * q).toContinuousMapOn (Icc a b) = e - ε • qC := by
    ext x; simp [e, qC]; ring
  exact (bestApproxError_le_norm_sub f hdeg).trans_lt (by rwa [heq])

/-- Sufficiency half of Chebyshev's alternation theorem: `n + 2` alternating extremal points
of `f - p` force `‖f - p‖ = Eₙ(f)`. -/
private theorem norm_sub_eq_bestApproxError_of_alternating (f : C(Icc a b, ℝ))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (x : Fin (n + 2) → Icc a b) (hx : StrictMono x)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hval : ∀ i, f (x i) - p.eval (x i : ℝ) =
      σ * (-1) ^ (i : ℕ) * ‖f - p.toContinuousMapOn (Icc a b)‖) :
    ‖f - p.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f := by
  refine le_antisymm ?_ (bestApproxError_le_norm_sub f hp)
  rcases eq_or_lt_of_le (norm_nonneg (f - p.toContinuousMapOn (Icc a b))) with h0 | he
  · rw [← h0]; exact bestApproxError_nonneg f
  · have hsign : ∀ i : Fin (n + 1),
        (f (x i.castSucc) - p.eval (x i.castSucc : ℝ)) *
          (f (x i.succ) - p.eval (x i.succ : ℝ)) < 0 := fun i ↦ by
      rw [hval i.castSucc, hval i.succ]
      have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hpow : (-1 : ℝ) ^ (i.castSucc : ℕ) * (-1 : ℝ) ^ (i.succ : ℕ) = -1 := by
        simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
        rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> simp [h]
      have hmul : (σ * (-1) ^ (i.castSucc : ℕ) * ‖f - p.toContinuousMapOn (Icc a b)‖) *
          (σ * (-1) ^ (i.succ : ℕ) * ‖f - p.toContinuousMapOn (Icc a b)‖) =
          -(‖f - p.toContinuousMapOn (Icc a b)‖ ^ 2) := by
        calc _ = (σ * σ) * ((-1 : ℝ) ^ (i.castSucc : ℕ) * (-1 : ℝ) ^ (i.succ : ℕ)) *
              ‖f - p.toContinuousMapOn (Icc a b)‖ ^ 2 := by ring
          _ = _ := by rw [hσσ, hpow]; ring
      rw [hmul]
      exact neg_lt_zero.mpr (sq_pos_of_pos he)
    have habs : ∀ i : Fin (n + 2),
        |f (x i) - p.eval (x i : ℝ)| = ‖f - p.toContinuousMapOn (Icc a b)‖ := fun i ↦ by
      rw [hval i, abs_mul, abs_mul]
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      simp [hσabs, abs_of_pos he]
    calc ‖f - p.toContinuousMapOn (Icc a b)‖
        = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |f (x i) - p.eval (x i : ℝ)|) := by
          simp only [habs]; exact (Finset.inf'_const Finset.univ_nonempty _).symm
      _ ≤ bestApproxError a b n f := inf'_abs_le_bestApproxError f hp x hx hsign

/-- **Chebyshev's alternation theorem.** For `a < b`, a polynomial `p` of degree at most `n` is
a best uniform approximation of `f` on `[a, b]` if and only if there exist `n + 2` strictly
increasing points `x₀ < ⋯ < x_{n+1}` of `[a, b]` and a sign `σ ∈ {1, -1}` such that
`f(xᵢ) - p(xᵢ) = σ (-1)^i ‖f - p‖` for every `i`. -/
theorem norm_sub_eq_bestApproxError_iff (hab : a < b) (f : C(Icc a b, ℝ))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ‖f - p.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f ↔
      ∃ x : Fin (n + 2) → Icc a b, StrictMono x ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ i, f (x i) - p.eval (x i : ℝ) =
          σ * (-1) ^ (i : ℕ) * ‖f - p.toContinuousMapOn (Icc a b)‖ := by
  refine ⟨fun hbest ↦ ?_, fun ⟨x, hx, σ, hσ, hval⟩ ↦
    norm_sub_eq_bestApproxError_of_alternating f hp x hx hσ hval⟩
  let e : C(Icc a b, ℝ) := f - p.toContinuousMapOn (Icc a b)
  rcases eq_or_lt_of_le (norm_nonneg e) with h0 | he
  · have he0 : e = 0 := norm_eq_zero.mp h0.symm
    have hmem : ∀ i : Fin (n + 2), a + (i : ℝ) / (n + 1 : ℝ) * (b - a) ∈ Icc a b := fun i ↦ by
      have hi0 : (0 : ℝ) ≤ (i : ℝ) / (n + 1 : ℝ) := by positivity
      have hi1 : (i : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀
        (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (by positivity)
      exact ⟨by nlinarith [hab.le], by nlinarith [hab.le]⟩
    refine ⟨fun i ↦ ⟨_, hmem i⟩, fun i j hij ↦ ?_, 1, Or.inl rfl, fun i ↦ ?_⟩
    · rw [← Subtype.coe_lt_coe]
      dsimp
      have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
      have hden : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      nlinarith [div_lt_div_of_pos_right hij' hden]
    · have hzero := congrArg (fun g : C(Icc a b, ℝ) ↦ g ⟨_, hmem i⟩) he0
      simpa [e, ← h0] using hzero
  · by_contra hno
    have hno' : ¬ IsGreedyAltChain e (n + 1) := fun ⟨σ, y, hσ, hy_mono, hy_val, _⟩ ↦
      hno ⟨y, hy_mono, σ, hσ, fun i ↦ by simpa [e] using hy_val i⟩
    obtain ⟨q, hq, hpos⟩ := exists_poly_pos_on_extremal he hno'
    exact (bestApproxError_lt_of_pos_on_extremal hp hq he (fun x hx ↦ by
      simpa [e] using hpos x (by simpa [e] using hx))).ne hbest.symm

/-- **Existence and uniqueness of best uniform approximation.** For `a < b`, every natural
number `n`, and every `f ∈ C(Set.Icc a b, ℝ)`, there is a unique real polynomial `p` of degree
at most `n` such that `‖f - p‖ = Eₙ(f)`. -/
theorem existsUnique_bestApprox (hab : a < b) (n : ℕ) (f : C(Icc a b, ℝ)) :
    ∃! p : ℝ[X], p.natDegree ≤ n ∧
      ‖f - p.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f := by
  obtain ⟨p, hp, hpE⟩ := exists_norm_sub_eq_bestApproxError (n := n) f
  refine ⟨p, ⟨hp, hpE⟩, fun q ⟨hq, hqE⟩ ↦ ?_⟩
  let r : ℝ[X] := C (2⁻¹ : ℝ) * (p + q)
  have hr : r.natDegree ≤ n :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le p q).trans (max_le hp hq))
  have hmid : f - r.toContinuousMapOn (Icc a b) =
      (2⁻¹ : ℝ) • ((f - p.toContinuousMapOn (Icc a b)) + (f - q.toContinuousMapOn (Icc a b))) := by
    ext x; simp [r]; ring
  have hrE : ‖f - r.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f := by
    refine le_antisymm ?_ (bestApproxError_le_norm_sub f hr)
    rw [hmid, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (2⁻¹ : ℝ) * ‖(f - p.toContinuousMapOn (Icc a b)) + (f - q.toContinuousMapOn (Icc a b))‖
        ≤ (2⁻¹ : ℝ) * (‖f - p.toContinuousMapOn (Icc a b)‖ + ‖f - q.toContinuousMapOn (Icc a b)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = bestApproxError a b n f := by rw [hpE, hqE]; ring
  obtain ⟨x, hx, σ, hσ, hval⟩ := (norm_sub_eq_bestApproxError_iff hab f hr).mp hrE
  have heval : ∀ i : Fin (n + 2), q.eval (x i : ℝ) = p.eval (x i : ℝ) := fun i ↦ by
    have hp_le : |f (x i) - p.eval (x i : ℝ)| ≤ bestApproxError a b n f := by
      rw [← hpE]; simpa using (f - p.toContinuousMapOn (Icc a b)).norm_coe_le_norm (x i)
    have hq_le : |f (x i) - q.eval (x i : ℝ)| ≤ bestApproxError a b n f := by
      rw [← hqE]; simpa using (f - q.toContinuousMapOn (Icc a b)).norm_coe_le_norm (x i)
    have havg : f (x i) - r.eval (x i : ℝ) = σ * (-1) ^ (i : ℕ) * bestApproxError a b n f := by
      rw [hval i, hrE]
    have hr_eval : r.eval (x i : ℝ) = (p.eval (x i : ℝ) + q.eval (x i : ℝ)) / 2 := by
      simp [r]; ring
    rw [hr_eval] at havg
    rcases abs_le.mp hp_le with ⟨hp1, hp2⟩
    rcases abs_le.mp hq_le with ⟨hq1, hq2⟩
    rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ (i : ℕ) with hpow | hpow <;>
      simp [hpow] at havg <;> linarith
  exact eq_of_natDegree_lt_card_of_eval_eq q p (Subtype.val_injective.comp hx.injective) heval
    (by simp only [Fintype.card_fin]; omega)

end TauCeti
