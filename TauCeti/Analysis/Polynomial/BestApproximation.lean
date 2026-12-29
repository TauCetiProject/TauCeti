/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Analysis.Approximation.HaarSpace.Basic
public import TauCeti.Analysis.Normed.Module.FiniteDimension.InfDist
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Analysis.Approximation.HaarSpace.Alternation
import TauCeti.Analysis.Approximation.HaarSpace.Uniqueness
import TauCeti.Order.Interval.Finite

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
also holds. All three are the special case of the corresponding results for a Haar space
(`TauCeti.inf'_abs_le_infDist_of_isHaarSpace`, `TauCeti.norm_sub_eq_infDist_iff_equioscillates`,
`TauCeti.IsHaarSpace.existsUnique_norm_sub_eq_infDist`): `TauCeti.polyDegLE a b n` is the Haar
space `TauCeti.polyRestrict (Set.Icc a b) (n + 1)` of dimension `n + 1`
(`TauCeti.polyDegLE_eq_polyRestrict`, `TauCeti.isHaarSpace_polyDegLE`).

## Main declarations

* `TauCeti.polyDegLE`: the polynomials of degree at most `n` in `C(Set.Icc a b, ℝ)`.
* `TauCeti.bestApproxError`: the error `Eₙ(f)` of best uniform approximation.
* `TauCeti.le_bestApproxError_iff`, `TauCeti.bestApproxError_lt_iff`: `Eₙ(f)` as an infimum of
  the errors `‖f - p‖` over the polynomials `p` of degree at most `n`.
* `TauCeti.bestApproxError_eq_zero_of_le`: `Eₙ(f) = 0` when `b ≤ a`.
* `TauCeti.exists_norm_sub_eq_bestApproxError`: a polynomial of best approximation exists.
* `ContinuousOn.exists_forall_abs_sub_eval_le_bestApproxError`: the same for a function continuous
  on `[a, b]`, with the bound at every point.
* `TauCeti.isHaarSpace_polyDegLE`: the polynomials of degree at most `n` form a Haar space of
  dimension `n + 1`.
* `TauCeti.inf'_abs_le_bestApproxError`: de la Vallée-Poussin's lower bound.
* `TauCeti.norm_sub_eq_bestApproxError_iff`: Chebyshev's alternation theorem.
* `TauCeti.existsUnique_bestApprox`: existence and uniqueness of best uniform approximation.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes (2011): Theorem 3.5.1 (Section 3.5)
  for de la Vallée-Poussin's bound and Chebyshev's alternation theorem, Theorem 3.5.4 for
  uniqueness, and Theorem 5.2.3 for existence from a finite-dimensional subspace.
* E. W. Cheney, *Introduction to Approximation Theory*, McGraw–Hill, 1966, Chapter 3, §4.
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

/-- If `b ≤ a`, then `[a, b]` has at most one point and `Eₙ(f) = 0` for every `f`. -/
@[simp]
theorem bestApproxError_eq_zero_of_le (hba : b ≤ a) (f : C(Icc a b, ℝ)) :
    bestApproxError a b n f = 0 := by
  have := (subsingleton_Icc_of_ge hba).coe_sort
  obtain ⟨c, hc⟩ :=
    Function.isConst_iff_exists_forall_eq.mp (Function.IsConst.of_subsingleton_domain ⇑f)
  have hp : (C c).toContinuousMapOn (Icc a b) = f := by ext x; simp [hc x]
  rw [← hp, bestApproxError_toContinuousMapOn (by simp)]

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

/-- A function continuous on `[a, b]` is within `Eₙ(f)` of some polynomial of degree at most `n`,
at every point of `[a, b]`. -/
theorem _root_.ContinuousOn.exists_forall_abs_sub_eval_le_bestApproxError {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ y ∈ Icc a b,
      |f y - p.eval y| ≤ bestApproxError a b n ⟨(Icc a b).domRestrict f, hf.domRestrict⟩ := by
  let F : C(Icc a b, ℝ) := ⟨(Icc a b).domRestrict f, hf.domRestrict⟩
  obtain ⟨p, hp, hbest⟩ := exists_norm_sub_eq_bestApproxError (n := n) F
  refine ⟨p, hp, fun y hy ↦ ?_⟩
  rw [← hbest]
  simpa [F] using (F - p.toContinuousMapOn _).norm_coe_le_norm ⟨y, hy⟩

/-- The polynomials of degree at most `n` on `[a, b]` are the polynomials of degree less than
`n + 1` restricted to `[a, b]`. -/
theorem polyDegLE_eq_polyRestrict : polyDegLE a b n = polyRestrict (Icc a b) (n + 1) := by
  rw [polyDegLE, polyRestrict_def, ← degreeLT_succ_eq_degreeLE]

/-- The polynomials of degree at most `n` on `[a, b]` form a Haar space of dimension `n + 1`. -/
theorem isHaarSpace_polyDegLE : IsHaarSpace (polyDegLE a b n) (n + 1) := by
  rw [polyDegLE_eq_polyRestrict]
  exact isHaarSpace_polyRestrict_self _ _

/-- **de la Vallée-Poussin's lower bound.** Let `p` have degree at most `n`, and let
`x₀ < x₁ < ⋯ < x_{n+1}` be points of `[a, b]` at which the values `f(xᵢ) - p(xᵢ)` alternate
strictly in sign. Then the least of the `|f(xᵢ) - p(xᵢ)|` is at most `Eₙ(f)`. -/
theorem inf'_abs_le_bestApproxError (f : C(Icc a b, ℝ)) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) (x : Fin (n + 2) → Icc a b) (hx : StrictMono x)
    (hsign : ∀ i : Fin (n + 1),
      (f (x i.castSucc) - p.eval (x i.castSucc : ℝ)) * (f (x i.succ) - p.eval (x i.succ : ℝ)) < 0) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |f (x i) - p.eval (x i : ℝ)|) ≤
      bestApproxError a b n f := by
  rw [bestApproxError_def]
  simpa using inf'_abs_le_infDist_of_isHaarSpace _ isHaarSpace_polyDegLE f
    (toContinuousMapOn_mem_polyDegLE hp) x hx (by simpa using hsign)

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
  rw [bestApproxError_def, norm_sub_eq_infDist_iff_equioscillates hab _ isHaarSpace_polyDegLE f
    (toContinuousMapOn_mem_polyDegLE hp), equioscillates_iff]
  simp

/-- Let `p` have degree at most `n`. If `|f - p| ≤ E` on `[a, b]` and `f - p` takes the values
`±E` with alternating signs at `n + 2` strictly increasing points, then `‖f - p‖ = E` and
`Eₙ(f) = E`. -/
theorem norm_sub_eq_and_bestApproxError_eq_of_alternating {f : C(Icc a b, ℝ)} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {E : ℝ} (hE : ∀ t : Icc a b, |f t - p.eval (t : ℝ)| ≤ E)
    {x : Fin (n + 2) → Icc a b} (hx : StrictMono x) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (halt : ∀ i, f (x i) - p.eval (x i : ℝ) = σ * (-1) ^ (i : ℕ) * E) :
    ‖f - p.toContinuousMapOn (Icc a b)‖ = E ∧ bestApproxError a b n f = E := by
  obtain ⟨hnorm, heq⟩ := norm_eq_and_equioscillates_of_forall_abs_le
    (g := f - p.toContinuousMapOn (Icc a b)) hE hx hσ halt
  rw [bestApproxError_def]
  exact ⟨hnorm, (norm_sub_eq_infDist_of_equioscillates isHaarSpace_polyDegLE
    (toContinuousMapOn_mem_polyDegLE hp) heq).symm.trans hnorm⟩

/-- If `f` attains its minimum at `s` and its maximum at `t`, the constant halfway between
these values attains the best uniform error `E₀(f) = (f t - f s) / 2`
(Sun, *Elementary Approximation Theory*, Corollary 3.5.3). -/
theorem norm_sub_C_and_bestApproxError_zero_of_min_max {f : C(Icc a b, ℝ)} {s t : Icc a b}
    (hs : ∀ u, f s ≤ f u) (ht : ∀ u, f u ≤ f t) :
    ‖f - (C ((f t + f s) / 2)).toContinuousMapOn (Icc a b)‖ = (f t - f s) / 2 ∧
    bestApproxError a b 0 f = (f t - f s) / 2 := by
  have hlo : (f t - f s) / 2 ≤ bestApproxError a b 0 f := by
    refine le_bestApproxError_iff.mpr fun p hp ↦ ?_
    rw [eq_C_of_natDegree_le_zero hp, div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
    simpa [Real.dist_eq, sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr (hs t))] using
      (f - (C (p.coeff 0)).toContinuousMapOn (Icc a b)).dist_le_two_norm t s
  have hhi : ‖f - (C ((f t + f s) / 2)).toContinuousMapOn (Icc a b)‖ ≤ (f t - f s) / 2 := by
    refine (ContinuousMap.norm_le _ (div_nonneg (sub_nonneg.mpr (hs t)) (by norm_num))).mpr
      fun u ↦ ?_
    simp only [sub_apply, toContinuousMapOn_apply, toContinuousMap_apply, eval_C,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs u, ht u]
  have hbest := bestApproxError_le_norm_sub (n := 0) f (p := C ((f t + f s) / 2)) (by simp)
  exact ⟨hhi.antisymm (hlo.trans hbest), (hbest.trans hhi).antisymm hlo⟩

/-- **Existence and uniqueness of best uniform approximation.** For `a < b`, every natural
number `n`, and every `f ∈ C(Set.Icc a b, ℝ)`, there is a unique real polynomial `p` of degree
at most `n` such that `‖f - p‖ = Eₙ(f)`. -/
theorem existsUnique_bestApprox (hab : a < b) (n : ℕ) (f : C(Icc a b, ℝ)) :
    ∃! p : ℝ[X], p.natDegree ≤ n ∧
      ‖f - p.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f := by
  obtain ⟨p, hp, hpE⟩ := exists_norm_sub_eq_bestApproxError (n := n) f
  refine ⟨p, ⟨hp, hpE⟩, fun q ⟨hq, hqE⟩ ↦ ?_⟩
  -- The restrictions of `p` and `q` to `[a, b]` coincide, and `[a, b]` is infinite.
  obtain ⟨_, hx⟩ := Set.exists_strictMono_fin_Icc hab (n + 1)
  have hV : IsHaarSpace (polyDegLE a b n) (n + 1) := isHaarSpace_polyDegLE
  have hpq := (hV.existsUnique_norm_sub_eq_infDist (hV.finrank_eq hx.injective).ge f).unique
    (y₁ := ⟨_, toContinuousMapOn_mem_polyDegLE hq⟩) (y₂ := ⟨_, toContinuousMapOn_mem_polyDegLE hp⟩)
    hqE hpE
  refine eq_of_infinite_eval_eq q p ((Icc_infinite hab).mono fun t ht ↦ ?_)
  simpa using congrArg (fun g : polyDegLE a b n ↦ (g : C(Icc a b, ℝ)) ⟨t, ht⟩) hpq

end TauCeti
