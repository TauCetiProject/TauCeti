/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Normed.Module.FiniteDimension.InfDist
import TauCeti.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Polynomial.BestApproximation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.Polynomial.DegreeLT
import TauCeti.Analysis.Approximation.BestUniformApproximation

/-!
# Best uniform approximation by complex polynomials

The restrictions of the complex polynomials of degree at most `n` to a real interval `[a, b]` form
the finite-dimensional subspace `TauCeti.complexPolyDegLE a b n` of `C([a, b], ℂ)`. Every continuous
complex function on `[a, b]` therefore has a best uniform approximation from this subspace. When
`a < b` the best approximation is unique: a nonzero complex polynomial of degree at most `n` has at
most `n` roots, so two distinct best approximations would make the error of their average attain
its maximum modulus at most `n` times, and interpolating the error at those points would then
strictly decrease the uniform error.

## Main declarations

* `TauCeti.complexPolyRestrict`: evaluation of a complex polynomial on `[a, b]`, as a continuous
  function.
* `TauCeti.complexPolyDegLE`: the complex polynomials of degree at most `n`, as a subspace of
  `C([a, b], ℂ)`.
* `TauCeti.exists_norm_sub_eq_infDist_complexPolyDegLE`: a best uniform approximation exists.
* `TauCeti.existsUnique_bestApprox_complexPoly`: for `a < b`, the best approximation is unique.
* `TauCeti.exists_real_bestApprox_complexPoly`: for `a < b`, the best complex approximation of a
  real function is its real best approximation.
* `TauCeti.norm_sub_complexPolyRestrict_C_of_eq_exp`,
  `TauCeti.infDist_complexPolyDegLE_zero_of_eq_exp`: the best constant approximation of
  `exp (i π x)` on `[-1, 1]` is zero, with error one.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorem 10.1.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 3,
  Theorem 4.2, p. 72, uniqueness for complex Haar systems.
-/

public section

noncomputable section

open Complex Metric Polynomial Set
open scoped ComplexConjugate

namespace TauCeti

variable {a b : ℝ}

/-- Evaluation of a complex polynomial on the real interval `[a, b]`, as a continuous function:
the `ℂ`-algebra map sending `p : ℂ[X]` to `x ↦ p(x)` in `C([a, b], ℂ)`. The endpoints `a` and `b`
are real; Mathlib's `Polynomial.toContinuousMapOn` only restricts to subsets of the coefficient
ring. -/
def complexPolyRestrict (a b : ℝ) : ℂ[X] →ₐ[ℂ] C(Icc a b, ℂ) :=
  aeval ⟨fun x ↦ ((x : ℝ) : ℂ), continuous_ofReal.comp continuous_subtypeVal⟩

/-- The restriction of a complex polynomial evaluates it at the corresponding real point. -/
@[simp]
theorem complexPolyRestrict_apply (p : ℂ[X]) (x : Icc a b) :
    complexPolyRestrict a b p x = p.eval ((x : ℝ) : ℂ) :=
  aeval_continuousMap_apply p _ x

/-- The complex subspace of `C([a, b], ℂ)` consisting of the restrictions to the real interval
`[a, b]` of complex polynomials of degree at most `n`. The degree is `natDegree`, so the zero
polynomial belongs to it for every `n`, and `n = 0` gives the constant functions. -/
def complexPolyDegLE (a b : ℝ) (n : ℕ) : Submodule ℂ C(Icc a b, ℂ) :=
  (degreeLE ℂ n).map (complexPolyRestrict a b).toLinearMap

/-- For real endpoints `a` and `b`, `complexPolyDegLE a b n` is the image of the complex
polynomials of degree at most `n` under restriction to `[a, b]`. -/
theorem complexPolyDegLE_def (a b : ℝ) (n : ℕ) :
    complexPolyDegLE a b n = (degreeLE ℂ n).map (complexPolyRestrict a b).toLinearMap :=
  (rfl)

/-- Membership in `complexPolyDegLE a b n` means being the restriction of a complex polynomial of
degree at most `n`. -/
@[simp]
theorem mem_complexPolyDegLE {n : ℕ} {g : C(Icc a b, ℂ)} :
    g ∈ complexPolyDegLE a b n ↔
      ∃ p : ℂ[X], p.natDegree ≤ n ∧ complexPolyRestrict a b p = g := by
  simp [complexPolyDegLE, mem_degreeLE, natDegree_le_iff_degree_le]

/-- If `p` has degree at most `n`, its restriction to `[a, b]` lies in `complexPolyDegLE a b n`. -/
theorem complexPolyRestrict_mem_complexPolyDegLE {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    complexPolyRestrict a b p ∈ complexPolyDegLE a b n :=
  mem_complexPolyDegLE.mpr ⟨p, hp, rfl⟩

/-- The subspaces `complexPolyDegLE a b n` increase with the degree bound `n`. -/
theorem complexPolyDegLE_monotone (a b : ℝ) : Monotone (complexPolyDegLE a b) := fun _ _ hmn ↦
  Submodule.map_mono (degreeLE_mono (R := ℂ) (WithBot.coe_le_coe.mpr hmn))

/-- The complex polynomials of degree at most `n` form a finite-dimensional subspace of
`C([a, b], ℂ)`. -/
instance (a b : ℝ) (n : ℕ) : FiniteDimensional ℂ (complexPolyDegLE a b n) := by
  have : Module.Finite ℂ (degreeLE ℂ n) := by
    rw [← degreeLT_succ_eq_degreeLE]
    infer_instance
  exact Module.Finite.map _ _

/-- For any real `a` and `b` and any natural number `n`, every continuous complex function `f` on
`[a, b]` has a best uniform approximation by a complex polynomial of degree at most `n`: the
uniform error equals the distance from `f` to `complexPolyDegLE a b n`. -/
theorem exists_norm_sub_eq_infDist_complexPolyDegLE {n : ℕ} (f : C(Icc a b, ℂ)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧
      ‖f - complexPolyRestrict a b p‖ = infDist f (complexPolyDegLE a b n) := by
  obtain ⟨g, hg, hfg⟩ := (complexPolyDegLE a b n).exists_infDist_eq_dist_of_finiteDimensional f
  obtain ⟨p, hp, rfl⟩ := mem_complexPolyDegLE.mp hg
  exact ⟨p, hp, by rw [hfg, dist_eq_norm]⟩

/-- If a best approximation `r` has error of modulus `E > 0` at most `n` points of `[a, b]`, then
interpolating the error at those points produces a direction that strictly decreases the error. -/
private theorem not_best_of_card_extreme_le {n : ℕ} {f r : C(Icc a b, ℂ)} {E : ℝ}
    (hE : ‖f - r‖ = E) (hEpos : 0 < E) (M : Finset (Icc a b))
    (hM : ∀ x, ‖(f - r) x‖ = E ↔ x ∈ M) (hcard : M.card ≤ n)
    (hr : r ∈ complexPolyDegLE a b n) :
    infDist f (complexPolyDegLE a b n) < E := by
  let sPoly : ℂ[X] :=
    Lagrange.interpolate M (fun x : Icc a b ↦ ((x : ℝ) : ℂ)) (fun x ↦ (f - r) x)
  have hinj : Set.InjOn (fun x : Icc a b ↦ ((x : ℝ) : ℂ)) M :=
    ofReal_injective.comp_injOn Subtype.val_injective.injOn
  have hdeg : sPoly.natDegree ≤ n := by
    rcases eq_or_ne sPoly 0 with hs0 | hs0
    · simp [hs0]
    · have hlt : sPoly.degree < M.card :=
        Lagrange.degree_interpolate_lt (s := M)
          (v := fun x : Icc a b ↦ ((x : ℝ) : ℂ)) (r := fun x ↦ (f - r) x) hinj
      have : sPoly.natDegree < M.card := (natDegree_lt_iff_degree_lt hs0).2 hlt
      exact Nat.le_of_lt_succ (Nat.lt_succ_of_lt (this.trans_le hcard))
  let s : C(Icc a b, ℂ) := complexPolyRestrict a b sPoly
  have hs_eval : ∀ x ∈ M, s x = (f - r) x := by
    intro x hx
    simp only [s, complexPolyRestrict_apply, sPoly]
    exact Lagrange.eval_interpolate_at_node _ hinj hx
  have hpos : ∀ x, ‖(f - r) x‖ = E → 0 < (conj ((f - r) x) * s x).re := by
    intro x hx
    rw [hs_eval x ((hM x).1 hx), ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hx]
    exact_mod_cast sq_pos_of_pos hEpos
  have hpos' : ∀ x, ‖(f - r) x‖ = ‖f - r‖ → 0 < inner ℝ ((f - r) x) (s x) := by
    intro x hx
    rw [Complex.inner, mul_comm]
    exact hpos x (hx.trans hE)
  obtain ⟨t, _ht, hlt⟩ := exists_pos_norm_sub_smul_lt_norm_of_inner_pos (f - r) s
    (norm_pos_iff.1 (hE ▸ hEpos)) hpos'
  rw [hE] at hlt
  have hmem : r + (t : ℂ) • s ∈ complexPolyDegLE a b n :=
    (complexPolyDegLE a b n).add_mem hr
      ((complexPolyDegLE a b n).smul_mem (t : ℂ) (complexPolyRestrict_mem_complexPolyDegLE hdeg))
  have hnorm : ‖f - (r + (t : ℂ) • s)‖ < E := by
    have : f - (r + (t : ℂ) • s) = f - r - t • s := by
      ext x
      simp [sub_apply, add_apply, smul_apply, real_smul]
      ring
    rwa [this]
  exact (infDist_le_dist_of_mem hmem).trans_lt (by rwa [dist_eq_norm])

/-- The error of the average of two equally good approximations is at most their common error. -/
private theorem norm_sub_average_le {f g h : C(Icc a b, ℂ)} {E : ℝ}
    (hg : ‖f - g‖ = E) (hh : ‖f - h‖ = E) :
    ‖f - (2 : ℂ)⁻¹ • (g + h)‖ ≤ E := by
  have havg : f - (2 : ℂ)⁻¹ • (g + h) = (2 : ℂ)⁻¹ • ((f - g) + (f - h)) := by
    module
  rw [havg, norm_smul]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by simp [norm_inv]
  rw [hhalf]
  have := (norm_add_le (f - g) (f - h)).trans_eq (by rw [hg, hh])
  linarith

/-- If two restrictions of degree `≤ n` both attain distance `E` from `f`, they agree at every
extreme point of the error of their average. -/
private theorem restrict_eq_on_extreme_average {f : C(Icc a b, ℂ)} {p q : ℂ[X]} {E : ℝ}
    (hpE : ‖f - complexPolyRestrict a b p‖ = E) (hqE : ‖f - complexPolyRestrict a b q‖ = E)
    {x : Icc a b}
    (hx : ‖(f - (2 : ℂ)⁻¹ • (complexPolyRestrict a b p + complexPolyRestrict a b q)) x‖ = E) :
    complexPolyRestrict a b p x = complexPolyRestrict a b q x := by
  set rP := complexPolyRestrict a b p
  set rQ := complexPolyRestrict a b q
  set r := (2 : ℂ)⁻¹ • (rP + rQ)
  have h1 : ‖(f - rP) x‖ ≤ E := hpE ▸ (f - rP).norm_coe_le_norm x
  have h2 : ‖(f - rQ) x‖ ≤ E := hqE ▸ (f - rQ).norm_coe_le_norm x
  have hmid : (f - r) x = ((f - rP) x + (f - rQ) x) / 2 := by
    simp only [r, sub_apply, smul_apply, add_apply, smul_eq_mul]
    ring
  have hsame : (f - rP) x = (f - rQ) x := by
    by_contra hne
    have hlt := norm_combo_lt_of_ne h1 h2 hne
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 2 : ℝ) • (f - rP) x + (1 / 2 : ℝ) • (f - rQ) x =
        ((f - rP) x + (f - rQ) x) / 2 := by
      simp only [Complex.real_smul]
      push_cast
      ring
    rw [heq, ← hmid, hx] at hlt
    exact lt_irrefl E hlt
  exact sub_right_inj.1 hsame

/-- If two distinct polynomials of degree at most `n` induce best approximations, the extreme set
of the average error is finite of cardinality at most `n`. -/
private theorem finite_extreme_average_of_ne {n : ℕ} {f : C(Icc a b, ℂ)} {p q : ℂ[X]} {E : ℝ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hpq : p ≠ q)
    (hpE : ‖f - complexPolyRestrict a b p‖ = E) (hqE : ‖f - complexPolyRestrict a b q‖ = E) :
    Set.Finite {x : Icc a b |
        ‖(f - (2 : ℂ)⁻¹ • (complexPolyRestrict a b p + complexPolyRestrict a b q)) x‖ = E} ∧
      Set.ncard ({x : Icc a b |
        ‖(f - (2 : ℂ)⁻¹ • (complexPolyRestrict a b p + complexPolyRestrict a b q)) x‖
          = E}) ≤ n := by
  classical
  set r := (2 : ℂ)⁻¹ • (complexPolyRestrict a b p + complexPolyRestrict a b q)
  have hpq0 : p - q ≠ 0 := sub_ne_zero.2 hpq
  have hinj : Function.Injective fun x : Icc a b ↦ ((x : ℝ) : ℂ) :=
    ofReal_injective.comp Subtype.val_injective
  have hroot : ∀ x : Icc a b, ‖(f - r) x‖ = E → (p - q).IsRoot ((x : ℝ) : ℂ) := by
    intro x hx
    have := restrict_eq_on_extreme_average hpE hqE hx
    simpa [IsRoot, complexPolyRestrict_apply, sub_eq_zero] using this
  have hfin : ({x : Icc a b | ‖(f - r) x‖ = E} : Set _).Finite :=
    ((p - q).roots.toFinset.finite_toSet.preimage hinj.injOn).subset fun x hx ↦ by
      simpa [mem_roots hpq0] using hroot x hx
  refine ⟨hfin, ?_⟩
  have himage : hfin.toFinset.image (fun x : Icc a b ↦ ((x : ℝ) : ℂ)) ⊆ (p - q).roots.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    simpa [mem_roots hpq0] using hroot x (hfin.mem_toFinset.1 hx)
  have hle : hfin.toFinset.card ≤ (p - q).roots.toFinset.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card himage
  have hroots : (p - q).roots.toFinset.card ≤ (p - q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  have : hfin.toFinset.card ≤ n :=
    hle.trans (hroots.trans ((natDegree_sub_le p q).trans (max_le hp hq)))
  rwa [Set.ncard_eq_toFinset_card _ hfin]

/-- **Existence and uniqueness of best uniform approximation by complex polynomials.** Let
`a < b` be real endpoints and `n` a natural number. Every continuous complex function `f` on
`[a, b]` has a unique complex polynomial `p` of degree at most `n` whose restriction to `[a, b]`
is at uniform distance `Metric.infDist f (complexPolyDegLE a b n)` from `f`. The hypothesis
`a < b` ensures that a polynomial is determined by its values on the interval. -/
theorem existsUnique_bestApprox_complexPoly (hab : a < b) (n : ℕ) (f : C(Icc a b, ℂ)) :
    ∃! p : ℂ[X], p.natDegree ≤ n ∧
      ‖f - complexPolyRestrict a b p‖ = infDist f (complexPolyDegLE a b n) := by
  classical
  obtain ⟨p, hp, hpE⟩ := exists_norm_sub_eq_infDist_complexPolyDegLE (n := n) f
  refine ⟨p, ⟨hp, hpE⟩, fun q ⟨hq, hqE⟩ ↦ ?_⟩
  set E := infDist f (complexPolyDegLE a b n)
  set rP := complexPolyRestrict a b p
  set rQ := complexPolyRestrict a b q
  set r := (2 : ℂ)⁻¹ • (rP + rQ)
  have hr : r ∈ complexPolyDegLE a b n :=
    (complexPolyDegLE a b n).smul_mem _
      ((complexPolyDegLE a b n).add_mem
        (complexPolyRestrict_mem_complexPolyDegLE hp) (complexPolyRestrict_mem_complexPolyDegLE hq))
  have hfu : ‖f - r‖ = E :=
    le_antisymm (norm_sub_average_le hpE hqE)
      ((infDist_le_dist_of_mem hr).trans_eq (dist_eq_norm f r))
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  -- Distinct polynomials of degree at most `n` agree at most at `n` points, so the extreme set of
  -- the midpoint has cardinality at most `n`. The interpolant of the error then improves it.
  obtain ⟨hfin, hcardn⟩ := finite_extreme_average_of_ne hp hq hpq hpE hqE
  have hcard : hfin.toFinset.card ≤ n := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin]
  have hEpos : 0 < E := by
    refine lt_of_le_of_ne infDist_nonneg fun hE0 ↦ hpq ?_
    have hrPeq : rP = f :=
      (sub_eq_zero.1 (norm_eq_zero.1 (hpE.trans hE0.symm))).symm
    have hrQeq : rQ = f :=
      (sub_eq_zero.1 (norm_eq_zero.1 (hqE.trans hE0.symm))).symm
    refine eq_of_infinite_eval_eq p q (((Icc_infinite hab).image ofReal_injective.injOn).mono ?_)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa [rP, rQ] using congrArg (fun g : C(Icc a b, ℂ) ↦ g ⟨x, hx⟩) (hrPeq.trans hrQeq.symm)
  have hM : ∀ x, ‖(f - r) x‖ = E ↔ x ∈ hfin.toFinset := fun x ↦ hfin.mem_toFinset.symm
  have hbest : infDist f (complexPolyDegLE a b n) < E :=
    not_best_of_card_extreme_le hfu hEpos hfin.toFinset hM hcard hr
  exact (lt_irrefl E hbest).elim

/-- On the real interval `[a, b]`, conjugating the coefficients of a complex polynomial `p`
conjugates the value of `p` at every point `x` of the interval. -/
@[simp]
theorem complexPolyRestrict_map_conj (p : ℂ[X]) (x : Icc a b) :
    complexPolyRestrict a b (p.map (starRingEnd ℂ)) x =
      conj (complexPolyRestrict a b p x) := by
  simp only [complexPolyRestrict_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eval_monomial]

private theorem complexPolyRestrict_map_ofReal (q : ℝ[X]) (x : Icc a b) :
    complexPolyRestrict a b (q.map Complex.ofRealHom) x =
      ((q.toContinuousMapOn (Icc a b) x : ℝ) : ℂ) := by
  rw [complexPolyRestrict_apply, toContinuousMapOn_apply, toContinuousMap_apply]
  exact eval_map_apply Complex.ofRealHom (x : ℝ)

/-- Two continuous functions with the same pointwise norms have the same uniform norm. -/
private theorem norm_eq_norm_of_forall {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {u : C(Icc a b, F)} {v : C(Icc a b, G)} (h : ∀ x, ‖u x‖ = ‖v x‖) : ‖u‖ = ‖v‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
      (h x).trans_le (ContinuousMap.norm_coe_le_norm _ x)
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦
      (h x).symm.trans_le (ContinuousMap.norm_coe_le_norm _ x)

private theorem norm_real_complex_eq {f : C(Icc a b, ℝ)} {fc : C(Icc a b, ℂ)}
    (hf : ∀ x : Icc a b, fc x = (f x : ℂ)) (q : ℝ[X]) :
    ‖fc - complexPolyRestrict a b (q.map Complex.ofRealHom)‖ =
      ‖f - q.toContinuousMapOn (Icc a b)‖ := by
  have h (x : Icc a b) :
      ‖(fc - complexPolyRestrict a b (q.map Complex.ofRealHom)) x‖ =
        ‖(f - q.toContinuousMapOn (Icc a b)) x‖ := by
    rw [sub_apply, sub_apply, hf, complexPolyRestrict_map_ofReal, ← Complex.ofReal_sub,
      Complex.norm_real]
  exact norm_eq_norm_of_forall h

/-- **Real functions have real best complex approximations.** Let `a < b`, let `n` be a natural
number, and let `f` be a continuous real function on `[a, b]`, viewed as the continuous complex
function `fc`. There is a real polynomial `q` of degree at most `n` such that its complexification
is the unique best uniform approximation of `fc` by complex polynomials of degree at most `n`, and
`q` itself is a best uniform approximation of `f` by real polynomials of degree at most `n`. -/
theorem exists_real_bestApprox_complexPoly (hab : a < b) (n : ℕ)
    {f : C(Icc a b, ℝ)} {fc : C(Icc a b, ℂ)} (hf : ∀ x : Icc a b, fc x = (f x : ℂ)) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧
      (∀ p : ℂ[X],
        (p.natDegree ≤ n ∧
          ‖fc - complexPolyRestrict a b p‖ = infDist fc (complexPolyDegLE a b n)) ↔
          p = q.map Complex.ofRealHom) ∧
      ‖f - q.toContinuousMapOn (Icc a b)‖ = bestApproxError a b n f := by
  obtain ⟨p, ⟨hp, hpE⟩, huniq⟩ := existsUnique_bestApprox_complexPoly hab n fc
  have hconj (x : Icc a b) :
      ‖(fc - complexPolyRestrict a b (p.map (starRingEnd ℂ))) x‖ =
        ‖(fc - complexPolyRestrict a b p) x‖ := by
    rw [sub_apply, sub_apply, complexPolyRestrict_map_conj, hf]
    have : (f x : ℂ) - conj (complexPolyRestrict a b p x) =
        conj ((f x : ℂ) - complexPolyRestrict a b p x) := by
      rw [map_sub, Complex.conj_ofReal]
    rw [this, Complex.norm_conj]
  have hnorm : ‖fc - complexPolyRestrict a b (p.map (starRingEnd ℂ))‖ =
      ‖fc - complexPolyRestrict a b p‖ := by
    exact norm_eq_norm_of_forall hconj
  have hpconj : p.map (starRingEnd ℂ) = p :=
    huniq _ ⟨natDegree_map_le.trans hp, hnorm.trans hpE⟩
  have hlift : p ∈ Polynomial.lifts Complex.ofRealHom := by
    rw [lifts_iff_coeff_lifts]
    intro k
    have hk : conj (p.coeff k) = p.coeff k := by
      rw [show conj (p.coeff k) = (starRingEnd ℂ) (p.coeff k) from rfl, ← coeff_map, hpconj]
    obtain ⟨z, hz⟩ := Complex.conj_eq_iff_real.1 hk
    exact ⟨z, hz.symm⟩
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 hlift
  have hq : q.natDegree ≤ n := by
    rwa [natDegree_map Complex.ofRealHom] at hp
  refine ⟨q, hq, fun r ↦ ⟨huniq r, ?_⟩, ?_⟩
  · rintro rfl
    exact ⟨hp, hpE⟩
  · apply le_antisymm
    · rw [le_bestApproxError_iff]
      intro r hr
      rw [← norm_real_complex_eq hf, ← norm_real_complex_eq hf, hpE]
      exact (infDist_le_dist_of_mem
        (complexPolyRestrict_mem_complexPolyDegLE (a := a) (b := b)
          (natDegree_map_le.trans hr))).trans_eq (dist_eq_norm _ _)
    · exact bestApproxError_le_norm_sub f hq

/-- For `f(x) = exp (i π x)` on `[-1, 1]` and every complex constant `c`, the uniform error
`‖f - c‖` is `1 + ‖c‖`, because `f` takes the value on the unit circle opposite to `c`. -/
theorem norm_sub_complexPolyRestrict_C_of_eq_exp {f : C(Icc (-1 : ℝ) 1, ℂ)}
    (hf : ∀ x : Icc (-1 : ℝ) 1, f x = Complex.exp ((Real.pi : ℂ) * ((x : ℝ) : ℂ) * Complex.I))
    (c : ℂ) : ‖f - complexPolyRestrict (-1) 1 (C c)‖ = 1 + ‖c‖ := by
  have hunit (x : Icc (-1 : ℝ) 1) : ‖f x‖ = 1 := by
    rw [hf, ← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    rw [sub_apply, complexPolyRestrict_apply, eval_C]
    simpa only [hunit] using norm_sub_le (f x) c
  · -- At `arg (-c) / π`, the function takes a value opposite to `c`.
    have hpi : 0 < Real.pi := Real.pi_pos
    let x : Icc (-1 : ℝ) 1 := ⟨(-c).arg / Real.pi,
      (le_div_iff₀ hpi).2 (by linarith [Complex.neg_pi_lt_arg (-c)]),
      (div_le_iff₀ hpi).2 (by linarith [Complex.arg_le_pi (-c)])⟩
    have hfx : (‖c‖ : ℂ) * f x = -c := by
      rw [hf]
      have hx : (x : ℝ) = (-c).arg / Real.pi := rfl -- the first component of the chosen point
      have hmul : (Real.pi : ℂ) * (((-c).arg / Real.pi : ℝ) : ℂ) = ((-c).arg : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hpi.ne']
      rw [hx, hmul, ← norm_neg c]
      exact Complex.norm_mul_exp_arg_mul_I (-c)
    have hnorm : ‖f x - c‖ = 1 + ‖c‖ := by
      have heq : (‖c‖ : ℂ) * (f x - c) = -((1 + (‖c‖ : ℂ)) * c) := by
        rw [mul_sub, hfx]
        ring
      have hn := congrArg norm heq
      have h1 : ‖(1 : ℂ) + (‖c‖ : ℂ)‖ = 1 + ‖c‖ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp only [norm_mul, norm_neg, Complex.norm_real, norm_norm, h1] at hn
      rcases eq_or_ne c 0 with rfl | hc
      · simp [hunit]
      · exact mul_left_cancel₀ (norm_ne_zero_iff.2 hc) (hn.trans (mul_comm _ _))
    have h := ContinuousMap.norm_coe_le_norm (f - complexPolyRestrict (-1) 1 (C c)) x
    rwa [sub_apply, complexPolyRestrict_apply, eval_C, hnorm] at h

/-- If `f(x) = exp (i π x)` for every `x` in `[-1, 1]`, the best constant approximation of `f`
on `[-1, 1]` is the constant `0`, and its uniform error is `1`. -/
theorem infDist_complexPolyDegLE_zero_of_eq_exp {f : C(Icc (-1 : ℝ) 1, ℂ)}
    (hf : ∀ x : Icc (-1 : ℝ) 1, f x = Complex.exp ((Real.pi : ℂ) * ((x : ℝ) : ℂ) * Complex.I)) :
    infDist f (complexPolyDegLE (-1) 1 0) = 1 ∧
      ‖f - complexPolyRestrict (-1) 1 0‖ = infDist f (complexPolyDegLE (-1) 1 0) := by
  have h0 : ‖f - complexPolyRestrict (-1) 1 0‖ = 1 := by
    have h := norm_sub_complexPolyRestrict_C_of_eq_exp hf 0
    simpa only [map_zero, norm_zero, add_zero] using h
  have hmem : complexPolyRestrict (-1) 1 (0 : ℂ[X]) ∈ complexPolyDegLE (-1) 1 0 :=
    complexPolyRestrict_mem_complexPolyDegLE (by simp)
  have hd : infDist f (complexPolyDegLE (-1) 1 0) = 1 := by
    apply le_antisymm
    · exact ((infDist_le_dist_of_mem hmem).trans_eq (dist_eq_norm _ _)).trans_eq h0
    · rw [le_infDist ⟨_, hmem⟩]
      intro g hg
      obtain ⟨p, hp, rfl⟩ := mem_complexPolyDegLE.1 hg
      rw [dist_eq_norm, eq_C_of_natDegree_le_zero hp]
      rw [norm_sub_complexPolyRestrict_C_of_eq_exp hf]
      exact le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨hd, h0.trans hd.symm⟩

end TauCeti

