/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.NearestPoint
import TauCeti.Analysis.Convex.Polyhedron.NormalCone

/-!
# Hoffman's error bound

Let `a i`, for `i` in a finite type `ι`, be finitely many continuous linear functionals on a real
normed space `E`. For a right-hand side `b : ι → ℝ` the inequalities `a i x ≤ b i` cut out a
polyhedron `P b`. Hoffman's error bound says that the distance from any point `x` to `P b` is
controlled by how much `x` violates the inequalities: there is one constant `L`, independent of
`b`, such that

`dist(x, P b) ≤ L ‖(a x - b)₊‖`

whenever `P b` is nonempty, where `(a x - b)₊` is the vector of the violations
`max (a i x - b i) 0`, measured in the sup norm. The residual `‖(a x - b)₊‖` is read off from
`x` directly, while the distance to the solution set is not; the bound is the error bound for
linear inequalities of variational analysis, and the inhomogeneous counterpart of the cone case
below. Applied to a point `x` of `P b'`, it shows that `P b` is within `L ‖b' - b‖` of `P b'`.

The proof adapts Dontchev–Rockafellar's from the Euclidean norm to an arbitrary one. Let `u` be a
nearest point of `P b` to `x ∉ P b`, and `f` a functional of norm one minimized over `P b` at `u`
with `f (u - x) = dist x u` (`Convex.exists_norm_eq_one_isMinOn_and_apply_sub_eq_dist`). By
Farkas' lemma `-f` is a nonnegative combination of the functionals active at `u`
(`TauCeti.exists_nonneg_sum_smul_eq_of_isMinOn`), and by Carathéodory's theorem for cones the
coefficients can be chosen at most a constant `M` that depends only on the family `a`
(`TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le`). Evaluating `-f` on `x - u` bounds
`dist x u` by `M` times the sum of the violations, since `a j x - a j u = a j x - b j` for the
active `j`. Nearest points exist in finite dimension, and a general normed space reduces to that
case: the map `x ↦ (a i x)ᵢ` has finite-dimensional range, on which a linear right inverse is
bounded.

The homogeneous case, for a cone in place of a polyhedron, is
`TauCeti.exists_forall_abs_apply_sub_le_of_forall_neg_le`.

## Main results

* `TauCeti.exists_forall_exists_forall_apply_le_and_norm_sub_le`: Hoffman's error bound, with a
  point of the polyhedron realizing the bound.
* `TauCeti.exists_infDist_le_mul_norm_posPart`: Hoffman's error bound for the distance to the
  polyhedron.
* `Matrix.exists_infDist_le_mul_norm_posPart`: the same for the system `A x ≤ b` of a real matrix.

## References

* A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of Research
  of the National Bureau of Standards 49 (1952), 263–265.
* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings*, Springer,
  2009, Lemma 3C.4.
-/

public section

open Metric Set

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bounded multipliers.** There is a constant `M ≥ 0`, depending only on the functionals
`a i`, such that whenever a functional `f` is minimized over `{x | ∀ i, a i x ≤ b i}` at a point `u`
of it, `-f` is a nonnegative combination of the functionals active at `u` with coefficients at
most `M ‖f‖`. -/
private theorem exists_forall_exists_nonneg_sum_smul_eq_neg_and_le (a : ι → StrongDual ℝ E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ι → ℝ) (u : E), (∀ i, a i u ≤ b i) → ∀ f : StrongDual ℝ E,
      IsMinOn f {x | ∀ i, a i x ≤ b i} u → ∃ μ : ι → ℝ, 0 ≤ μ ∧ (∀ j, a j u ≠ b j → μ j = 0) ∧
        (∀ j, μ j ≤ M * ‖f‖) ∧ ∑ j, μ j • a j = -f := by
  classical
  -- Carathéodory: for each set `s` of constraints, nonnegative combinations of the functionals
  -- in `s` have coefficients bounded by `M s` times their norm.
  choose M hM0 hM using fun s : Set ι ↦
    exists_forall_exists_nonneg_sum_smul_eq_and_le (s.indicator a)
  refine ⟨∑ s : Set ι, M s, Finset.sum_nonneg fun s _ ↦ hM0 s, fun b u hu f hf ↦ ?_⟩
  have hPeq : {x | ∀ i, a i x ≤ b i} = polyhedron (fun j ↦ -(a j : E →ₗ[ℝ] ℝ)) (-b) := by
    ext y
    simp
  -- `f` is a nonnegative combination of the functionals `-a j` active at `u`.
  obtain ⟨μ, hμ, hμs, hμf⟩ := exists_nonneg_sum_smul_eq_of_isMinOn (g := (f : E →ₗ[ℝ] ℝ))
    (hPeq ▸ hu) (hPeq ▸ hf)
  set s := activeSet (fun j ↦ -(a j : E →ₗ[ℝ] ℝ)) (-b) u
  have hs (j : ι) : j ∈ s ↔ a j u = b j := by simp [s]
  have hneg : ∑ j, μ j • s.indicator a j = -f := ContinuousLinearMap.ext fun w ↦ by
    have h := LinearMap.congr_fun hμf w
    simp only [smul_neg, Finset.sum_neg_distrib, LinearMap.neg_apply, LinearMap.coe_sum,
      LinearMap.coe_smul, ContinuousLinearMap.coe_coe, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [sum_apply, smul_apply, smul_eq_mul, neg_apply, ← h, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ s
    · rw [indicator_of_mem hj]
    · simp [hμs j hj]
  -- Reduce the coefficients by Carathéodory, and drop those of the inactive constraints.
  obtain ⟨μ', hμ', hsum, hμ'M⟩ := hM s μ hμ
  rw [hneg, norm_neg] at hμ'M
  refine ⟨s.indicator μ', fun j ↦ ?_, fun j hj ↦ indicator_of_notMem (mt (hs j).1 hj) μ',
    fun j ↦ ?_, ?_⟩
  · by_cases hj : j ∈ s
    · simpa [indicator_of_mem hj] using hμ' j
    · simp [indicator_of_notMem hj]
  · refine le_trans ?_ ((hμ'M j).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun s _ ↦ hM0 s) (Finset.mem_univ s)) (norm_nonneg f)))
    by_cases hj : j ∈ s
    · rw [indicator_of_mem hj]
    · simpa [indicator_of_notMem hj] using hμ' j
  · rw [← hneg, ← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ s
    · simp [indicator_of_mem hj]
    · simp [indicator_of_notMem hj]

/-- **Hoffman's error bound at a nearest point.** There is a constant `L ≥ 0`, depending only on
the functionals `a i`, such that the distance from `x` to a nearest point `u` of the polyhedron
`{y | ∀ i, a i y ≤ b i}` is at most `L ‖(a x - b)₊‖`. -/
private theorem exists_forall_norm_sub_le_of_infDist_eq_dist (a : ι → StrongDual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : ι → ℝ) (x u : E), (∀ i, a i u ≤ b i) →
      infDist x {y | ∀ i, a i y ≤ b i} = dist x u →
        ‖x - u‖ ≤ L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_exists_nonneg_sum_smul_eq_neg_and_le a
  refine ⟨Fintype.card ι * M, by positivity, fun b x u hu hdu ↦ ?_⟩
  set r : ι → ℝ := fun i ↦ max (a i x - b i) 0
  have hPc : Convex ℝ {y | ∀ i, a i y ≤ b i} := by
    simp only [ofPred_forall]
    exact convex_iInter fun i ↦ convex_halfSpace_le (a i).isLinear (b i)
  obtain rfl | hxu := eq_or_ne x u
  · rw [sub_self, norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _)
  -- A functional `f` of norm one supporting the polyhedron at `u`, and its multipliers.
  obtain ⟨f, hf1, hfmin, hfd⟩ := hPc.exists_norm_eq_one_isMinOn_and_apply_sub_eq_dist hu hdu hxu
  obtain ⟨μ, hμ, hμs, hμM, hμf⟩ := hM b u hu f hfmin
  rw [hf1, mul_one] at hμM
  -- Evaluate `-f = ∑ j, μ j • a j` on `x - u`: for the active `j`,
  -- `a j x - a j u = a j x - b j ≤ ‖r‖`, and the other terms vanish.
  have hterm (j : ι) : μ j * (a j x - a j u) ≤ M * ‖r‖ := by
    by_cases hj : a j u = b j
    · rw [hj]
      exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans ((Real.le_norm_self (r j)).trans
        (norm_le_pi_norm r j))) (hμ j)).trans (mul_le_mul_of_nonneg_right (hμM j) (norm_nonneg r))
    · rw [hμs j hj, zero_mul]
      exact mul_nonneg hM0 (norm_nonneg r)
  have hfx : dist x u = ∑ j, μ j * (a j x - a j u) := by
    have h := congrArg (fun g : StrongDual ℝ E ↦ g x - g u) hμf
    simp only [sum_apply, smul_apply, smul_eq_mul, neg_apply, ← Finset.sum_sub_distrib,
      ← mul_sub] at h
    rw [← hfd, map_sub, h]
    ring
  rw [← dist_eq_norm, hfx, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ ↦ hterm j

/-- **Hoffman's error bound.** For finitely many continuous linear functionals `a i` on a real
normed space there is a constant `L ≥ 0` such that, for every right-hand side `b` for which the
system `a i x ≤ b i` is solvable, every `x` is within `L ‖(a x - b)₊‖` of a solution, the size of
the violation being measured in the sup norm. The constant does not depend on `b`. -/
theorem exists_forall_exists_forall_apply_le_and_norm_sub_le (a : ι → StrongDual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : ι → ℝ, {x | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      ∃ x' : E, (∀ i, a i x' ≤ b i) ∧ ‖x - x'‖ ≤ L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  -- Reduce to the finite-dimensional range `R` of `T x = (a i x)ᵢ`, with the coordinate
  -- functionals `a' i`, where nearest points exist, and lift back along a bounded linear right
  -- inverse `G` of `T` onto `R`.
  set T : E →L[ℝ] ι → ℝ := ContinuousLinearMap.pi a
  set R := LinearMap.range (T : E →ₗ[ℝ] ι → ℝ)
  obtain ⟨g, hg⟩ := (T : E →ₗ[ℝ] ι → ℝ).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  set G : R →L[ℝ] E := LinearMap.toContinuousLinearMap g
  have hTG (z : R) : T (G z) = z := by
    simpa [G] using congrArg Subtype.val (LinearMap.congr_fun hg z)
  set a' : ι → StrongDual ℝ R := fun i ↦ (ContinuousLinearMap.proj i).comp R.subtypeL
  obtain ⟨L, hL0, hL⟩ := exists_forall_norm_sub_le_of_infDist_eq_dist a'
  refine ⟨‖G‖ * L, by positivity, fun b ⟨y, hy⟩ x ↦ ?_⟩
  have hTmem (x : E) : T x ∈ R := LinearMap.mem_range_self _ x
  have hP : IsClosed {z : R | ∀ i, a' i z ≤ b i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (a' i).continuous continuous_const
  obtain ⟨z', hz', hd⟩ := hP.exists_infDist_eq_dist ⟨⟨T y, hTmem y⟩, hy⟩ ⟨T x, hTmem x⟩
  refine ⟨x - G (⟨T x, hTmem x⟩ - z'), fun i ↦ ?_, ?_⟩
  · have h := congrFun (hTG (⟨T x, hTmem x⟩ - z')) i
    have hz'i := hz' i
    simp only [map_sub, Pi.sub_apply, Submodule.coe_sub, T, ContinuousLinearMap.pi_apply] at h
    simp only [a', ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Submodule.subtypeL_apply] at hz'i
    simp only [map_sub]
    linarith
  · rw [sub_sub_cancel, mul_assoc]
    refine (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [a', T] using hL b _ z' hz' hd

/-- **Hoffman's error bound**, for the distance to the polyhedron. For finitely many continuous
linear functionals `a i` on a real normed space there is a constant `L ≥ 0` such that, for every
right-hand side `b` for which the system `a i x ≤ b i` is solvable, the distance from any `x` to
its solution set is at most `L ‖(a x - b)₊‖`. The constant does not depend on `b`. -/
theorem exists_infDist_le_mul_norm_posPart (a : ι → StrongDual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : ι → ℝ, {x | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      infDist x {x' | ∀ i, a i x' ≤ b i} ≤ L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_forall_exists_forall_apply_le_and_norm_sub_le a
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := hL b hne x
  exact (infDist_le_dist_of_mem hx').trans (by rwa [dist_eq_norm])

end TauCeti

/-- **Hoffman's error bound** for a real matrix `A`: there is a constant `L ≥ 0` such that, for
every `b` for which `A x ≤ b` is solvable, the distance from any `x` to the solution set is at most
`L ‖(A x - b)₊‖`, in the sup norms. The constant does not depend on `b`. -/
theorem Matrix.exists_infDist_le_mul_norm_posPart {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : n → ℝ | A.mulVec x ≤ b}.Nonempty → ∀ x : n → ℝ,
      Metric.infDist x {x' : n → ℝ | A.mulVec x' ≤ b} ≤
        L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := TauCeti.exists_infDist_le_mul_norm_posPart fun i ↦
    (ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap A.mulVecLin)
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  simpa [Pi.le_def] using hL b (by simpa [Pi.le_def] using hne) x
