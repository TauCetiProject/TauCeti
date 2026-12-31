/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Inverse estimates on finite-dimensional spaces of analytic functions

Let `V` be a finite-dimensional space of functions `E → F` analytic on the whole of a
finite-dimensional real normed space `E`, with values in a real normed space `F`, such as the
polynomials of degree at most `k` (`TauCeti.polynomialsDegLE`). On `V` a lower derivative
controls a higher one: for `m ≤ l` and `1 ≤ p, q ≤ ∞` there is a constant `C` with

`‖D^l v‖_{L^q(ν, T)} ≤ C ‖D^m v‖_{L^p(μ, S)}` for every `v ∈ V`

(`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv`), where `S` is any set with
nonempty interior, `μ` is positive on open sets and finite on compact sets, `T` is a bounded set
and `ν` gives it finite measure. The constant depends on `V`, the sets, the measures, the orders
and the exponents, but not on `v`.

The right-hand side may be infinite when `S` is unbounded, so the proof first replaces `S` by an
open ball `B ⊆ S`. Both `v ↦ ‖D^l v‖_{L^q(ν, T)}` and `v ↦ ‖D^m v‖_{L^p(μ, B)}` are finite
seminorms on `V`. If `D^m v` vanishes almost everywhere on `B`, it vanishes on `B` by continuity and
positivity of `μ` on open sets, hence everywhere by the identity principle, and so does `D^l v`. On
a finite-dimensional space a seminorm dominates every seminorm vanishing on its kernel
(`LinearMap.exists_norm_le_mul_norm_of_inf_ker_le`), which gives the estimate with `B` in place of
`S`; monotonicity of the `Lᵖ` norm in the set then extends it to `S`.

With `V` the polynomials of degree at most `k` and `S = T` a reference simplex, this is the
estimate on the reference element from which the local inverse estimates of finite element
analysis follow by affine scaling. Taking `l = m = 0` and for `ν` a surface measure on a face, it
compares norms of polynomials on the face and on the element, as in discrete trace inequalities.

Samples of `v` control its derivatives as well
(`TauCeti.exists_norm_iteratedFDeriv_le_mul_of_forall_exists_dist_le`): there are `ε > 0` and `C`,
which depend on `V`, `S`, `T` and `n`, such that a bound `m` for `‖v‖` at some point within `ε` of
each point of `S` gives `‖D^n v‖ ≤ C m` on `T`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Lemma 4.5.3.
* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Lemma 12.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Submodule ℝ (E → F)}

/-- The `l`-th derivative of the elements of a space of analytic functions, as a linear map into
`Lᵖ` of a measure restricted to a bounded set of finite measure. -/
private def iteratedFDerivLp (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) (l : ℕ) {ν : Measure E}
    {T : Set E} (hT : Bornology.IsBounded T) (hνT : ν T ≠ ∞) (q : ℝ≥0∞) :
    V →ₗ[ℝ] Lp (ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) F) q (ν.restrict T) where
  toFun v :=
    ((hV v v.property).contDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top
      le_top hT hνT q).toLp _
  map_add' v w := by
    have h (u : V) :=
      (hV u u.property).contDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top
        (n := l) le_top hT hνT q
    refine (MemLp.toLp_congr (h (v + w)) ((h v).add (h w)) (.of_eq ?_)).trans
      (MemLp.toLp_add (h v) (h w))
    simpa using iteratedFDeriv_add (hV v v.property).contDiff (hV w w.property).contDiff
  map_smul' c v := by
    have h (u : V) :=
      (hV u u.property).contDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top
        (n := l) le_top hT hνT q
    refine (MemLp.toLp_congr (h (c • v)) ((h v).const_smul c) (.of_eq (funext fun x ↦ ?_))).trans
      (MemLp.toLp_const_smul c (h v))
    simpa using iteratedFDeriv_const_smul_apply (a := c) (hV v v.property).contDiff.contDiffAt

private theorem iteratedFDerivLp_apply (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) (l : ℕ)
    {ν : Measure E} {T : Set E} (hT : Bornology.IsBounded T) (hνT : ν T ≠ ∞) (q : ℝ≥0∞)
    (v : V) :
    iteratedFDerivLp hV l hT hνT q v =
      ((hV v v.property).contDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top
        le_top hT hνT q).toLp _ :=
  (rfl)

private theorem eNorm_iteratedFDerivLp (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) (l : ℕ)
    {ν : Measure E} {T : Set E} (hT : Bornology.IsBounded T) (hνT : ν T ≠ ∞) (q : ℝ≥0∞)
    (v : V) :
    ‖iteratedFDerivLp hV l hT hνT q v‖ₑ =
      eLpNorm (iteratedFDeriv ℝ l (v : E → F)) q (ν.restrict T) := by
  rw [iteratedFDerivLp_apply, Lp.eNorm_toLp]

private theorem iteratedFDerivLp_eq_zero_iff (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) (l : ℕ)
    {ν : Measure E} {T : Set E} (hT : Bornology.IsBounded T) (hνT : ν T ≠ ∞) (q : ℝ≥0∞)
    (v : V) :
    iteratedFDerivLp hV l hT hνT q v = 0 ↔ iteratedFDeriv ℝ l (v : E → F) =ᵐ[ν.restrict T] 0 := by
  rw [iteratedFDerivLp_apply, Lp.eq_zero_iff_ae_eq_zero]
  exact EventuallyEq.congr_left (MemLp.coeFn_toLp _)

/-- **Inverse estimate on a finite-dimensional space of analytic functions.** Let `V` be a
finite-dimensional space of functions from a finite-dimensional real normed space `E` to a
real normed space, analytic on the whole of `E`, and let `m ≤ l` and `1 ≤ p, q ≤ ∞`. Let `S` have
nonempty interior, with `μ` positive on open sets and finite on compact sets, and let `T` be
bounded with `ν T < ∞`. Then there is a constant `C` such that
`‖D^l v‖_{L^q(ν, T)} ≤ C ‖D^m v‖_{L^p(μ, S)}` for every `v ∈ V`, an inequality between extended
`Lᵖ` seminorms (`eLpNorm`). The left-hand side is finite, while the right-hand side may be infinite
when `S` is unbounded. -/
theorem exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv [FiniteDimensional ℝ V]
    (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) {m l : ℕ} (hml : m ≤ l)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {S : Set E} (hS : (interior S).Nonempty) {ν : Measure E} {T : Set E}
    (hT : Bornology.IsBounded T) (hνT : ν T ≠ ∞) :
    ∃ C : ℝ≥0, ∀ v ∈ V, eLpNorm (iteratedFDeriv ℝ l v) q (ν.restrict T) ≤
      C * eLpNorm (iteratedFDeriv ℝ m v) p (μ.restrict S) := by
  have := Fact.mk hp
  have := Fact.mk hq
  -- Compare on an open ball `ball x₀ r ⊆ S`, where `D^m v = 0` a.e. forces `D^l v = 0`.
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  set A := iteratedFDerivLp hV l hT hνT q
  set D := iteratedFDerivLp hV m (ν := μ) (T := ball x₀ r) isBounded_ball measure_ball_lt_top.ne p
  have hker : ⊤ ⊓ LinearMap.ker D ≤ LinearMap.ker A := by
    intro v hv
    rw [Submodule.mem_inf, LinearMap.mem_ker, iteratedFDerivLp_eq_zero_iff] at hv
    have hc := (hV v v.property).contDiff.continuous_iteratedFDeriv (m := m) le_top
    have hzero : iteratedFDeriv ℝ m (v : E → F) =ᶠ[𝓝 x₀] 0 :=
      mem_of_superset (ball_mem_nhds x₀ hr) (Measure.eqOn_open_of_ae_eq hv.2 isOpen_ball
        hc.continuousOn continuousOn_const)
    rw [LinearMap.mem_ker, iteratedFDerivLp_eq_zero_iff,
      (hV v v.property).iteratedFDeriv_eq_zero_of_eventuallyEq_zero hml hzero]
  obtain ⟨C, hC⟩ := A.exists_norm_le_mul_norm_of_inf_ker_le hker
  refine ⟨C.toNNReal, fun v hv ↦ ?_⟩
  calc eLpNorm (iteratedFDeriv ℝ l v) q (ν.restrict T) = ‖A ⟨v, hv⟩‖ₑ := by
        rw [eNorm_iteratedFDerivLp]
    _ ≤ C.toNNReal * ‖D ⟨v, hv⟩‖ₑ := by
        simp only [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
          C.toNNReal.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal ((hC _ trivial).trans
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)))
    _ = C.toNNReal * eLpNorm (iteratedFDeriv ℝ m v) p (μ.restrict (ball x₀ r)) := by
        rw [eNorm_iteratedFDerivLp]
    _ ≤ C.toNNReal * eLpNorm (iteratedFDeriv ℝ m v) p (μ.restrict S) := by
        gcongr
        exact hB.trans interior_subset

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- **Pointwise inverse estimate.** On a finite-dimensional space of analytic functions a bound
on a set with nonempty interior bounds the derivatives of a given order on a bounded set. -/
private theorem exists_norm_iteratedFDeriv_le_mul [FiniteDimensional ℝ V]
    (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) (n : ℕ) {S T : Set E} (hS : (interior S).Nonempty)
    (hT : Bornology.IsBounded T) :
    ∃ C : ℝ≥0, ∀ v ∈ V, ∀ M, (∀ w ∈ S, ‖v w‖ ≤ M) →
      ∀ z ∈ T, ‖iteratedFDeriv ℝ n v z‖ ≤ C * M := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨R, hR⟩ := hT.subset_ball (0 : E)
  let μ : Measure E := Measure.addHaar
  obtain ⟨C, hC⟩ := exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv hV n.zero_le
    le_top le_top (μ := μ) (ν := μ) (by rwa [interior_interior] : (interior (interior S)).Nonempty)
    isBounded_ball (measure_ball_lt_top (x := (0 : E)) (r := R)).ne
  refine ⟨C, fun v hv M hM z hz ↦ ?_⟩
  obtain ⟨w, hw⟩ := hS
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM w (interior_subset hw))
  have hsup : eLpNorm (iteratedFDeriv ℝ 0 v) ∞ (μ.restrict (interior S)) ≤ ENNReal.ofReal M := by
    have hmeas := ((hV v hv).contDiff.continuous_iteratedFDeriv (m := 0) le_top)
      |>.aestronglyMeasurable (μ := μ.restrict (interior S))
    simpa using eLpNorm_le_of_ae_bound (p := ∞) hmeas <|
      (ae_restrict_iff' isOpen_interior.measurableSet).2 <| .of_forall fun x hx ↦
        norm_iteratedFDeriv_zero.trans_le (hM x (interior_subset hx))
  have hcont := (hV v hv).contDiff.continuous_iteratedFDeriv (m := n) le_top
  have hz' := ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict (μ := μ) hcont.continuousWithinAt
    (isOpen_ball.mem_nhds (hR hz))
  have h := hz'.trans ((hC v hv).trans (mul_le_mul_right hsup _))
  rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- **Sampling estimate on a finite-dimensional space of analytic functions.** Let `V` be a
finite-dimensional space of functions from a finite-dimensional real normed space `E` to a real
normed space, analytic on the whole of `E`. Let `S` have nonempty interior and let `T` be bounded.
Then there are `ε > 0` and `C` such that, if each point of `S` is within `ε` of a point where
`‖v‖ ≤ m`, then `‖D^n v‖ ≤ C m` on `T`, for every `v ∈ V`. -/
theorem exists_norm_iteratedFDeriv_le_mul_of_forall_exists_dist_le [FiniteDimensional ℝ V]
    (hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ) (n : ℕ) {S T : Set E}
    (hS : (interior S).Nonempty) (hT : Bornology.IsBounded T) :
    ∃ ε > 0, ∃ C : ℝ≥0, ∀ v ∈ V, ∀ m, (∀ w ∈ S, ∃ y, dist w y ≤ ε ∧ ‖v y‖ ≤ m) →
      ∀ z ∈ T, ‖iteratedFDeriv ℝ n v z‖ ≤ C * m := by
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  have hB' : (interior (ball x₀ r)).Nonempty := by
    simpa only [isOpen_ball.interior_eq] using nonempty_ball.2 hr
  obtain ⟨C₁, hC₁⟩ := exists_norm_iteratedFDeriv_le_mul hV 1 hB' (isBounded_ball (x := x₀)
    (r := r + 1))
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_mul hV n hB' hT
  refine ⟨min 1 (2 * (C₁ + 1))⁻¹, by positivity, C * 2, fun v hv m hm z hz ↦ ?_⟩
  -- The supremum `M` of `‖v‖` on the ball satisfies `M ≤ m + M / 2` by the mean value inequality.
  have hbdd : BddAbove ((fun w ↦ ‖v w‖) '' ball x₀ r) :=
    ((isCompact_closedBall x₀ r).bddAbove_image
      ((hV v hv).continuousOn.mono (subset_univ _)).norm).mono (image_mono ball_subset_closedBall)
  set M := sSup ((fun w ↦ ‖v w‖) '' ball x₀ r)
  have hM (w) (hw : w ∈ ball x₀ r) : ‖v w‖ ≤ M := le_csSup hbdd (mem_image_of_mem _ hw)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_ball_self hr))
  have hMm : M ≤ m + M / 2 := by
    refine csSup_le ((nonempty_ball.2 hr).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hwy, hy⟩ := hm w (interior_subset (hB hw))
    have hyB : y ∈ ball x₀ (r + 1) := by
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle_left y x₀ w, hwy.trans (min_le_left _ _)]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ ↦ (hV v hv x trivial).differentiableAt)
      (fun x hx ↦ (norm_iteratedFDeriv_one v).symm.trans_le (hC₁ v hv M hM x hx))
      (convex_ball x₀ (r + 1)) hyB (ball_subset_ball (by linarith) hw)
    rw [← dist_eq_norm w y] at hmvt
    have hε : (C₁ : ℝ) * dist w y ≤ 1 / 2 := by
      grw [hwy, min_le_right]
      field_simp
      linarith
    have := mul_le_mul_of_nonneg_left hε hM₀
    linarith [norm_sub_norm_le (v w) (v y)]
  have := hC v hv M hM z hz
  push_cast
  nlinarith [C.coe_nonneg]

end TauCeti
