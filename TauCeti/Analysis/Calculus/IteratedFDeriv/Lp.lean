/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
public import TauCeti.MeasureTheory.Function.Lp.Dilation
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm.Basic

/-!
# Iterated derivative seminorms: linear changes of variables and the Euclidean Hessian

Composing a vector-valued function with a linear automorphism `e` multiplies the `Lᵖ` seminorm
of its `i`-th derivative by at most `‖e‖ ^ i * |det e|^(-1 / p)`. The estimate compares a set
with its preimage under `e`, works against any additive Haar measure on a finite-dimensional
real normed space, and requires no differentiability of the function. Only the derivative of
the composite must be a.e. strongly measurable on the preimage. Against any measure, the `i`-th
derivative of `f ∘ e` is in `Lᵖ` exactly when that of `f` read through `e` is, and their real
`Lᵖ` norms differ by at most the factors `‖e‖ ^ i` and `‖e⁻¹‖ ^ i`
(`ContinuousLinearEquiv.memLp_iteratedFDeriv_comp_right_iff`,
`ContinuousLinearEquiv.lpNorm_iteratedFDeriv_comp_right_le`,
`ContinuousLinearEquiv.lpNorm_iteratedFDeriv_le_pow_mul_lpNorm_iteratedFDeriv_comp_right`).

For a finite-dimensional real normed space it also records finiteness and change-of-variables
bounds for iterated derivatives of a `Cᵏ` function on bounded sets. The `Lᵖ` norm of `Dᵏu` on a
bounded measurable set whose closure lies where `u` is `Cᵏ` is finite
(`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_ne_top_of_closure_subset`), in particular the `L²`
norm of `D²u` on a thickening of a bounded set
(`MeasureTheory.Measure.eLpNorm_iteratedFDeriv_two_thickening_ne_top`). For any measurable set
`T`, the `L²` norm of `D²(u ∘ e)` on a subset of `e ⁻¹' T` is controlled by that of `D²u` on `T`,
through the ellipticity constants of `e`
(`MeasureTheory.Measure.toReal_eLpNorm_iteratedFDeriv_two_comp_le`).

On a finite-dimensional inner product space with an additive Haar measure, the Hessian of a
function supported in a closed ball, continuous on a measurable set `s` and with all second partial
derivatives along an orthonormal basis bounded by `B` on `s`, is in `Lᵖ` on `s`, with norm at most
the `1/p`-th power of the measure of the ball times `(card ι)² B`
(`Measure.memLp_and_toReal_eLpNorm_iteratedFDeriv_two_le_of_support_subset_closedBall`).

The iterated derivatives of order at most `k` of a compactly supported `C^k` function are in every
`Lᵖ`, also when evaluated on fixed directions (`ContDiff.memLp_iteratedFDeriv_of_hasCompactSupport`,
`ContDiff.memLp_iteratedFDeriv_apply_of_hasCompactSupport`). On a proper space, those of a `C^k`
function are in every `Lᵖ` of a measure restricted to a bounded set of finite measure
(`ContDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top`), and those of sums,
differences and constant multiples of `C^k` functions are in `Lᵖ` when those of the functions are
(`ContDiff.memLp_iteratedFDeriv_add`, `ContDiff.memLp_iteratedFDeriv_sub`,
`MeasureTheory.MemLp.iteratedFDeriv_const_smul`). For a continuous bilinear map `B`,
the Leibniz rule and Hölder's inequality bound the `Lᵖ` norm of `D^k (B (u, v))` by a binomial sum
of products of `Lᵠ` norms of `D^i u` and `Lʳ` norms of `D^(k-i) v`
(`ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear`). The derivative of the `k`-th
derivative has the `Lᵖ` norm of the `(k + 1)`-th derivative, for any function and any measure
(`TauCeti.eLpNorm_fderiv_iteratedFDeriv`, `TauCeti.lpNorm_fderiv_iteratedFDeriv`), so the
derivatives of a directional derivative `y ↦ Df(y) v` are in `Lᵖ` with those of `f`
(`MeasureTheory.MemLp.iteratedFDeriv_fderiv_apply`), and the zeroth
derivative has the `Lᵖ` norm of the function and lies in `Lᵖ`, or is integrable, exactly when
the function does (`TauCeti.eLpNorm_iteratedFDeriv_zero`, `TauCeti.lpNorm_iteratedFDeriv_zero`,
`TauCeti.memLp_iteratedFDeriv_zero_iff`, `TauCeti.integrable_iteratedFDeriv_zero_iff`). If a
function and its derivative are in `Lᵖ`, so are its iterated derivatives through order one
(`TauCeti.memLp_iteratedFDeriv_le_one`). On a Hilbert space, the gradient of a scalar function has
the `Lᵖ` norm of the first iterated derivative
(`TauCeti.eLpNorm_gradient_eq_eLpNorm_iteratedFDeriv_one`).
-/

public section

namespace ContinuousLinearEquiv

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Under a linear change of variables `e`, the `Lᵖ` seminorm of `Dⁱ(f ∘ e)` on `e ⁻¹' s` is at
most `‖e‖ⁱ |det e|^(-1/p)` times the `Lᵖ` seminorm of `Dⁱf` on `s`, against any additive Haar
measure. The set need not be measurable, and no differentiability of `f` is required. -/
theorem eLpNorm_iteratedFDeriv_comp_right_restrict_preimage_le (e : E ≃L[ℝ] E)
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) {s : Set E} (i : ℕ) (p : ℝ≥0∞)
    (hm : AEStronglyMeasurable (iteratedFDeriv ℝ i (f ∘ e)) (μ.restrict (e ⁻¹' s))) :
    eLpNorm (iteratedFDeriv ℝ i (f ∘ e)) p (μ.restrict (e ⁻¹' s)) ≤
      ENNReal.ofReal (‖(e : E →L[ℝ] E)‖ ^ i) *
        (ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal *
          eLpNorm (iteratedFDeriv ℝ i f) p (μ.restrict s)) := by
  rw [← Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm
    (ae_of_all _ fun y => e.norm_iteratedFDeriv_comp_right_le f y i) p

section Measure

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E G F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {m : MeasurableSpace G} {μ : Measure G} {p : ℝ≥0∞}

/-- Under a linear change of variables `e`, the `i`-th derivative of `f ∘ e` is in `Lᵖ` exactly
when the `i`-th derivative of `f` read through `e` is, for any measure: each is the other
precomposed with `e` or `e⁻¹` in every slot. No differentiability of `f` is needed. -/
theorem memLp_iteratedFDeriv_comp_right_iff (e : G ≃L[𝕜] E) (f : E → F) (i : ℕ) :
    MemLp (iteratedFDeriv 𝕜 i (f ∘ e)) p μ ↔ MemLp (fun x ↦ iteratedFDeriv 𝕜 i f (e x)) p μ := by
  have hΦ : iteratedFDeriv 𝕜 i (f ∘ e) = fun x ↦
      ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        (fun _ : Fin i ↦ (e : G →L[𝕜] E)) (iteratedFDeriv 𝕜 i f (e x)) :=
    funext fun x ↦ e.iteratedFDeriv_comp_right f x i
  have hΨ : (fun x ↦ iteratedFDeriv 𝕜 i f (e x)) = fun x ↦
      ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        (fun _ : Fin i ↦ (e.symm : E →L[𝕜] G)) (iteratedFDeriv 𝕜 i (f ∘ e) x) := by
    funext x
    have hf : (f ∘ e) ∘ e.symm = f := funext fun z ↦ by simp
    have := e.symm.iteratedFDeriv_comp_right (f ∘ e) (e x) i
    rw [hf, e.symm_apply_apply] at this
    exact this
  constructor
  · intro hA
    rw [hΨ]
    exact ContinuousLinearMap.comp_memLp' _ hA
  · intro hB
    rw [hΦ]
    exact ContinuousLinearMap.comp_memLp' _ hB

/-- Under a linear change of variables `e`, the real `Lᵖ` norm of `Dⁱ(f ∘ e)` is at most `‖e‖ⁱ`
times that of `Dⁱf` read through `e`, for any measure. No differentiability of `f` is needed. -/
theorem lpNorm_iteratedFDeriv_comp_right_le (e : G ≃L[𝕜] E) (f : E → F) (i : ℕ) :
    lpNorm (iteratedFDeriv 𝕜 i (f ∘ e)) p μ ≤
      ‖(e : G →L[𝕜] E)‖ ^ i * lpNorm (fun x ↦ iteratedFDeriv 𝕜 i f (e x)) p μ := by
  by_cases hB : MemLp (fun x ↦ iteratedFDeriv 𝕜 i f (e x)) p μ
  · exact lpNorm_le_mul_lpNorm_of_ae_le_mul
      ((e.memLp_iteratedFDeriv_comp_right_iff f i).2 hB).aestronglyMeasurable hB
      (ae_of_all _ fun x ↦ e.norm_iteratedFDeriv_comp_right_le f x i)
  · rw [lpNorm_of_not_memLp (mt (e.memLp_iteratedFDeriv_comp_right_iff f i).1 hB),
      lpNorm_of_not_memLp hB, mul_zero]

/-- Under a linear change of variables `e`, the real `Lᵖ` norm of `Dⁱf` read through `e` is at
most `‖e⁻¹‖ⁱ` times that of `Dⁱ(f ∘ e)`, for any measure. No differentiability of `f` is
needed. -/
theorem lpNorm_iteratedFDeriv_le_pow_mul_lpNorm_iteratedFDeriv_comp_right (e : G ≃L[𝕜] E)
    (f : E → F) (i : ℕ) :
    lpNorm (fun x ↦ iteratedFDeriv 𝕜 i f (e x)) p μ ≤
      ‖(e.symm : E →L[𝕜] G)‖ ^ i * lpNorm (iteratedFDeriv 𝕜 i (f ∘ e)) p μ := by
  by_cases hA : MemLp (iteratedFDeriv 𝕜 i (f ∘ e)) p μ
  · exact lpNorm_le_mul_lpNorm_of_ae_le_mul
      ((e.memLp_iteratedFDeriv_comp_right_iff f i).1 hA).aestronglyMeasurable hA
      (ae_of_all _ fun x ↦ e.norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_right f x i)
  · rw [lpNorm_of_not_memLp (mt (e.memLp_iteratedFDeriv_comp_right_iff f i).2 hA),
      lpNorm_of_not_memLp hA, mul_zero]

end Measure

end ContinuousLinearEquiv

namespace MeasureTheory.Measure

open Metric Set
open scoped ENNReal

section Thickening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)

/-- The `Lᵖ` norm of `Dᵏu` on a bounded measurable set `T` is finite when `u` is `Cᵏ` on an open
set containing the closure of `T`. -/
theorem eLpNorm_iteratedFDeriv_ne_top_of_closure_subset [IsFiniteMeasureOnCompacts μ]
    {U T : Set E} {u : E → ℝ} {k : ℕ} (p : ℝ≥0∞) (hU : IsOpen U) (hu : ContDiffOn ℝ k u U)
    (hT : Bornology.IsBounded T) (hTm : MeasurableSet T) (hTU : closure T ⊆ U) :
    eLpNorm (iteratedFDeriv ℝ k u) p (μ.restrict T) ≠ ∞ :=
  (((ContinuousOn.continuousOn_iteratedFDeriv hu hU le_rfl).mono
    hTU).memLp_restrict_of_subset_isCompact hT.isCompact_closure hTm subset_closure
      p).eLpNorm_ne_top

/-- The `L²` norm of `D²u` on the open `R`-thickening of a bounded set `S` is finite when `u` is
`C²` on an open set containing the closed `R`-thickening. -/
theorem eLpNorm_iteratedFDeriv_two_thickening_ne_top [IsFiniteMeasureOnCompacts μ]
    {U S : Set E} {u : E → ℝ} {R : ℝ} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hS : Bornology.IsBounded S)
    (hSU : cthickening R S ⊆ U) :
    eLpNorm (iteratedFDeriv ℝ 2 u) 2 (μ.restrict (thickening R S)) ≠ ∞ :=
  eLpNorm_iteratedFDeriv_ne_top_of_closure_subset μ 2 hU hu hS.thickening
    isOpen_thickening.measurableSet ((closure_thickening_subset_cthickening R S).trans hSU)

/-- Let `e` be a linear automorphism with `‖e ξ‖ ≤ √Λ ‖ξ‖` and `‖e⁻¹‖ ≤ 1 / √λ`, and let `u` be
`C²` on an open set containing a measurable set `T` on which `D²u` is in `L²`. Then on every
`T' ⊆ e ⁻¹' T` the `L²` norm of `D²(u ∘ e)` is at most `Λ λ^{-d/4}` times the `L²` norm of `D²u`
on `T`, where `d` is the dimension of `E`. -/
theorem toReal_eLpNorm_iteratedFDeriv_two_comp_le [μ.IsAddHaarMeasure]
    {e : E ≃L[ℝ] E} {lam Lam : ℝ} {U T T' : Set E} {u : E → ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (he' : ∀ ξ, ‖e ξ‖ ≤ √Lam * ‖ξ‖) (hesn : ‖(e.symm : E →L[ℝ] E)‖ ≤ (√lam)⁻¹)
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hT : MeasurableSet T) (hTU : T ⊆ U)
    (hT' : T' ⊆ e ⁻¹' T) (hfin : eLpNorm (iteratedFDeriv ℝ 2 u) 2 (μ.restrict T) ≠ ∞) :
    (eLpNorm (iteratedFDeriv ℝ 2 (u ∘ e)) 2 (μ.restrict T')).toReal ≤
      Lam * lam ^ (-((Module.finrank ℝ E : ℝ) / 4)) *
        (eLpNorm (iteratedFDeriv ℝ 2 u) 2 (μ.restrict T)).toReal := by
  -- `D²(u ∘ e) = D²u ∘ e (e, e)` and `|det e⁻¹| ≤ ‖e⁻¹‖^d ≤ λ^{-d/2}`.
  have hU' : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hv : ContDiffOn ℝ 2 (u ∘ e) (e ⁻¹' U) :=
    hu.comp (e : E →L[ℝ] E).contDiff.contDiffOn (mapsTo_preimage _ _)
  have hdet : |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ≤ lam ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
    have h2 := (e.symm : E →L[ℝ] E).norm_det_le_opNorm_pow
    rw [Real.norm_eq_abs, e.det_coe_symm] at h2
    refine h2.trans ((pow_le_pow_left₀ (norm_nonneg _) hesn _).trans_eq ?_)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    ring_nf
  have hL2 : eLpNorm (iteratedFDeriv ℝ 2 (u ∘ e)) 2 (μ.restrict T') ≤
      ENNReal.ofReal (Lam * lam ^ (-((Module.finrank ℝ E : ℝ) / 4))) *
        eLpNorm (iteratedFDeriv ℝ 2 u) 2 (μ.restrict T) := by
    have hcont : ContinuousOn (iteratedFDeriv ℝ 2 (u ∘ e)) (e ⁻¹' T) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hv hU' le_rfl).mono (preimage_mono hTU)
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hT' le_rfl)).trans
      ((e.eLpNorm_iteratedFDeriv_comp_right_restrict_preimage_le μ u 2 2
        (hcont.aestronglyMeasurable (hT.preimage e.continuous.measurable))).trans ?_)
    rw [ENNReal.ofReal_mul hLam.le, mul_assoc]
    gcongr
    · calc ‖(e : E →L[ℝ] E)‖ ^ 2 ≤ √Lam ^ 2 := by
            gcongr
            exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) he'
        _ = Lam := Real.sq_sqrt hLam.le
    · rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by simp)]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _) hdet
        (by simp)).trans_eq ?_)
      rw [← Real.rpow_mul hlam.le]
      norm_num
      ring_nf
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hL2).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end Thickening

section InnerHessian

/-- The second derivative of a function `w` on a finite-dimensional real inner product space with
an additive Haar measure `μ` is in `Lᵖ` on a measurable set `s` on which it is continuous, with
norm at most `μ (closedBall 0 R) ^ (1/p) * (card ι) ^ 2 * B`, when it is supported in the closed
ball `closedBall x₀ R` and all its second partial derivatives along an orthonormal basis `b` are
bounded on `s` by `B ≥ 0`. Only the second derivative needs to be supported there, so `w` itself
may be nonzero outside. -/
theorem memLp_and_toReal_eLpNorm_iteratedFDeriv_two_le_of_support_subset_closedBall
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) {w : E → ℝ} {s : Set E} (hs : MeasurableSet s)
    (hw : ContinuousOn (iteratedFDeriv ℝ 2 w) s) {x₀ : E} {R B : ℝ} {p : ℝ≥0∞}
    (hsupp : Function.support (iteratedFDeriv ℝ 2 w) ⊆ closedBall x₀ R) (hB₀ : 0 ≤ B)
    (hB : ∀ x ∈ s, ∀ i j, |fderiv ℝ (fderiv ℝ w) x (b i) (b j)| ≤ B) :
    MemLp (iteratedFDeriv ℝ 2 w) p (μ.restrict s) ∧
      (eLpNorm (iteratedFDeriv ℝ 2 w) p (μ.restrict s)).toReal ≤
        (μ (closedBall (0 : E) R)).toReal ^ p.toReal⁻¹ * ((Fintype.card ι : ℝ) ^ 2 * B) := by
  have hnorm (x : E) (hx : x ∈ s) :
      ‖iteratedFDeriv ℝ 2 w x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
    refine (iteratedFDeriv ℝ 2 w x).opNorm_le_card_sq_mul_of_norm_apply_le b (B := B) fun i j => ?_
    simpa [iteratedFDeriv_two_apply] using hB x hx i j
  have hle : eLpNorm (iteratedFDeriv ℝ 2 w) p (μ.restrict s) ≤
      μ (closedBall (0 : E) R) ^ p.toReal⁻¹ * ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * B) := by
    refine (eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero (hw.aestronglyMeasurable hs)
      (.of_forall (Function.support_subset_iff'.1 hsupp))
      (ae_restrict_of_forall_mem hs hnorm)).trans ?_
    refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ (by positivity)) _
    exact (Measure.restrict_apply_le _ _).trans_eq (Measure.addHaar_closedBall_center _ _ _)
  have hfin : μ (closedBall (0 : E) R) ^ p.toReal⁻¹ *
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ 2 * B) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      measure_closedBall_lt_top.ne) ENNReal.ofReal_ne_top
  have hmem : MemLp (iteratedFDeriv ℝ 2 w) p (μ.restrict s) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · refine memLp_zero_iff.2 ⟨hw.aestronglyMeasurable hs, ?_⟩
      exact (measure_mono fun x hx ↦
        hsupp ((eNorm_ne_zero (a := iteratedFDeriv ℝ 2 w x)).1 hx)).trans_lt
        ((Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top)
    · exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hle.trans_lt (lt_top_iff_ne_top.2 hfin))
  refine ⟨hmem, (ENNReal.toReal_mono hfin hle).trans_eq ?_⟩
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)]

end InnerHessian

end MeasureTheory.Measure

section CompactSupport

open MeasureTheory
open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : WithTop ℕ∞} {n : ℕ} {u : E → F} {p : ℝ≥0∞}

/-- The iterated derivatives of order at most `N` of a compactly supported `C^N` function are in
every `Lᵖ`. -/
theorem ContDiff.memLp_iteratedFDeriv_of_hasCompactSupport (hn : n ≤ N) (hu : ContDiff 𝕜 N u)
    (hc : HasCompactSupport u) : MemLp (iteratedFDeriv 𝕜 n u) p μ :=
  (hu.continuous_iteratedFDeriv hn).memLp_of_hasCompactSupport (hc.iteratedFDeriv n)

/-- The iterated derivatives of order at most `N` of a compactly supported `C^N` function,
evaluated on fixed directions `v`, are in every `Lᵖ`. -/
theorem ContDiff.memLp_iteratedFDeriv_apply_of_hasCompactSupport (hn : n ≤ N)
    (hu : ContDiff 𝕜 N u) (hc : HasCompactSupport u) (v : Fin n → E) :
    MemLp (fun x ↦ iteratedFDeriv 𝕜 n u x v) p μ :=
  (hu.continuous_iteratedFDeriv_apply hn v).memLp_of_hasCompactSupport (hc.iteratedFDeriv_apply v)

end CompactSupport

section BoundedSet

open MeasureTheory
open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [ProperSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {N : WithTop ℕ∞} {n : ℕ} {u : E → F}

/-- On a proper space, the iterated derivatives of order at most `N` of a `C^N` function are in
every `Lᵖ` of a measure restricted to a bounded set of finite measure, without requiring the set
to be measurable. -/
theorem ContDiff.memLp_iteratedFDeriv_restrict_of_isBounded_of_measure_ne_top (hn : n ≤ N)
    (hu : ContDiff 𝕜 N u) {T : Set E} (hT : Bornology.IsBounded T) (hμT : μ T ≠ ∞) (p : ℝ≥0∞) :
    MemLp (iteratedFDeriv 𝕜 n u) p (μ.restrict T) :=
  (hu.continuous_iteratedFDeriv hn).memLp_restrict_of_isBounded_of_measure_ne_top hT hμT p

end BoundedSet

section Algebra

open MeasureTheory
open scoped ENNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] {μ : Measure E} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {N : WithTop ℕ∞} {n : ℕ} {u v : E → F} {p : ℝ≥0∞}

/-- The `n`-th derivative of a sum of `C^N` functions, `n ≤ N`, is in `Lᵖ` when those of the two
summands are. -/
theorem ContDiff.memLp_iteratedFDeriv_add (hn : n ≤ N) (hu : ContDiff 𝕜 N u)
    (hv : ContDiff 𝕜 N v) (hum : MemLp (iteratedFDeriv 𝕜 n u) p μ)
    (hvm : MemLp (iteratedFDeriv 𝕜 n v) p μ) : MemLp (iteratedFDeriv 𝕜 n (u + v)) p μ := by
  rw [iteratedFDeriv_add (hu.of_le hn) (hv.of_le hn)]
  exact hum.add hvm

/-- The `n`-th derivative of a difference of `C^N` functions, `n ≤ N`, is in `Lᵖ` when those of
the two functions are. -/
theorem ContDiff.memLp_iteratedFDeriv_sub (hn : n ≤ N) (hu : ContDiff 𝕜 N u)
    (hv : ContDiff 𝕜 N v) (hum : MemLp (iteratedFDeriv 𝕜 n u) p μ)
    (hvm : MemLp (iteratedFDeriv 𝕜 n v) p μ) : MemLp (iteratedFDeriv 𝕜 n (u - v)) p μ := by
  rw [iteratedFDeriv_sub (hu.of_le hn) (hv.of_le hn)]
  exact hum.sub hvm

/-- The `n`-th derivative of a constant multiple of a function is in `Lᵖ` when that of the
function is. No smoothness is needed, by `TauCeti.iteratedFDeriv_fun_const_smul_apply`. -/
theorem MeasureTheory.MemLp.iteratedFDeriv_const_smul (hum : MemLp (iteratedFDeriv 𝕜 n u) p μ)
    (c : 𝕜) : MemLp (iteratedFDeriv 𝕜 n (c • u)) p μ := by
  rw [show iteratedFDeriv 𝕜 n (c • u) = c • iteratedFDeriv 𝕜 n u from
    funext fun x ↦ TauCeti.iteratedFDeriv_fun_const_smul_apply u c x n]
  exact hum.const_smul c

end Algebra

namespace TauCeti

open MeasureTheory

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The zeroth derivative of a function has its `eLpNorm`, since the two differ by a linear
isometry equivalence. -/
@[simp]
theorem eLpNorm_iteratedFDeriv_zero (f : E → F) (p : ENNReal) (μ : Measure E) :
    eLpNorm (iteratedFDeriv 𝕜 0 f) p μ = eLpNorm f p μ := by
  rw [iteratedFDeriv_zero_eq_comp, Function.comp_def]
  exact LinearIsometryEquiv.eLpNorm_comp _ _ p μ

/-- The zeroth derivative of a function has its `Lᵖ` norm, since the two differ by a linear
isometry equivalence. -/
theorem lpNorm_iteratedFDeriv_zero (f : E → F) (p : ENNReal) (μ : Measure E) :
    lpNorm (iteratedFDeriv 𝕜 0 f) p μ = lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_iteratedFDeriv_zero]

/-- The zeroth derivative of a function is in `Lᵖ` exactly when the function is, since the two
have the same `eLpNorm`. -/
theorem memLp_iteratedFDeriv_zero_iff {f : E → F} {p : ENNReal} {μ : Measure E} :
    MemLp (iteratedFDeriv 𝕜 0 f) p μ ↔ MemLp f p μ := by
  rw [iteratedFDeriv_zero_eq_comp]
  exact LipschitzWith.memLp_comp_iff_of_antilipschitz
    (continuousMultilinearCurryFin0 𝕜 E F).symm.lipschitzWith
    (continuousMultilinearCurryFin0 𝕜 E F).symm.antilipschitzWith (map_zero _)

/-- The zeroth derivative of a function is integrable exactly when the function is. -/
theorem integrable_iteratedFDeriv_zero_iff {f : E → F} {μ : Measure E} :
    Integrable (iteratedFDeriv 𝕜 0 f) μ ↔ Integrable f μ := by
  rw [← memLp_one_iff_integrable, ← memLp_one_iff_integrable, memLp_iteratedFDeriv_zero_iff]

/-- The derivative of the `n`-th derivative has the `eLpNorm` of the `(n + 1)`-th derivative:
`‖D(Dⁿ f)‖_p = ‖Dⁿ⁺¹ f‖_p`, since the two differ by a linear isometry equivalence. -/
theorem eLpNorm_fderiv_iteratedFDeriv (f : E → F) (n : ℕ) (p : ENNReal) (μ : Measure E) :
    eLpNorm (fderiv 𝕜 (iteratedFDeriv 𝕜 n f)) p μ = eLpNorm (iteratedFDeriv 𝕜 (n + 1) f) p μ := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_def]
  exact (LinearIsometryEquiv.eLpNorm_comp (F := E →L[𝕜] E [×n]→L[𝕜] F)
    (G := E [×n.succ]→L[𝕜] F) _ _ p μ).symm

/-- The derivative of the `n`-th derivative has the `Lᵖ` norm of the `(n + 1)`-th derivative:
`‖D(Dⁿ f)‖_p = ‖Dⁿ⁺¹ f‖_p`, since the two differ by a linear isometry equivalence. -/
theorem lpNorm_fderiv_iteratedFDeriv (f : E → F) (n : ℕ) (p : ENNReal) (μ : Measure E) :
    lpNorm (fderiv 𝕜 (iteratedFDeriv 𝕜 n f)) p μ = lpNorm (iteratedFDeriv 𝕜 (n + 1) f) p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_fderiv_iteratedFDeriv]

/-- The `n`-th derivative of the derivative is in `Lᵖ` exactly when the `(n + 1)`-th derivative
is: `Dⁿ (D f)` and `Dⁿ⁺¹ f` differ by a linear isometry equivalence
(`iteratedFDeriv_succ_eq_comp_right`). -/
theorem memLp_iteratedFDeriv_fderiv_iff {f : E → F} {n : ℕ} {p : ENNReal} {μ : Measure E} :
    MemLp (iteratedFDeriv 𝕜 n (fderiv 𝕜 f)) p μ ↔ MemLp (iteratedFDeriv 𝕜 (n + 1) f) p μ := by
  obtain ⟨L, hL⟩ : ∃ L : (E [×n]→L[𝕜] E →L[𝕜] F) ≃ₗᵢ[𝕜] E [×n.succ]→L[𝕜] F,
      L = (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm := ⟨_, rfl⟩
  have h : iteratedFDeriv 𝕜 (n + 1) f = L ∘ iteratedFDeriv 𝕜 n (fderiv 𝕜 f) :=
    funext fun _ ↦ hL ▸ iteratedFDeriv_succ_eq_comp_right
  rw [h]
  exact (L.lipschitzWith.memLp_comp_iff_of_antilipschitz L.antilipschitzWith
    L.toLinearEquiv.map_zero).symm

/-- The gradient of a scalar function has the `eLpNorm` of its first iterated derivative, for any
function and any measure, since the two differ by isometric equivalences. -/
theorem eLpNorm_gradient_eq_eLpNorm_iteratedFDeriv_one {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [MeasurableSpace E]
    (f : E → 𝕜) (p : ENNReal) (μ : Measure E) :
    eLpNorm (gradient f) p μ = eLpNorm (iteratedFDeriv 𝕜 1 f) p μ := by
  rw [gradient_eq_toDual_symm_comp_fderiv, fderiv_eq_continuousMultilinearCurryFin1_comp]
  exact ((InnerProductSpace.toDual 𝕜 E).symm.eLpNorm_comp _ p μ).trans
    ((continuousMultilinearCurryFin1 𝕜 E 𝕜).eLpNorm_comp _ p μ)

/-- If a function and its derivative belong to `Lᵖ`, so do its iterated derivatives of order at
most one. -/
theorem memLp_iteratedFDeriv_le_one {f : E → F} {p : ENNReal} {μ : Measure E}
    (hf : MemLp f p μ) (hdf : MemLp (fderiv 𝕜 f) p μ) :
    ∀ i ≤ 1, MemLp (iteratedFDeriv 𝕜 i f) p μ := by
  intro i hi
  interval_cases i
  · exact memLp_iteratedFDeriv_zero_iff.2 hf
  · exact memLp_iteratedFDeriv_fderiv_iff.1 (memLp_iteratedFDeriv_zero_iff.2 hdf)

/-- The `n`-th derivative of a directional derivative `y ↦ Df(y) v` is in `Lᵖ` when the
`(n + 1)`-th derivative of a `Cⁿ⁺¹` function `f` is. -/
theorem _root_.MeasureTheory.MemLp.iteratedFDeriv_fderiv_apply {f : E → F} {n : ℕ}
    {p : ENNReal} {μ : Measure E} (hfm : MemLp (iteratedFDeriv 𝕜 (n + 1) f) p μ)
    (hf : ContDiff 𝕜 (n + 1) f) (v : E) :
    MemLp (iteratedFDeriv 𝕜 n (fun y ↦ fderiv 𝕜 f y v)) p μ := by
  -- `Dⁿ (y ↦ Df(y) v)` is `Dⁿ (Df)` followed by evaluation at `v`.
  set A := ContinuousLinearMap.apply 𝕜 F v
  have hD : iteratedFDeriv 𝕜 n (fun y ↦ fderiv 𝕜 f y v) =
      fun x ↦ A.compContinuousMultilinearMap (iteratedFDeriv 𝕜 n (fderiv 𝕜 f) x) := by
    funext x
    exact A.iteratedFDeriv_comp_left (hf.fderiv_right le_rfl).contDiffAt le_rfl
  rw [hD]
  exact (ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ E) (E →L[𝕜] F) F
    A).comp_memLp' (memLp_iteratedFDeriv_fderiv_iff.2 hfm)

end TauCeti

section Bilinear

open MeasureTheory
open scoped ENNReal NNReal

variable {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- **The Leibniz rule in `Lᵖ`.** For a continuous bilinear map `B`, `C^N` functions `u` and `v`,
`k ≤ N` and `1 ≤ p`, the `Lᵖ` norm of `D^k (B (u, v))` is at most
`∑ i ≤ k, ‖B‖ C(k, i) ‖D^i u‖_{q i} ‖D^(k-i) v‖_{r i}` whenever `1 / q i + 1 / r i = 1 / p` for all
`i ≤ k`. This is `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` combined with Hölder's
inequality for each term. -/
theorem ContinuousLinearMap.eLpNorm_iteratedFDeriv_le_of_bilinear (B : F →L[𝕜] G →L[𝕜] H)
    {u : E → F} {v : E → G} {N : WithTop ℕ∞} (hu : ContDiff 𝕜 N u) (hv : ContDiff 𝕜 N v) {k : ℕ}
    (hk : k ≤ N) {p : ℝ≥0∞} (hp : 1 ≤ p) {q r : ℕ → ℝ≥0∞}
    (hqr : ∀ i ≤ k, ENNReal.HolderTriple (q i) (r i) p) :
    eLpNorm (iteratedFDeriv 𝕜 k (fun x ↦ B (u x) (v x))) p μ ≤
      ∑ i ∈ Finset.range (k + 1), ‖B‖ₑ * (k.choose i : ℝ≥0∞) *
        eLpNorm (iteratedFDeriv 𝕜 i u) (q i) μ * eLpNorm (iteratedFDeriv 𝕜 (k - i) v) (r i) μ := by
  set f : ℕ → E → ℝ := fun i x ↦
    ‖B‖ * (k.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i u x‖ * ‖iteratedFDeriv 𝕜 (k - i) v x‖
  have hcont : ∀ i ≤ k, Continuous (iteratedFDeriv 𝕜 i u) ∧
      Continuous (iteratedFDeriv 𝕜 (k - i) v) := fun i hi ↦
    ⟨hu.continuous_iteratedFDeriv ((Nat.cast_le.2 hi).trans hk),
      hv.continuous_iteratedFDeriv ((Nat.cast_le.2 (Nat.sub_le k i)).trans hk)⟩
  calc eLpNorm (iteratedFDeriv 𝕜 k (fun x ↦ B (u x) (v x))) p μ
      ≤ eLpNorm (∑ i ∈ Finset.range (k + 1), f i) p μ := by
        refine eLpNorm_mono_real ?_ fun x ↦ ?_
        · exact ((B.isBoundedBilinearMap.contDiff.comp (hu.prodMk hv)).continuous_iteratedFDeriv
            hk).aestronglyMeasurable
        · refine (B.norm_iteratedFDeriv_le_of_bilinear hu hv x hk).trans_eq ?_
          simp [f, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i ∈ Finset.range (k + 1), eLpNorm (f i) p μ := eLpNorm_sum_le hp
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have := hqr i hik
        have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := q i) (q := r i) (r := p)
          (f := iteratedFDeriv 𝕜 i u) (g := iteratedFDeriv 𝕜 (k - i) v)
          (fun S T ↦ ‖B‖ * (k.choose i : ℝ) * ‖S‖ * ‖T‖) (‖B‖₊ * (k.choose i : ℝ≥0))
          (by fun_prop) (hcont i hik).1.aestronglyMeasurable
          (hcont i hik).2.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; exact le_of_eq (by push_cast; ring))
        refine h.trans_eq ?_
        push_cast
        rw [eNorm_eq_nnNorm]

end Bilinear
