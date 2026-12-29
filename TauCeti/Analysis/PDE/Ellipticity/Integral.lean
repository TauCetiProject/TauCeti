/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Oscillation

/-!
# Integrability and averages of uniformly elliptic coefficient fields

A measurable coefficient field which is uniformly elliptic with constants `λ, Λ` has operators
bounded by `Λ`, so they are essentially bounded and locally integrable. Since the elliptic operators
form a closed convex set, the average of these operators over a set of positive finite measure is
again elliptic: freezing the field at this average gives a constant elliptic field, whose mean
deviation from the field is the mean oscillation of the operators.

## Main declarations

* `TauCeti.PDE.UniformlyEllipticOn.memLp_top_toEuclideanCLM`: the operators of a measurable field,
  uniformly elliptic on a measurable set, are essentially bounded there, and
  `TauCeti.PDE.IsUniformlyEllipticAE.memLp_top_toEuclideanCLM` is the same statement for the
  almost-everywhere inverse-coercive predicate.
* `TauCeti.PDE.IsUniformlyEllipticAE.memLp_toEuclideanCLM_apply`: a measurable field, uniformly
  elliptic in the almost-everywhere inverse-coercive sense, applied to an `Lʳ` vector field gives an
  `Lʳ` vector field.
* `TauCeti.PDE.UniformlyEllipticOn.locallyIntegrable_toEuclideanCLM`: the operators of a
  measurable, uniformly elliptic field are locally integrable.
* `TauCeti.PDE.UniformlyEllipticOn.exists_uniformlyEllipticOn_const_and_setAverage_le`: freezing
  a uniformly elliptic field at the average of its operators over a set gives an elliptic constant
  matrix, whose mean deviation from the field is bounded by the mean oscillation of the operators.
* `exists_uniformlyEllipticOn_const_and_forall_setAverage_indicator_le`, in the namespace
  `TauCeti.PDE.UniformlyEllipticOn`: the version for a field elliptic only on `s`, averaged over
  another set `t`. Some elliptic constant matrix is within a factor `2` of the best constant matrix
  for the mean deviation from the field on `s ∩ t`.
* `TauCeti.PDE.UniformlyEllipticOn.of_ae_eq_of_continuousOn`: a field continuous on an open set
  and almost everywhere equal there to a uniformly elliptic field is uniformly elliptic on it, with
  the same constants. This is what lets a continuous representative of a coefficient field, such
  as the precise representative of a Sobolev field, replace the field.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal

namespace TauCeti

namespace PDE

variable {X n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace X] {μ : Measure X}
  {s : Set X} {a : X → Matrix n n ℝ} {lam Lam : ℝ}

/-- The operators of a measurable coefficient field, uniformly elliptic on `s` in the
almost-everywhere inverse-coercive sense with upper constant `Λ`, are essentially bounded on `s`. -/
theorem IsUniformlyEllipticAE.memLp_top_toEuclideanCLM (h : IsUniformlyEllipticAE μ s a lam Lam)
    (ha : AEStronglyMeasurable a (μ.restrict s)) :
    MemLp (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) ⊤ (μ.restrict s) :=
  memLp_top_of_bound (Matrix.aestronglyMeasurable_toEuclideanCLM_iff.2 ha) Lam <|
    h.ae_opNorm_matrixBilinearForm_le.mono fun x hx => by
      rwa [← norm_matrixBilinearForm_eq_norm_toEuclideanCLM]

/-- A measurable field, uniformly elliptic in the almost-everywhere inverse-coercive sense, applied
to an `Lʳ` vector field gives an `Lʳ` vector field. -/
theorem IsUniformlyEllipticAE.memLp_toEuclideanCLM_apply (h : IsUniformlyEllipticAE μ s a lam Lam)
    (ha : AEStronglyMeasurable a (μ.restrict s)) {r : ℝ≥0∞} {g : X → EuclideanSpace ℝ n}
    (hg : MemLp g r (μ.restrict s)) :
    MemLp (fun x => toEuclideanCLM (𝕜 := ℝ) (a x) (g x)) r (μ.restrict s) := by
  refine (h.memLp_top_toEuclideanCLM ha).of_bilin (r := r)
    (fun A (v : EuclideanSpace ℝ n) => A v) 1 hg (continuous_fst.clm_apply continuous_snd)
    (.of_forall fun x => ?_)
  rw [one_mul]
  exact ContinuousLinearMap.le_opNNNorm _ _

namespace UniformlyEllipticOn

/-- The operators of a measurable coefficient field, uniformly elliptic on a measurable set `s`
with upper constant `Λ`, are essentially bounded on `s`. -/
theorem memLp_top_toEuclideanCLM (hell : UniformlyEllipticOn s a lam Lam) (hs : MeasurableSet s)
    (ha : AEStronglyMeasurable a (μ.restrict s)) :
    MemLp (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) ⊤ (μ.restrict s) :=
  (hell.isUniformlyEllipticAE hs.nullMeasurableSet).memLp_top_toEuclideanCLM ha

/-- The operators of a measurable, uniformly elliptic coefficient field are locally integrable. -/
theorem locallyIntegrable_toEuclideanCLM [TopologicalSpace X] [IsLocallyFiniteMeasure μ]
    (hell : UniformlyEllipticOn univ a lam Lam) (ha : AEStronglyMeasurable a μ) :
    LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ := by
  have h := hell.memLp_top_toEuclideanCLM MeasurableSet.univ (μ := μ)
    (by rwa [Measure.restrict_univ])
  rw [Measure.restrict_univ] at h
  exact h.locallyIntegrable le_top

/-- **Freezing at the average.** Let `a` be measurable and uniformly elliptic with constants
`λ, Λ` on a measurable set `s` of positive finite measure. If the mean oscillation of the operators
of `a` on `s` is at most `δ ≥ 0`, then there is a constant matrix `A`, elliptic with the same
constants, from which `a` deviates in mean on `s` by at most `δ`: the average of the operators
over `s`, which is elliptic since the elliptic operators form a closed convex set. -/
theorem exists_uniformlyEllipticOn_const_and_setAverage_le
    (hell : UniformlyEllipticOn s a lam Lam) (hs : MeasurableSet s)
    (ha : AEStronglyMeasurable a (μ.restrict s)) (h0 : μ s ≠ 0) (hfin : μ s ≠ ∞) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hosc : ⨍⁻ x in s, ‖toEuclideanCLM (𝕜 := ℝ) (a x) -
      ⨍ y in s, toEuclideanCLM (𝕜 := ℝ) (a y) ∂μ‖ₑ ∂μ ≤ ENNReal.ofReal δ) :
    ∃ A : Matrix n n ℝ, UniformlyEllipticOn s (fun _ => A) lam Lam ∧
      ⨍ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∂μ ≤ δ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hfin
  have hint : IntegrableOn (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) s μ :=
    (hell.memLp_top_toEuclideanCLM hs ha).integrable le_top
  set κ := ⨍ y in s, toEuclideanCLM (𝕜 := ℝ) (a y) ∂μ
  have hκ : κ ∈ ellipticCLMSet lam Lam := Convex.set_average_mem (convex_ellipticCLMSet lam Lam)
    (isClosed_ellipticCLMSet lam Lam) h0 hfin
    (ae_restrict_of_forall_mem hs fun x hx => (toEuclideanCLM_mem_ellipticCLMSet_iff _).2
      ((uniformlyEllipticOn_iff.1 hell).2.2 hx)) hint
  refine ⟨(toEuclideanCLM (𝕜 := ℝ)).symm κ,
    uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le
      fun _ _ => by rwa [StarAlgEquiv.apply_symm_apply], ?_⟩
  have hint' : IntegrableOn (fun x => toEuclideanCLM (𝕜 := ℝ) (a x) - κ) s μ :=
    hint.sub (integrableOn_const hfin)
  rw [setLAverage_enorm_eq_ofReal_setAverage_norm hint', ENNReal.ofReal_le_ofReal_iff hδ] at hosc
  simpa only [norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub,
    StarAlgEquiv.apply_symm_apply] using hosc

/-- **Freezing at the average, relative to a set.** Let `a` be measurable and uniformly elliptic
with constants `λ, Λ` on a measurable set `s`, with no condition off `s`, and let `t` have finite
measure. Then there is a constant matrix `A`, elliptic with the same constants, from which `a`
deviates in mean on `s ∩ t` at most twice as much as from any constant matrix `A₀`, elliptic or not:
`⨍_t 1_s ‖a - A‖ ≤ 2 ⨍_t 1_s ‖a - A₀‖`. The average of `a` over `s ∩ t` is such a matrix, unless
`s ∩ t` is null. -/
theorem exists_uniformlyEllipticOn_const_and_forall_setAverage_indicator_le
    (hell : UniformlyEllipticOn s a lam Lam) (hs : MeasurableSet s)
    (ha : AEStronglyMeasurable a (μ.restrict s)) {t : Set X} (hfin : μ t ≠ ∞) :
    ∃ A : Matrix n n ℝ, UniformlyEllipticOn univ (fun _ : X => A) lam Lam ∧ ∀ A₀ : Matrix n n ℝ,
      ⨍ x in t, s.indicator (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) x ∂μ ≤
        2 * ⨍ x in t, s.indicator
          (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A₀‖) x ∂μ := by
  set ν := μ.restrict t
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hfin
  rcases eq_or_ne (ν s) 0 with h0 | h0
  · -- Both integrands vanish almost everywhere on `t`.
    refine ⟨lam • 1, uniformlyEllipticOn_const_smul_one univ hell.pos le_rfl hell.le, fun A₀ => ?_⟩
    simp [average_congr (indicator_meas_zero h0), average_eq]
  have haν : AEStronglyMeasurable a (ν.restrict s) :=
    ha.mono_measure (Measure.restrict_mono_measure Measure.restrict_le_self s)
  have hint : IntegrableOn (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) s ν :=
    (hell.memLp_top_toEuclideanCLM hs haν).integrable le_top
  obtain ⟨A, hA, hle⟩ := hell.exists_uniformlyEllipticOn_const_and_setAverage_le hs haν h0
    (measure_ne_top ν s) (average_nonneg fun _ => norm_nonneg _)
    (setLAverage_enorm_eq_ofReal_setAverage_norm
      (hint.sub (integrableOn_const (measure_ne_top ν s)))).le
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h0
  refine ⟨A, hA.const_of_mem hx univ, fun A₀ => ?_⟩
  -- On `s`, the deviation from `A` is at most that from the average, hence twice that from `A₀`.
  have key : ∫ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ∂ν ≤
      2 * ∫ x in s, ‖matrixBilinearForm (a x) - matrixBilinearForm A₀‖ ∂ν := by
    have hs0 : 0 < (ν.real s)⁻¹ := inv_pos.2 (ENNReal.toReal_pos h0 (measure_ne_top ν s))
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, mul_le_mul_iff_right₀ hs0] at hle
    simpa only [norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub, Pi.sub_apply] using
      hle.trans (setIntegral_norm_sub_setAverage_le_two_mul (measure_ne_top ν s) hint
        (toEuclideanCLM (𝕜 := ℝ) A₀))
  rw [average_eq, average_eq, integral_indicator hs, integral_indicator hs, smul_eq_mul,
    smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left key (inv_nonneg.2 (measureReal_nonneg (μ := ν) (s := univ)))]

/-- **Uniform ellipticity passes to a continuous representative.** Let `a` be uniformly elliptic
with constants `λ, Λ` on an open set `s`, and let `a'` be continuous on `s` and equal to `a`
almost everywhere on `s`, for a measure positive on nonempty open sets. Then `a'` is uniformly
elliptic on `s` with the same constants: the points of `s` where the operator of `a'` leaves the
closed set of elliptic operators form an open set, which is null, hence empty. -/
theorem of_ae_eq_of_continuousOn [TopologicalSpace X] [OpensMeasurableSpace X]
    [μ.IsOpenPosMeasure] {a' : X → Matrix n n ℝ} (hell : UniformlyEllipticOn s a lam Lam)
    (hs : IsOpen s) (ha' : ContinuousOn a' s) (h : a' =ᵐ[μ.restrict s] a) :
    UniformlyEllipticOn s a' lam Lam := by
  refine uniformlyEllipticOn_of_forall_toEuclideanCLM_mem hell.pos hell.le fun x hx => ?_
  by_contra hx'
  -- The points of `s` where `a'` is not elliptic form a relatively open set containing `x`.
  obtain ⟨U, hU, hUs⟩ := continuousOn_iff'.1
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn ha') _
    (isClosed_ellipticCLMSet (n := n) lam Lam).isOpen_compl
  have hxU : x ∈ U ∩ s := by
    rw [← hUs]
    exact ⟨hx', hx⟩
  -- Almost every point of `s` is one where `a' = a` is elliptic, so this set is null.
  have hae : ∀ᵐ y ∂μ, y ∈ s → toEuclideanCLM (𝕜 := ℝ) (a' y) ∈ ellipticCLMSet lam Lam := by
    refine (ae_restrict_iff' hs.measurableSet).1 ?_
    filter_upwards [h, ae_restrict_mem hs.measurableSet] with y hy hys
    rw [hy]
    exact (toEuclideanCLM_mem_ellipticCLMSet_iff _).2 ((uniformlyEllipticOn_iff.1 hell).2.2 hys)
  have hnull : μ (U ∩ s) = 0 := measure_eq_zero_iff_ae_notMem.2 <| hae.mono fun y hy hyU => by
    rw [← hUs] at hyU
    exact hyU.1 (hy hyU.2)
  exact ((hU.inter hs).measure_pos μ ⟨x, hxU⟩).ne' hnull

end UniformlyEllipticOn

end PDE

end TauCeti
