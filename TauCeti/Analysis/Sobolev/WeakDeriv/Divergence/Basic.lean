/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner

/-!
# Weak divergence and solenoidal fields

On an open set, weak divergence is defined by pairing a locally integrable vector field with
scalar test gradients. The field is solenoidal if these pairings vanish. The predicate supports
restriction and changes of representative, and agrees with the trace when the field has a weak
Fréchet derivative. Against an additive Haar measure it therefore recovers classical divergence
for a continuously differentiable field. In particular, the kernel of divergence on test
fields consists exactly of the weakly solenoidal test fields. In a weak equation tested against
test functions on `Ω`, a datum `h - div u` with `u` of weak divergence `g` is the single datum
`h - g` (`TauCeti.HasWeakDivergenceOn.setIntegral_inner_gradient_add_setIntegral_mul_eq`).

A field `u • e` pointing in a fixed direction `e` has as weak divergence the weak derivative of `u`
in the direction `e`. So, against an additive Haar measure, it is solenoidal as soon as the scalar
`u` is locally integrable on the open set and locally constant along the lines parallel to `e`
through it, with no further regularity of `u` across them, as for the shear `(g(x₂), 0)` of the
plane.

Solenoidality is preserved under uniformly bounded almost everywhere limits
(`TauCeti.IsSolenoidalOn.of_tendsto`).
-/

public section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Distributions Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {Ω Ω' : Opens E} {u v : E → E} {g h : E → ℝ}

section Basic

variable [CompleteSpace E]

/-- The locally integrable field `u` has weak divergence `g` on `Ω` with respect to `μ` if
`∫ ⟪u, ∇φ⟫ ∂μ = -∫ φ g ∂μ` for every scalar test function on `Ω`. This gives the usual
distributional divergence when `μ` is an additive Haar measure. -/
def HasWeakDivergenceOn (μ : Measure E) (Ω : Opens E) (u : E → E) (g : E → ℝ) : Prop :=
  LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = -∫ x, φ x * g x ∂μ

/-- The defining conditions for weak divergence, expressed using scalar test functions. -/
theorem hasWeakDivergenceOn_iff :
    HasWeakDivergenceOn μ Ω u g ↔ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn g Ω μ ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = -∫ x, φ x * g x ∂μ :=
  (Iff.rfl)

/-- A solenoidal field is locally integrable and has weak divergence zero on `Ω`. -/
def IsSolenoidalOn (μ : Measure E) (Ω : Opens E) (u : E → E) : Prop :=
  HasWeakDivergenceOn μ Ω u 0

/-- Solenoidality is weak divergence zero. -/
theorem isSolenoidalOn_iff_hasWeakDivergenceOn :
    IsSolenoidalOn μ Ω u ↔ HasWeakDivergenceOn μ Ω u 0 :=
  (Iff.rfl)

/-- A field is solenoidal exactly when it is locally integrable and annihilates scalar test
gradients under integration. -/
theorem isSolenoidalOn_iff :
    IsSolenoidalOn μ Ω u ↔
      LocallyIntegrableOn u Ω μ ∧ ∀ φ : 𝓓(Ω, ℝ), ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  have hzero : LocallyIntegrableOn (0 : E → ℝ) Ω μ := locallyIntegrableOn_zero
  simp [isSolenoidalOn_iff_hasWeakDivergenceOn, hasWeakDivergenceOn_iff, hzero]

namespace HasWeakDivergenceOn

/-- A field with a weak divergence is locally integrable on the open set. -/
theorem locallyIntegrableOn (hu : HasWeakDivergenceOn μ Ω u g) : LocallyIntegrableOn u Ω μ :=
  hu.1

/-- The weak divergence is locally integrable on the open set. -/
theorem locallyIntegrableOn_divergence (hu : HasWeakDivergenceOn μ Ω u g) :
    LocallyIntegrableOn g Ω μ :=
  hu.2.1

/-- The integration-by-parts identity pairing the field with a scalar test gradient. -/
theorem integral_inner_gradient_eq_neg_integral_mul (hu : HasWeakDivergenceOn μ Ω u g)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = -∫ x, φ x * g x ∂μ :=
  hu.2.2 φ

/-- A weak divergence restricts to smaller open sets. -/
theorem mono (hu : HasWeakDivergenceOn μ Ω u g) (hΩ : Ω' ≤ Ω) : HasWeakDivergenceOn μ Ω' u g :=
  ⟨hu.locallyIntegrableOn.mono_set hΩ, hu.locallyIntegrableOn_divergence.mono_set hΩ,
    fun φ ↦ hu.integral_inner_gradient_eq_neg_integral_mul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- Almost-everywhere changes of the field and of its divergence on `Ω` preserve weak divergence. -/
theorem congr_ae (hu : HasWeakDivergenceOn μ Ω u g) (huv : u =ᵐ[μ.restrict Ω] v)
    (hgh : g =ᵐ[μ.restrict Ω] h) : HasWeakDivergenceOn μ Ω v h := by
  refine ⟨hu.locallyIntegrableOn.congr huv, hu.locallyIntegrableOn_divergence.congr hgh, fun φ ↦ ?_⟩
  have hfield : ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = ∫ x, ⟪v x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict huv] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [hx hxΩ]
    · rw [gradient_of_notMem_tsupport (fun hmem ↦ hxΩ (φ.tsupport_subset hmem))]
      simp
  have hdiv : ∫ x, φ x * g x ∂μ = ∫ x, φ x * h x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hgh] with x hx
    by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [hx hxΩ]
    · simp [φ.zero_on_compl hxΩ]
  rw [← hfield, ← hdiv, hu.integral_inner_gradient_eq_neg_integral_mul]

/-- The zero field has weak divergence zero. -/
@[simp]
theorem zero : HasWeakDivergenceOn μ Ω (0 : E → E) 0 := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
  simp

/-- Negating a vector field negates its weak divergence. -/
theorem neg (hu : HasWeakDivergenceOn μ Ω u g) : HasWeakDivergenceOn μ Ω (-u) (-g) := by
  refine ⟨hu.locallyIntegrableOn.neg, hu.locallyIntegrableOn_divergence.neg, fun φ ↦ ?_⟩
  simp only [Pi.neg_apply, inner_neg_left, mul_neg, integral_neg,
    hu.integral_inner_gradient_eq_neg_integral_mul]

/-- Multiplying a field by a constant scales its weak divergence by that constant. -/
theorem const_smul (hu : HasWeakDivergenceOn μ Ω u g) (c : ℝ) :
    HasWeakDivergenceOn μ Ω (c • u) (c • g) := by
  refine ⟨hu.locallyIntegrableOn.smul c, hu.locallyIntegrableOn_divergence.smul c, fun φ ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_left_comm (φ _),
    integral_const_mul, hu.integral_inner_gradient_eq_neg_integral_mul, mul_neg]

variable [OpensMeasurableSpace E]

/-- The divergence of the sum is the sum of the weak divergences. -/
theorem add (hu : HasWeakDivergenceOn μ Ω u g) (hv : HasWeakDivergenceOn μ Ω v h) :
    HasWeakDivergenceOn μ Ω (u + v) (g + h) := by
  refine ⟨hu.locallyIntegrableOn.add hv.locallyIntegrableOn,
    hu.locallyIntegrableOn_divergence.add hv.locallyIntegrableOn_divergence, fun φ ↦ ?_⟩
  have hinner {w : E → E} (hw : LocallyIntegrableOn w Ω μ) :
      Integrable (fun x ↦ ⟪w x, ∇ (φ : E → ℝ) x⟫_ℝ) μ := by
    simpa only [real_inner_comm, TestFunction.gradientCLM_apply] using
      (TestFunction.gradientCLM φ).integrable_inner hw
  have hmul {q : E → ℝ} (hq : LocallyIntegrableOn q Ω μ) :
      Integrable (fun x ↦ φ x * q x) μ := by
    simpa only [smul_eq_mul] using φ.integrable_smul hq
  simp only [Pi.add_apply, inner_add_left, mul_add]
  rw [integral_add (hinner hu.locallyIntegrableOn) (hinner hv.locallyIntegrableOn),
    integral_add (hmul hu.locallyIntegrableOn_divergence) (hmul hv.locallyIntegrableOn_divergence),
    hu.integral_inner_gradient_eq_neg_integral_mul, hv.integral_inner_gradient_eq_neg_integral_mul,
    neg_add]

/-- The weak divergence of a difference is the difference of the weak divergences. -/
theorem sub (hu : HasWeakDivergenceOn μ Ω u g) (hv : HasWeakDivergenceOn μ Ω v h) :
    HasWeakDivergenceOn μ Ω (u - v) (g - h) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Weak divergence commutes with finite sums. -/
theorem sum {ι : Type*} {w : ι → E → E} {q : ι → E → ℝ} (s : Finset ι)
    (hs : ∀ i ∈ s, HasWeakDivergenceOn μ Ω (w i) (q i)) :
    HasWeakDivergenceOn μ Ω (∑ i ∈ s, w i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (μ := μ) (Ω := Ω))
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hs a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

/-- **A divergence datum is a zeroth-order datum.** If `u` has weak divergence `g` on `Ω` and `h`
is locally integrable on `Ω`, then for every test function `φ` on `Ω`

`∫_Ω ⟪u, ∇φ⟫ + ∫_Ω h φ = ∫_Ω (h - g) φ`.

So a weak equation with right-hand side `h - div u` is the weak equation with the single datum
`h - g`. -/
theorem setIntegral_inner_gradient_add_setIntegral_mul_eq (hu : HasWeakDivergenceOn μ Ω u g)
    (hh : LocallyIntegrableOn h Ω μ) (φ : 𝓓(Ω, ℝ)) :
    (∫ x in Ω, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) + ∫ x in Ω, h x * φ x ∂μ =
      ∫ x in Ω, (h x - g x) * φ x ∂μ := by
  have hΩ (q : E → ℝ) : ∫ x in Ω, q x * φ x ∂μ = ∫ x, φ x * q x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [φ.zero_on_compl hx]]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  have hmul {q : E → ℝ} (hq : LocallyIntegrableOn q Ω μ) : Integrable (fun x ↦ φ x * q x) μ := by
    simpa only [smul_eq_mul] using φ.integrable_smul hq
  rw [hΩ h, hΩ fun x ↦ h x - g x, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [gradient_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem), inner_zero_right],
    hu.integral_inner_gradient_eq_neg_integral_mul]
  simp only [mul_sub]
  rw [integral_sub (hmul hh) (hmul hu.locallyIntegrableOn_divergence)]
  ring

end HasWeakDivergenceOn

namespace IsSolenoidalOn

/-- The zero field is solenoidal on every open set. -/
@[simp]
theorem zero : IsSolenoidalOn μ Ω (0 : E → E) :=
  isSolenoidalOn_iff_hasWeakDivergenceOn.mpr HasWeakDivergenceOn.zero

/-- Solenoidality is preserved when restricting the open set. -/
theorem mono (hu : IsSolenoidalOn μ Ω u) (hΩ : Ω' ≤ Ω) : IsSolenoidalOn μ Ω' u :=
  HasWeakDivergenceOn.mono hu hΩ

/-- Changing the field almost everywhere on the open set preserves solenoidality. -/
theorem congr_ae (hu : IsSolenoidalOn μ Ω u) (huv : u =ᵐ[μ.restrict Ω] v) :
    IsSolenoidalOn μ Ω v :=
  HasWeakDivergenceOn.congr_ae hu huv .rfl

/-- The negative of a solenoidal field is solenoidal. -/
theorem neg (hu : IsSolenoidalOn μ Ω u) : IsSolenoidalOn μ Ω (-u) := by
  rw [isSolenoidalOn_iff_hasWeakDivergenceOn]
  simpa only [neg_zero] using HasWeakDivergenceOn.neg hu

/-- Scalar multiplication by a constant preserves solenoidality. -/
theorem const_smul (hu : IsSolenoidalOn μ Ω u) (c : ℝ) : IsSolenoidalOn μ Ω (c • u) := by
  rw [isSolenoidalOn_iff_hasWeakDivergenceOn]
  simpa only [smul_zero] using HasWeakDivergenceOn.const_smul hu c

/-- A sum of solenoidal fields is solenoidal. -/
theorem add [OpensMeasurableSpace E] (hu : IsSolenoidalOn μ Ω u) (hv : IsSolenoidalOn μ Ω v) :
    IsSolenoidalOn μ Ω (u + v) := by
  rw [isSolenoidalOn_iff_hasWeakDivergenceOn]
  simpa only [add_zero] using HasWeakDivergenceOn.add hu hv

/-- The difference of two solenoidal fields is solenoidal. -/
theorem sub [OpensMeasurableSpace E] (hu : IsSolenoidalOn μ Ω u) (hv : IsSolenoidalOn μ Ω v) :
    IsSolenoidalOn μ Ω (u - v) := by
  rw [isSolenoidalOn_iff_hasWeakDivergenceOn]
  simpa only [sub_zero] using HasWeakDivergenceOn.sub hu hv

/-- A finite sum of solenoidal fields is solenoidal. -/
theorem sum [OpensMeasurableSpace E] {ι : Type*} {w : ι → E → E} (s : Finset ι)
    (hs : ∀ i ∈ s, IsSolenoidalOn μ Ω (w i)) : IsSolenoidalOn μ Ω (∑ i ∈ s, w i) := by
  rw [isSolenoidalOn_iff_hasWeakDivergenceOn]
  simpa only [Finset.sum_const_zero] using
    (HasWeakDivergenceOn.sum (q := fun _ ↦ 0) s fun i hi ↦
      isSolenoidalOn_iff_hasWeakDivergenceOn.mp (hs i hi))

/-- **Solenoidality passes to bounded limits.** If solenoidal fields `w i` are uniformly bounded
and converge almost everywhere along a countably generated filter to a field `v`, then `v` is
solenoidal on `Ω`: it is bounded, hence locally integrable, and the pairings with test gradients
pass to the limit by dominated convergence. -/
theorem of_tendsto [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {w : ι → E → E} {C : ℝ}
    (hw : ∀ i, IsSolenoidalOn μ Ω (w i)) (hwm : ∀ i, AEStronglyMeasurable (w i) μ)
    (hC : ∀ i, ∀ᵐ x ∂μ, ‖w i x‖ ≤ C) (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (w · x) l (𝓝 (v x))) :
    IsSolenoidalOn μ Ω v := by
  have hvm : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto_ae l hwm hlim
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hvC : ∀ᵐ x ∂μ, ‖v x‖ ≤ C := by
    filter_upwards [hlim, ae_all_iff.2 fun n ↦ hC (u n)] with x hx hxC
    exact le_of_tendsto' (hx.comp hu).norm hxC
  have hv : LocallyIntegrable v μ := fun x ↦ by
    obtain ⟨U, hU, hμU⟩ := μ.finiteAt_nhds x
    exact ⟨U, hU, Measure.integrableOn_of_bounded hμU.ne hvm (ae_restrict_of_ae hvC)⟩
  refine isSolenoidalOn_iff.2 ⟨hv.locallyIntegrableOn Ω, fun φ ↦ ?_⟩
  have hg : Continuous (∇ (φ : E → ℝ)) := by
    simpa using (TestFunction.gradientCLM φ : 𝓓(Ω, E)).continuous
  have hgc : HasCompactSupport (∇ (φ : E → ℝ)) := by
    simpa using (TestFunction.gradientCLM φ : 𝓓(Ω, E)).hasCompactSupport
  have hgi : Integrable (∇ (φ : E → ℝ)) μ := hg.integrable_of_hasCompactSupport hgc
  have hbound : Integrable (fun x ↦ C * ‖∇ (φ : E → ℝ) x‖) μ := hgi.norm.const_mul C
  have h := tendsto_integral_filter_of_dominated_convergence (l := l)
    (F := fun i x ↦ ⟪w i x, ∇ (φ : E → ℝ) x⟫_ℝ) (f := fun x ↦ ⟪v x, ∇ (φ : E → ℝ) x⟫_ℝ) _
    (.of_forall fun i ↦ (hwm i).inner hgi.aestronglyMeasurable)
    (.of_forall fun i ↦ (hC i).mono fun x hx ↦ (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) hbound
    (hlim.mono fun x hx ↦ hx.inner tendsto_const_nhds)
  refine tendsto_nhds_unique h ?_
  simp only [(isSolenoidalOn_iff.1 (hw _)).2 φ, tendsto_const_nhds]

end IsSolenoidalOn

/-- If the scalar field `u` has weak derivative `u'` in the direction `e`, then the vector field
`u • e` has weak divergence `u'`. -/
theorem HasWeakLineDerivOn.hasWeakDivergenceOn_smul_const {u u' : E → ℝ} {e : E}
    (hu : HasWeakLineDerivOn μ Ω u u' e) :
    HasWeakDivergenceOn μ Ω (fun x ↦ u x • e) u' := by
  have hfield : LocallyIntegrableOn (fun x ↦ u x • e) Ω μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ e).locallyIntegrableOn_comp hu.locallyIntegrableOn
  refine ⟨hfield, hu.locallyIntegrableOn_deriv, fun φ ↦ ?_⟩
  have hφ : Differentiable ℝ (φ : E → ℝ) := φ.contDiff.differentiable (by simp)
  simpa [real_inner_smul_left, inner_gradient_right, (hφ _).lineDeriv_eq_fderiv, mul_comm] using
    hu.integral_lineDeriv_smul_eq_neg_integral_smul φ

end Basic

variable [FiniteDimensional ℝ E]

/-- The trace of a weak Fréchet derivative is a weak divergence. -/
theorem HasWeakFDerivOn.hasWeakDivergenceOn [OpensMeasurableSpace E] {U : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn μ Ω u U) :
    HasWeakDivergenceOn μ Ω u (fun x ↦ LinearMap.trace ℝ E (U x)) := by
  refine ⟨hu.locallyIntegrableOn, ?_, fun φ ↦ ?_⟩
  · simpa only [Function.comp_def, traceCLM_apply] using
      (traceCLM ℝ E).locallyIntegrableOn_comp hu.locallyIntegrableOn_deriv
  · simpa only [real_inner_comm, smul_eq_mul] using
      hu.integral_inner_gradient_eq_neg_integral_smul_trace φ

variable [BorelSpace E]

/-- Two weak divergences of the same field agree almost everywhere on the open set. -/
theorem HasWeakDivergenceOn.ae_eq (hu : HasWeakDivergenceOn μ Ω u g)
    (hv : HasWeakDivergenceOn μ Ω u h) : g =ᵐ[μ.restrict Ω] h := by
  apply Distribution.ofFun_injective (n := ⊤)
    hu.locallyIntegrableOn_divergence hv.locallyIntegrableOn_divergence
  ext φ
  rw [Distribution.ofFun_apply hu.locallyIntegrableOn_divergence,
    Distribution.ofFun_apply hv.locallyIntegrableOn_divergence]
  exact neg_injective ((hu.integral_inner_gradient_eq_neg_integral_mul φ).symm.trans
    (hv.integral_inner_gradient_eq_neg_integral_mul φ))

/-- The weak derivative of a solenoidal field is trace-free almost everywhere on the open set. -/
theorem HasWeakFDerivOn.ae_trace_eq_zero_of_isSolenoidalOn {U : E → E →L[ℝ] E}
    (hu : HasWeakFDerivOn μ Ω u U) (hdiv : IsSolenoidalOn μ Ω u) :
    ∀ᵐ x ∂μ.restrict Ω, LinearMap.trace ℝ E (U x) = 0 := by
  filter_upwards [hu.hasWeakDivergenceOn.ae_eq (isSolenoidalOn_iff_hasWeakDivergenceOn.1 hdiv)]
    with x hx
  rwa [Pi.zero_apply] at hx

variable [μ.IsAddHaarMeasure]

/-- The weak divergence of a `C¹` field is the trace of its classical derivative. -/
theorem _root_.ContDiffOn.hasWeakDivergenceOn (hu : ContDiffOn ℝ 1 u Ω) :
    HasWeakDivergenceOn μ Ω u (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ u x)) :=
  hu.hasWeakFDerivOn_fderiv.hasWeakDivergenceOn

/-- A `C¹` field is solenoidal exactly when its classical divergence vanishes throughout the
open set. -/
theorem _root_.ContDiffOn.isSolenoidalOn_iff (hu : ContDiffOn ℝ 1 u Ω) :
    IsSolenoidalOn μ Ω u ↔ ∀ x ∈ (Ω : Set E), LinearMap.trace ℝ E (fderiv ℝ u x) = 0 := by
  have hdiv := hu.hasWeakDivergenceOn (μ := μ)
  rw [isSolenoidalOn_iff_hasWeakDivergenceOn]
  constructor
  · intro hzero
    refine Measure.eqOn_open_of_ae_eq (hdiv.ae_eq hzero) Ω.isOpen ?_ continuousOn_const
    simpa only [Function.comp_def, traceCLM_apply] using
      (traceCLM ℝ E).continuous.comp_continuousOn
        (hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  · intro hzero
    exact hdiv.congr_ae .rfl (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hzero)

/-- A locally integrable scalar `f` that is locally constant along the lines in the direction `e`
through each point of the open set makes `f • e` solenoidal there, with no further regularity of `f`
across these lines and no condition on `f` outside the open set. -/
theorem
  _root_.MeasureTheory.LocallyIntegrableOn.isSolenoidalOn_smul_const_of_forall_eventuallyEq_add_smul
    {f : E → ℝ} {e : E} (hf : LocallyIntegrableOn f Ω μ)
    (hfe : ∀ x ∈ (Ω : Set E), ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • e) = f x) :
    IsSolenoidalOn μ Ω (fun x ↦ f x • e) :=
  HasWeakLineDerivOn.hasWeakDivergenceOn_smul_const
    (hasWeakLineDerivOn_of_hasLineDerivAt hf locallyIntegrableOn_zero fun x hx ↦
      (hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq (hfe x hx))

end TauCeti

namespace TestFunction

open MeasureTheory Set TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A test field belongs to the kernel of divergence exactly when its underlying field is
weakly solenoidal. -/
theorem mem_solenoidalSubmodule_iff_isSolenoidalOn {φ : 𝓓(Ω, E)} :
    φ ∈ solenoidalSubmodule Ω ↔ TauCeti.IsSolenoidalOn μ Ω (φ : E → E) := by
  have hφ : ContDiffOn ℝ 1 (φ : E → E) Ω := (φ.contDiff.of_le (by simp)).contDiffOn
  rw [hφ.isSolenoidalOn_iff, mem_solenoidalSubmodule_iff]
  constructor
  · intro h x _
    simpa only [divergenceCLM_apply, FunLike.coe_zero, Pi.zero_apply] using congrArg (· x) h
  · intro h
    ext x
    by_cases hx : x ∈ (Ω : Set E)
    · simpa only [divergenceCLM_apply, FunLike.coe_zero, Pi.zero_apply] using h x hx
    · rw [(divergenceCLM φ).zero_on_compl hx, FunLike.coe_zero, Pi.zero_apply]

end TestFunction
