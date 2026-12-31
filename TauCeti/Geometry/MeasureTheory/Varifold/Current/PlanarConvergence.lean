/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.AffinePlane
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Geometry.MeasureTheory.Varifold.Current.Basic
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.InnerProductSpace.Projection.ExteriorOverlap
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.MeasureTheory.Measure.Vague.AffineSubspace
import TauCeti.Topology.Algebra.Support

/-!
# Tilt excess from convergence to a plane

The constant form dual to an oriented orthonormal frame controls the squared operator-norm
distance to its plane. After insertion of a smooth cutoff, the resulting bound is the
difference between a mass integral and a current evaluation; a multiplicity-one affine
plane makes this difference vanish
(`Distribution.affinePlaneCurrent_planeCalibrationTest`). This gives vanishing normalized
tilt on relatively compact sets, in particular on interior balls, when the currents converge to a
multiplicity-one plane and so do their mass integrals of smooth compactly supported functions. The
normalized mass of a ball centered on the plane converges to one by vague convergence.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti exteriorPower
open scoped CompactlySupported Distributions ENNReal InnerProductSpace Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} {n : ℕ∞}

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

local notation "G" => Euclidean.grassmannian ℝ E k
local notation "C" => 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

private theorem integral_mul_norm_sub_starProjection_sq_frameVarifold {μ : Measure Ω}
    {τ : E → Fin k → E} (hτ : Measurable τ) (hτi : ∀ᵐ x : Ω ∂μ, LinearIndependent ℝ (τ x))
    (u : Fin k → E) (χ : 𝓓(Ω, ℝ)) :
    (∫ q : Ω × G, χ q.1 *
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
          ∂frameVarifold μ τ) =
      ∫ x : Ω, χ x * ‖(Submodule.span ℝ (range (τ x))).starProjection -
        (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂μ := by
  let U := Submodule.span ℝ (range u)
  let f : Ω × (E →L[ℝ] E) → ℝ := fun q ↦ χ q.1 * ‖q.2 - U.starProjection‖ ^ 2
  have hf : Continuous f :=
    ((χ.continuous.comp continuous_subtypeVal).comp continuous_fst).mul
      ((continuous_snd.sub continuous_const).norm.pow 2)
  -- Name the ambient integrand and its subtype pullback so integral_map can match it.
  change (∫ q, f ((Prod.map id Subtype.val : Ω × G → Ω × (E →L[ℝ] E)) q)
    ∂frameVarifold μ τ) = _
  rw [← Euclidean.measurableEmbedding_prodMap_id_subtypeVal.integral_map f,
    map_prodMap_subtypeVal_frameVarifold μ hτ hτi,
    integral_map_of_stronglyMeasurable (measurable_frameLift hτ) hf.stronglyMeasurable]
  simp only [f, frameLift_apply, U]

/-- A nonnegative smooth cutoff of the squared projection tilt of an integer-rectifiable current
is bounded by twice the degree times its localized calibration deficit. Both terms in the deficit
use the same cutoff. -/
theorem IsIntegerRectifiable.integral_mul_norm_sub_starProjection_sq_le {T : C}
    (hT : IsIntegerRectifiable T) {u : Fin k → E} (hu : Orthonormal ℝ u)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, 0 ≤ χ x) :
    (∫ q : Ω × G, χ q.1 *
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂hT.toVarifold) ≤
      (2 * k : ℝ) * ((∫ x : Ω, χ x ∂massMeasure T) - T (planeCalibrationTest u χ)) := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  let F : E → ℝ := fun x ↦ ‖(Submodule.span ℝ (range (τ x))).starProjection -
    (Submodule.span ℝ (range u)).starProjection‖ ^ 2
  have hn : ∀ᵐ x : Ω ∂massMeasure T, θ x ≠ 0 := by
    rw [hTf]
    exact ae_ne_zero_massMeasure_frameCurrent_intCast hθm hθ hτ hτo
  have heq := integral_mul_norm_sub_starProjection_sq_frameVarifold hτ
    (hn.mono fun x hx ↦ (hτo x hx).linearIndependent) u χ
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf, heq]
  -- F abbreviates the projection gap under the integral; there is no equality to rewrite.
  change (∫ x : Ω, χ x * F x ∂massMeasure T) ≤ _
  have hτo' : ∀ x, (θ x : ℝ) ≠ 0 → Orthonormal ℝ (τ x) :=
    fun x hx ↦ hτo x (by exact_mod_cast hx)
  have hχΩ : Function.support χ ⊆ Ω := (subset_tsupport _).trans χ.tsupport_subset
  have hmassχ : (∫ x : Ω, χ x ∂massMeasure (frameCurrent (fun x ↦ (θ x : ℝ)) τ : C)) =
      ∫ x, |(θ x : ℝ)| * χ x ∂μHE[k] := by
    simpa only [smul_eq_mul] using
      integral_massMeasure_frameCurrent_of_support_subset hθ hτ hτo' hχΩ
  have hmassF := integral_massMeasure_frameCurrent_of_support_subset (n := (⊤ : ℕ∞)) hθ hτ hτo'
    ((Function.support_mul_subset_left (fun x ↦ χ x) F).trans hχΩ)
  simp only [smul_eq_mul] at hmassF
  rw [hTf, hmassF, hmassχ]
  have hiχ : Integrable (fun x ↦ |(θ x : ℝ)| * χ x) μHE[k] :=
    hθ.norm.integrable_smul_right_of_hasCompactSupport χ.continuous.continuousOn
      χ.hasCompactSupport χ.tsupport_subset
  have hiψ := integrable_frameCurrent_integrand hθ hτ hτo' (planeCalibrationTest u χ)
  rw [frameCurrent_apply hθ hτ hτo', ← integral_sub hiχ hiψ, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_)
    ((hiχ.sub hiψ).const_mul _) (ae_of_all _ fun x ↦ ?_)
  · exact mul_nonneg (abs_nonneg _) (mul_nonneg (hχ _) (sq_nonneg _))
  · simp only [planeCalibrationTest_apply]
    by_cases hz : θ x = 0
    · simp [hz]
    let c := ⟪ιMulti ℝ k u, ιMulti ℝ k (τ x)⟫_ℝ
    have hf : F x ≤ k * (1 - c ^ 2) :=
      hu.norm_starProjection_span_range_sub_sq_le (hτo x hz)
    -- Name the exterior overlap c in the pointwise deficit, matching the scalar bound.
    change |(θ x : ℝ)| * (χ x * F x) ≤ 2 * k * (|(θ x : ℝ)| * χ x - θ x * (χ x * c))
    calc
      _ ≤ |(θ x : ℝ)| * (χ x * (k * (1 - c ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (hχ x)) (abs_nonneg _)
      _ = χ x * k * (|(θ x : ℝ)| * (1 - c ^ 2)) := by ring
      _ ≤ χ x * k * (2 * (|(θ x : ℝ)| - θ x * c)) :=
        mul_le_mul_of_nonneg_left (abs_mul_one_sub_sq_le_two_mul_abs_sub_mul _ _)
          (mul_nonneg (hχ x) (Nat.cast_nonneg _))
      _ = _ := by ring

private theorem integral_norm_sub_starProjection_sq_le_weighted {T : C}
    (hT : IsIntegerRectifiable T)
    (u : Fin k → E) {s : Set E} (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (hχs : ∀ x ∈ s, 1 ≤ χ x) :
    (∫ q : Ω × G in {q | (q.1 : E) ∈ s},
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂hT.toVarifold) ≤
      ∫ q : Ω × G, χ q.1 *
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂hT.toVarifold := by
  let f : Ω × G → ℝ := fun q ↦
    ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
  have hf : Continuous f :=
    (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hc : Continuous (fun q : Ω × G ↦ χ q.1 * f q) :=
    ((χ.continuous.comp continuous_subtypeVal).comp continuous_fst).mul hf
  have hχc : HasCompactSupport (fun x : Ω ↦ χ x) :=
    χ.hasCompactSupport.comp_subtypeVal χ.tsupport_subset
  have hcs : HasCompactSupport (fun q : Ω × G ↦ χ q.1 * f q) := by
    refine HasCompactSupport.intro' (K := tsupport (fun x : Ω ↦ χ x) ×ˢ (univ : Set G))
      (hχc.isCompact.prod isCompact_univ) ((isClosed_tsupport _).prod isClosed_univ) ?_
    intro q hq
    have hqχ : q.1 ∉ tsupport (fun x : Ω ↦ χ x) := fun h ↦ hq ⟨h, mem_univ _⟩
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hqχ) _
  let : IsFiniteMeasureOnCompacts hT.toVarifold :=
    IsIntegerRectifiable.isFiniteMeasureOnCompacts_toVarifold hT
  have hi := hc.integrable_of_hasCompactSupport hcs (μ := hT.toVarifold)
  -- `s` need not be measurable, but the set where the integrands compare is closed.
  have hle : ∀ᵐ q ∂hT.toVarifold.restrict {q : Ω × G | (q.1 : E) ∈ s}, f q ≤ χ q.1 * f q :=
    (ae_restrict_iff (isClosed_le hf hc).measurableSet).2 (ae_of_all _ fun q hq ↦
      le_mul_of_one_le_left (sq_nonneg _) (hχs _ hq))
  exact (integral_mono_of_nonneg (ae_of_all _ fun q ↦ sq_nonneg _) hi.restrict hle).trans
    (setIntegral_le_integral hi (ae_of_all _ fun q ↦ mul_nonneg (hχ _) (sq_nonneg _)))

/-- Weak convergence to a multiplicity-one affine plane, together with convergence of the mass
integrals of smooth compactly supported functions, forces the squared projection tilt to vanish on
every set, measurable or not, whose closure is a compact subset of the domain. -/
theorem tendsto_setIntegral_norm_sub_starProjection_sq_of_affinePlaneCurrent
    {ι : Type*} {l : Filter ι}
    {T : ι → C} (hT : ∀ i, IsIntegerRectifiable (T i)) {a : E} {u : Fin k → E}
    (hu : Orthonormal ℝ u) {s : Set E} (hs : IsCompact (closure s)) (hsΩ : closure s ⊆ Ω)
    (hcurrent : ∀ ω, Tendsto (fun i ↦ T i ω) l (𝓝 (affinePlaneCurrent Ω a u ω)))
    (hmass : ∀ χ : 𝓓(Ω, ℝ), Tendsto (fun i ↦ ∫ x : Ω, χ x ∂massMeasure (T i)) l
      (𝓝 (∫ x : Ω, χ x ∂massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u)))) :
    Tendsto (fun i ↦ ∫ q : Ω × G in {q | (q.1 : E) ∈ s},
      ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
        ∂(hT i).toVarifold) l (𝓝 0) := by
  obtain ⟨χ, hχ, hχ1, _⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω := Ω)
      hs (Ω.isOpen.mem_nhdsSet.2 hsΩ) hsΩ
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ (hχ x).1
  have hχs : ∀ x ∈ s, 1 ≤ χ x := fun x hx ↦ (hχ1.self_of_nhdsSet x (subset_closure hx)).ge
  have hdef := ((hmass χ).sub (hcurrent (planeCalibrationTest u χ))).const_mul (2 * k : ℝ)
  rw [affinePlaneCurrent_planeCalibrationTest hu a χ, sub_self, mul_zero] at hdef
  exact squeeze_zero (fun i ↦ integral_nonneg fun q ↦ sq_nonneg _)
    (fun i ↦ (integral_norm_sub_starProjection_sq_le_weighted (hT i) u χ hχ0 hχs).trans
      ((hT i).integral_mul_norm_sub_starProjection_sq_le hu χ hχ0)) hdef

/-- Weak convergence to a multiplicity-one affine plane, together with convergence of the mass
integrals of smooth compactly supported functions, forces the normalized squared projection tilt to
vanish on each interior ball, centered on the plane or not. -/
theorem tendsto_tilt_of_affinePlaneCurrent {ι : Type*} {l : Filter ι}
    {T : ι → C} (hT : ∀ i, IsIntegerRectifiable (T i)) {a x : E} {u : Fin k → E}
    (hu : Orthonormal ℝ u) {r : ℝ} (hrΩ : closedBall x r ⊆ Ω)
    (hcurrent : ∀ ω, Tendsto (fun i ↦ T i ω) l (𝓝 (affinePlaneCurrent Ω a u ω)))
    (hmass : ∀ χ : 𝓓(Ω, ℝ), Tendsto (fun i ↦ ∫ y : Ω, χ y ∂massMeasure (T i)) l
      (𝓝 (∫ y : Ω, χ y ∂massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u)))) :
    Tendsto (fun i ↦ (r ^ k)⁻¹ *
      ∫ q : Ω × G in {q | (q.1 : E) ∈ ball x r},
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
          ∂(hT i).toVarifold) l (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_setIntegral_norm_sub_starProjection_sq_of_affinePlaneCurrent
    hT hu
    ((isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans hrΩ) hcurrent hmass).const_mul ((r ^ k)⁻¹)

/-- Vague mass convergence to a multiplicity-one affine plane forces the normalized mass ratio
on each positive-radius interior ball centered at a point of that plane to converge to one. -/
theorem tendsto_real_preimage_ball_div_sub_one_of_affinePlaneCurrent
    {ι : Type*} {l : Filter ι} {n m : ℕ∞}
    {T : ι → (𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)} {a x : E} {u : Fin k → E}
    (hu : Orthonormal ℝ u) (hx : x ∈ AffineSubspace.mk' a (Submodule.span ℝ (range u)))
    {r : ℝ} (hr : 0 < r) (hrΩ : closedBall x r ⊆ Ω)
    (hmass : ∀ f : Ω → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ y, f y ∂massMeasure (T i)) l
        (𝓝 (∫ y, f y ∂massMeasure (affinePlaneCurrent (n := m) Ω a u)))) :
    Tendsto (fun i ↦ (massMeasure (T i)).real ((fun y : Ω ↦ (y : E)) ⁻¹' ball x r) /
      ((unitBallVolume k).toReal * r ^ k) - 1) l (𝓝 0) := by
  have h := Measure.tendsto_real_preimage_ball_div_of_tendsto_integral_compactlySupported
    (μs := fun i ↦ massMeasure (T i)) hx hr hrΩ fun f ↦ by
      simpa only [hu.linearIndependent.finrank_span_range_fin,
        massMeasure_affinePlaneCurrent hu a] using hmass f f.continuous f.hasCompactSupport
  simpa only [hu.linearIndependent.finrank_span_range_fin, sub_self] using h.sub_const 1

end Distribution
