/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.FDeriv.Apply
import TauCeti.Analysis.Distribution.DuBoisReymond.Primitive
import TauCeti.Dynamics.Flow.Interval
import TauCeti.Dynamics.Flow.Variational

/-!
# The continuity equation with a log-Lipschitz velocity

Let `E` be a finite-dimensional inner product space and `v` a bounded velocity field on
`[a, c] × E`. Assume `v` is continuous in time at every point and log-Lipschitz in space:
`‖v t x - v t y‖ ≤ C ℓ(dist x y)` with `ℓ(r) = r (1 + log⁺ r⁻¹)`. Let a density `ρ` be bounded in
`L¹` on `[a, c]` and weakly continuous in time against continuous compactly supported functions.
If `ρ` solves the continuity equation `∂ₜρ + div (ρ v) = 0` weakly on `[a, c)` with initial value
`0`, then `ρ t = 0` almost everywhere for every `t ∈ [a, c]`
(`TauCeti.ae_eq_zero_of_weak_continuity_equation`).

The proof is by duality.

* Mollifying `v` in space and time gives smooth fields `W`
  (`TauCeti.exists_smooth_approx`). Each `W` is globally Lipschitz in space with constant
  `C K (1 + 4m)`, where `K` is the first moment of the mollifier's gradient
  (`TauCeti.mollifierMoment`). On a given compact set, `W` is within `(1 + 3C) √2 e^{-2m}` of
  `v`.
* Test the equation against `ζ (Y t T x)`, where `Y` is the two-time flow of `W`. This gives
  `|∫ ρ T ζ| ≤ A ‖∇ζ‖ e^{L (T - a)} sup |v - W| (T - a)`.
* The bound tends to `0` as `m → ∞` when `C K (T - a) ≤ 1/4`.
* Restarting from later times covers `[a, c]` in finitely many steps.

## Main declarations

* `TauCeti.lipschitzWith_normed_convolution_of_logLipschitz`: mollifying a log-Lipschitz field at
  scale `r` gives a Lipschitz field with constant `C K (1 + log⁺ r⁻¹)`.
* `TauCeti.spaceTimeMollify`: mollification in time and space.
* `TauCeti.continuousOn_integral_mul`: time continuity of pairings with moving test functions.
* `TauCeti.ae_eq_zero_of_weak_continuity_equation`: uniqueness for the continuity equation.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 3 (transport equations with non-Lipschitz velocities).
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8 (Yudovich's theorem).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Real Set
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

/-- The modulus `ℓ(ρ) = ρ (1 + log⁺ ρ⁻¹)` is at most `3 √ρ` on `[0, 1]`. -/
lemma mul_one_add_posLog_inv_le_three_mul_sqrt {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ρ * (1 + log⁺ ρ⁻¹) ≤ 3 * √ρ := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ ρ = s * s :=
    ⟨√ρ, Real.sqrt_pos.2 hpos, (Real.mul_self_sqrt h0).symm⟩
  rw [Real.sqrt_mul_self hs.le]
  have hs1 : s ≤ 1 := by nlinarith
  -- `log (s²)⁻¹ = 2 log s⁻¹ ≤ 2 s⁻¹`.
  have hlog : log⁺ (s * s)⁻¹ ≤ 2 * s⁻¹ := by
    refine max_le (by positivity) ?_
    rw [mul_inv, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    linarith
  calc s * s * (1 + log⁺ (s * s)⁻¹) ≤ s * s * (1 + 2 * s⁻¹) := by gcongr
    _ = s * s + 2 * s := by
        rw [mul_add, mul_one, show s * s * (2 * s⁻¹) = 2 * s by field_simp]
    _ ≤ 3 * s := by nlinarith

/-- The modulus `C ℓ(ρ)`, `ℓ(ρ) = ρ (1 + log⁺ ρ⁻¹)`, is small for small `ρ ≥ 0`. -/
lemma exists_pos_forall_mul_one_add_posLog_inv_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ, 0 ≤ ρ → ρ < δ → C * (ρ * (1 + log⁺ ρ⁻¹)) < ε := by
  have hC1 : 0 < 3 * C + 1 := by linarith
  refine ⟨min 1 ((ε / (3 * C + 1)) ^ 2), lt_min one_pos (pow_pos (div_pos hε hC1) 2),
    fun ρ h0 hρ ↦ ?_⟩
  have h2 : √ρ < ε / (3 * C + 1) := by
    rw [← Real.sqrt_sq (div_pos hε hC1).le]
    exact Real.sqrt_lt_sqrt h0 (hρ.trans_le (min_le_right _ _))
  calc C * (ρ * (1 + log⁺ ρ⁻¹)) ≤ C * (3 * √ρ) := mul_le_mul_of_nonneg_left
        (mul_one_add_posLog_inv_le_three_mul_sqrt h0 (hρ.le.trans (min_le_left _ _))) hC
    _ ≤ (3 * C + 1) * √ρ := by nlinarith [Real.sqrt_nonneg ρ]
    _ < (3 * C + 1) * (ε / (3 * C + 1)) := mul_lt_mul_of_pos_left h2 hC1
    _ = ε := by field_simp

/-- A function with `‖f x - f y‖ ≤ C ℓ(d(x, y))`, `ℓ(ρ) = ρ (1 + log⁺ ρ⁻¹)`, is continuous. -/
lemma continuous_of_logLipschitz {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {f : X → Y} {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹))) : Continuous f := by
  refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mul_one_add_posLog_inv_lt hC hε
  exact ⟨δ, hδ, fun y hy ↦ by rw [dist_eq_norm]; exact (hfC y x).trans_lt (h _ dist_nonneg hy)⟩

/-- **Joint continuity of log-Lipschitz fields.** If every `v t`, `t ∈ [a, c]`, satisfies
`‖v t x - v t y‖ ≤ C ℓ(d(x, y))` and `t ↦ v t x` is continuous on `[a, c]` for every `x`, then
`(t, x) ↦ v t x` is continuous on `[a, c] × X`. -/
lemma continuousOn_uncurry_of_logLipschitz {X Y : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Y] {a c : ℝ} {v : ℝ → X → Y} {C : ℝ} (hC : 0 ≤ C)
    (hvC : ∀ t ∈ Icc a c, ∀ x y, ‖v t x - v t y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c)) :
    ContinuousOn (fun p : ℝ × X ↦ v p.1 p.2) (Icc a c ×ˢ univ) := by
  rintro p ⟨hp, -⟩
  refine Metric.continuousWithinAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_mul_one_add_posLog_inv_lt hC (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousWithinAt_iff.1 (hcont p.2 p.1 hp) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {q} hq hqp ↦ ?_⟩
  rw [Prod.dist_eq] at hqp
  have hq1 : dist q.1 p.1 < δ₂ := (le_max_left _ _).trans_lt (hqp.trans_le (min_le_right _ _))
  have hq2 : dist q.2 p.2 < δ₁ := (le_max_right _ _).trans_lt (hqp.trans_le (min_le_left _ _))
  calc dist (v q.1 q.2) (v p.1 p.2) ≤ dist (v q.1 q.2) (v q.1 p.2) + dist (v q.1 p.2) (v p.1 p.2) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ?_ (h₂ hq.1 hq1)
        rw [dist_eq_norm]; exact (hvC q.1 hq.1 _ _).trans_lt (h₁ _ dist_nonneg hq2)
    _ = ε := add_halves ε

section Mollifier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- A normalized bump is constant on the ball of its inner radius, so its derivative vanishes
there. -/
lemma fderiv_normed_eq_zero_of_norm_lt {μ : Measure E} (η : ContDiffBump (0 : E)) {y : E}
    (hy : ‖y‖ < η.rIn) : fderiv ℝ (η.normed μ) y = 0 := by
  have h : η.normed μ =ᶠ[𝓝 y] fun _ ↦ 1 / ∫ z, η z ∂μ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    rw [ContDiffBump.normed_def, η.one_of_mem_closedBall (ball_subset_closedBall hz)]
  rw [h.fderiv_eq, fderiv_const_apply]

variable (E) in
/-- The first moment `∫ ‖y‖ ‖D η₀ y‖ dy` of the derivative of the normalized reference bump `η₀` of
radii `1` and `2`. It controls the Lipschitz constants of mollified log-Lipschitz fields
(`TauCeti.lipschitzWith_normed_convolution_of_logLipschitz`). -/
def mollifierMoment : ℝ :=
  ∫ y, ‖y‖ * ‖fderiv ℝ ((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)).normed volume) y‖

lemma mollifierMoment_nonneg : 0 ≤ mollifierMoment E :=
  integral_nonneg fun _ ↦ by positivity

/-- **The first moment of the derivative of a mollifier.** Every normalized bump `η` with
`η.rOut = 2 η.rIn` satisfies `∫ ‖y‖ |∂ᵥ η y| dy ≤ K₁ ‖v‖`, `K₁ = mollifierMoment E`. -/
lemma integral_norm_mul_norm_fderiv_normed_le (η : ContDiffBump (0 : E))
    (hη : η.rOut = 2 * η.rIn) (v : E) :
    ∫ y, ‖y‖ * ‖fderiv ℝ (η.normed volume) y v‖ ≤ mollifierMoment E * ‖v‖ := by
  let η₀ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη₀ := η₀.contDiff_normed (μ := volume) (n := 1)
  have hc : Continuous fun y : E ↦ ‖y‖ * ‖fderiv ℝ (η₀.normed volume) y‖ :=
    continuous_norm.mul (hη₀.continuous_fderiv one_ne_zero).norm
  have hcs : HasCompactSupport fun y : E ↦ ‖y‖ * ‖fderiv ℝ (η₀.normed volume) y‖ :=
    ((η₀.hasCompactSupport_normed.fderiv ℝ).norm).mul_left
  -- Directional first moments, as lower integrals, agree for `η` and `η₀`.
  have hlin := ContDiffBump.lintegral_eNorm_mul_eNorm_fderiv_normed_apply_eq (μ := volume) η η₀
    (by rw [hη]; change 2 * η.rIn / η.rIn = 2 / 1; field_simp [η.rIn_pos.ne']) v
  have hconv (φ : ContDiffBump (0 : E)) : ∫ y, ‖y‖ * ‖fderiv ℝ (φ.normed volume) y v‖ =
      (∫⁻ y, ‖y‖ₑ * ‖fderiv ℝ (φ.normed volume) y v‖ₑ).toReal := by
    have hφ1 : ContDiff ℝ 1 (φ.normed volume) := φ.contDiff_normed
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun y ↦ ‖y‖ * ‖fderiv ℝ (φ.normed volume) y v‖)
      (ae_of_all _ fun y ↦ mul_nonneg (norm_nonneg y) (norm_nonneg _))
      (((continuous_norm.mul ((hφ1.continuous_fderiv_apply_const
        one_ne_zero v).norm)).aestronglyMeasurable))]
    congr 1; refine lintegral_congr fun y ↦ ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [hconv η, hlin, ← hconv η₀, mollifierMoment, ← integral_mul_const]
  exact integral_mono ((continuous_norm.mul ((hη₀.continuous_fderiv_apply_const one_ne_zero
    v).norm)).integrable_of_hasCompactSupport
      (((η₀.hasCompactSupport_normed.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v)
        (zero_apply v)).norm.mul_left))
    ((hc.integrable_of_hasCompactSupport hcs).mul_const _) fun y ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)

/-- The directional derivative of a mollification:
`∂ᵥ (η ⋆ f) x = ∫ ∂ᵥη(y) (f (x - y) - f x) dy`. -/
lemma fderiv_normed_convolution_apply_eq_integral {f : E → E} (hf : Continuous f)
    (η : ContDiffBump (0 : E)) (x v : E) :
    fderiv ℝ (η.normed volume ⋆[lsmul ℝ ℝ, volume] f) x v =
      ∫ y, fderiv ℝ (η.normed volume) y v • (f (x - y) - f x) := by
  set η' := η.normed volume
  have hη1 : ContDiff ℝ 1 η' := η.contDiff_normed
  have hηc : HasCompactSupport η' := η.hasCompactSupport_normed
  set D : E → ℝ := fun y ↦ fderiv ℝ η' y v
  have hDc : Continuous D := hη1.continuous_fderiv_apply_const one_ne_zero v
  have hDs : HasCompactSupport D :=
    (hηc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v) (zero_apply v)
  -- The derivative of the mollification of a constant vanishes.
  have hzero : ∫ y, D y • f x = 0 := by
    have hconst : (η' ⋆[lsmul ℝ ℝ, volume] fun _ : E ↦ f x) = fun _ ↦ f x := by
      ext z; simp [convolution_def, integral_smul_const, η', η.integral_normed]
    have h := hηc.fderiv_convolution_left_apply (lsmul ℝ ℝ) hη1
      (locallyIntegrable_const (μ := volume) (f x)) x v
    rw [hconst, fderiv_const_apply, zero_apply] at h
    simpa [convolution_def, D] using h.symm
  have hex : Integrable fun y ↦ D y • f (x - y) := by
    simpa [convolution_def] using
      (hDs.convolutionExists_left (lsmul ℝ ℝ) hDc (hf.locallyIntegrable (μ := volume))
        x).integrable
  have hex' : Integrable fun y ↦ D y • f x := (hDc.integrable_of_hasCompactSupport hDs).smul_const _
  rw [hηc.fderiv_convolution_left_apply (lsmul ℝ ℝ) hη1 (hf.locallyIntegrable (μ := volume)) x v,
    convolution_def]
  simp only [lsmul_apply, smul_sub]
  rw [integral_sub hex hex', hzero, sub_zero]

/-- **Mollifying a log-Lipschitz field gives a Lipschitz field.** If `‖f x - f y‖ ≤ C ℓ(|x - y|)`,
`ℓ(ρ) = ρ (1 + log⁺ ρ⁻¹)`, then for every normalized bump `η` with `η.rOut = 2 η.rIn` the
mollification `η ⋆ f` is Lipschitz with constant `C K₁ (1 + log⁺ η.rIn⁻¹)`,
`K₁ = mollifierMoment E`. -/
lemma lipschitzWith_normed_convolution_of_logLipschitz {f : E → E} {C : ℝ} (hf : Continuous f)
    (hC : 0 ≤ C) (hfC : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (η : ContDiffBump (0 : E)) (hη : η.rOut = 2 * η.rIn) :
    LipschitzWith (C * mollifierMoment E * (1 + log⁺ η.rIn⁻¹)).toNNReal
      (η.normed volume ⋆[lsmul ℝ ℝ, volume] f) := by
  set K₁ := mollifierMoment E
  have hK₁ : 0 ≤ K₁ := mollifierMoment_nonneg
  set η' := η.normed volume
  have hη1 : ContDiff ℝ 1 η' := η.contDiff_normed
  have hηc : HasCompactSupport η' := η.hasCompactSupport_normed
  set L := C * K₁ * (1 + log⁺ η.rIn⁻¹)
  have hL : 0 ≤ L := by have := posLog_nonneg (x := η.rIn⁻¹); positivity
  refine lipschitzWith_of_nnNorm_fderiv_le
    ((η.contDiff_normed_convolution hf.locallyIntegrable (n := 1)).differentiable one_ne_zero)
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hL]
  refine opNorm_le_bound _ hL fun v ↦ ?_
  set D : E → ℝ := fun y ↦ fderiv ℝ η' y v
  have hDc : Continuous D := hη1.continuous_fderiv_apply_const one_ne_zero v
  have hDs : HasCompactSupport D :=
    (hηc.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] ℝ ↦ A v) (zero_apply v)
  rw [fderiv_normed_convolution_apply_eq_integral hf η x v]
  -- Pointwise, `|D y| ‖f (x - y) - f x‖ ≤ C (1 + log⁺ rIn⁻¹) ‖y‖ |D y|`, as `D` vanishes
  -- on the inner ball.
  have hpt (y : E) : ‖D y • (f (x - y) - f x)‖ ≤
      C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) := by
    rw [norm_smul]
    by_cases hy : ‖y‖ < η.rIn
    · have h0 : D y = 0 := by
        simp only [D, η', fderiv_normed_eq_zero_of_norm_lt η hy, zero_apply]
      simp [h0]
    have hy' : η.rIn ≤ ‖y‖ := not_lt.1 hy
    have hlog : log⁺ (‖y‖)⁻¹ ≤ log⁺ η.rIn⁻¹ :=
      posLog_le_posLog (by have := inv_nonneg.2 (norm_nonneg y); linarith)
        (inv_anti₀ η.rIn_pos hy')
    have hd := hfC (x - y) x
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
    calc ‖D y‖ * ‖f (x - y) - f x‖ ≤ ‖D y‖ * (C * (‖y‖ * (1 + log⁺ (‖y‖)⁻¹))) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ ≤ ‖D y‖ * (C * (‖y‖ * (1 + log⁺ η.rIn⁻¹))) := by gcongr
      _ = C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) := by ring
  have hmom := integral_norm_mul_norm_fderiv_normed_le η hη v
  calc ‖∫ y, D y • (f (x - y) - f x)‖ ≤ ∫ y, C * (1 + log⁺ η.rIn⁻¹) * (‖y‖ * ‖D y‖) :=
        norm_integral_le_of_norm_le
          (((continuous_norm.mul hDc.norm).integrable_of_hasCompactSupport
            hDs.norm.mul_left).const_mul _) (ae_of_all _ hpt)
    _ = C * (1 + log⁺ η.rIn⁻¹) * ∫ y, ‖y‖ * ‖D y‖ := integral_const_mul _ _
    _ ≤ C * (1 + log⁺ η.rIn⁻¹) * (K₁ * ‖v‖) := by
        have := posLog_nonneg (x := η.rIn⁻¹)
        exact mul_le_mul_of_nonneg_left hmom (by positivity)
    _ = L * ‖v‖ := by ring

/-- A normalized bump of outer radius `r ≤ 1` moves a field with
`‖f x - f y‖ ≤ C ℓ(|x - y|)` by at most `3 C √r`. -/
lemma dist_normed_convolution_le_of_logLipschitz {f : E → E} {C : ℝ} (hf : Continuous f)
    (hC : 0 ≤ C) (hfC : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (η : ContDiffBump (0 : E)) (hη : η.rOut ≤ 1) (x : E) :
    dist ((η.normed volume ⋆[lsmul ℝ ℝ, volume] f) x) (f x) ≤ 3 * C * √η.rOut :=
  η.dist_normed_convolution_le hf.aestronglyMeasurable fun y hy ↦ by
    have hy' : dist y x < η.rOut := hy
    rw [dist_eq_norm]
    refine (hfC y x).trans ?_
    calc C * (dist y x * (1 + log⁺ (dist y x)⁻¹)) ≤ C * (3 * √(dist y x)) :=
          mul_le_mul_of_nonneg_left
            (mul_one_add_posLog_inv_le_three_mul_sqrt dist_nonneg (by linarith)) hC
      _ ≤ C * (3 * √η.rOut) := by gcongr
      _ = 3 * C * √η.rOut := by ring

end Mollifier

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The product `χ(t) ζ(x)` of compactly supported functions has compact support, inside
`tsupport χ ×ˢ tsupport ζ`. -/
lemma hasCompactSupport_mul_comp {χ : ℝ → ℝ} {ζ : E → ℝ} (hχc : HasCompactSupport χ)
    (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun p : ℝ × E ↦ χ p.1 * ζ p.2) ∧
      tsupport (fun p : ℝ × E ↦ χ p.1 * ζ p.2) ⊆ tsupport χ ×ˢ tsupport ζ := by
  have hsub : support (fun p : ℝ × E ↦ χ p.1 * ζ p.2) ⊆ tsupport χ ×ˢ tsupport ζ :=
    fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hts := closure_minimal hsub ((isClosed_tsupport χ).prod (isClosed_tsupport ζ))
  exact ⟨(hχc.prod hζc).of_isClosed_subset (isClosed_tsupport _) hts, hts⟩

/-- The space-time derivative of `χ(t) ζ(x)` in the direction `(1, w)`. -/
lemma fderiv_mul_comp_apply {χ : ℝ → ℝ} {ζ : E → ℝ} (hχ : Differentiable ℝ χ)
    (hζ : Differentiable ℝ ζ) (t : ℝ) (x w : E) :
    fderiv ℝ (fun p : ℝ × E ↦ χ p.1 * ζ p.2) (t, x) (1, w) =
      deriv χ t * ζ x + χ t * fderiv ℝ ζ x w := by
  have h₁ : HasFDerivAt (fun p : ℝ × E ↦ χ p.1)
      ((fderiv ℝ χ t).comp (ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
    (hχ t).hasFDerivAt.comp (t, x) hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun p : ℝ × E ↦ ζ p.2)
      ((fderiv ℝ ζ x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) :=
    (hζ x).hasFDerivAt.comp (t, x) hasFDerivAt_snd
  rw [(h₁.fun_mul h₂).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, deriv]
  ring

/-- The space-time derivative of `χ(t) G(t, x)` in the direction `(1, w)`. -/
lemma fderiv_mul_fst_apply {χ : ℝ → ℝ} {G : ℝ × E → ℝ} (hχ : Differentiable ℝ χ) {t : ℝ} {x : E}
    (hG : DifferentiableAt ℝ G (t, x)) (w : E) :
    fderiv ℝ (fun p : ℝ × E ↦ χ p.1 * G p) (t, x) (1, w) =
      deriv χ t * G (t, x) + χ t * fderiv ℝ G (t, x) (1, w) := by
  have h₁ : HasFDerivAt (fun p : ℝ × E ↦ χ p.1)
      ((fderiv ℝ χ t).comp (ContinuousLinearMap.fst ℝ ℝ E)) (t, x) :=
    (hχ t).hasFDerivAt.comp (t, x) hasFDerivAt_fst
  rw [(h₁.fun_mul hG.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    smul_eq_mul, deriv]
  ring

end Product

section Bounded

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- The convolution of a compactly supported `C¹` kernel with a bounded continuous function is
globally Lipschitz. -/
lemma exists_lipschitzWith_convolution_of_norm_le {f : G → ℝ} (hfc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) {g : G → F} (hg : Continuous g) {V : ℝ} (hV : ∀ x, ‖g x‖ ≤ V) :
    ∃ K, LipschitzWith K (f ⋆[lsmul ℝ ℝ, μ] g) := by
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have hDc : Continuous fun y ↦ ‖fderiv ℝ f y‖ := (hf.continuous_fderiv one_ne_zero).norm
  have hDi : Integrable (fun y ↦ ‖fderiv ℝ f y‖) μ :=
    hDc.integrable_of_hasCompactSupport (hfc.fderiv ℝ).norm
  set K := V * ∫ y, ‖fderiv ℝ f y‖ ∂μ
  have hK : 0 ≤ K := mul_nonneg hV0 (integral_nonneg fun _ ↦ norm_nonneg _)
  refine ⟨K.toNNReal, lipschitzWith_of_nnNorm_fderiv_le
    ((hfc.contDiff_convolution_left (lsmul ℝ ℝ) hf hg.locallyIntegrable).differentiable
      one_ne_zero) fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK]
  refine opNorm_le_bound _ hK fun v ↦ ?_
  rw [hfc.fderiv_convolution_left_apply (lsmul ℝ ℝ) hf hg.locallyIntegrable x v, convolution_def]
  calc ‖∫ y, (lsmul ℝ ℝ) (fderiv ℝ f y v) (g (x - y)) ∂μ‖
      ≤ ∫ y, ‖fderiv ℝ f y‖ * ‖v‖ * V ∂μ := by
        refine norm_integral_le_of_norm_le ((hDi.mul_const _).mul_const _) (ae_of_all _ fun y ↦ ?_)
        rw [lsmul_apply, norm_smul]
        exact mul_le_mul (le_opNorm _ _) (hV _) (norm_nonneg _) (by positivity)
    _ = K * ‖v‖ := by rw [integral_mul_const, integral_mul_const]; ring

end Bounded

section SpaceTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lebesgue measure on `ℝ × E` is an additive Haar measure. -/
instance instIsAddHaarMeasureVolumeProd : (volume : Measure (ℝ × E)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The space-time mollifier `κ(s, y) = θ(s) η(y)`. -/
def spaceTimeMollifier (θ : ContDiffBump (0 : ℝ)) (η : ContDiffBump (0 : E)) : ℝ × E → ℝ :=
  fun p ↦ θ.normed volume p.1 * η.normed volume p.2

variable (θ : ContDiffBump (0 : ℝ)) (η : ContDiffBump (0 : E))

lemma contDiff_spaceTimeMollifier {n : ℕ∞} : ContDiff ℝ n (spaceTimeMollifier θ η) :=
  (θ.contDiff_normed.comp contDiff_fst).mul (η.contDiff_normed.comp contDiff_snd)

lemma hasCompactSupport_spaceTimeMollifier : HasCompactSupport (spaceTimeMollifier θ η) :=
  (hasCompactSupport_mul_comp θ.hasCompactSupport_normed η.hasCompactSupport_normed).1

lemma spaceTimeMollifier_nonneg (p : ℝ × E) : 0 ≤ spaceTimeMollifier θ η p :=
  mul_nonneg (θ.nonneg_normed _) (η.nonneg_normed _)

lemma integral_spaceTimeMollifier : ∫ p, spaceTimeMollifier θ η p = 1 := by
  change ∫ p : ℝ × E, θ.normed volume p.1 * η.normed volume p.2 ∂(volume.prod volume) = 1
  rw [integral_prod_mul (f := θ.normed volume) (g := η.normed volume), θ.integral_normed,
    η.integral_normed, one_mul]

lemma integrable_spaceTimeMollifier : Integrable (spaceTimeMollifier θ η) :=
  (contDiff_spaceTimeMollifier θ η (n := 0)).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_spaceTimeMollifier θ η)

/-- Outside `(-θ.rOut, θ.rOut) × ball 0 η.rOut` the space-time mollifier vanishes. -/
lemma spaceTimeMollifier_eq_zero {p : ℝ × E} (hp : θ.rOut ≤ |p.1| ∨ η.rOut ≤ ‖p.2‖) :
    spaceTimeMollifier θ η p = 0 := by
  simp only [spaceTimeMollifier, mul_eq_zero]
  rcases hp with hp | hp
  · refine .inl (Function.notMem_support.1 ?_)
    rw [θ.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs]
    exact not_lt.2 hp
  · refine .inr (Function.notMem_support.1 ?_)
    rw [η.support_normed_eq, mem_ball_zero_iff]
    exact not_lt.2 hp

variable {v : ℝ → E → E}

/-- The space-time mollification `w = κ ⋆ v` of a time-dependent field, as a function of
`(t, x)`. -/
def spaceTimeMollify (v : ℝ → E → E) : ℝ × E → E :=
  spaceTimeMollifier θ η ⋆[lsmul ℝ ℝ, volume] fun p : ℝ × E ↦ v p.1 p.2

lemma contDiff_spaceTimeMollify (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2) :
    ContDiff ℝ (⊤ : ℕ∞) (spaceTimeMollify θ η v) :=
  (hasCompactSupport_spaceTimeMollifier θ η).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_spaceTimeMollifier θ η) hv.locallyIntegrable

lemma exists_lipschitzWith_spaceTimeMollify (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2) {V : ℝ}
    (hV : ∀ t x, ‖v t x‖ ≤ V) : ∃ K, LipschitzWith K (spaceTimeMollify θ η v) :=
  exists_lipschitzWith_convolution_of_norm_le (hasCompactSupport_spaceTimeMollifier θ η)
    (contDiff_spaceTimeMollifier θ η) hv fun p ↦ hV p.1 p.2

lemma integrable_spaceTimeMollifier_smul (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2)
    (z : ℝ × E) :
    Integrable fun q ↦ spaceTimeMollifier θ η q • v (z - q).1 (z - q).2 := by
  simpa [convolution_def] using ((hasCompactSupport_spaceTimeMollifier θ η).convolutionExists_left
    (lsmul ℝ ℝ) (contDiff_spaceTimeMollifier θ η (n := 0)).continuous hv.locallyIntegrable
      (μ := volume) z).integrable

/-- The mollification of a field bounded by `V` is bounded by `V`. -/
lemma norm_spaceTimeMollify_le {V : ℝ} (hV : ∀ t x, ‖v t x‖ ≤ V) (p : ℝ × E) :
    ‖spaceTimeMollify θ η v p‖ ≤ V := by
  rw [spaceTimeMollify, convolution_def]
  calc ‖∫ q, lsmul ℝ ℝ (spaceTimeMollifier θ η q) (v (p - q).1 (p - q).2)‖
      ≤ ∫ q, spaceTimeMollifier θ η q * V :=
        norm_integral_le_of_norm_le ((integrable_spaceTimeMollifier θ η).mul_const _)
          (ae_of_all _ fun q ↦ by
            rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (spaceTimeMollifier_nonneg θ η q)]
            exact mul_le_mul_of_nonneg_left (hV _ _) (spaceTimeMollifier_nonneg θ η q))
    _ = V := by rw [integral_mul_const, integral_spaceTimeMollifier, one_mul]

/-- **The mollified field stays close to the field.** If `‖v (t - s) (x - y) - v t x‖ ≤ B` on the
support of the mollifier, then `‖w (t, x) - v t x‖ ≤ B`. -/
lemma norm_spaceTimeMollify_sub_le (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2) {t : ℝ} {x : E}
    {B : ℝ} (hB : ∀ s y, |s| < θ.rOut → ‖y‖ < η.rOut → ‖v (t - s) (x - y) - v t x‖ ≤ B) :
    ‖spaceTimeMollify θ η v (t, x) - v t x‖ ≤ B := by
  have h1 : spaceTimeMollify θ η v (t, x) - v t x =
      ∫ q, spaceTimeMollifier θ η q • (v ((t, x) - q).1 ((t, x) - q).2 - v t x) := by
    simp only [smul_sub]
    rw [integral_sub (integrable_spaceTimeMollifier_smul θ η hv _)
      ((integrable_spaceTimeMollifier θ η).smul_const _), integral_smul_const,
      integral_spaceTimeMollifier, one_smul, spaceTimeMollify, convolution_def]
    simp
  rw [h1]
  calc ‖∫ q, spaceTimeMollifier θ η q • (v ((t, x) - q).1 ((t, x) - q).2 - v t x)‖
      ≤ ∫ q, spaceTimeMollifier θ η q * B := by
        refine norm_integral_le_of_norm_le ((integrable_spaceTimeMollifier θ η).mul_const _)
          (ae_of_all _ fun q ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (spaceTimeMollifier_nonneg θ η q)]
        by_cases hq : |q.1| < θ.rOut ∧ ‖q.2‖ < η.rOut
        · exact mul_le_mul_of_nonneg_left (hB q.1 q.2 hq.1 hq.2)
            (spaceTimeMollifier_nonneg θ η q)
        · rw [spaceTimeMollifier_eq_zero θ η (by
            rcases not_and_or.1 hq with h | h
            · exact .inl (not_lt.1 h)
            · exact .inr (not_lt.1 h))]
          simp
    _ = B := by rw [integral_mul_const, integral_spaceTimeMollifier, one_mul]

/-- **The mollified field is Lipschitz in space** with the Lipschitz constant of the spatial
mollifications `η ⋆ v s`. -/
lemma lipschitzWith_spaceTimeMollify_apply (hv : Continuous fun p : ℝ × E ↦ v p.1 p.2)
    {L : ℝ≥0} (hL : ∀ s, LipschitzWith L (η.normed volume ⋆[lsmul ℝ ℝ, volume] v s)) (t : ℝ) :
    LipschitzWith L fun x ↦ spaceTimeMollify θ η v (t, x) := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  set θ' := θ.normed volume
  set η' := η.normed volume
  have hηi (s : ℝ) (z : E) : Integrable fun y ↦ η' y • v s (z - y) := by
    simpa [convolution_def] using (η.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      η.continuous_normed (hv.comp (Continuous.prodMk_right s)).locallyIntegrable
        (μ := volume) z).integrable
  -- The difference, by Fubini, is the time average of the differences of `η ⋆ v s`.
  have hdiff : spaceTimeMollify θ η v (t, x) - spaceTimeMollify θ η v (t, x') =
      ∫ s, θ' s • ((η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x -
        (η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x') := by
    rw [spaceTimeMollify, convolution_def, convolution_def]
    simp only [lsmul_apply]
    rw [← integral_sub (integrable_spaceTimeMollifier_smul θ η hv _)
        (integrable_spaceTimeMollifier_smul θ η hv _),
      Measure.volume_eq_prod, integral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact (integrable_spaceTimeMollifier_smul θ η hv _).sub
          (integrable_spaceTimeMollifier_smul θ η hv _))]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [spaceTimeMollifier, Prod.mk_sub_mk, lsmul_apply, convolution_def, mul_smul,
      ← smul_sub]
    rw [integral_smul, ← integral_sub (hηi _ _) (hηi _ _)]
    simp only [smul_sub, θ', η']
  rw [dist_eq_norm, hdiff]
  calc ‖∫ s, θ' s • ((η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x -
        (η' ⋆[lsmul ℝ ℝ, volume] v (t - s)) x')‖
      ≤ ∫ s, θ' s * (L * dist x x') := by
        refine norm_integral_le_of_norm_le (θ.integrable_normed.mul_const _)
          (ae_of_all _ fun s ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (θ.nonneg_normed s), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left ((hL _).dist_le_mul _ _) (θ.nonneg_normed s)
    _ = L * dist x x' := by rw [integral_mul_const, θ.integral_normed, one_mul]

end SpaceTime

section Transported

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : ℝ → E → E} {K : ℝ≥0} (hW : LipschitzWith K (timeDependentSuspension W)) {ζ : E → ℝ}
  (T : ℝ)

/-- The test function `(t, x) ↦ ζ (Y t T x)` transported by a smooth flow is smooth. -/
lemma contDiff_comp_timeDependentFlow (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) :
    ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine contDiff_infty.2 fun n ↦ ?_
  have h := contDiff_timeDependentFlow hW n (hWs.of_le (by exact_mod_cast le_top))
  have h2 : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ timeDependentFlow W hW p.1 T p.2 :=
    h.comp (by fun_prop : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ ((p.1, T), p.2))
  exact ((hζ.of_le (by exact_mod_cast le_top)).comp h2).of_le (by exact_mod_cast Nat.le_succ n)

/-- **The transported test function solves the transport equation**: `∂ₜG + ⟪W, ∇G⟫ = 0` for
`G (t, x) = ζ (Y t T x)`. -/
lemma fderiv_comp_timeDependentFlow_apply (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (t : ℝ) (x : E) :
    fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x) (1, W t x) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set G := fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)
  have hG : Differentiable ℝ G :=
    (contDiff_comp_timeDependentFlow hW T hWs hζ).differentiable (by simp)
  have hγ : HasDerivAt (fun s ↦ (s, timeDependentFlow W hW t s x)) ((1 : ℝ), W t x) t := by
    simpa [timeDependentFlow_self] using
      (hasDerivAt_id t).prodMk (hasDerivAt_timeDependentFlow W hW t t x)
  have hcomp := (hG (t, timeDependentFlow W hW t t x)).hasFDerivAt.comp_hasDerivAt t hγ
  have hconst : (G ∘ fun s ↦ (s, timeDependentFlow W hW t s x)) =
      fun _ ↦ ζ (timeDependentFlow W hW t T x) := by
    ext s; simp [G, timeDependentFlow_trans]
  rw [hconst, timeDependentFlow_self] at hcomp
  exact ((hasDerivAt_const t _).unique hcomp).symm

/-- **The spatial derivative of the transported test function.** If `ζ` is `Lζ`-Lipschitz and every
`W s` is `L`-Lipschitz, then for `t ≤ T` the derivative of `G (t, x) = ζ (Y t T x)` in a spatial
direction `h` is at most `Lζ exp (L (T - t)) ‖h‖`. -/
lemma norm_fderiv_comp_timeDependentFlow_apply_le
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    {Lζ L : ℝ≥0} (hζL : LipschitzWith Lζ ζ)
    (hL : ∀ s, LipschitzWith L (W s)) {t : ℝ} (htT : t ≤ T) (x h : E) :
    ‖fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x) (0, h)‖ ≤
      Lζ * Real.exp (L * (T - t)) * ‖h‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set G := fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)
  have hG : Differentiable ℝ G :=
    (contDiff_comp_timeDependentFlow hW T hWs hζ).differentiable (by simp)
  have hpart : fderiv ℝ G (t, x) (0, h) = fderiv ℝ (fun y ↦ G (t, y)) x h := by
    have hd : HasFDerivAt (fun y ↦ G (t, y))
        ((fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      (hG (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    rw [hd.fderiv]; rfl
  have hY : LipschitzWith (Real.exp (L * (T - t))).toNNReal (timeDependentFlow W hW t T) :=
    (isFlowOn_timeDependentFlow hW (a := t) (b := T)).lipschitzWith (fun s _ ↦ hL s)
      ⟨htT, le_rfl⟩
  have hGL : LipschitzWith (Lζ * (Real.exp (L * (T - t))).toNNReal) fun y ↦ G (t, y) :=
    hζL.comp hY
  rw [hpart]
  refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_fderiv_le_of_lipschitz ℝ hGL).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_nonneg _)]

/-- The transported test function vanishes off the image of `tsupport ζ` under the flow back from
time `T`. -/
lemma comp_timeDependentFlow_eq_zero {S : Set ℝ} {t : ℝ} (ht : t ∈ S) {x : E}
    (hx : x ∉ (fun q : ℝ × E ↦ timeDependentFlow W hW T q.1 q.2) '' (S ×ˢ tsupport ζ)) :
    ζ (timeDependentFlow W hW t T x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(t, timeDependentFlow W hW t T x), ⟨ht, h⟩,
    by simp [timeDependentFlow_trans, timeDependentFlow_self]⟩

/-- For `χ` and `ζ` compactly supported, `χ(t) ζ (Y t T x)` is compactly supported in
`tsupport χ × E`. -/
lemma hasCompactSupport_mul_comp_timeDependentFlow {χ : ℝ → ℝ} (hχc : HasCompactSupport χ)
    (hζc : HasCompactSupport ζ) :
    HasCompactSupport (fun p : ℝ × E ↦ χ p.1 * ζ (timeDependentFlow W hW p.1 T p.2)) ∧
      tsupport (fun p : ℝ × E ↦ χ p.1 * ζ (timeDependentFlow W hW p.1 T p.2)) ⊆
        tsupport χ ×ˢ univ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set Φ : ℝ × E → ℝ × E := fun q ↦ (q.1, timeDependentFlow W hW T q.1 q.2)
  have hΦ : Continuous Φ := continuous_fst.prodMk ((continuous_timeDependentFlow W hW).comp
    (by fun_prop : Continuous fun q : ℝ × E ↦ ((T, q.1), q.2)))
  have hcpt : IsCompact (Φ '' (tsupport χ ×ˢ tsupport ζ)) := (hχc.prod hζc).image hΦ
  have hsub : support (fun p : ℝ × E ↦ χ p.1 * ζ (timeDependentFlow W hW p.1 T p.2)) ⊆
      Φ '' (tsupport χ ×ˢ tsupport ζ) := fun p hp ↦
    ⟨(p.1, timeDependentFlow W hW p.1 T p.2),
      ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩,
      by simp [Φ, timeDependentFlow_trans, timeDependentFlow_self]⟩
  have hts := closure_minimal hsub hcpt.isClosed
  refine ⟨hcpt.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hq.1, mem_univ _⟩

/-- A flow of a field bounded by `V` moves points by at most `V |s - T|`. -/
lemma dist_timeDependentFlow_le {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V) (s : ℝ) (x : E) :
    dist (timeDependentFlow W hW T s x) x ≤ V * |s - T| := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ timeDependentFlow W hW T u x)
    (fun u _ ↦ (hasDerivAt_timeDependentFlow W hW T u x).hasDerivWithinAt)
    (fun u _ ↦ hWV u _) (mem_univ T) (mem_univ s)
  rwa [timeDependentFlow_self, ← dist_eq_norm, Real.norm_eq_abs] at h

/-- If `‖W‖ ≤ V` and `t, T ∈ [a, c]`, the transported test function `ζ (Y t T x)` and its derivative
vanish off the `V (c - a + 2)`-thickening of `tsupport ζ`. -/
lemma comp_timeDependentFlow_eq_zero_and_fderiv_eq_zero {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V)
    {a c : ℝ} (hT : T ∈ Icc a c) {t : ℝ} (ht : t ∈ Icc a c) {x : E}
    (hx : x ∉ cthickening (V * (c - a + 2)) (tsupport ζ)) :
    ζ (timeDependentFlow W hW t T x) = 0 ∧
      fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x) = 0 := by
  have hV : 0 ≤ V := (norm_nonneg _).trans (hWV 0 0)
  have hsub : ∀ s ∈ Ioo (a - 1) (c + 1), ∀ y ∉ cthickening (V * (c - a + 2)) (tsupport ζ),
      ζ (timeDependentFlow W hW s T y) = 0 := by
    intro s hs y hy
    refine comp_timeDependentFlow_eq_zero hW T (S := Ioo (a - 1) (c + 1)) hs
      fun ⟨q, hq, hqy⟩ ↦ hy (mem_cthickening_of_dist_le y q.2 _ _ hq.2 ?_)
    rw [← hqy]
    refine (dist_timeDependentFlow_le hW T hWV q.1 q.2).trans (mul_le_mul_of_nonneg_left ?_ hV)
    rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, hT.1, hT.2]
  refine ⟨hsub t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx, ?_⟩
  have h : (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) =ᶠ[𝓝 (t, x)] fun _ ↦ 0 := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds (by linarith [ht.1] : a - 1 < t)
      (by linarith [ht.2] : t < c + 1)) (isClosed_cthickening.isOpen_compl.mem_nhds hx)] with q hq
    exact hsub q.1 hq.1 q.2 hq.2
  rw [h.fderiv_eq]
  exact fderiv_const_apply _

end Transported

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- **Time continuity of pairings.** Let `ρ t` be bounded in `L¹` on a compact set `S` of times and
weakly continuous against continuous compactly supported functions. If `G` is continuous on
`S × E` and vanishes off a fixed compact set, then `t ↦ ∫ ρ t G t` is continuous on `S`. -/
lemma continuousOn_integral_mul {ρ : ℝ → E → ℝ} {G : ℝ → E → ℝ} {S : Set ℝ} (hS : IsCompact S)
    {A : ℝ} (hρ : ∀ t ∈ S, Integrable (ρ t) μ) (hA : ∀ t ∈ S, ∫ x, ‖ρ t x‖ ∂μ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x ∂μ) S)
    {Kc : Set E} (hK : IsCompact Kc) (hG : ContinuousOn (fun p : ℝ × E ↦ G p.1 p.2) (S ×ˢ univ))
    (hGK : ∀ t ∈ S, ∀ x ∉ Kc, G t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, ρ t x * G t x ∂μ) S := by
  intro t₀ ht₀
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA t₀ ht₀)
  have hGt (t : ℝ) (ht : t ∈ S) : Continuous (G t) :=
    continuousOn_univ.1 (hG.comp (f := fun x : E ↦ (t, x))
      (Continuous.prodMk_right t).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩)
  have hGs (t : ℝ) (ht : t ∈ S) : HasCompactSupport (G t) :=
    HasCompactSupport.intro hK fun x hx ↦ hGK t ht x hx
  have hGi (t : ℝ) (ht : t ∈ S) (t' : ℝ) (ht' : t' ∈ S) :
      Integrable (fun x ↦ ρ t' x * G t x) μ := by
    obtain ⟨B, hB⟩ := (hGt t ht).bounded_above_of_compact_support (hGs t ht)
    exact (hρ t' ht').mul_bdd (hGt t ht).aestronglyMeasurable (ae_of_all _ hB)
  have huc := (hS.prod hK).uniformContinuousOn_of_continuous
    (hG.mono (prod_mono subset_rfl (subset_univ _)))
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set ε' := ε / (2 * (A + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousWithinAt_iff.1
    (hρc (G t₀) (hGt t₀ ht₀) (hGs t₀ ht₀) t₀ ht₀) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdt ↦ ?_⟩
  have hpt (x : E) : ‖G t x - G t₀ x‖ ≤ ε' := by
    by_cases hx : x ∈ Kc
    · have := hδ₁' (t, x) ⟨ht, hx⟩ (t₀, x) ⟨ht₀, hx⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdt.trans_le (min_le_left _ _))
      rw [← dist_eq_norm]; exact this.le
    · simp [hGK t ht x hx, hGK t₀ ht₀ x hx, hε'.le]
  have h1 : ‖∫ x, ρ t x * G t x ∂μ - ∫ x, ρ t x * G t₀ x ∂μ‖ ≤ A * ε' := by
    rw [← integral_sub (hGi t ht t ht) (hGi t₀ ht₀ t ht)]
    calc ‖∫ x, (ρ t x * G t x - ρ t x * G t₀ x) ∂μ‖ ≤ ∫ x, ‖ρ t x‖ * ε' ∂μ :=
          norm_integral_le_of_norm_le ((hρ t ht).norm.mul_const _) (ae_of_all _ fun x ↦ by
            rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left (hpt x) (norm_nonneg _))
      _ ≤ A * ε' := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hA t ht) hε'.le
  have h2 := hδ₂' ht (hdt.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h2 ⊢
  have hAε : A * ε' < ε / 2 := by
    rw [show A * ε' = ε / 2 * (A / (A + 1)) by simp only [ε']; field_simp]
    exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one (by linarith)).2 (by linarith))
  calc ‖∫ x, ρ t x * G t x ∂μ - ∫ x, ρ t₀ x * G t₀ x ∂μ‖
      ≤ ‖∫ x, ρ t x * G t x ∂μ - ∫ x, ρ t x * G t₀ x ∂μ‖ +
          ‖∫ x, ρ t x * G t₀ x ∂μ - ∫ x, ρ t₀ x * G t₀ x ∂μ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

end Continuity

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a c : ℝ} {v : ℝ → E → E} {ρ : ℝ → E → ℝ}

/-- **The tested equation at one time.** If `∂ₜG + ⟪W, ∇G⟫ = 0` at time `t` and `G t`, `∇G t`
vanish off a compact set, then testing against `χ(t) G(t, x)` gives
`∫ ρ t (∂ₜ + ⟪v t, ∇⟫)(χ G) = χ' t ∫ ρ t G t + χ t ∫ ρ t ⟪v t - W t, ∇G t⟫`. -/
lemma integral_mul_fderiv_mul_fst_apply {t : ℝ} (hρt : Integrable (ρ t)) (hvx : Continuous (v t))
    {W : ℝ → E → E} (hWc : Continuous fun p : ℝ × E ↦ W p.1 p.2) {G : ℝ × E → ℝ}
    (hGs : ContDiff ℝ (⊤ : ℕ∞) G) (hGW : ∀ x, fderiv ℝ G (t, x) (1, W t x) = 0) {Kc : Set E}
    (hK : IsCompact Kc) (hK0 : ∀ x ∉ Kc, G (t, x) = 0 ∧ fderiv ℝ G (t, x) = 0) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) :
    ∫ x, ρ t x * fderiv ℝ (fun p : ℝ × E ↦ χ p.1 * G p) (t, x) (1, v t x) =
      deriv χ t * (∫ x, ρ t x * G (t, x)) +
        χ t * ∫ x, ρ t x * fderiv ℝ G (t, x) (0, v t x - W t x) := by
  have hint {g : E → ℝ} (hg : Continuous g) (hgK : ∀ x ∉ Kc, g x = 0) :
      Integrable fun x ↦ ρ t x * g x := by
    obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support (HasCompactSupport.intro hK hgK)
    exact hρt.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hB)
  have hDt : Continuous fun x ↦ fderiv ℝ G (t, x) (0, v t x - W t x) :=
    ((hGs.continuous_fderiv (by simp)).comp (Continuous.prodMk_right t)).clm_apply
      (continuous_const.prodMk (hvx.sub (hWc.comp (Continuous.prodMk_right t))))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((hint (g := fun x ↦ G (t, x)) (hGs.continuous.comp (Continuous.prodMk_right t))
      fun x hx ↦ (hK0 x hx).1).const_mul _)
    ((hint hDt fun x hx ↦ by simp [(hK0 x hx).2]).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hsplit : fderiv ℝ G (t, x) (1, v t x) = fderiv ℝ G (t, x) (0, v t x - W t x) := by
    rw [show ((1 : ℝ), v t x) = (1, W t x) + (0, v t x - W t x) by
        rw [Prod.mk_add_mk, add_zero, add_sub_cancel], map_add, hGW, zero_add]
  beta_reduce
  rw [fderiv_mul_fst_apply hχ ((hGs.differentiable (by simp)) (t, x)), hsplit]
  ring

/-- **The duality identity.** Let `ρ` be bounded in `L¹` and weakly continuous on `[a, c]`, and let
it solve `∂ₜρ + div (ρ v) = 0`, `ρ a = 0`, weakly on `[a, c)`. For a smooth, globally Lipschitz
field `W` with flow `Y`, the transported test function `G (t, x) = ζ (Y t T x)` gives
`∫ ρ T ζ = ∫_a^T ∫ ρ t ⟪v t - W t, ∇G t⟫`. -/
lemma integral_mul_eq_intervalIntegral_fderiv (hac : a < c) {A : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {W : ℝ → E → E} {K : ℝ≥0} (hW : LipschitzWith K (timeDependentSuspension W))
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V)
    {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) {T : ℝ}
    (hT : T ∈ Icc a c) :
    ∫ x, ρ T x * ζ x = ∫ t in a..T, ∫ x, ρ t x *
      fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x)
        (0, v t x - W t x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set G : ℝ × E → ℝ := fun p ↦ ζ (timeDependentFlow W hW p.1 T p.2)
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_comp_timeDependentFlow hW T hWs hζ
  have hDG : Continuous (fderiv ℝ G) := hGs.continuous_fderiv (by simp)
  set Kc := cthickening (V * (c - a + 2)) (tsupport ζ)
  have hK : IsCompact Kc := hζc.isCompact.cthickening
  have hK0 : ∀ t ∈ Icc a c, ∀ x ∉ Kc, G (t, x) = 0 ∧ fderiv ℝ G (t, x) = 0 := fun t ht x hx ↦
    comp_timeDependentFlow_eq_zero_and_fderiv_eq_zero hW T hWV hT ht hx
  have hk : ContinuousOn (fun t ↦ ∫ x, ρ t x * fderiv ℝ G (t, x) (0, v t x - W t x)) (Icc a c) :=
    continuousOn_integral_mul isCompact_Icc hρ hA hρc hK
      (G := fun t x ↦ fderiv ℝ G (t, x) (0, v t x - W t x))
      (hDG.continuousOn.clm_apply (continuousOn_const.prodMk (hv.sub hWs.continuous.continuousOn)))
      fun t ht x hx ↦ by simp [(hK0 t ht x hx).2]
  have hH : ContinuousOn (fun t ↦ ∫ x, ρ t x * G (t, x)) (Icc a c) :=
    continuousOn_integral_mul isCompact_Icc hρ hA hρc hK (G := fun t x ↦ G (t, x))
      hGs.continuous.continuousOn fun t ht x hx ↦ (hK0 t ht x hx).1
  have hprim : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio c →
      (∫ t in Ioo a c, (deriv χ t * (∫ x, ρ t x * G (t, x)) +
        χ t * ∫ x, ρ t x * fderiv ℝ G (t, x) (0, v t x - W t x))) + χ a * 0 = 0 := by
    intro χ hχ hχc hχs
    obtain ⟨hψc, hψs⟩ := hasCompactSupport_mul_comp_timeDependentFlow hW T hχc hζc
    rw [mul_zero, add_zero]
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans
      (hweak (fun p ↦ χ p.1 * G p) ((hχ.comp contDiff_fst).mul hGs) hψc
        (hψs.trans (prod_mono hχs subset_rfl)))
    have ht' : t ∈ Icc a c := Ioo_subset_Icc_self ht
    exact (integral_mul_fderiv_mul_fst_apply (hρ t ht')
      (hv.comp_continuous (Continuous.prodMk_right t) fun x ↦ ⟨ht', mem_univ x⟩) hWs.continuous
      hGs (fderiv_comp_timeDependentFlow_apply hW T hWs hζ t) hK (fun x hx ↦ hK0 t ht' x hx)
      (hχ.differentiable (by simp))).symm
  have h := eq_const_add_primitive hac hH
    ((hk.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) hprim T hT
  simpa [G, timeDependentFlow_self] using h

/-- **The duality bound.** In the setting of `integral_mul_eq_intervalIntegral_fderiv`, if `ζ` is
`Lζ`-Lipschitz, every `W s` is `L`-Lipschitz and `‖v t - W t‖ ≤ B` on `[a, T]`, then
`|∫ ρ T ζ| ≤ A Lζ exp (L (T - a)) B (T - a)`. -/
lemma abs_integral_mul_le_of_norm_sub_le (hac : a < c) {A : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {W : ℝ → E → E} {K : ℝ≥0} (hW : LipschitzWith K (timeDependentSuspension W))
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V)
    {L : ℝ≥0} (hL : ∀ s, LipschitzWith L (W s)) {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) {Lζ : ℝ≥0} (hζL : LipschitzWith Lζ ζ) {T : ℝ} (hT : T ∈ Icc a c)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc a T, ∀ x ∈ cthickening (V * (c - a + 2)) (tsupport ζ), ‖v t x - W t x‖ ≤ B) :
    |∫ x, ρ T x * ζ x| ≤ A * (Lζ * exp (L * (T - a)) * B) * (T - a) := by
  rw [integral_mul_eq_intervalIntegral_fderiv hac hρ hA hρc hv hweak hW hWs hWV hζ hζc hT,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A * (Lζ * exp (L * (T - a)) * B)) fun t ht ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 hT.1)])
  rw [uIoc_of_le hT.1] at ht
  have ht' : t ∈ Icc a c := ⟨ht.1.le, ht.2.trans hT.2⟩
  have he : exp (L * (T - t)) ≤ exp (L * (T - a)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) L.coe_nonneg)
  calc ‖∫ x, ρ t x * fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x)
        (0, v t x - W t x)‖ ≤ ∫ x, ‖ρ t x‖ * (Lζ * exp (L * (T - a)) * B) :=
        norm_integral_le_of_norm_le ((hρ t ht').norm.mul_const _) (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hx : x ∈ cthickening (V * (c - a + 2)) (tsupport ζ)
          · refine (norm_fderiv_comp_timeDependentFlow_apply_le hW T hWs hζ hζL hL ht.2 x
              _).trans ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left he Lζ.coe_nonneg)
              (hB t ⟨ht.1.le, ht.2⟩ x hx) (norm_nonneg _) (by positivity)
          · rw [(comp_timeDependentFlow_eq_zero_and_fderiv_eq_zero hW T hWV hT ht' hx).2]
            simp only [zero_apply, norm_zero]
            positivity)
    _ ≤ A * (Lζ * exp (L * (T - a)) * B) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hA t ht') (by positivity)

/-- The spatial scale `r = 2 e⁻⁴ᵐ`, `m ≥ 1`: `0 < r ≤ 1`, `√r = √2 e⁻²ᵐ` and
`log⁺ (r / 2)⁻¹ = 4m`. -/
lemma mollifierScale_facts {m : ℕ} (hm : 1 ≤ m) :
    0 < 2 * exp (-(2 * (m : ℝ))) ^ 2 ∧ 2 * exp (-(2 * (m : ℝ))) ^ 2 ≤ 1 ∧
      √(2 * exp (-(2 * (m : ℝ))) ^ 2) = √2 * exp (-(2 * (m : ℝ))) ∧
      log⁺ (2 * exp (-(2 * (m : ℝ))) ^ 2 / 2)⁻¹ = 4 * m := by
  set e := exp (-(2 * (m : ℝ))) with he_def
  have he0 : 0 < e := exp_pos _
  have he : e ≤ 1 / 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : e ≤ exp (-2) := exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    have h3 : exp (-2) ≤ 2⁻¹ := by rw [exp_neg]; exact (inv_le_inv₀ (exp_pos 2) two_pos).2 h2
    linarith
  refine ⟨by positivity, by nlinarith, by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq he0.le],
    ?_⟩
  have h : (2 * e ^ 2 / 2)⁻¹ = exp (4 * m) := by
    rw [show 2 * e ^ 2 / 2 = e ^ 2 by ring, he_def, sq, ← exp_add, ← exp_neg]
    congr 1; ring
  rw [h, posLog_eq_log (by rw [abs_of_pos (exp_pos _)]; exact one_le_exp (by positivity)), log_exp]

/-- **Smoothing the field at scale `m`.** A bounded field, continuous on `[a, c] × E` and with
`‖v t x - v t y‖ ≤ C ℓ(|x - y|)`, is within `(1 + 3C) √2 e⁻²ᵐ` on `[a, c] × Q`, `Q` compact, of a
smooth, globally Lipschitz field `W` bounded by the same constant, whose time slices are
`C K₁ (1 + 4m)`-Lipschitz, `K₁ = mollifierMoment E`. -/
lemma exists_smooth_approx (hac : a < c) {V C : ℝ} (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V)
    (hC : 0 ≤ C)
    (hvC : ∀ t ∈ Icc a c, ∀ x y, ‖v t x - v t y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ)) {Q : Set E}
    (hQ : IsCompact Q) {m : ℕ} (hm : 1 ≤ m) :
    ∃ W : ℝ → E → E, ∃ K : ℝ≥0, LipschitzWith K (timeDependentSuspension W) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E ↦ W p.1 p.2) ∧ (∀ s x, ‖W s x‖ ≤ V) ∧
      (∀ s, LipschitzWith (C * mollifierMoment E * (1 + 4 * m)).toNNReal (W s)) ∧
      ∀ t ∈ Icc a c, ∀ x ∈ Q, ‖v t x - W t x‖ ≤ (1 + 3 * C) * √2 * exp (-(2 * (m : ℝ))) := by
  set v' : ℝ → E → E := fun t x ↦ v (projIcc a c hac.le t) x
  have hv' : Continuous fun p : ℝ × E ↦ v' p.1 p.2 :=
    hv.comp_continuous (((continuous_subtypeVal.comp (continuous_projIcc (h := hac.le))).comp
      continuous_fst).prodMk continuous_snd) fun p ↦ ⟨(projIcc a c hac.le p.1).prop, mem_univ _⟩
  have hvv' : ∀ t ∈ Icc a c, v' t = v t := fun t ht ↦ by simp [v', projIcc_of_mem hac.le ht]
  set e := exp (-(2 * (m : ℝ)))
  set r := 2 * e ^ 2
  obtain ⟨hr0, hr1, hsqrt, hlog⟩ := mollifierScale_facts hm
  have hP : IsCompact (Icc (a - 1) (c + 1) ×ˢ cthickening 1 Q) :=
    isCompact_Icc.prod hQ.cthickening
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hP.uniformContinuousOn_of_continuous hv'.continuousOn) (√r) (Real.sqrt_pos.2 hr0)
  let θ : ContDiffBump (0 : ℝ) :=
    ⟨min δ 1 / 2, min δ 1, half_pos (lt_min hδ one_pos), half_lt_self (lt_min hδ one_pos)⟩
  let η : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hV' (t : ℝ) (x : E) : ‖v' t x‖ ≤ V := hV _ (projIcc a c hac.le t).prop x
  obtain ⟨K, hK⟩ := exists_lipschitzWith_spaceTimeMollify θ η hv' hV'
  refine ⟨fun t x ↦ spaceTimeMollify θ η v' (t, x), K, lipschitzWith_timeDependentSuspension hK,
    contDiff_spaceTimeMollify θ η hv', fun s x ↦ norm_spaceTimeMollify_le θ η hV' (s, x),
    fun s ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have h := lipschitzWith_spaceTimeMollify_apply θ η hv' (fun s ↦
      lipschitzWith_normed_convolution_of_logLipschitz (hv'.comp (Continuous.prodMk_right s)) hC
        (hvC _ (projIcc a c hac.le s).prop) η (by change r = 2 * (r / 2); ring)) s
    change LipschitzWith (C * mollifierMoment E * (1 + log⁺ (r / 2)⁻¹)).toNNReal _ at h
    rwa [hlog] at h
  rw [norm_sub_rev, ← hvv' t ht, show (1 + 3 * C) * √2 * e = √r + 3 * C * √r by rw [hsqrt]; ring]
  refine norm_spaceTimeMollify_sub_le θ η hv' fun s y hs hy ↦ ?_
  have hd : dist (x - y) x = ‖y‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have hs1 := abs_lt.1 (hs.trans_le (min_le_right _ _))
  have hxy : x - y ∈ cthickening 1 Q := mem_cthickening_of_dist_le _ x 1 Q hx (by
    rw [hd]; exact (hy.le.trans hr1))
  calc ‖v' (t - s) (x - y) - v' t x‖
      ≤ ‖v' (t - s) (x - y) - v' t (x - y)‖ + ‖v' t (x - y) - v' t x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ √r + 3 * C * √r := by
        refine add_le_add ?_ ?_
        · rw [← dist_eq_norm]
          refine (hδ' (t - s, x - y) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hxy⟩ (t, x - y)
            ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hxy⟩ ?_).le
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            max_eq_left (abs_nonneg _)]
          exact hs.trans_le (min_le_left _ _)
        refine (hvC _ (projIcc a c hac.le t).prop _ _).trans ?_
        rw [hd]
        calc C * (‖y‖ * (1 + log⁺ ‖y‖⁻¹)) ≤ C * (3 * √‖y‖) := mul_le_mul_of_nonneg_left
              (mul_one_add_posLog_inv_le_three_mul_sqrt (norm_nonneg _) (hy.le.trans hr1)) hC
          _ ≤ C * (3 * √r) := by gcongr
          _ = 3 * C * √r := by ring

/-- **One mollification scale.** Comparing with the smooth field of `exists_smooth_approx`, the
duality bound gives `|∫ ρ T ζ| ≤ A Lζ (1 + 3C) √2 exp (C K₁ (T - a)) (T - a) e⁻ᵐ` once
`C K₁ (T - a) ≤ 1/4`. -/
lemma abs_integral_mul_le_exp_neg (hac : a < c) {A V C : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hC : 0 ≤ C)
    (hvC : ∀ t ∈ Icc a c, ∀ x y, ‖v t x - v t y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) {Lζ : ℝ≥0}
    (hζL : LipschitzWith Lζ ζ) {T : ℝ} (hT : T ∈ Icc a c)
    (hτ : C * mollifierMoment E * (T - a) ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m) :
    |∫ x, ρ T x * ζ x| ≤ A * Lζ * (1 + 3 * C) * √2 * exp (C * mollifierMoment E * (T - a)) *
      (T - a) * exp (-(m : ℝ)) := by
  set K₁ := mollifierMoment E
  have hv := continuousOn_uncurry_of_logLipschitz hC hvC hcont
  obtain ⟨W, K, hW, hWs, hWV, hL, hB⟩ :=
    exists_smooth_approx hac hV hC hvC hv (hζc.isCompact.cthickening (r := V * (c - a + 2))) hm
  set e := exp (-(2 * (m : ℝ))) with he_def
  have hc0 : 0 ≤ (1 + 3 * C) * √2 * e :=
    mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (exp_pos _).le
  have hmain := abs_integral_mul_le_of_norm_sub_le hac hρ hA hρc hv hweak hW hWs hWV hL hζ hζc hζL
    hT hc0 fun t ht x hx ↦ hB t ⟨ht.1, ht.2.trans hT.2⟩ x hx
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA a ⟨le_rfl, hac.le⟩)
  have hτ0 : 0 ≤ T - a := sub_nonneg.2 hT.1
  have hexp : exp ((C * K₁ * (1 + 4 * m)).toNNReal * (T - a)) ≤
      exp (C * K₁ * (T - a)) * exp m := by
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hC mollifierMoment_nonneg) (by positivity)),
      ← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hτ) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hme : exp m * e = exp (-(m : ℝ)) := by rw [he_def, ← exp_add]; congr 1; ring
  refine hmain.trans ?_
  calc A * (Lζ * exp ((C * K₁ * (1 + 4 * m)).toNNReal * (T - a)) * ((1 + 3 * C) * √2 * e)) *
        (T - a)
      ≤ A * (Lζ * (exp (C * K₁ * (T - a)) * exp m) * ((1 + 3 * C) * √2 * e)) * (T - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp Lζ.coe_nonneg) hc0) hA0) hτ0
    _ = A * Lζ * (1 + 3 * C) * √2 * exp (C * K₁ * (T - a)) * (T - a) * (exp m * e) := by ring
    _ = _ := by rw [hme]

/-- **The local step.** If `C K₁ (T - a) ≤ 1/4`, then `ρ T = 0` almost everywhere. -/
lemma ae_eq_zero_of_mul_sub_le (hac : a < c) {A V C : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hC : 0 ≤ C)
    (hvC : ∀ t ∈ Icc a c, ∀ x y, ‖v t x - v t y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {T : ℝ} (hT : T ∈ Icc a c) (hτ : C * mollifierMoment E * (T - a) ≤ 1 / 4) :
    ρ T =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hρ T hT).locallyIntegrable
    fun ζ hζ hζc ↦ ?_
  obtain ⟨Lζ, hζL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hζc hζ (by simp)
  simp_rw [smul_eq_mul, mul_comm (ζ _)]
  set X := A * Lζ * (1 + 3 * C) * √2 * exp (C * mollifierMoment E * (T - a)) * (T - a)
  have hX : Tendsto (fun m : ℕ ↦ X * exp (-(m : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul X
  exact abs_nonpos_iff.1 (ge_of_tendsto hX (eventually_atTop.2 ⟨1, fun m hm ↦
    abs_integral_mul_le_exp_neg hac hρ hA hρc hV hC hvC hcont hweak hζ hζc hζL hT hτ hm⟩))

/-- **Uniqueness for the continuity equation with a log-Lipschitz field.** Let
`v : ℝ → E → E` be bounded on `[a, c]`, with `‖v t x - v t y‖ ≤ C ℓ(|x - y|)`,
`ℓ(ρ) = ρ (1 + log⁺ ρ⁻¹)`, and continuous in time at every point. Let `ρ` be bounded in `L¹`
and weakly continuous on `[a, c]` and solve `∂ₜρ + div (ρ v) = 0` with `ρ a = 0`, weakly on
`[a, c)`: `∫∫ ρ (∂ₜψ + ⟪v, ∇ψ⟫) = 0` for smooth compactly supported `ψ` vanishing for `t ≥ c`.
Then `ρ t = 0` almost everywhere for every `t ∈ [a, c]`. -/
theorem ae_eq_zero_of_weak_continuity_equation (hac : a < c) {A V C : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hC : 0 ≤ C)
    (hvC : ∀ t ∈ Icc a c, ∀ x y, ‖v t x - v t y‖ ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0) :
    ∀ t ∈ Icc a c, ρ t =ᵐ[volume] 0 := by
  set K₁ := mollifierMoment E
  have hP : 0 ≤ C * K₁ := mul_nonneg hC mollifierMoment_nonneg
  set τ := 1 / (4 * (C * K₁ + 1))
  have hτ0 : 0 < τ := one_div_pos.2 (by linarith)
  have hτ : C * K₁ * τ ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  -- Steps of length `τ`, restarting the equation at `a + n τ`.
  have key (n : ℕ) : ∀ t ∈ Icc a c, t ≤ a + n * τ → ρ t =ᵐ[volume] 0 := by
    induction n with
    | zero =>
      intro t ht ht'
      refine ae_eq_zero_of_mul_sub_le hac hρ hA hρc hV hC hvC hcont hweak ht ?_
      rw [show t - a = 0 by push_cast at ht'; linarith [ht.1], mul_zero]; norm_num
    | succ n ih =>
      intro t ht ht'
      by_cases htn : t ≤ a + n * τ
      · exact ih t ht htn
      set a' := a + n * τ
      have ha' : a ≤ a' := le_add_of_nonneg_right (by positivity)
      have hsub : Icc a' c ⊆ Icc a c := Icc_subset_Icc_left ha'
      refine ae_eq_zero_of_mul_sub_le ((lt_of_not_ge htn).trans_le ht.2) (A := A) (V := V)
        (fun s hs ↦ hρ s (hsub hs)) (fun s hs ↦ hA s (hsub hs))
        (fun g hg hgc ↦ (hρc g hg hgc).mono hsub) (fun s hs ↦ hV s (hsub hs)) hC
        (fun s hs ↦ hvC s (hsub hs)) (fun x ↦ (hcont x).mono hsub) (fun ψ hψ hψc hψs ↦ ?_)
        ⟨(lt_of_not_ge htn).le, ht.2⟩ ?_
      · rw [← hweak ψ hψ hψc hψs, ← inter_eq_right.2 (Ioo_subset_Ioo_left ha'),
          ← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases h : s ∈ Ioo a' c
        · rw [indicator_of_mem h]
        rw [indicator_of_notMem h, eq_comm]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ih s ⟨hs.1.le, hs.2.le⟩ (not_lt.1 fun h' ↦ h ⟨h', hs.2⟩)] with x hx
        simp [hx]
      · have : t - a' ≤ τ := by push_cast at ht'; linarith
        exact (mul_le_mul_of_nonneg_left this hP).trans hτ
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ((c - a) / τ)
  exact key n t ht (by have := (div_le_iff₀ hτ0).1 hn; linarith [ht.2])

end Duality

end TauCeti
