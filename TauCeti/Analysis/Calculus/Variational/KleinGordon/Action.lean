/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Variational.KleinGordon.Operator
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Normed.Algebra.RealField
import Mathlib.Tactic.Ring

/-!
# First and second variations of the scalar field action

On real test functions this is the action with kinetic sign `(+, -, …, -)`. Over the
complex numbers we use its **bilinear** extension. It is generally complex-valued.
Multiplying a field by `I` changes the sign of the quadratic term.

The action integrates the first-order density. The pairing and continuity results use a
measure finite on compact sets for which opens are measurable. If the measure is also
translation invariant, integration by parts gives the quadratic form `(φ, Aφ)`, where
`A = -P/2` for the massive wave operator `P`. Under this hypothesis the first variation
pairs the test direction with `2 Aφ`. The mixed derivative is the symmetric bilinear form
represented by `2 A = -P`, independent of the background and of any linear source.

All derivatives are on actual lines or affine planes of test functions. These statements
do not assume an inverse for the wave operator or a norm on the test function space.

## References

* R. E. Borcherds, *Quantum Field Theory* (handwritten lecture notes, 2001), physical p. 52
  of the 121-page scan in the LocalVariationalFieldTheory inventory, flat scalar example
  with quadratic form `(φ, Aφ)`. See also §3.9, `LVF3.Borcherds52Quadratic`, of that roadmap.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace TestFunction
open scoped Distributions LineDeriv

attribute [local instance] NormedAlgebra.Real.completeSpace

namespace TauCeti.KleinGordon

variable {E ι 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {Ω : Opens E}
  (τ : E) (v : ι → E) (m : 𝕜) [MeasurableSpace E] (μ : Measure E)

/-- The scalar action with the time derivative entering with a plus sign.
All squares are algebraic squares. -/
def action (φ : 𝓓(Ω, 𝕜)) : 𝕜 :=
  ∫ x, ((∂_{τ} φ x) ^ 2 - (∑ i, (∂_{v i} φ x) ^ 2) - m ^ 2 * φ x ^ 2) / 2 ∂μ

theorem action_def (φ : 𝓓(Ω, 𝕜)) :
    action τ v m μ φ =
      ∫ x, ((∂_{τ} φ x) ^ 2 - (∑ i, (∂_{v i} φ x) ^ 2) - m ^ 2 * φ x ^ 2) / 2 ∂μ :=
  (rfl)

@[simp]
theorem action_zero : action (Ω := Ω) τ v m μ 0 = 0 := by
  simp [action_def]

/-- Homogeneity of degree two holds for arbitrary measures. In particular, scaling
a complex field by the imaginary unit negates the action. -/
theorem action_smul (c : 𝕜) (φ : 𝓓(Ω, 𝕜)) :
    action τ v m μ (c • φ) = c ^ 2 * action τ v m μ φ := by
  rw [action_def, action_def, ← smul_eq_mul (c ^ 2), ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [LineDeriv.lineDerivOp_smul, smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

/-- Add a linear source with the positive coupling sign. The continuous dual allows
both smooth and distributional sources. -/
def actionWithSource (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (φ : 𝓓(Ω, 𝕜)) : 𝕜 :=
  action τ v m μ φ + J φ

theorem actionWithSource_def (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (φ : 𝓓(Ω, 𝕜)) :
    actionWithSource τ v m μ J φ = action τ v m μ φ + J φ :=
  (rfl)

@[simp]
theorem actionWithSource_zero (φ : 𝓓(Ω, 𝕜)) :
    actionWithSource τ v m μ 0 φ = action τ v m μ φ := by
  simp [actionWithSource_def]

variable [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts μ]

/-- The diagonal expression in the first derivatives before integration by parts.
This identity holds for measures that are not translation invariant as well. -/
theorem action_eq_sub (φ : 𝓓(Ω, 𝕜)) :
    action τ v m μ φ = (2 : 𝕜)⁻¹ *
      (bilinearPairing μ (∂_{τ} φ) (∂_{τ} φ) -
        (∑ i, bilinearPairing μ (∂_{v i} φ) (∂_{v i} φ)) - m ^ 2 * bilinearPairing μ φ φ) := by
  have hi (f : 𝓓(Ω, 𝕜)) : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa only [sq] using f.integrable_mul (μ := μ) f
  have hv := integrable_finsetSum Finset.univ fun i _ ↦ hi (∂_{v i} φ)
  have hm : Integrable (fun x ↦ m ^ 2 • (φ x ^ 2)) μ := (hi φ).smul (m ^ 2)
  have hd (x : E) :
      ((∂_{τ} φ x) ^ 2 - (∑ i, (∂_{v i} φ x) ^ 2) - m ^ 2 * φ x ^ 2) / 2 =
        (2 : 𝕜)⁻¹ • ((∂_{τ} φ x) ^ 2 - (∑ i, (∂_{v i} φ x) ^ 2) - m ^ 2 • (φ x ^ 2)) := by
    rw [div_eq_inv_mul, smul_eq_mul, smul_eq_mul]
  simp_rw [action, hd]
  rw [integral_smul, integral_sub ((hi _).sub' hv) hm,
    integral_sub (hi _) hv, integral_finsetSum _ (fun i _ ↦ hi (∂_{v i} φ)), integral_smul]
  simp only [bilinearPairing_apply, sq, smul_eq_mul]

/-- Continuity for the test function topology, including the linear source term. -/
theorem continuous_actionWithSource (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) :
    Continuous (actionWithSource τ v m μ J) := by
  have hd (w : E) : Continuous (fun φ : 𝓓(Ω, 𝕜) ↦ ∂_{w} φ) :=
    (TestFunction.lineDerivCLM 𝕜 w).continuous
  have hb : Continuous (fun φ : 𝓓(Ω, 𝕜) ↦ bilinearPairing μ φ φ) :=
    (continuous_bilinearPairing μ).comp (continuous_id.prodMk continuous_id)
  simp only [funext (actionWithSource_def τ v m μ J), funext (action_eq_sub (Ω := Ω) τ v m μ)]
  exact (continuous_const.mul (((hb.comp (hd τ)).sub
    (continuous_finsetSum _ fun i _ ↦ hb.comp (hd (v i)))).sub (continuous_const.mul hb))).add
      J.continuous

variable [μ.IsAddLeftInvariant]

/-- **Quadratic representation.** Integration by parts in each constant direction gives
the operator representing the action in the bilinear integral pairing. -/
theorem action_eq_bilinearPairing (φ : 𝓓(Ω, 𝕜)) :
    action τ v m μ φ = bilinearPairing μ φ (quadraticOperator τ v m φ) := by
  rw [action_eq_sub, quadraticOperator_apply, map_smul, bilinearPairing_massiveWaveOperator,
    smul_eq_mul]
  ring

/-- Exact quadratic expansion on an affine line. The source only affects the constant
and linear coefficients. -/
theorem actionWithSource_add_smul (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (φ h : 𝓓(Ω, 𝕜)) (t : 𝕜) :
    actionWithSource τ v m μ J (φ + t • h) = actionWithSource τ v m μ J φ +
      t * (2 * bilinearPairing μ h (quadraticOperator τ v m φ) + J h) +
        t ^ 2 * action τ v m μ h := by
  simp only [actionWithSource, action_eq_bilinearPairing, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [quadraticOperator_symm τ v m μ φ h, bilinearPairing_comm μ (quadraticOperator τ v m φ) h]
  ring

/-- The directional derivative is the pairing with `-Pφ` plus the source. -/
theorem hasDerivAt_actionWithSource (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (φ h : 𝓓(Ω, 𝕜)) :
    HasDerivAt (fun t : 𝕜 ↦ actionWithSource τ v m μ J (φ + t • h))
      (J h - bilinearPairing μ h (massiveWaveOperator τ v m φ)) 0 := by
  have hd (a b c : 𝕜) : HasDerivAt (fun t : 𝕜 ↦ a + t * b + t ^ 2 * c) b 0 := by
    have hi := hasDerivAt_id' (0 : 𝕜)
    simpa [Pi.add_def] using (((hi.mul_const b).const_add a).add ((hi.pow 2).mul_const c))
  have hc : 2 * bilinearPairing μ h (quadraticOperator τ v m φ) + J h =
      J h - bilinearPairing μ h (massiveWaveOperator τ v m φ) := by
    rw [← smul_eq_mul, ← map_smul, two_smul_quadraticOperator, map_neg, add_comm, sub_eq_add_neg]
  rw [funext (actionWithSource_add_smul τ v m μ J φ h), hc]
  exact hd _ _ _

/-- **First variation without a source.** The coefficient of the test direction is
twice the pairing with the operator representing the quadratic action. -/
theorem hasDerivAt_action (φ h : 𝓓(Ω, 𝕜)) :
    HasDerivAt (fun t : 𝕜 ↦ action τ v m μ (φ + t • h))
      (2 * bilinearPairing μ h (quadraticOperator τ v m φ)) 0 := by
  rw [← smul_eq_mul, ← map_smul, two_smul_quadraticOperator, map_neg]
  simpa using hasDerivAt_actionWithSource τ v m μ 0 φ h

/-- Stationarity in the presence of a dual source means the field represents that
source after application of the massive wave operator. -/
theorem stationary_iff (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (φ : 𝓓(Ω, 𝕜)) :
    (∀ h, HasDerivAt (fun t : 𝕜 ↦ actionWithSource τ v m μ J (φ + t • h)) 0 0) ↔
      J = bilinearPairing μ (massiveWaveOperator τ v m φ) := by
  constructor
  · intro H
    ext h
    rw [bilinearPairing_comm]
    exact sub_eq_zero.mp ((hasDerivAt_actionWithSource τ v m μ J φ h).unique (H h))
  · rintro rfl h
    simpa only [bilinearPairing_comm μ h, sub_self] using
      hasDerivAt_actionWithSource τ v m μ (bilinearPairing μ (massiveWaveOperator τ v m φ)) φ h

/-- With a source that is itself a test function the equation is an equality in the
test function space, by nondegeneracy of the pairing. -/
theorem stationary_iff_massiveWaveOperator_eq [μ.IsOpenPosMeasure] (J φ : 𝓓(Ω, 𝕜)) :
    (∀ h, HasDerivAt (fun t : 𝕜 ↦
        actionWithSource τ v m μ (bilinearPairing μ J) (φ + t • h)) 0 0) ↔
      massiveWaveOperator τ v m φ = J := by
  rw [stationary_iff, (bilinearPairing_injective μ).eq_iff, eq_comm]

/-- In the absence of a source both `Pφ = 0` and `Aφ = 0` describe the stationary points. -/
theorem stationary_iff_quadraticOperator_eq_zero [μ.IsOpenPosMeasure] (φ : 𝓓(Ω, 𝕜)) :
    (∀ h, HasDerivAt (fun t : 𝕜 ↦ action τ v m μ (φ + t • h)) 0 0) ↔
      quadraticOperator τ v m φ = 0 := by
  simpa using stationary_iff_massiveWaveOperator_eq τ v m μ 0 φ

omit [μ.IsAddLeftInvariant] in
/-- The bilinear form `(h, k) ↦ -∫ h (P k)`. For a translation-invariant measure it
is symmetric and gives the mixed second variation of `action`, even after adding a
linear source (see `hasDerivAt_deriv_actionWithSource`). -/
def hessian : 𝓓(Ω, 𝕜) →L[𝕜] 𝓓(Ω, 𝕜) →L[𝕜] 𝕜 :=
  -((massiveWaveOperator τ v m).precomp 𝕜 ∘L bilinearPairing μ)

omit [μ.IsAddLeftInvariant] in
theorem hessian_apply (h k : 𝓓(Ω, 𝕜)) :
    hessian τ v m μ h k = -bilinearPairing μ h (massiveWaveOperator τ v m k) :=
  (rfl)

omit [μ.IsAddLeftInvariant] in
theorem hessian_eq_two_mul (h k : 𝓓(Ω, 𝕜)) :
    hessian τ v m μ h k = 2 * bilinearPairing μ h (quadraticOperator τ v m k) := by
  rw [hessian_apply, ← smul_eq_mul, ← map_smul, two_smul_quadraticOperator, map_neg]

/-- For a translation-invariant measure the diagonal of the Hessian is twice the action. -/
theorem hessian_self (φ : 𝓓(Ω, 𝕜)) :
    hessian τ v m μ φ φ = 2 * action τ v m μ φ := by
  rw [hessian_eq_two_mul, action_eq_bilinearPairing]

/-- Translation invariance of the measure makes the Hessian symmetric. -/
theorem hessian_comm (h k : 𝓓(Ω, 𝕜)) : hessian τ v m μ h k = hessian τ v m μ k h := by
  rw [hessian_apply, hessian_apply, massiveWaveOperator_symm, bilinearPairing_comm]

/-- **Mixed second variation.** The derivative in `k` of the first variation in `h`
is the same bilinear form at every field, with or without a source. -/
theorem hasDerivAt_deriv_actionWithSource (J : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜) (φ h k : 𝓓(Ω, 𝕜)) :
    HasDerivAt (fun s : 𝕜 ↦
      deriv (fun t : 𝕜 ↦ actionWithSource τ v m μ J (φ + s • k + t • h)) 0)
      (hessian τ v m μ h k) 0 := by
  have hd (a b c : 𝕜) : HasDerivAt (fun s : 𝕜 ↦ a - (b + s * c)) (-c) 0 := by
    simpa using (((hasDerivAt_id' (0 : 𝕜)).mul_const c).const_add b).const_sub a
  simp only [(hasDerivAt_actionWithSource τ v m μ J _ h).deriv, map_add, map_smul, smul_eq_mul,
    hessian_apply]
  exact hd _ _ _

/-- **First variation for an external function.** A locally integrable source need not
be compactly supported. Its contribution has the same sign as its coupling. -/
theorem hasDerivAt_action_add_integral {J : E → 𝕜} (hJ : LocallyIntegrableOn J Ω μ)
    (φ h : 𝓓(Ω, 𝕜)) :
    HasDerivAt (fun t : 𝕜 ↦ action τ v m μ (φ + t • h) +
      ∫ x, (φ + t • h) x * J x ∂μ)
      (∫ x, h x * (J x - massiveWaveOperator τ v m φ x) ∂μ) 0 := by
  let j : 𝓓(Ω, 𝕜) →L[𝕜] 𝕜 := integralAgainstBilinCLM (ContinuousLinearMap.mul 𝕜 𝕜) μ J
  have hj (f : 𝓓(Ω, 𝕜)) : j f = ∫ x, f x * J x ∂μ :=
    integralAgainstBilinCLM_eq_integral hJ
  have hi : Integrable (fun x ↦ h x * J x) μ :=
    h.integrable_bilin (ContinuousLinearMap.mul 𝕜 𝕜) hJ
  have hp : Integrable (fun x ↦ h x * massiveWaveOperator τ v m φ x) μ :=
    h.integrable_mul (massiveWaveOperator τ v m φ)
  simp_rw [mul_sub]
  rw [integral_sub hi hp]
  simpa only [actionWithSource_def, hj, bilinearPairing_apply] using
    hasDerivAt_actionWithSource τ v m μ j φ h

/-- A continuous external source gives the pointwise inhomogeneous equation on `Ω`,
including when the source extends beyond the support of the field. -/
theorem stationary_iff_massiveWaveOperator_eqOn [FiniteDimensional ℝ E] [μ.IsOpenPosMeasure]
    {J : E → 𝕜} (hJ : ContinuousOn J Ω) (φ : 𝓓(Ω, 𝕜)) :
    (∀ h, HasDerivAt (fun t : 𝕜 ↦ action τ v m μ (φ + t • h) +
      ∫ x, (φ + t • h) x * J x ∂μ) 0 0) ↔ Set.EqOn (massiveWaveOperator τ v m φ) J Ω := by
  have hd := hasDerivAt_action_add_integral τ v m μ
    (hJ.locallyIntegrableOn Ω.isOpen.measurableSet) φ
  set P := massiveWaveOperator τ v m φ
  constructor
  · intro H
    have hn : Set.EqOn (J - ⇑P) 0 Ω := by
      refine Ω.isOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
        (hJ.sub P.continuous.continuousOn) fun g hg hc hs ↦ ?_
      obtain ⟨f, hf⟩ := exists_mul_eq_smul (R := 𝕜) (Ω := Ω) (n := ⊤) ⟨g, hg, hc, hs⟩
      simpa only [Pi.sub_apply, hf, TestFunction.coe_mk] using (hd f).unique (H f)
    exact fun x hx ↦ (sub_eq_zero.mp (hn hx)).symm
  · intro he h
    have hz : ∫ x, h x * (J x - P x) ∂μ = 0 := by
      simpa using h.integral_smul_congr_of_eqOn (μ := μ) (g₁ := J - ⇑P) (g₂ := 0)
        fun x hx ↦ by simp [he hx]
    simpa only [hz] using hd h

end TauCeti.KleinGordon
