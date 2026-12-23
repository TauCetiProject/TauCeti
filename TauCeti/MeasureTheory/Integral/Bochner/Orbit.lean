/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Orbit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Ring

/-!
# Integration of operator fields with integrable orbits

For Banach spaces, an operator field whose every orbit is Bochner integrable
defines a bounded operator by integrating each orbit. This construction uses
the bounded orbit map into L¹ and the native L¹ integral. It does not require
strong measurability of the field in the operator-norm topology.

An integrable scalar majorant bounds its operator norm. If the field itself is
Bochner integrable in operator norm, the orbitwise integral agrees with that
Bochner integral.

An operator family with uniformly bounded orbits whose weighted vector orbits are integrable also
integrates scalar L¹ weights vectorwise, via `weightedStrongIntegralL1`. This construction admits
a seminormed input space
and a distinct output space, with no completeness or operator-norm measurability
hypothesis. On an incomplete codomain its value is the total Bochner integral's zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*,
  Volume I, §1.1, for orbitwise measurable operator fields.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

attribute [local instance] ContinuousConstSMul.smulCommClass_real
attribute [local instance 100] SMulCommClass.symm

section OrbitIntegral

variable {S 𝕜 X Y : Type*} [MeasurableSpace S] {μ : Measure S} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  [NormedSpace ℝ Y]

/-- Integrate an operator field orbitwise. Integrability of each orbit suffices for
the resulting linear operator to be bounded, even on an arbitrary measure space. -/
noncomputable def orbitIntegralCLM (A : S → X →L[𝕜] Y)
    (hA : ∀ x, Integrable (fun s ↦ A s x) μ) : X →L[𝕜] Y :=
  (L1.integralCLM' 𝕜).comp
    (orbitLpCLM A (fun x ↦ memLp_one_iff_integrable.2 (hA x)))

/-- Evaluation of the orbitwise integral is the integral of the orbit. -/
@[simp]
theorem orbitIntegralCLM_apply (A : S → X →L[𝕜] Y)
    (hA : ∀ x, Integrable (fun s ↦ A s x) μ) (x : X) :
    orbitIntegralCLM A hA x = ∫ s, A s x ∂μ := by
  rw [orbitIntegralCLM, ContinuousLinearMap.comp_apply, ← L1.integral_eq',
    L1.integral_eq_integral]
  exact integral_congr_ae (coeFn_orbitLpCLM A _ x)

/-- The orbit formula uniquely determines the orbitwise integral operator. -/
theorem eq_orbitIntegralCLM_iff (A : S → X →L[𝕜] Y)
    (hA : ∀ x, Integrable (fun s ↦ A s x) μ) (T : X →L[𝕜] Y) :
    T = orbitIntegralCLM A hA ↔ ∀ x, T x = ∫ s, A s x ∂μ := by
  simp only [← orbitIntegralCLM_apply A hA, ContinuousLinearMap.ext_iff]

/-- Changing an operator field on orbitwise null sets preserves its integral.
The exceptional null set may depend on the vector. -/
theorem orbitIntegralCLM_congr (A B : S → X →L[𝕜] Y)
    (hA : ∀ x, Integrable (fun s ↦ A s x) μ)
    (hB : ∀ x, Integrable (fun s ↦ B s x) μ)
    (h : ∀ x, (fun s ↦ A s x) =ᵐ[μ] fun s ↦ B s x) :
    orbitIntegralCLM A hA = orbitIntegralCLM B hB := by
  ext x
  simp only [orbitIntegralCLM_apply]
  exact integral_congr_ae (h x)

/-- An integrable nonnegative majorant bounds the norm of the orbitwise integral. -/
theorem norm_orbitIntegralCLM_le (A : S → X →L[𝕜] Y)
    (hA : ∀ x, Integrable (fun s ↦ A s x) μ) {g : S → ℝ}
    (hg : Integrable g μ) (hg_nonneg : ∀ᵐ s ∂μ, 0 ≤ g s)
    (hbound : ∀ x, ∀ᵐ s ∂μ, ‖A s x‖ ≤ g s * ‖x‖) :
    ‖orbitIntegralCLM A hA‖ ≤ ∫ s, g s ∂μ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg_of_ae hg_nonneg)
  intro x
  rw [orbitIntegralCLM_apply, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.mul_const ‖x‖) (hbound x)

/-- For a Bochner integrable operator field, orbitwise integration agrees with the
Bochner integral in the operator-norm topology. -/
theorem orbitIntegralCLM_eq_integral (A : S → X →L[𝕜] Y) (hA : Integrable A μ) :
    orbitIntegralCLM A (fun x ↦ hA.apply_continuousLinearMap x) = ∫ s, A s ∂μ := by
  ext x
  rw [orbitIntegralCLM_apply]
  simpa using integral_comp_comm_of_addMonoidHomClass (ContinuousLinearMap.apply 𝕜 Y x) hA

end OrbitIntegral

end TauCeti

public noncomputable section

open MeasureTheory

namespace TauCeti

attribute [local instance] ContinuousConstSMul.smulCommClass_real
attribute [local instance 100] SMulCommClass.symm

variable {𝕜 X E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace X]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] {μ : Measure X}


private theorem norm_integral_smul_apply_le (K : X → E →L[𝕜] F)
    (f : X →₁[μ] 𝕜) (v : E) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖) :
    ‖∫ x, f x • K x v ∂μ‖ ≤ C * ‖f‖ * ‖v‖ := by
  rw [L1.norm_eq_integral_norm]
  exact (norm_integral_smul_le (L1.integrable_coeFn f) hC).trans_eq (by ring)

variable (K : X → E →L[𝕜] F)

/-- The continuous bilinear map `(X →₁[μ] 𝕜) →L[𝕜] E →L[𝕜] F` sending an L¹ scalar weight
`f` and a vector `v` to the Bochner integral `∫ x, f x • K x v ∂μ`. The operator family `K`
has a nonnegative uniform bound on every vector orbit, with the exceptional null set allowed
to depend on the vector, and every weighted orbit `x ↦ f x • K x v` is integrable. -/
def weightedStrongIntegralL1 (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖) :
    (X →₁[μ] 𝕜) →L[𝕜] E →L[𝕜] F :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (f : X →₁[μ] 𝕜) v => ∫ x, f x • K x v ∂μ)
      (fun f₁ f₂ v => by
        rw [← integral_add (hint f₁ v) (hint f₂ v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [hx, Pi.add_apply, add_smul])
      (fun c f v => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun f v w => by
        rw [← integral_add (hint f v) (hint f w)]
        simp_rw [map_add, smul_add])
      (fun c f v => by
        rw [← integral_smul]
        simp_rw [map_smul, smul_comm c]))
    hbdd.choose fun f v ↦ by
      rw [LinearMap.mk₂_apply]
      exact norm_integral_smul_apply_le K f v (hbdd.choose_spec.2 v)

/-- The weighted strong integral of `K` against the L¹ scalar weight `f` sends `v` to
`∫ x, f x • K x v ∂μ`. -/
@[simp]
theorem weightedStrongIntegralL1_apply (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖)
    (f : X →₁[μ] 𝕜) (v : E) :
    weightedStrongIntegralL1 K μ hint hbdd f v = ∫ x, f x • K x v ∂μ := by
  rw [weightedStrongIntegralL1, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

/-- The weighted strong integral against the L¹ class of an integrable scalar function `f`
sends `v` to `∫ x, f x • K x v ∂μ`. -/
@[simp high]
theorem weightedStrongIntegralL1_toL1 (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖) {f : X → 𝕜}
    (hf : Integrable f μ) (v : E) :
    weightedStrongIntegralL1 K μ hint hbdd (hf.toL1 f) v = ∫ x, f x • K x v ∂μ := by
  rw [weightedStrongIntegralL1_apply]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

/-- On an incomplete codomain, the weighted strong integral for every L¹ scalar weight is the
zero operator, since the total Bochner integral on that codomain is defined to be zero. -/
theorem weightedStrongIntegralL1_of_not_completeSpace (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖) (hF : ¬CompleteSpace F)
    (f : X →₁[μ] 𝕜) : weightedStrongIntegralL1 K μ hint hbdd f = 0 := by
  ext v
  simp only [weightedStrongIntegralL1_apply, integral_of_not_completeSpace hF,
    zero_apply]

/-- If every orbit of `K` is almost everywhere bounded by `C * ‖v‖`, where `C` is
nonnegative, its weighted strong integral against `f` has operator norm at most `C * ‖f‖`.
The exceptional null set may depend on the vector. -/
theorem norm_weightedStrongIntegralL1_apply_le (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖)
    (f : X →₁[μ] 𝕜) :
    ‖weightedStrongIntegralL1 K μ hint ⟨C, hC0, hC⟩ f‖ ≤ C * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg f)) fun v ↦ ?_
  rw [weightedStrongIntegralL1_apply]
  exact norm_integral_smul_apply_le K f v (hC v)

/-- If every vector orbit is almost everywhere bounded by `C * ‖v‖`, with `C` nonnegative,
the weighted strong integral has operator norm at most `C` as a bilinear map. -/
theorem norm_weightedStrongIntegralL1_le (μ : Measure X)
    (hint : ∀ (f : X →₁[μ] 𝕜) (v : E), Integrable (fun x => f x • K x v) μ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, ∀ᵐ x ∂μ, ‖K x v‖ ≤ C * ‖v‖) :
    ‖weightedStrongIntegralL1 K μ hint ⟨C, hC0, hC⟩‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound₂ _ hC0 fun f v ↦
    (weightedStrongIntegralL1 K μ hint ⟨C, hC0, hC⟩ f).le_of_opNorm_le
      (norm_weightedStrongIntegralL1_apply_le K μ hint hC0 hC f) v

end TauCeti
