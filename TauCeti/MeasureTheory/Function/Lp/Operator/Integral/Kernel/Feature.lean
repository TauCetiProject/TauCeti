/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.Algebra.InfiniteSum.UniformTail

/-!
# The feature operator of a continuous family of vectors

Let `Φ : C(D, H)` be a continuous family of vectors in a real or complex inner product space, on
a compact space `D` with a finite Borel measure `μ`. The *feature operator* `J` sends `h` to the
function `x ↦ ⟪Φ x, h⟫`, as a continuous function or as an element of `L²(μ)`. When `H` is
complete, `J` is a Hilbert–Schmidt operator into `L²(μ)` with `‖J‖_HS ^ 2 = ∫ ‖Φ x‖ ^ 2 dμ`, and
`J J†` is the integral operator of the kernel `⟪Φ x, Φ y⟫`, of trace class with
`Tr (J J†) = ∫ ⟪Φ x, Φ x⟫ dμ`. No separability of `H` is assumed.

## Main definitions

* `ContinuousMap.featureToContinuousMap`: the feature operator into `C(D, 𝕜)`.
* `ContinuousMap.featureToLp`: the feature operator into `L²(μ)`.

## Main results

* `ContinuousMap.inner_eq_zero_of_featureToLp_eq_zero`: a vector killed by the feature operator
  into `L²(μ)` is orthogonal to `Φ x` for every `x` in the support of `μ`.
* `ContinuousMap.inner_adjoint_featureToLp`, `ContinuousMap.adjoint_featureToLp_apply`: the adjoint
  is `J† f = ∫ f x • Φ x dμ`, in the weak and in the strong form.
* `ContinuousMap.hasSum_norm_featureToLp_sq`: the integrated Parseval identity
  `∑ᵢ ‖J bᵢ‖ ^ 2 = ∫ ‖Φ x‖ ^ 2 dμ` along any Hilbert basis.
* `ContinuousMap.featureToLp_mem_hilbertSchmidt`, `ContinuousMap.isCompactOperator_featureToLp`:
  `J` is Hilbert–Schmidt, hence compact.
* `ContinuousMap.isKernelOperatorL2_featureToLp_comp_adjoint`: `J J†` is the integral operator of
  `⟪Φ x, Φ y⟫`.
* `ContinuousMap.nuclearENorm_featureToLp_comp_adjoint`,
  `ContinuousMap.trace_featureToLp_comp_adjoint`: the trace norm and the trace of `J J†`.

## References

* Adapted from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
  `CKMA/Analysis/IntegralEquation/Mercer.lean`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace ENNReal

namespace ContinuousMap

variable {D H : Type*} [TopologicalSpace D] [CompactSpace D]

section Operator

variable [SeminormedAddCommGroup H] (Φ : C(D, H)) (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]

/-- The feature operator `h ↦ (x ↦ ⟪Φ x, h⟫)` of a continuous family `Φ` of vectors, as a bounded
operator into the continuous functions on the compact domain. -/
def featureToContinuousMap : H →L[𝕜] C(D, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun x ↦ ⟪Φ x, h⟫_𝕜, Φ.continuous.inner continuous_const⟩
      map_add' := fun h g ↦ ContinuousMap.ext fun x ↦ inner_add_right (Φ x) h g
      map_smul' := fun c h ↦ ContinuousMap.ext fun x ↦ inner_smul_right (Φ x) h c }
    ‖Φ‖ fun h ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      fun x ↦ (norm_inner_le_norm (Φ x) h).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm Φ x) (norm_nonneg _))

@[simp]
theorem featureToContinuousMap_apply (h : H) (x : D) :
    Φ.featureToContinuousMap 𝕜 h x = ⟪Φ x, h⟫_𝕜 := (rfl)

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

/-- The feature operator `h ↦ (x ↦ ⟪Φ x, h⟫)` into `L²(μ)`: the operator
`ContinuousMap.featureToContinuousMap` followed by the map `ContinuousMap.toLp`, which sends a
continuous function to its almost-everywhere equivalence class. -/
def featureToLp : H →L[𝕜] Lp 𝕜 2 μ :=
  (ContinuousMap.toLp 2 μ 𝕜).comp (Φ.featureToContinuousMap 𝕜)

theorem featureToLp_def :
    Φ.featureToLp 𝕜 μ = (ContinuousMap.toLp 2 μ 𝕜).comp (Φ.featureToContinuousMap 𝕜) := (rfl)

theorem featureToLp_apply (h : H) :
    Φ.featureToLp 𝕜 μ h = ContinuousMap.toLp 2 μ 𝕜 (Φ.featureToContinuousMap 𝕜 h) := by
  rw [featureToLp_def, ContinuousLinearMap.comp_apply]

/-- `Φ.featureToLp 𝕜 μ h` is almost everywhere `x ↦ ⟪Φ x, h⟫`. -/
theorem coeFn_featureToLp (h : H) : Φ.featureToLp 𝕜 μ h =ᵐ[μ] fun x ↦ ⟪Φ x, h⟫_𝕜 := by
  rw [featureToLp_apply]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ (Φ.featureToContinuousMap 𝕜 h)]
    with x hx
  rw [hx, featureToContinuousMap_apply]

variable {𝕜 μ} in
/-- A vector `h` killed by `Φ.featureToLp 𝕜 μ` is orthogonal to the feature vectors `Φ x` at every
point `x` of the support of `μ`: the continuous function `x ↦ ⟪Φ x, h⟫` vanishes almost
everywhere, hence on the support. -/
theorem inner_eq_zero_of_featureToLp_eq_zero {h : H} (hh : Φ.featureToLp 𝕜 μ h = 0) {x : D}
    (hx : x ∈ μ.support) : ⟪Φ x, h⟫_𝕜 = 0 := by
  have hae : (fun x ↦ ⟪Φ x, h⟫_𝕜) =ᵐ[μ] fun _ ↦ 0 :=
    (Φ.coeFn_featureToLp 𝕜 μ h).symm.trans (hh ▸ Lp.coeFn_zero 𝕜 2 μ)
  exact Measure.eqOn_support_of_ae_eq (Φ.continuous.inner continuous_const) continuous_const
    hae hx

/-- The squared `L²` norm of `Φ.featureToLp 𝕜 μ h` is `∫ ‖⟪Φ x, h⟫‖ ^ 2`. -/
theorem norm_featureToLp_sq (h : H) :
    ‖Φ.featureToLp 𝕜 μ h‖ ^ 2 = ∫ x, ‖⟪Φ x, h⟫_𝕜‖ ^ 2 ∂μ :=
  Lp.norm_sq_eq_integral_of_ae_eq (Φ.coeFn_featureToLp 𝕜 μ h)

end Operator

section Parseval

variable [NormedAddCommGroup H] (Φ : C(D, H)) (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 H]
  [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

/-- **Integrated Parseval identity.** Along any Hilbert basis `(bᵢ)`, the squared `L²` norms
`‖Φ.featureToLp 𝕜 μ bᵢ‖ ^ 2 = ∫ ‖⟪Φ x, bᵢ⟫‖ ^ 2` sum to `∫ ‖Φ x‖ ^ 2`: by Dini's theorem the
Parseval series of `‖Φ x‖ ^ 2` converges uniformly on the compact domain. -/
theorem hasSum_norm_featureToLp_sq {ι : Type*} (b : HilbertBasis ι 𝕜 H) :
    HasSum (fun i ↦ ‖Φ.featureToLp 𝕜 μ (b i)‖ ^ 2) (∫ x, ‖Φ x‖ ^ 2 ∂μ) := by
  let q (i : ι) : C(D, ℝ) :=
    ⟨fun x ↦ ‖⟪Φ x, b i⟫_𝕜‖ ^ 2, (Φ.continuous.inner continuous_const).norm.pow 2⟩
  have hq : HasSum q ⟨fun x ↦ ‖Φ x‖ ^ 2, Φ.continuous.norm.pow 2⟩ :=
    ContinuousMap.hasSum_of_nonneg_of_forall_hasSum (fun _ _ ↦ sq_nonneg _) fun x ↦ by
      simpa only [q, ContinuousMap.coe_mk, norm_inner_symm (𝕜 := 𝕜) (b _)] using
        b.hasSum_norm_inner_sq (Φ x)
  refine (((continuous_integral_continuousMap (μ := μ)).tendsto _).comp hq).congr fun s ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [integral_finsetSum s fun i _ ↦ (q i).integrable μ]
  exact Finset.sum_congr rfl fun i _ ↦ (Φ.norm_featureToLp_sq 𝕜 μ (b i)).symm

end Parseval

section Adjoint

variable [NormedAddCommGroup H] [CompleteSpace H] (Φ : C(D, H)) (𝕜 : Type*) [RCLike 𝕜]
  [InnerProductSpace 𝕜 H] [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ]

/-- The adjoint of the feature operator in weak form: `⟪h, J† f⟫ = ∫ ⟪h, Φ y⟫ * f y dμ(y)` for
every fixed vector `h`. -/
theorem inner_adjoint_featureToLp (h : H) (f : Lp 𝕜 2 μ) :
    ⟪h, (Φ.featureToLp 𝕜 μ).adjoint f⟫_𝕜 = ∫ y, ⟪h, Φ y⟫_𝕜 * f y ∂μ := by
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Φ.coeFn_featureToLp 𝕜 μ h] with y hy
  rw [hy, RCLike.inner_apply', inner_conj_symm]

/-- The adjoint of the feature operator integrates a function against the feature vectors:
`J† f = ∫ f x • Φ x dμ`. -/
theorem adjoint_featureToLp_apply [NormedSpace ℝ H] (f : Lp 𝕜 2 μ) :
    (Φ.featureToLp 𝕜 μ).adjoint f = ∫ x, f x • Φ x ∂μ := by
  have hf : Integrable (fun x ↦ f x • Φ x) μ :=
    ((Lp.memLp f).integrable one_le_two).smul_bdd ‖Φ‖ (Φ.integrable μ).aestronglyMeasurable
      (.of_forall Φ.norm_coe_le_norm)
  refine ext_inner_left 𝕜 fun h ↦ ?_
  rw [inner_adjoint_featureToLp, ← integral_inner hf]
  simp only [inner_smul_right, mul_comm]

/-- The feature operator into `L²(μ)` is a Hilbert–Schmidt operator. -/
theorem featureToLp_mem_hilbertSchmidt :
    Φ.featureToLp 𝕜 μ ∈
      ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H (Lp 𝕜 2 μ)).finiteSubmodule := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 H
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  exact (Φ.hasSum_norm_featureToLp_sq 𝕜 μ b).summable

/-- The feature operator into `L²(μ)` is compact. -/
theorem isCompactOperator_featureToLp : IsCompactOperator (Φ.featureToLp 𝕜 μ) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 H
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b)
    ((OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).1
      (Φ.featureToLp_mem_hilbertSchmidt 𝕜 μ))

/-- For the feature operator `J`, the product `J J†` is the integral operator of the kernel
`⟪Φ x, Φ y⟫`. -/
theorem isKernelOperatorL2_featureToLp_comp_adjoint :
    IsKernelOperatorL2 ((Φ.featureToLp 𝕜 μ).comp (Φ.featureToLp 𝕜 μ).adjoint)
      fun p : D × D ↦ ⟪Φ p.1, Φ p.2⟫_𝕜 := by
  rw [isKernelOperatorL2_def]
  intro f
  simp only [← inner_adjoint_featureToLp]
  exact Φ.coeFn_featureToLp 𝕜 μ _

/-- **The trace norm of `J J†`** for the feature operator `J` is `∫ ‖Φ x‖ ^ 2 dμ`. In particular
`J J†` is trace class. -/
theorem nuclearENorm_featureToLp_comp_adjoint :
    ((Φ.featureToLp 𝕜 μ).comp (Φ.featureToLp 𝕜 μ).adjoint).nuclearENorm =
      ENNReal.ofReal (∫ x, ‖Φ x‖ ^ 2 ∂μ) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 H
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  have hs := Φ.hasSum_norm_featureToLp_sq 𝕜 μ b
  have h := (Φ.featureToLp 𝕜 μ).adjoint.nuclearENorm_adjoint_comp_self c
  rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.hilbertSchmidtEnergy_adjoint _ b c,
    ContinuousLinearMap.hilbertSchmidtEnergy_def] at h
  rw [h, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs.summable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The trace of `J J†`** for the feature operator `J` is `∫ ⟪Φ x, Φ x⟫ dμ`. -/
theorem trace_featureToLp_comp_adjoint :
    ((Φ.featureToLp 𝕜 μ).comp (Φ.featureToLp 𝕜 μ).adjoint).trace = ∫ x, ⟪Φ x, Φ x⟫_𝕜 ∂μ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 H
  have hJ := Φ.featureToLp_mem_hilbertSchmidt 𝕜 μ
  have h := ContinuousLinearMap.hasSum_inner_adjoint_apply_apply_trace_comp_right hJ
    (OperatorIdealFamily.adjoint_mem_hilbertSchmidt hJ) b
  simp only [ContinuousLinearMap.adjoint_adjoint, inner_self_eq_norm_sq_to_K] at h
  have hs := (Φ.hasSum_norm_featureToLp_sq 𝕜 μ b).mapL (RCLike.ofRealCLM (K := 𝕜))
  simp only [RCLike.ofRealCLM_apply, RCLike.ofReal_pow] at hs
  simp only [h.unique hs, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal]

end Adjoint

end ContinuousMap
