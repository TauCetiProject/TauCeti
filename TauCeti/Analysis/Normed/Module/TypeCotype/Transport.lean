/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.Norm.Map

import TauCeti.Data.ENNReal.Mul
import TauCeti.Topology.Instances.ENNReal

/-!
# Transport of optimal type and cotype constants

A linear embedding with bounds `‖v‖ ≤ K * ‖f v‖` and `‖f v‖ ≤ M * ‖v‖` transports
both optimal constants from its range to its domain with loss at most `K * M`.
The sequence exponent and random moment are independent, and either may be infinity.
The coefficient law need not be symmetric, bounded, or have a finite moment.
In particular, isometric embeddings preserve upper bounds on these constants.

Type constants also pass to quotients: if a linear map is bounded by `M` and every vector of
its codomain has lifts of norm arbitrarily close to `K` times its own, the fixed-length and
uniform type constants of the codomain are at most `M * K` times those of the domain. The
lifts need not depend linearly on the vector.

The cotype estimates use the defining ratios rather than admissibility of the optimal
multiplier: for unbounded laws at infinite moment the optimal constant may vanish
without satisfying the finite-tuple inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 54–56.

The transport argument extends the real second-moment transport in
`TauCeti.HasType.of_map` and `TauCeti.HasCotype.of_map` to the optimal constants.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace LinearMap

open TauCeti.TypeCotype

variable {𝕜 E F : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} {p q s : ℝ≥0∞} {n : ℕ} {K M : ℝ≥0}

/-- A linear embedding transports fixed-length type with loss at most the product
of its upper and inverse norm bounds. -/
theorem typeAt_le [Fact (1 ≤ p)] (f : E →ₗ[𝕜] F)
    (hK : ∀ v, ‖v‖ ≤ K * ‖f v‖) (hM : ∀ v, ‖f v‖ ≤ M * ‖v‖) :
    typeAt E ν p s n ≤ K * typeAt F ν p s n * M := by
  apply typeAt_le_iff.mpr
  intro x
  calc
    lawNorm ν s x ≤ K * lawNorm ν s (fun i ↦ f (x i)) := by
      simpa using f.lawNorm_le_mul_comp hK x
    _ ≤ K * (typeAt F ν p s n *
        (M * ENNReal.ofReal ‖WithLp.toLp p x‖)) := by
      gcongr
      exact (lawNorm_le_typeAt_mul (fun i ↦ f (x i))).trans (mul_le_mul_right
        ((ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)).mpr
          (PiLp.norm_toLp_comp_le (p := p) hM x)) _)
    _ = _ := by ring

/-- Fixed-length type passes to quotients. If `f` is bounded by `M` and every vector `y` has
lifts of norm at most `d * K * ‖y‖` for each `d > 1`, then the type constant of the codomain is
at most `M * K` times that of the domain. -/
theorem typeAt_le_of_forall_exists_lift [Fact (1 ≤ p)] (f : E →ₗ[𝕜] F)
    (hM : ∀ v, ‖f v‖ ≤ M * ‖v‖)
    (hK : ∀ d : ℝ, 1 < d → ∀ y, ∃ v, f v = y ∧ ‖v‖ ≤ d * K * ‖y‖) :
    typeAt F ν p s n ≤ M * typeAt E ν p s n * K := by
  refine ENNReal.le_of_forall_one_lt_le_ofReal_pow_mul 1 fun d hd ↦ typeAt_le_iff.mpr fun y ↦ ?_
  choose x hfx hx using fun i ↦ hK d hd (y i)
  have hseq : ‖WithLp.toLp p x‖ ≤ d * K * ‖WithLp.toLp p y‖ :=
    PiLp.norm_le_mul_of_forall_norm_le_mul hx
  calc
    lawNorm ν s y ≤ M * lawNorm ν s x := by
      simpa [hfx] using f.lawNorm_comp_le (ν := ν) (s := s) hM x
    _ ≤ M * (typeAt E ν p s n * ENNReal.ofReal (d * K * ‖WithLp.toLp p y‖)) := by
      gcongr
      exact (lawNorm_le_typeAt_mul x).trans (by gcongr)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal, pow_one]
      ring

/-- A linear embedding transports uniform type with loss at most the product
of its upper and inverse norm bounds. -/
theorem tau_le [Fact (1 ≤ p)] (f : E →ₗ[𝕜] F)
    (hK : ∀ v, ‖v‖ ≤ K * ‖f v‖) (hM : ∀ v, ‖f v‖ ≤ M * ‖v‖) :
    tau E ν p s ≤ K * tau F ν p s * M := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_le f hK hM).trans
    (by gcongr; exact typeAt_le_tau n)

/-- Uniform type passes to quotients. If `f` is bounded by `M` and every vector `y` has
lifts of norm at most `d * K * ‖y‖` for each `d > 1`, then the type constant of the codomain is
at most `M * K` times that of the domain. -/
theorem tau_le_of_forall_exists_lift [Fact (1 ≤ p)] (f : E →ₗ[𝕜] F)
    (hM : ∀ v, ‖f v‖ ≤ M * ‖v‖)
    (hK : ∀ d : ℝ, 1 < d → ∀ y, ∃ v, f v = y ∧ ‖v‖ ≤ d * K * ‖y‖) :
    tau F ν p s ≤ M * tau E ν p s * K := by
  rw [tau_def]
  exact iSup_le fun n ↦ (typeAt_le_of_forall_exists_lift f hM hK).trans
    (by gcongr; exact typeAt_le_tau n)

/-- A linear embedding transports fixed-length cotype with loss at most the product
of its upper and inverse norm bounds, even if the scalar moment is infinite. -/
theorem cotypeAt_le [Fact (1 ≤ q)] (f : E →ₗ[𝕜] F)
    (hK : ∀ v, ‖v‖ ≤ K * ‖f v‖) (hM : ∀ v, ‖f v‖ ≤ M * ‖v‖) :
    cotypeAt E ν q s n ≤ K * cotypeAt F ν q s n * M := by
  by_cases hM0 : M = 0
  · have hv (v : E) : v = 0 := by
      have hf0 : ‖f v‖ = 0 := le_antisymm (by simpa [hM0] using hM v) (norm_nonneg _)
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa [hf0] using hK v) (norm_nonneg _)
    have : Subsingleton E := ⟨fun v w ↦ (hv v).trans (hv w).symm⟩
    simp
  have hM0' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM0
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  have hseq : ENNReal.ofReal ‖WithLp.toLp q x‖ ≤
      K * ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ f (x i))‖ :=
    (ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)).mpr
      (PiLp.norm_le_mul_of_forall_norm_le_mul
        (x := WithLp.toLp q x) (y := WithLp.toLp q (fun i ↦ f (x i))) (fun i ↦ hK (x i)))
  have hrand : (M : ℝ≥0∞)⁻¹ * lawNorm ν s (fun i ↦ f (x i)) ≤ lawNorm ν s x := by
    apply (ENNReal.inv_mul_le_iff hM0' ENNReal.coe_ne_top).mpr
    simpa using f.lawNorm_comp_le hM x
  calc
    _ ≤ (K * ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ f (x i))‖) /
        ((M : ℝ≥0∞)⁻¹ * lawNorm ν s (fun i ↦ f (x i))) :=
      ENNReal.div_le_div hseq hrand
    _ = K * (ENNReal.ofReal ‖WithLp.toLp q (fun i ↦ f (x i))‖ /
        lawNorm ν s (fun i ↦ f (x i))) * M := by
      rw [div_eq_mul_inv, ENNReal.mul_inv
        (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top))
        (Or.inl (ENNReal.inv_ne_top.mpr hM0')), inv_inv, div_eq_mul_inv]
      ring
    _ ≤ _ := by gcongr; exact div_le_cotypeAt (fun i ↦ f (x i))

/-- A linear embedding transports uniform cotype with loss at most the product
of its upper and inverse norm bounds, without scalar moment assumptions. -/
theorem cot_le [Fact (1 ≤ q)] (f : E →ₗ[𝕜] F)
    (hK : ∀ v, ‖v‖ ≤ K * ‖f v‖) (hM : ∀ v, ‖f v‖ ≤ M * ‖v‖) :
    cot E ν q s ≤ K * cot F ν q s * M := by
  rw [cot_def]
  exact iSup_le fun n ↦ (cotypeAt_le f hK hM).trans
    (by gcongr; exact cotypeAt_le_cot n)

/-- An embedding with a common positive lower scale and upper scale `D` times as large
transports the uniform type constant with loss at most `D`. -/
theorem tau_le_of_distortion [Fact (1 ≤ p)] (f : E →ₗ[𝕜] F)
    {b D : ℝ≥0} (hb : 0 < b) (hlo : ∀ v, b * ‖v‖ ≤ ‖f v‖)
    (hhi : ∀ v, ‖f v‖ ≤ (D * b : ℝ≥0) * ‖v‖) :
    tau E ν p s ≤ D * tau F ν p s := by
  have hK (v : E) : ‖v‖ ≤ (b⁻¹ : ℝ≥0) * ‖f v‖ := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ (NNReal.coe_pos.mpr hb)]
    exact hlo v
  exact (f.tau_le hK hhi).trans_eq (ENNReal.coe_inv_mul_mul_coe_mul hb.ne' D _)

/-- An embedding with a common positive lower scale and upper scale `D` times as large
transports the uniform cotype constant with loss at most `D`. -/
theorem cot_le_of_distortion [Fact (1 ≤ q)] (f : E →ₗ[𝕜] F)
    {b D : ℝ≥0} (hb : 0 < b) (hlo : ∀ v, b * ‖v‖ ≤ ‖f v‖)
    (hhi : ∀ v, ‖f v‖ ≤ (D * b : ℝ≥0) * ‖v‖) :
    cot E ν q s ≤ D * cot F ν q s := by
  have hK (v : E) : ‖v‖ ≤ (b⁻¹ : ℝ≥0) * ‖f v‖ := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ (NNReal.coe_pos.mpr hb)]
    exact hlo v
  exact (f.cot_le hK hhi).trans_eq (ENNReal.coe_inv_mul_mul_coe_mul hb.ne' D _)

end LinearMap

namespace ContinuousLinearEquiv

open TauCeti.TypeCotype

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} {p q s : ℝ≥0∞}

/-- A continuous linear equivalence transports uniform type with loss at most its distortion,
for arbitrary coefficient laws and random moments. -/
theorem tau_le [Fact (1 ≤ p)] (e : E ≃L[𝕜] F) :
    tau E ν p s ≤ ‖e.symm.toContinuousLinearMap‖ₑ * tau F ν p s *
      ‖e.toContinuousLinearMap‖ₑ := by
  simpa only [eNorm_eq_nnNorm] using e.toLinearMap.tau_le (M := ‖e.toContinuousLinearMap‖₊)
    (e.antilipschitzWith.le_mul_norm (map_zero e)) e.toContinuousLinearMap.le_opNorm

/-- A continuous linear equivalence transports uniform cotype with loss at most its distortion,
for arbitrary coefficient laws and random moments. -/
theorem cot_le [Fact (1 ≤ q)] (e : E ≃L[𝕜] F) :
    cot E ν q s ≤ ‖e.symm.toContinuousLinearMap‖ₑ * cot F ν q s *
      ‖e.toContinuousLinearMap‖ₑ := by
  simpa only [eNorm_eq_nnNorm] using e.toLinearMap.cot_le (M := ‖e.toContinuousLinearMap‖₊)
    (e.antilipschitzWith.le_mul_norm (map_zero e)) e.toContinuousLinearMap.le_opNorm

end ContinuousLinearEquiv

namespace LinearIsometry

open TauCeti.TypeCotype

variable {𝕜 E F : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} {p q s : ℝ≥0∞} {n : ℕ}

/-- A linear isometric embedding does not increase a fixed-length type constant. -/
theorem typeAt_le (f : E →ₗᵢ[𝕜] F) : typeAt E ν p s n ≤ typeAt F ν p s n := by
  rw [typeAt_def]
  refine iSup_le fun x ↦ ?_
  have hseq : ‖WithLp.toLp p (fun i ↦ f (x i))‖ = ‖WithLp.toLp p x‖ :=
    PiLp.norm_eq_of_forall_norm_eq (fun i ↦ f.norm_map (x i))
  simpa only [f.lawNorm_comp, hseq] using
    div_le_typeAt (ν := ν) (p := p) (s := s) (fun i ↦ f (x i))

/-- A linear isometric embedding does not increase a fixed-length cotype constant. -/
theorem cotypeAt_le (f : E →ₗᵢ[𝕜] F) : cotypeAt E ν q s n ≤ cotypeAt F ν q s n := by
  rw [cotypeAt_def]
  refine iSup_le fun x ↦ ?_
  have hseq : ‖WithLp.toLp q (fun i ↦ f (x i))‖ = ‖WithLp.toLp q x‖ :=
    PiLp.norm_eq_of_forall_norm_eq (fun i ↦ f.norm_map (x i))
  simpa only [f.lawNorm_comp, hseq] using
    div_le_cotypeAt (ν := ν) (q := q) (s := s) (fun i ↦ f (x i))

/-- A linear isometric embedding does not increase the uniform type constant. -/
theorem tau_le (f : E →ₗᵢ[𝕜] F) : tau E ν p s ≤ tau F ν p s := by
  simp only [tau_def]
  exact iSup_mono fun _ ↦ f.typeAt_le

/-- A linear isometric embedding does not increase the uniform cotype constant. -/
theorem cot_le (f : E →ₗᵢ[𝕜] F) : cot E ν q s ≤ cot F ν q s := by
  simp only [cot_def]
  exact iSup_mono fun _ ↦ f.cotypeAt_le

end LinearIsometry

namespace LinearIsometryEquiv

open TauCeti.TypeCotype

variable {𝕜 E F : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} {p q s : ℝ≥0∞} {n : ℕ}

/-- Linearly isometric spaces have the same fixed-length type constants. -/
theorem typeAt_eq (f : E ≃ₗᵢ[𝕜] F) : typeAt E ν p s n = typeAt F ν p s n :=
  le_antisymm f.toLinearIsometry.typeAt_le f.symm.toLinearIsometry.typeAt_le

/-- Linearly isometric spaces have the same fixed-length cotype constants. -/
theorem cotypeAt_eq (f : E ≃ₗᵢ[𝕜] F) : cotypeAt E ν q s n = cotypeAt F ν q s n :=
  le_antisymm f.toLinearIsometry.cotypeAt_le f.symm.toLinearIsometry.cotypeAt_le

/-- Linearly isometric spaces have the same uniform type constants. -/
theorem tau_eq (f : E ≃ₗᵢ[𝕜] F) : tau E ν p s = tau F ν p s :=
  le_antisymm f.toLinearIsometry.tau_le f.symm.toLinearIsometry.tau_le

/-- Linearly isometric spaces have the same uniform cotype constants. -/
theorem cot_eq (f : E ≃ₗᵢ[𝕜] F) : cot E ν q s = cot F ν q s :=
  le_antisymm f.toLinearIsometry.cot_le f.symm.toLinearIsometry.cot_le

end LinearIsometryEquiv
