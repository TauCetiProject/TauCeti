/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.RieszThorin.Bochner

/-!
# The norm of the Beurling operator near exponent two

The symbol `conj ξ / ξ` of the Beurling operator has modulus one, so by Plancherel's theorem the
operator is an isometry of `L²(ℂ)` (`TauCeti.norm_beurlingL2_apply`). On `Lᵖ(ℂ)` its norm is
finite for `1 < p < ∞`, and by the Riesz–Thorin theorem it tends to one as `p → 2`. The form used
here is that `a ‖B‖_{Lᵖ → Lᵖ} < 1` for some `p > 2`, for each `a < 1`
(`TauCeti.exists_two_lt_mul_norm_beurlingLp_lt_one`). This is what makes the Beltrami equation
`\bar∂ u = μ ∂u` with `‖μ‖_∞ < 1` solvable in `W^{1,p}` for some `p > 2`, where solutions are
continuous.

The interpolation uses that the operators on `L²` and `Lᵖ` agree on `L² ∩ Lᵖ`
(`TauCeti.beurlingLp_ae_eq_beurlingL2`).

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, second edition, Chapter V, §A–B.
* B. Bojarski, *Generalized solutions of a system of differential equations of the first order of
  elliptic type with discontinuous coefficients*, Mat. Sb. 43 (1957), 451–503.
-/

public noncomputable section

open MeasureTheory FourierTransform Filter Set
open scoped ENNReal NNReal SchwartzMap Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- **The norm of the Beurling operator near exponent two.** For every `a < 1` there is a finite
exponent `p > 2` with `a ‖B‖_{Lᵖ → Lᵖ} < 1`. -/
theorem exists_two_lt_mul_norm_beurlingLp_lt_one {a : ℝ} (ha : a < 1) :
    ∃ (p : ℝ) (_ : Fact (1 ≤ ENNReal.ofReal p)) (_ : 2 < p) (hp : 1 < ENNReal.ofReal p),
      a * ‖beurlingLp (F := F) (ENNReal.ofReal p) hp ENNReal.ofReal_ne_top‖ < 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h4 : (1 : ℝ≥0∞) < 4 := by norm_num
  have h4' : (4 : ℝ≥0∞) ≠ ∞ := by norm_num
  set M : ℝ := ‖beurlingLp (F := F) 4 h4 h4'‖ + 1
  have hM : 0 < M := by positivity
  -- Interpolate with parameter `θ` between the exponents `2` and `4`, and let `θ → 0`.
  have hlim : Tendsto (fun θ : ℝ ↦ a * M ^ θ) (𝓝[>] 0) (𝓝 a) := by
    have h : ContinuousAt (fun θ : ℝ ↦ a * M ^ θ) 0 :=
      continuousAt_const.mul (Real.continuousAt_const_rpow hM.ne')
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨θ, haθ, hθ⟩ := ((hlim.eventually_lt_const ha).and
    (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have h2θ : 0 < 2 - θ := by linarith [hθ.2]
  set p : ℝ := 4 / (2 - θ)
  have hp2 : 2 < p := by rw [lt_div_iff₀ h2θ]; linarith [hθ.1]
  have hp1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1.le⟩
  have hp : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * 4⁻¹ := by
    refine inv_eq_of_inv_toReal_eq (by simp; linarith) (by norm_num) (by norm_num)
      (Ioo_subset_Icc_self hθ) ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
    simp only [p, inv_div, ENNReal.toReal_ofNat]
    ring
  have hcons (u : Lp F 2 (volume : Measure ℂ)) (v : Lp F 4 (volume : Measure ℂ))
      (huv : u =ᵐ[volume] v) : beurlingL2 F u =ᵐ[volume] beurlingLp 4 h4 h4' v :=
    (beurlingLp_ae_eq_beurlingL2 h4 h4' huv.symm).symm
  have hS : (beurlingL2 F).rieszThorin (beurlingLp 4 h4 h4') hcons hθ hp hp =
      beurlingLp (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top :=
    (eq_beurlingLp_iff hp1 ENNReal.ofReal_ne_top _).2 fun g ↦
      ContinuousLinearMap.coeFn_rieszThorin_of_ae_eq_fst _ _ hcons hθ hp hp
        ((g.coeFn_toLp (zero_lt_one.trans hp1).ne' volume).trans
          (g.coeFn_toLp two_ne_zero volume).symm)
  refine ⟨p, inferInstance, hp2, hp1, ?_⟩
  have hnorm : ‖beurlingLp (F := F) (ENNReal.ofReal p) hp1 ENNReal.ofReal_ne_top‖ ≤ M ^ θ := by
    rw [← hS]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    simpa using ContinuousLinearMap.norm_rieszThorin_apply_le _ _ hcons hθ hp hp zero_le_one hM.le
      (fun g ↦ by simp) (fun g ↦ (ContinuousLinearMap.le_opNorm _ g).trans
        (mul_le_mul_of_nonneg_right (by simp [M]) (norm_nonneg g))) f
  rcases le_total a 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h
      (ContinuousLinearMap.opNorm_nonneg _)).trans_lt zero_lt_one
  · exact (mul_le_mul_of_nonneg_left hnorm h).trans_lt haθ

end TauCeti
