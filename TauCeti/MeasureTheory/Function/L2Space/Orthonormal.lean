/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Orthonormal families of functions in `L²`

A family `φ : ι → E → 𝕜` of real or complex functions is orthonormal on a set `I` of indices with
respect to a measure `μ` (`TauCeti.IsOrthonormalOn φ I μ`) when the functions `φ k`, `k ∈ I`, are
measurable and orthonormal in `L²(μ)`. Nothing is asked of `φ k` for `k ∉ I`. The predicate speaks
about functions rather than classes in `Lp`, so it can be used for kernels that are evaluated at
points.

For orthonormal families `v` of classes in `L²(μ)` the functions `f` of the closed span satisfy
`∫_s ‖f‖² ≤ ‖f‖² ∫_s ∑ᵢ ‖vᵢ‖²` on every set `s`, so that `f` cannot concentrate where
the energy density `∑ᵢ ‖vᵢ‖²` of the family is small.

## Main definitions

* `TauCeti.IsOrthonormalOn φ I μ`: the `φ k`, `k ∈ I`, are measurable and orthonormal in `L²(μ)`.

## Main results

* `TauCeti.isOrthonormalOn_iff`: the defining properties.
* `TauCeti.IsOrthonormalOn.mono`: orthonormality passes to smaller index sets.
* `TauCeti.IsOrthonormalOn.integral_mul_star_self`: `∫ φ k * star (φ k) = 1` for `k ∈ I`.
* `Orthonormal.setLIntegral_eNorm_sq_le_of_mem_topologicalClosure`: a bound for the energy on
  a set of a function in the closed span of an orthonormal family.
-/

public section

open MeasureTheory Set ComplexConjugate
open scoped ENNReal

namespace TauCeti

variable {ι E 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜] [MeasurableSpace E]

/-- The functions `φ k`, `k ∈ I`, are measurable and orthonormal in `L²(μ)`; nothing is asked of
`φ k` for `k ∉ I`. -/
def IsOrthonormalOn (φ : ι → E → 𝕜) (I : Set ι) (μ : Measure E) : Prop :=
  (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
    ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0

/-- The defining properties of an orthonormal family. -/
theorem isOrthonormalOn_iff {φ : ι → E → 𝕜} {I : Set ι} {μ : Measure E} :
    IsOrthonormalOn φ I μ ↔ (∀ k ∈ I, Measurable (φ k)) ∧ (∀ k ∈ I, MemLp (φ k) 2 μ) ∧
      ∀ i ∈ I, ∀ j ∈ I, ∫ x, conj (φ i x) * φ j x ∂μ = if i = j then 1 else 0 :=
  Iff.rfl

/-- An orthonormal family stays orthonormal on a smaller index set. -/
theorem IsOrthonormalOn.mono {φ : ι → E → 𝕜} {I J : Set ι} {μ : Measure E}
    (h : IsOrthonormalOn φ I μ) (hJI : J ⊆ I) : IsOrthonormalOn φ J μ :=
  ⟨fun k hk ↦ h.1 k (hJI hk), fun k hk ↦ h.2.1 k (hJI hk),
    fun i hi j hj ↦ h.2.2 i (hJI hi) j (hJI hj)⟩

/-- The functions of an orthonormal family have unit norm, in the form `∫ φ k * star (φ k) = 1`. -/
theorem IsOrthonormalOn.integral_mul_star_self {φ : ι → E → 𝕜} {I : Set ι} {μ : Measure E}
    (h : IsOrthonormalOn φ I μ) {k : ι} (hk : k ∈ I) : ∫ x, φ k x * star (φ k x) ∂μ = 1 := by
  simpa [mul_comm] using h.2.2 k hk k hk

/-- The energy on a set `s` of a function `f` in the closed span of an orthonormal family `v` of
`L²(μ)` is at most `‖f‖²` times the integral over `s` of the energy density `∑ᵢ ‖vᵢ‖²` of the
family. The set `s` need not be measurable, and the right-hand side may be infinite. -/
theorem _root_.Orthonormal.setLIntegral_eNorm_sq_le_of_mem_topologicalClosure {α 𝕜 F ι : Type*}
    [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {v : ι → Lp F 2 μ} (hv : Orthonormal 𝕜 v) {f : Lp F 2 μ}
    (hf : f ∈ (Submodule.span 𝕜 (range v)).topologicalClosure) (s : Set α) :
    ∫⁻ x in s, ‖f x‖ₑ ^ 2 ∂μ ≤ ‖f‖ₑ ^ 2 * ∫⁻ x in s, ∑' i, ‖v i x‖ₑ ^ 2 ∂μ := by
  set C := ∫⁻ x in s, ∑' i, ‖v i x‖ₑ ^ 2 ∂μ
  -- for finite combinations this is the Cauchy–Schwarz inequality at almost every point
  have hspan : ∀ g ∈ Submodule.span 𝕜 (range v),
      ∫⁻ x in s, ‖g x‖ₑ ^ 2 ∂μ ≤ ‖g‖ₑ ^ 2 * C := by
    intro g hg
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hg
    have hnorm : ‖c.sum fun i a ↦ a • v i‖₊ ^ 2 = ∑ i ∈ c.support, ‖c i‖₊ ^ 2 := by
      ext
      simpa [Finsupp.sum] using hv.orthogonalFamily.norm_sum c c.support
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_fun_finsetSum c.support fun i ↦ c i • v i,
      (ae_ball_iff c.support.countable_toSet).2 fun i _ ↦ Lp.coeFn_smul (c i) (v i)] with x h₁ h₂
    have hx : (c.sum fun i a ↦ a • v i : Lp F 2 μ) x = ∑ i ∈ c.support, c i • v i x := by
      rw [Finsupp.sum, h₁]
      exact Finset.sum_congr rfl fun i hi ↦ h₂ i hi
    calc ‖(c.sum fun i a ↦ a • v i : Lp F 2 μ) x‖ₑ ^ 2
        ≤ ‖c.sum fun i a ↦ a • v i‖ₑ ^ 2 * ∑ i ∈ c.support, ‖v i x‖ₑ ^ 2 := by
          rw [hx]
          simp only [eNorm_eq_nnNorm]
          norm_cast
          rw [hnorm]
          refine (pow_le_pow_left₀ zero_le ((nnNorm_sum_le _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ nnNorm_smul _ _)) 2).trans ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := by gcongr; exact sum_le_tsum _
  -- the inequality passes to limits, since restriction to `s` is continuous on `L²`
  have hR (g : Lp F 2 μ) : ∫⁻ x in s, ‖g x‖ₑ ^ 2 ∂μ = ‖LpToLpRestrictCLM α F 𝕜 μ 2 s g‖ₑ ^ 2 := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn 𝕜 s g),
      eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable g).restrict]
  rcases eq_or_ne C ∞ with hC | hC
  · rcases eq_or_ne f 0 with rfl | hf0
    · simpa using hspan 0 (zero_mem _)
    · rw [hC, ENNReal.mul_top (by simpa using hf0)]
      exact le_top
  · have hcl : IsClosed {g : Lp F 2 μ | ∫⁻ x in s, ‖g x‖ₑ ^ 2 ∂μ ≤ ‖g‖ₑ ^ 2 * C} := by
      simp only [hR]
      exact isClosed_le (by fun_prop)
        ((ENNReal.continuous_mul_const hC).comp (by fun_prop))
    exact closure_minimal (fun g hg ↦ hspan g hg) hcl hf

end TauCeti
