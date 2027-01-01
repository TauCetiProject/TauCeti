/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Multiplication

/-!
# Multiplication by `x`: kernel estimates do not give `L²` boundedness

A Calderón–Zygmund operator (`TauCeti.HasStandardKernel`) is a bounded operator on `L²` which, away
from the support of its argument, is integration against a standard kernel. This file shows on the
real line that the `L²` bound cannot be dropped from that definition: the kernel estimates alone
admit an operator that is bounded on no `Lᵖ` with `p ≠ 0`.

The operator is multiplication by the coordinate, `T f (x) = x f(x)`, on functions with values in a
normed space `F`. That it is unbounded needs `F ≠ 0`.

* **Its off-diagonal kernel is `0`.** If `f` vanishes outside a set `s`, then `T f` vanishes there
  too, so `T f (x) = ∫ 0 · f(y) dy` for `x ∉ s` (`ae_smul_eq_integral_zero_smul`). This is the
  representation demanded by `TauCeti.HasStandardKernel.ae_apply_eq_integral`, and the kernel `0`
  satisfies every size and smoothness estimate, as for the identity
  (`TauCeti.hasStandardKernel_id`).
* **It is unbounded.** For `f = c 1_{[R, R + 1]}` one has `‖f‖₂ = ‖c‖`, while
  `‖T f‖₂² = ∫_R^{R+1} x² ‖c‖² dx = (R² + R + 1/3) ‖c‖²`
  (`integral_norm_smul_indicator_Icc_sq`), which tends to infinity with `R` if `c ≠ 0`. More
  generally a function vanishing below `R > 0` has `R ‖f‖_p ≤ ‖T f‖_p`
  (`MeasureTheory.ofReal_mul_eLpNorm_le_eLpNorm_smul` with the factor `x`), so if `F ≠ 0`, for no
  `p ≠ 0` is there a constant `C` with `‖T f‖_p ≤ C ‖f‖_p` for all compactly supported `f ∈ Lᵖ`
  (`not_exists_eLpNorm_smul_le`), and no bounded linear operator on `Lᵖ`, `1 ≤ p ≤ ∞`, agrees with
  `T` on the compactly supported elements (`not_exists_continuousLinearMap_ae_eq_smul`). In
  particular no Calderón–Zygmund operator does.

A definition of Calderón–Zygmund operators by kernel bounds alone would therefore include `T` and
claim for it the false `Lᵖ` bounds of the Calderón–Zygmund theorem.

* **Its form on Schwartz functions is not weakly bounded.** The form `B f g = ∫ x f(x) g(x) dx` is
  continuous in each variable and has the off-diagonal kernel `0`, but it does not have the weak
  boundedness property (`TauCeti.HasWeakBoundedness`) of any order, with any constant
  (`exists_hasOffDiagKernel_zero_not_hasWeakBoundedness`). So in the `T(1)` theorem of David and
  Journé the weak boundedness property does not follow from the kernel estimates.

## References

* E. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Chapter I, §6, and Chapter VII, §3.
* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* L. Grafakos, *Classical Fourier Analysis*, Section 5.3 (standard kernels and Calderón–Zygmund
  operators).
-/

open MeasureTheory SchwartzMap Set
open scoped ENNReal NNReal

public noncomputable section

namespace TauCeti.Examples.CoordinateMultiplication

variable {F : Type*} [NormedAddCommGroup F]

/-- **Multiplication by `x` has the off-diagonal kernel `0`.** If `f` vanishes almost everywhere
outside a set `s`, then for almost every `x ∉ s`, `x f(x)` is the integral of `f` against the kernel
`0`, in the form of `TauCeti.HasStandardKernel.ae_apply_eq_integral`. -/
theorem ae_smul_eq_integral_zero_smul [NormedSpace ℂ F] {f : ℝ → F} {s : Set ℝ}
    (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → x • f x = ∫ y, (0 : ℝ → ℝ → ℂ) x y • f y := by
  filter_upwards [hf] with x hx hxs
  simp [hx hxs]

variable [NormedSpace ℝ F]

/-- **The `L²` norm of `T (c 1_{[R, R + 1]})`.** For multiplication by `x`,
`∫ ‖x c 1_{[R, R + 1]}(x)‖² dx = (R² + R + 1/3) ‖c‖²`, while `c 1_{[R, R + 1]}` has squared `L²`
norm `‖c‖²`. -/
theorem integral_norm_smul_indicator_Icc_sq (R : ℝ) (c : F) :
    ∫ x, ‖x • (Icc R (R + 1)).indicator (fun _ ↦ c) x‖ ^ 2 =
      (R ^ 2 + R + 1 / 3) * ‖c‖ ^ 2 := by
  have h : (fun x : ℝ ↦ ‖x • (Icc R (R + 1)).indicator (fun _ ↦ c) x‖ ^ 2) =
      (Icc R (R + 1)).indicator fun x ↦ x ^ 2 * ‖c‖ ^ 2 := by
    ext x
    by_cases hx : x ∈ Icc R (R + 1) <;> simp [hx, norm_smul, mul_pow]
  rw [h, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
    integral_pow]
  ring

/-- **Multiplication by `x` is bounded on no `Lᵖ`, `p ≠ 0`.** Let `F` be a nonzero real normed
space. For every exponent `p ≠ 0` there is no constant `C` with `‖x f‖_p ≤ C ‖f‖_p` for all
compactly supported `f ∈ Lᵖ(ℝ, F)`: the functions `c 1_{[R, R + 1]}` with `c ≠ 0` violate it once
`R > C`. -/
theorem not_exists_eLpNorm_smul_le [Nontrivial F] {p : ℝ≥0∞} (hp : p ≠ 0) :
    ¬ ∃ C : ℝ≥0, ∀ f : ℝ → F, HasCompactSupport f → MemLp f p →
      eLpNorm (fun x ↦ x • f x) p ≤ C * eLpNorm f p := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  set R : ℝ := C + 1 with hRC
  set f : ℝ → F := (Icc R (R + 1)).indicator fun _ ↦ c
  have hfs : HasCompactSupport f :=
    HasCompactSupport.intro isCompact_Icc fun x hx ↦ indicator_of_notMem hx _
  have hfp : MemLp f p :=
    memLp_indicator_const p measurableSet_Icc.nullMeasurableSet c (Or.inr (by simp))
  have hf : eLpNorm f p = ‖c‖ₑ := by
    rw [eLpNorm_indicator_const' measurableSet_Icc.nullMeasurableSet (by simp) hp]
    simp
  have hfR : ∀ᵐ x, f x ≠ 0 → R ≤ ‖x‖ := Filter.Eventually.of_forall fun x hx ↦
    (mem_of_indicator_ne_zero hx).1.trans (Real.le_norm_self x)
  have hle : ENNReal.ofReal R * ‖c‖ₑ ≤ C * ‖c‖ₑ := by
    rw [← hf]
    exact (ofReal_mul_eLpNorm_le_eLpNorm_smul (φ := fun x : ℝ ↦ x)
      aestronglyMeasurable_id hfR p).trans (hC f hfs hfp)
  have hR : ENNReal.ofReal R ≤ C :=
    (ENNReal.mul_le_mul_iff_left (eNorm_ne_zero.2 hc) eNorm_ne_top).1 hle
  rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at hR
  linarith [hRC]

/-- **No bounded operator on `Lᵖ` is multiplication by `x`.** Let `F ≠ 0` and `1 ≤ p ≤ ∞`. For any
nontrivially normed field of scalars, no continuous linear map `T` on `Lᵖ(ℝ, F)` satisfies
`T f = x f` for every `f` vanishing outside a compact set. In particular no Calderón–Zygmund
operator (`TauCeti.HasStandardKernel`) acts on compactly supported functions as multiplication by
`x`, although that multiplication has the off-diagonal kernel `0`
(`ae_smul_eq_integral_zero_smul`). -/
theorem not_exists_continuousLinearMap_ae_eq_smul [Nontrivial F] {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ¬ ∃ T : Lp F p (volume : Measure ℝ) →L[𝕜] Lp F p (volume : Measure ℝ),
      ∀ f : Lp F p (volume : Measure ℝ), (∃ s, IsCompact s ∧ ∀ᵐ x, x ∉ s → f x = 0) →
        T f =ᵐ[volume] fun x ↦ x • f x := by
  rintro ⟨T, hT⟩
  refine not_exists_eLpNorm_smul_le (F := F) (p := p)
    (zero_lt_one.trans_le Fact.out).ne' ⟨‖T‖₊, fun f hfs hfp ↦ ?_⟩
  have hTf := hT (hfp.toLp f) ⟨tsupport f, hfs, by
    filter_upwards [hfp.coeFn_toLp] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs]⟩
  have hf : (fun x ↦ x • (hfp.toLp f) x) =ᵐ[volume] fun x ↦ x • f x := by
    filter_upwards [hfp.coeFn_toLp] with x hx
    rw [hx]
  rw [← eLpNorm_congr_ae (hTf.trans hf), ← Lp.eNorm_toLp hfp, ← Lp.eNorm_def,
    ← eNorm_eq_nnNorm T]
  exact T.le_opENorm _

/-- **The form of multiplication by `x` is not weakly bounded.** There is a bilinear form `B` on the
Schwartz functions of `ℝ` with `B f g = ∫ x f(x) g(x) dx`. It is continuous in each variable and has
the off-diagonal kernel `0`, and it does not have the weak boundedness property of order `N` with
constant `C`, for any `N` and `C`. -/
theorem exists_hasOffDiagKernel_zero_not_hasWeakBoundedness :
    ∃ B : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ, (∀ f g, B f g = ∫ x : ℝ, x * f x * g x) ∧
      (∀ g, Continuous fun f ↦ B f g) ∧ (∀ f, Continuous (B f)) ∧
      HasOffDiagKernel B 0 volume ∧ ∀ N C, ¬ HasWeakBoundedness B N C := by
  have hx : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  let P := pairing (D := ℝ) (ContinuousLinearMap.mul ℂ ℂ)
  let M := smulLeftCLM (F := ℂ) fun x : ℝ ↦ (x : ℂ)
  let B : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun f g ↦ integralCLM ℂ volume (P (M f) g))
      (fun f₁ f₂ g ↦ by simp only [map_add, add_apply])
      (fun c f g ↦ by simp only [map_smul, smul_apply])
      (fun f g₁ g₂ ↦ by simp only [map_add])
      (fun c f g ↦ by simp only [map_smul])
  have hB (f g : 𝓢(ℝ, ℂ)) : B f g = ∫ x : ℝ, x * f x * g x := by
    simp only [B, P, M, LinearMap.mk₂_apply, integralCLM_apply, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', smulLeftCLM_apply_apply hx, smul_eq_mul]
  have hB' (f : 𝓢(ℝ, ℂ)) : Continuous (B f) := ((integralCLM ℂ volume).comp (P (M f))).continuous
  refine ⟨B, hB, fun g ↦ (hB' g).congr fun f ↦ ?_, hB', .of_forall_eq_integral_mul hB,
    fun N C hW ↦ ?_⟩
  · rw [hB, hB]
    exact integral_congr_ae (.of_forall fun x ↦ mul_right_comm _ _ _)
  · obtain ⟨D, hD⟩ := exists_ae_norm_le_of_hasWeakBoundedness (volume : Measure ℝ) N
    have h := hD Complex.continuous_ofReal.locallyIntegrable hB hW
    have hsub : Set.Ioi (D * C) ⊆ {x : ℝ | ¬ ‖(x : ℂ)‖ ≤ D * C} := fun x hx ↦ by
      simpa using (Set.mem_Ioi.1 hx).trans_le (le_abs_self x)
    exact ENNReal.top_ne_zero (Real.volume_Ioi.symm.trans (measure_mono_null hsub (ae_iff.1 h)))

end TauCeti.Examples.CoordinateMultiplication
