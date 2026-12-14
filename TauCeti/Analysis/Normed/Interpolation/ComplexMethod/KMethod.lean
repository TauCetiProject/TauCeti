/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.Normed.Interpolation.Rescale
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The complex method between the real methods of exponents `1` and `∞`

For a compatible couple `(X₀, X₁)` of complex normed spaces and `0 ≤ θ ≤ 1`, the complex
interpolation space `[X₀, X₁]_θ` lies between the real interpolation spaces of the `K`-method with
second exponents `1` and `∞`:

`(X₀, X₁)_{θ,1} ⊆ [X₀, X₁]_θ ⊆ (X₀, X₁)_{θ,∞}`,

both inclusions being continuous and the identity on the underlying elements of `X₀ + X₁`. The
first inclusion needs `X₀` and `X₁` to be complete. These are the inclusions of Peetre's
comparison of the two methods for the Fourier type `1`, which every Banach space has; together
with reiteration they place the complex method among the real ones.

* `ComplexMethodSpace.kFunctional_toSum_le`: `K(t, u) ≤ t ^ θ ‖u‖_θ` for `t > 0`. The
  `K`-functional at `t` is the norm of the sum space of the rescaled couple `(X₀, t X₁)`, whose
  complex interpolation norm is `t ^ θ` times that of `(X₀, X₁)`
  (`ComplexMethodSpace.norm_rescaleEquiv`).
* `ComplexMethodSpace.toKMethodSpaceTop`: the resulting contraction
  `[X₀, X₁]_θ →L[ℂ] (X₀, X₁)_{θ,∞}`.
* `KMethodSpace.toComplexMethodSpace`: for complete `X₀`, `X₁`, the continuous inclusion
  `(X₀, X₁)_{θ,1} →L[ℂ] [X₀, X₁]_θ`, of norm at most `2 (1 + 2 ^ θ) 2 ^ θ / log 2`
  (`KMethodSpace.norm_toComplexMethodSpace_le`).

For the second map, write `x ∈ (X₀, X₁)_{θ,1}` as `x = a₀(s) + a₁(s)` with
`‖a₀(s)‖ + s ‖a₁(s)‖ ≤ 2 K(s, x)` at the dyadic points `s = 2 ^ n`, `n ∈ ℤ`. The differences
`d n = a₀(2 ^ (n + 1)) - a₀(2 ^ n) = a₁(2 ^ n) - a₁(2 ^ (n + 1))` lie in `X₀ ∩ X₁`, and the
log-convexity `‖d‖_θ ≤ ‖d‖_{X₀} ^ (1 - θ) ‖d‖_{X₁} ^ θ`
(`ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow`) bounds `‖d n‖_θ` by
`2 ^ (-n θ) (2 K(2 ^ n, x) + 2 K(2 ^ (n + 1), x))`. On `[2 ^ n, 2 ^ (n + 1))` the integrand
`t ^ (-θ) K(t, x)` of the `K`-method norm is at least `2 ^ (-θ) 2 ^ (-n θ) K(2 ^ n, x)`, so these
bounds are summable, and the series `∑ₙ d n` converges in `[X₀, X₁]_θ`. Its image in `X₀ + X₁`
telescopes to `x`, because `a₀(2 ^ n) → 0` as `n → -∞` and `a₁(2 ^ n) → 0` as `n → ∞`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.7 (Theorem 4.7.1).
* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*,
  Rend. Sem. Mat. Univ. Padova 42 (1969), 15–26.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ}

/-! ### From the complex method to `(X₀, X₁)_{θ,∞}` -/

namespace ComplexMethodSpace

/-- The `K`-functional of an element of `[X₀, X₁]_θ` satisfies `K(t, u) ≤ t ^ θ ‖u‖_θ` for
`t > 0`. -/
theorem kFunctional_toSum_le {t : ℝ} (ht : 0 < t) (u : C.ComplexMethodSpace θ) :
    C.kFunctional t (toSum u) ≤ t ^ θ * ‖u‖ := by
  have hb : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  -- `K(t, ·)` is the sum norm of the couple `(X₀, t X₁)`
  have h := C.kFunctional_rescale one_ne_zero hb zero_le_one (toSum u)
  rw [kFunctional_one, ← toSum_rescaleEquiv one_ne_zero hb, hnorm, norm_one, one_mul, one_mul,
    div_one] at h
  rw [← h]
  calc ‖toSum (rescaleEquiv one_ne_zero hb θ u)‖ ≤ ‖rescaleEquiv one_ne_zero hb θ u‖ :=
        norm_toSum_le _
    _ = t ^ θ * ‖u‖ := by rw [norm_rescaleEquiv, hnorm, norm_one, Real.one_rpow, one_mul]

/-- The `K`-method norm with second exponent `∞` is at most the complex interpolation norm:
`‖u‖_{θ,∞} ≤ ‖u‖_θ`. -/
theorem kMethodENorm_top_toSum_le (u : C.ComplexMethodSpace θ) :
    C.kMethodENorm θ ∞ (toSum u) ≤ ‖u‖ₑ := by
  refine (kMethodENorm_le_eLpNorm_of_le (g := fun _ => ‖u‖) fun t ht => ?_).trans ?_
  · calc t ^ (-θ) * C.kFunctional t (toSum u) ≤ t ^ (-θ) * (t ^ θ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (kFunctional_toSum_le ht u) (Real.rpow_nonneg ht.le _)
      _ = ‖u‖ := by
          rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
  · rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    refine (eLpNormEssSup_le_of_ae_bound ?_).trans_eq (_root_.ofReal_norm u)
    exact Eventually.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg u)).le

/-- Every element of `[X₀, X₁]_θ` lies in `(X₀, X₁)_{θ,∞}`. -/
theorem toSum_mem_kMethod_top (u : C.ComplexMethodSpace θ) : toSum u ∈ C.kMethod θ ∞ :=
  mem_kMethod_iff.2 ((kMethodENorm_top_toSum_le u).trans_lt eNorm_lt_top)

/-- The inclusion `[X₀, X₁]_θ →L[ℂ] (X₀, X₁)_{θ,∞}`, the identity on the underlying elements of the
sum space (`ComplexMethodSpace.toSumₗ_toKMethodSpaceTop`). It does not increase norms
(`ComplexMethodSpace.norm_toKMethodSpaceTop_le`). -/
def toKMethodSpaceTop : C.ComplexMethodSpace θ →L[ℂ] C.KMethodSpace θ ∞ :=
  LinearMap.mkContinuous
    { toFun u := KMethodSpace.mk (toSum u) (toSum_mem_kMethod_top u)
      map_add' u v := KMethodSpace.ext (by simp)
      map_smul' c u := KMethodSpace.ext (by simp) }
    1 fun u => by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, KMethodSpace.norm_mk]
      exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u)
        ((kMethodENorm_top_toSum_le u).trans_eq (_root_.ofReal_norm u).symm)

/-- The inclusion `[X₀, X₁]_θ → (X₀, X₁)_{θ,∞}` is the identity on the sum space. -/
@[simp]
theorem toSumₗ_toKMethodSpaceTop (u : C.ComplexMethodSpace θ) :
    KMethodSpace.toSumₗ (toKMethodSpaceTop u) = toSum u := by
  simp [toKMethodSpaceTop]

/-- The inclusion `[X₀, X₁]_θ → (X₀, X₁)_{θ,∞}` does not increase norms. -/
theorem norm_toKMethodSpaceTop_le (u : C.ComplexMethodSpace θ) : ‖toKMethodSpaceTop u‖ ≤ ‖u‖ := by
  rw [KMethodSpace.norm_def, toSumₗ_toKMethodSpaceTop]
  exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg u)
    ((kMethodENorm_top_toSum_le u).trans_eq (_root_.ofReal_norm u).symm)

/-- The inclusion `[X₀, X₁]_θ → (X₀, X₁)_{θ,∞}` has norm at most `1`. -/
theorem opNorm_toKMethodSpaceTop_le :
    ‖(toKMethodSpaceTop : C.ComplexMethodSpace θ →L[ℂ] C.KMethodSpace θ ∞)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact norm_toKMethodSpaceTop_le u

/-- The inclusion `[X₀, X₁]_θ → (X₀, X₁)_{θ,∞}` is injective. -/
theorem toKMethodSpaceTop_injective :
    Function.Injective (toKMethodSpaceTop : C.ComplexMethodSpace θ → C.KMethodSpace θ ∞) :=
  fun u v h => toSum_injective <| by
    rw [← toSumₗ_toKMethodSpaceTop, h, toSumₗ_toKMethodSpaceTop]

/-- On the intersection, the inclusion `[X₀, X₁]_θ → (X₀, X₁)_{θ,∞}` is compatible with the two
embeddings of `X₀ ∩ X₁`. -/
@[simp]
theorem toKMethodSpaceTop_ofInter (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    toKMethodSpaceTop (ofInter θ x) = KMethodSpace.ofInter θ ∞ hθ x :=
  KMethodSpace.ext <| by
    rw [toSumₗ_toKMethodSpaceTop, toSum_ofInter (Ioo_subset_Icc_self hθ),
      KMethodSpace.toSumₗ_ofInter]

end ComplexMethodSpace

/-! ### From `(X₀, X₁)_{θ,1}` to the complex method -/

omit [T1Space V] in
/-- Discretization of the `K`-method norm with second exponent `1` at the dyadic points: on
`[2 ^ n, 2 ^ (n + 1))`, which has `dt / t`-measure `log 2`, the integrand `t ^ (-θ) K(t, x)` is at
least `2 ^ (-θ) (2 ^ n) ^ (-θ) K(2 ^ n, x)`. -/
private theorem ofReal_mul_tsum_le_kMethodENorm (hθ : 0 ≤ θ) (x : C.SumSpace) :
    ENNReal.ofReal (Real.log 2 * 2 ^ (-θ)) *
        ∑' n : ℤ, ENNReal.ofReal (((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x) ≤
      C.kMethodENorm θ 1 x := by
  rw [kMethodENorm_def,
    eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_rpow_neg_mul_kFunctional θ x),
    ENNReal.ofReal_mul (Real.log_nonneg one_le_two), mul_assoc, ← ENNReal.tsum_mul_left]
  have h := ofReal_mul_tsum_int_le_lintegral_multHaar (b := 2) (c := 1) (μ := 1) one_le_two one_pos
    (f := fun r => ‖r ^ (-θ) * C.kFunctional r x‖ₑ)
    (g := fun n : ℤ => ENNReal.ofReal (2 ^ (-θ)) *
      ENNReal.ofReal (((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x)) ?_
  · simpa using h
  intro j r hr
  simp only [one_mul, abs_one] at hr
  have hs : 0 < (2 : ℝ) ^ (j : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hr0 : 0 < r := hs.trans_le hr.1
  have hr2 : r ≤ 2 * 2 ^ (j : ℝ) := by
    rw [Real.rpow_add_one two_ne_zero, mul_comm] at hr
    exact hr.2.le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
    Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (kFunctional_nonneg hr0.le)),
    ← mul_assoc, ← Real.mul_rpow zero_le_two hs.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hr0 hr2 (neg_nonpos.2 hθ)) (kFunctional_mono hs.le hr.1 x)
    (kFunctional_nonneg hs.le) (Real.rpow_nonneg hr0.le _))

omit [T1Space V] in
/-- For `x ∈ (X₀, X₁)_{θ,1}`, the dyadic samples `(2 ^ n) ^ (-θ) K(2 ^ n, x)` are summable over
`n ∈ ℤ`, and `log 2 * 2 ^ (-θ)` times their sum is at most `‖x‖_{θ,1}`. -/
private theorem summable_rpow_neg_mul_kFunctional (hθ : 0 ≤ θ) {x : C.SumSpace}
    (hx : x ∈ C.kMethod θ 1) :
    Summable (fun n : ℤ => ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x) ∧
      Real.log 2 * 2 ^ (-θ) *
          ∑' n : ℤ, ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x ≤
        (C.kMethodENorm θ 1 x).toReal := by
  set w : ℤ → ℝ := fun n => ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x
  have hw0 (n : ℤ) : 0 ≤ w n :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _)
      (kFunctional_nonneg (Real.rpow_nonneg zero_le_two _))
  have hc : 0 < Real.log 2 * 2 ^ (-θ) := mul_pos (Real.log_pos one_lt_two) (by positivity)
  have hle := ofReal_mul_tsum_le_kMethodENorm hθ x
  have hx' : C.kMethodENorm θ 1 x ≠ ∞ := (mem_kMethod_iff.1 hx).ne
  have hT : ∑' n, ENNReal.ofReal (w n) ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hle
    exact hx' (top_le_iff.1 hle)
  have hw : Summable w := (ENNReal.summable_toReal hT).congr fun n => ENNReal.toReal_ofReal (hw0 n)
  refine ⟨hw, (ENNReal.ofReal_le_iff_le_toReal hx').1 ?_⟩
  rwa [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_tsum_of_nonneg hw0 hw]

/-- The differences of two near-optimal decompositions `x = a₀ + a₁ = b₀ + b₁` at `s` and `2 s`
give an element `d = b₀ - a₀ = a₁ - b₁` of `X₀ ∩ X₁` with
`‖d‖_θ ≤ s ^ (-θ) (2 K(s, x) + 2 K(2 s, x))`. -/
private theorem norm_ofInter_le_of_decomposition (hθ : θ ∈ Icc 0 1) {s : ℝ} (hs : 0 < s)
    {x : C.SumSpace} {a₀ b₀ : X₀} {a₁ b₁ : X₁}
    (ha : ‖a₀‖ + s * ‖a₁‖ ≤ 2 * C.kFunctional s x)
    (hb : ‖b₀‖ + 2 * s * ‖b₁‖ ≤ 2 * C.kFunctional (2 * s) x)
    {d : C.inter} (hd₀ : C.interFst d = b₀ - a₀) (hd₁ : C.interSnd d = a₁ - b₁) :
    ‖ComplexMethodSpace.ofInter θ d‖ ≤
      s ^ (-θ) * (2 * C.kFunctional s x + 2 * C.kFunctional (2 * s) x) := by
  set B := 2 * C.kFunctional s x + 2 * C.kFunctional (2 * s) x
  have hB : 0 ≤ B := by
    have := kFunctional_nonneg (C := C) (u := x) hs.le
    have := kFunctional_nonneg (C := C) (u := x) (by positivity : (0 : ℝ) ≤ 2 * s)
    positivity
  have h₀ : ‖C.interFst d‖ ≤ B := by
    rw [hd₀]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_nonneg a₁, norm_nonneg b₁, mul_nonneg hs.le (norm_nonneg a₁),
      mul_nonneg hs.le (norm_nonneg b₁)]
  have h₁ : ‖C.interSnd d‖ ≤ B / s := by
    rw [hd₁, le_div_iff₀ hs]
    calc ‖a₁ - b₁‖ * s ≤ (‖a₁‖ + ‖b₁‖) * s :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hs.le
      _ ≤ B := by
          nlinarith [norm_nonneg a₀, norm_nonneg b₀, mul_nonneg hs.le (norm_nonneg b₁)]
  calc ‖ComplexMethodSpace.ofInter θ d‖ ≤ ‖C.interFst d‖ ^ (1 - θ) * ‖C.interSnd d‖ ^ θ :=
        ComplexMethodSpace.norm_ofInter_le_rpow_mul_rpow hθ d
    _ ≤ B ^ (1 - θ) * (B / s) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h₀ (sub_nonneg.2 hθ.2))
          (Real.rpow_le_rpow (norm_nonneg _) h₁ hθ.1) (by positivity) (Real.rpow_nonneg hB _)
    _ = s ^ (-θ) * B := by
        rw [Real.div_rpow hB hs.le, Real.rpow_neg hs.le, mul_div_assoc',
          ← Real.rpow_add' hB (by rw [sub_add_cancel]; exact one_ne_zero), sub_add_cancel,
          Real.rpow_one, div_eq_inv_mul]

/-- For near-optimal decompositions `x = a₀(s) + a₁(s)` of `x ∈ (X₀, X₁)_{θ,1}`, the dyadic
differences of `a₀` telescope to `x` in the sum space: `a₀(2 ^ n) → 0` as `n → -∞` and
`a₀(2 ^ n) → x` as `n → ∞`. -/
private theorem hasSum_fstToSum_sub (hθ : θ ∈ Icc 0 1) {x : C.SumSpace} {a₀ : ℝ → X₀}
    {a₁ : ℝ → X₁} (ha : ∀ s, 0 < s → C.fstToSum (a₀ s) + C.sndToSum (a₁ s) = x)
    (hale : ∀ s, 0 < s → ‖a₀ s‖ + s * ‖a₁ s‖ ≤ 2 * C.kFunctional s x)
    (hw : Summable fun n : ℤ => ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x)
    (hsum : Summable fun n : ℤ =>
      C.fstToSum (a₀ (2 ^ ((n + 1 : ℤ) : ℝ))) - C.fstToSum (a₀ (2 ^ (n : ℝ)))) :
    HasSum (fun n : ℤ =>
      C.fstToSum (a₀ (2 ^ ((n + 1 : ℤ) : ℝ))) - C.fstToSum (a₀ (2 ^ (n : ℝ)))) x := by
  set w : ℤ → ℝ := fun n => ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x
  have hs (n : ℤ) : 0 < (2 : ℝ) ^ (n : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hK (n : ℤ) := kFunctional_nonneg (C := C) (u := x) (hs n).le
  have hw2 : Tendsto (fun n => 2 * w n) cofinite (𝓝 0) := by
    simpa using hw.tendsto_cofinite_zero.const_mul 2
  -- `a₀(2 ^ n) → x` as `n → ∞`: the remainder is `a₁(2 ^ n)`, of norm at most `2 w n` for `n ≥ 0`
  have htop : Tendsto (fun n : ℤ => C.fstToSum (a₀ (2 ^ (n : ℝ)))) atTop (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (hw2.mono_left (by rw [Int.cofinite_eq]; exact le_sup_right)))
    filter_upwards [eventually_ge_atTop 0] with n hn
    have h1 : 1 ≤ (2 : ℝ) ^ (n : ℝ) := Real.one_le_rpow one_le_two (Int.cast_nonneg hn)
    rw [← ha _ (hs n), sub_add_cancel_left, norm_neg]
    calc ‖C.sndToSum (a₁ (2 ^ (n : ℝ)))‖ ≤ ‖a₁ (2 ^ (n : ℝ))‖ := norm_sndToSum_le _ _
      _ = ((2 : ℝ) ^ (n : ℝ)) ^ (-1 : ℝ) * (2 ^ (n : ℝ) * ‖a₁ (2 ^ (n : ℝ))‖) := by
          rw [← mul_assoc, ← Real.rpow_add_one (hs n).ne', neg_add_cancel, Real.rpow_zero,
            one_mul]
      _ ≤ ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * (2 * C.kFunctional (2 ^ (n : ℝ)) x) :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hθ.2))
            (by linarith [hale _ (hs n), norm_nonneg (a₀ (2 ^ (n : ℝ)))])
            (mul_nonneg (hs n).le (norm_nonneg _)) (Real.rpow_nonneg (hs n).le _)
      _ = 2 * w n := by ring
  -- `a₀(2 ^ n) → 0` as `n → -∞`, with norm at most `2 w n` for `n ≤ 0`
  have hbot : Tendsto (fun n : ℤ => C.fstToSum (a₀ (2 ^ (n : ℝ)))) atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ (hw2.mono_left (by rw [Int.cofinite_eq]; exact le_sup_left)))
    filter_upwards [eventually_le_atBot 0] with n hn
    have h1 : (2 : ℝ) ^ (n : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by exact_mod_cast hn)
    calc ‖C.fstToSum (a₀ (2 ^ (n : ℝ)))‖ ≤ ‖a₀ (2 ^ (n : ℝ))‖ := norm_fstToSum_le _ _
      _ ≤ 1 * (2 * C.kFunctional (2 ^ (n : ℝ)) x) := by
          nlinarith [hale _ (hs n), mul_nonneg (hs n).le (norm_nonneg (a₁ (2 ^ (n : ℝ))))]
      _ ≤ ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * (2 * C.kFunctional (2 ^ (n : ℝ)) x) :=
          mul_le_mul_of_nonneg_right
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hs n) h1 (neg_nonpos.2 hθ.1))
            (by linarith [hK n])
      _ = 2 * w n := by ring
  simpa using hsum.hasSum_int_add_one_sub htop hbot

/-- The dyadic differences `a₀(2 ^ (n + 1)) - a₀(2 ^ n) = a₁(2 ^ n) - a₁(2 ^ (n + 1))` of
near-optimal decompositions `x = a₀(s) + a₁(s)` lie in `X₀ ∩ X₁`, and with
`w n = (2 ^ n) ^ (-θ) K(2 ^ n, x)` their complex interpolation norm is at most
`2 w n + 2 * 2 ^ θ * w (n + 1)`. -/
private theorem exists_inter_dyadic (hθ : θ ∈ Icc 0 1) {x : C.SumSpace} {a₀ : ℝ → X₀}
    {a₁ : ℝ → X₁} (ha : ∀ s, 0 < s → C.fstToSum (a₀ s) + C.sndToSum (a₁ s) = x)
    (hale : ∀ s, 0 < s → ‖a₀ s‖ + s * ‖a₁ s‖ ≤ 2 * C.kFunctional s x) (n : ℤ) :
    ∃ d : C.inter, C.interFst d = a₀ (2 ^ ((n + 1 : ℤ) : ℝ)) - a₀ (2 ^ (n : ℝ)) ∧
      ‖ComplexMethodSpace.ofInter θ d‖ ≤
        2 * (((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x) +
          2 * 2 ^ θ * (((2 : ℝ) ^ ((n + 1 : ℤ) : ℝ)) ^ (-θ) *
            C.kFunctional (2 ^ ((n + 1 : ℤ) : ℝ)) x) := by
  set s : ℝ := (2 : ℝ) ^ (n : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos two_pos _
  have hs1 : (2 : ℝ) ^ ((n + 1 : ℤ) : ℝ) = 2 * s := by
    rw [Int.cast_add, Int.cast_one, Real.rpow_add_one two_ne_zero, mul_comm]
  rw [hs1]
  have h : C.fstToSum (a₀ (2 * s) - a₀ s) = C.sndToSum (a₁ s - a₁ (2 * s)) := by
    have h₁ := ha _ hs
    have h₂ := ha _ (mul_pos two_pos hs)
    rw [map_sub, map_sub]
    linear_combination (norm := abel) h₂ - h₁
  let d : C.inter := ⟨(_, _), C.mem_inter_iff.2 (C.fstToSum_eq_sndToSum_iff.1 h)⟩
  refine ⟨d, C.interFst_apply d, ?_⟩
  have hb := hale _ (mul_pos two_pos hs)
  have h2 : s ^ (-θ) = 2 ^ θ * (2 * s) ^ (-θ) := by
    rw [Real.mul_rpow zero_le_two hs.le, ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel,
      Real.rpow_zero, one_mul]
  calc ‖ComplexMethodSpace.ofInter θ d‖ ≤
        s ^ (-θ) * (2 * C.kFunctional s x + 2 * C.kFunctional (2 * s) x) :=
        norm_ofInter_le_of_decomposition hθ hs (hale _ hs) hb (C.interFst_apply d)
          (C.interSnd_apply d)
    _ = 2 * (s ^ (-θ) * C.kFunctional s x) + 2 * (s ^ (-θ) * C.kFunctional (2 * s) x) := by ring
    _ = _ := by rw [h2]; ring

/-- Every `x ∈ (X₀, X₁)_{θ,1}` is the value of an element of `[X₀, X₁]_θ` of norm at most
`2 (1 + 2 ^ θ) 2 ^ θ / log 2 * ‖x‖_{θ,1}`: the sum of the dyadic differences of near-optimal
decompositions of `x`. -/
private theorem exists_toSum_eq_and_norm_le [CompleteSpace X₀] [CompleteSpace X₁]
    (hθ : θ ∈ Icc 0 1) {x : C.SumSpace} (hx : x ∈ C.kMethod θ 1) :
    ∃ v : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum v = x ∧
      ‖v‖ ≤ 2 * (1 + 2 ^ θ) * 2 ^ θ / Real.log 2 * (C.kMethodENorm θ 1 x).toReal := by
  obtain ⟨a₀, a₁, ha, hale⟩ := exists_decomposition_le_mul (C := C) one_lt_two x
  obtain ⟨hw, hS⟩ := summable_rpow_neg_mul_kFunctional hθ.1 hx
  choose d hd₀ hg using exists_inter_dyadic hθ ha hale
  set w : ℤ → ℝ := fun n => ((2 : ℝ) ^ (n : ℝ)) ^ (-θ) * C.kFunctional (2 ^ (n : ℝ)) x
  have hgs : HasSum (fun n => 2 * w n + 2 * 2 ^ θ * w (n + 1))
      (2 * (1 + 2 ^ θ) * ∑' n, w n) := by
    have hw1 : HasSum (fun n => w (n + 1)) (∑' n, w n) :=
      (Equiv.addRight (1 : ℤ)).hasSum_iff.2 hw.hasSum
    convert (hw.hasSum.mul_left 2).add (hw1.mul_left (2 * 2 ^ θ)) using 1
    ring
  have hv : Summable fun n => ComplexMethodSpace.ofInter θ (d n) :=
    Summable.of_norm_bounded hgs.summable hg
  refine ⟨∑' n, ComplexMethodSpace.ofInter θ (d n), ?_, ?_⟩
  · -- the image in the sum space telescopes to `x`
    have himg (n : ℤ) : ComplexMethodSpace.toSum (ComplexMethodSpace.ofInter θ (d n)) =
        C.fstToSum (a₀ (2 ^ ((n + 1 : ℤ) : ℝ))) - C.fstToSum (a₀ (2 ^ (n : ℝ))) := by
      rw [ComplexMethodSpace.toSum_ofInter hθ, hd₀, map_sub]
    have h := hv.hasSum.mapL ComplexMethodSpace.toSum
    simp only [himg] at h
    exact h.unique (hasSum_fstToSum_sub hθ ha hale hw h.summable)
  · have hinv : 2 ^ θ / Real.log 2 * (Real.log 2 * 2 ^ (-θ)) = 1 := by
      rw [Real.rpow_neg zero_le_two]
      field_simp
    calc ‖∑' n, ComplexMethodSpace.ofInter θ (d n)‖ ≤ 2 * (1 + 2 ^ θ) * ∑' n, w n :=
          tsum_of_norm_bounded hgs hg
      _ = 2 * (1 + 2 ^ θ) * (2 ^ θ / Real.log 2 * (Real.log 2 * 2 ^ (-θ) * ∑' n, w n)) := by
          rw [← mul_assoc (2 ^ θ / Real.log 2), hinv, one_mul]
      _ ≤ 2 * (1 + 2 ^ θ) * (2 ^ θ / Real.log 2 * (C.kMethodENorm θ 1 x).toReal) := by
          gcongr
      _ = _ := by ring

namespace KMethodSpace

variable [CompleteSpace X₀] [CompleteSpace X₁]

private theorem exists_toSum_eq_and_norm_le' (hθ : θ ∈ Icc 0 1) (u : C.KMethodSpace θ 1) :
    ∃ v : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum v = toSumₗ u ∧
      ‖v‖ ≤ 2 * (1 + 2 ^ θ) * 2 ^ θ / Real.log 2 * ‖u‖ :=
  exists_toSum_eq_and_norm_le hθ (toSumₗ_mem u)

/-- The element of `[X₀, X₁]_θ` with the same value in the sum space as `u ∈ (X₀, X₁)_{θ,1}`. -/
private def toComplexMethodSpaceFun (hθ : θ ∈ Icc 0 1) (u : C.KMethodSpace θ 1) :
    C.ComplexMethodSpace θ :=
  (exists_toSum_eq_and_norm_le' hθ u).choose

private theorem toSum_toComplexMethodSpaceFun (hθ : θ ∈ Icc 0 1) (u : C.KMethodSpace θ 1) :
    ComplexMethodSpace.toSum (toComplexMethodSpaceFun hθ u) = toSumₗ u :=
  (exists_toSum_eq_and_norm_le' hθ u).choose_spec.1

private theorem norm_toComplexMethodSpaceFun_le (hθ : θ ∈ Icc 0 1) (u : C.KMethodSpace θ 1) :
    ‖toComplexMethodSpaceFun hθ u‖ ≤ 2 * (1 + 2 ^ θ) * 2 ^ θ / Real.log 2 * ‖u‖ :=
  (exists_toSum_eq_and_norm_le' hθ u).choose_spec.2

/-- For complete `X₀` and `X₁` and `0 ≤ θ ≤ 1`, the inclusion
`(X₀, X₁)_{θ,1} →L[ℂ] [X₀, X₁]_θ`, the identity on the underlying elements of the sum space
(`KMethodSpace.toSum_toComplexMethodSpace`). Its norm is at most `2 (1 + 2 ^ θ) 2 ^ θ / log 2`
(`KMethodSpace.norm_toComplexMethodSpace_le`). -/
def toComplexMethodSpace (hθ : θ ∈ Icc 0 1) : C.KMethodSpace θ 1 →L[ℂ] C.ComplexMethodSpace θ :=
  LinearMap.mkContinuous
    { toFun := toComplexMethodSpaceFun hθ
      map_add' u v := ComplexMethodSpace.ext <| by
        rw [map_add, toSum_toComplexMethodSpaceFun, toSum_toComplexMethodSpaceFun,
          toSum_toComplexMethodSpaceFun, map_add]
      map_smul' c u := ComplexMethodSpace.ext <| by
        rw [map_smul, toSum_toComplexMethodSpaceFun, toSum_toComplexMethodSpaceFun,
          RingHom.id_apply, map_smul] }
    (2 * (1 + 2 ^ θ) * 2 ^ θ / Real.log 2) (norm_toComplexMethodSpaceFun_le hθ)

/-- The inclusion `(X₀, X₁)_{θ,1} → [X₀, X₁]_θ` is the identity on the sum space. -/
@[simp]
theorem toSum_toComplexMethodSpace (hθ : θ ∈ Icc 0 1) (u : C.KMethodSpace θ 1) :
    ComplexMethodSpace.toSum (toComplexMethodSpace hθ u) = toSumₗ u := by
  rw [toComplexMethodSpace, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact toSum_toComplexMethodSpaceFun hθ u

/-- The inclusion `(X₀, X₁)_{θ,1} → [X₀, X₁]_θ` multiplies norms by at most
`2 (1 + 2 ^ θ) 2 ^ θ / log 2`. -/
theorem norm_toComplexMethodSpace_le (hθ : θ ∈ Icc 0 1) (u : C.KMethodSpace θ 1) :
    ‖toComplexMethodSpace hθ u‖ ≤ 2 * (1 + 2 ^ θ) * 2 ^ θ / Real.log 2 * ‖u‖ := by
  rw [toComplexMethodSpace, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact norm_toComplexMethodSpaceFun_le hθ u

/-- The inclusion `(X₀, X₁)_{θ,1} → [X₀, X₁]_θ` has norm at most
`2 (1 + 2 ^ θ) 2 ^ θ / log 2`. -/
theorem opNorm_toComplexMethodSpace_le (hθ : θ ∈ Icc 0 1) :
    ‖(toComplexMethodSpace hθ : C.KMethodSpace θ 1 →L[ℂ] C.ComplexMethodSpace θ)‖ ≤
      2 * (1 + 2 ^ θ) * 2 ^ θ / Real.log 2 :=
  ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (by positivity) (Real.log_nonneg one_le_two)) (norm_toComplexMethodSpace_le hθ)

/-- The inclusion `(X₀, X₁)_{θ,1} → [X₀, X₁]_θ` is injective. -/
theorem toComplexMethodSpace_injective (hθ : θ ∈ Icc 0 1) :
    Function.Injective (toComplexMethodSpace hθ : C.KMethodSpace θ 1 → C.ComplexMethodSpace θ) :=
  fun u v h => toSumₗ_injective <| by
    rw [← toSum_toComplexMethodSpace hθ, h, toSum_toComplexMethodSpace]

/-- On the intersection, the inclusion `(X₀, X₁)_{θ,1} → [X₀, X₁]_θ` is compatible with the two
embeddings of `X₀ ∩ X₁`. -/
@[simp]
theorem toComplexMethodSpace_ofInter (hθ : θ ∈ Ioo 0 1) (x : C.inter) :
    toComplexMethodSpace (Ioo_subset_Icc_self hθ) (ofInter θ 1 hθ x) =
      ComplexMethodSpace.ofInter θ x :=
  ComplexMethodSpace.ext <| by
    rw [toSum_toComplexMethodSpace, toSumₗ_ofInter, ComplexMethodSpace.toSum_ofInter
      (Ioo_subset_Icc_self hθ)]

end KMethodSpace

end CompatibleCouple

end TauCeti
