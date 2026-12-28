/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import TauCeti.Analysis.Convolution.WeightedProduct
import TauCeti.Analysis.Distribution.SchwartzSpace.NormalizedDilation
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.ScaleSum
import TauCeti.Topology.Algebra.Support.Prod

/-!
# The kernel of a dyadic paraproduct

Let `Φ` and `θ` be Schwartz functions on a real normed space `V` of finite dimension `n`, and let
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`. Let the functions `b j`, `j ∈ ℤ`, on `V` be a.e. strongly
measurable with `‖b j x‖ ≤ A` for almost every `x`, and let

`L z y = ∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)`.

This file proves that `L` is a standard kernel. If the series
`∑ j, ∫ x, b j x * (Φ_j ⋆ f) x * (θ_j ⋆ g) x` converges to `P f g` for all Schwartz functions `f`
and `g`, where `P` is a bilinear form, then `L` is the kernel of `P` off the diagonal: it represents
`P f g` for `f` and `g` with compact, disjoint supports.

Such a form `P` is a dyadic paraproduct. In the proof of the `T(1)` theorem of David and Journé two
paraproducts are subtracted from the operator, with `b j = ψ_j ⋆ b` for a function `b ∈ BMO` and a
Schwartz function `ψ` with `∫ ψ = 0`; these `b j` are bounded by a multiple of the `BMO` norm of
`b`. If `V` is a real inner product space, `μ` is its volume, the `b j` satisfy a Carleson condition
and `∫ θ = 0`, then `P` exists and is bounded on `L²`: this is
`SchwartzMap.exists_linearMap_hasSum_paraproduct_and_norm_le`, in
`TauCeti/MeasureTheory/Integral/CalderonZygmund/T1/Paraproduct/Basic.lean`.

## Main results

* `SchwartzMap.exists_isStandardKernel_tsum_integral_mul_dilate`: `L` is a standard kernel of
  growth exponent `n` and smoothness exponent `1`, with constant `C * A`.
* `TauCeti.hasOffDiagKernel_of_hasSum_integral_mul_convolution`: if the series that defines `P`
  converges to `P f g` for all Schwartz functions `f` and `g`, then `L` is the off-diagonal kernel
  of `P`.

## References

* G. David, J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Module SchwartzMap
open scoped Convolution NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The kernel of one scale `c > 0`: size and smoothness in the variable `y`, with decay. -/
private theorem exists_norm_integral_mul_dilate_le (μ : Measure V) [μ.IsAddHaarMeasure]
    (Φ θ : 𝓢(V, ℂ)) (N : ℕ) :
    ∃ D : ℝ≥0, ∀ {b : V → ℂ} {A : ℝ≥0}, AEStronglyMeasurable b μ → (∀ᵐ x ∂μ, ‖b x‖ ≤ A) →
      ∀ {c : ℝ} (hc : 0 < c) (z y : V),
      letI k (z y : V) : ℂ := ∫ x, b x * (|c ^ finrank ℝ V| • Φ.dilate hc.ne' : 𝓢(V, ℂ)) (x - y) *
        (|c ^ finrank ℝ V| • θ.dilate hc.ne' : 𝓢(V, ℂ)) (x - z) ∂μ
      ‖k z y‖ ≤ (D * A : ℝ≥0) * c ^ finrank ℝ V * ((1 + c * dist z y) ^ N)⁻¹ ∧
        ∀ y', 2 * dist y y' < dist z y → ‖k z y - k z y'‖ ≤
          (D * A : ℝ≥0) * dist y y' * c ^ (finrank ℝ V + 1) * ((1 + c * dist z y) ^ N)⁻¹ := by
  obtain ⟨S, hS⟩ := Φ.exists_norm_abs_pow_finrank_smul_dilate_comp_sub_le N
  have hI0 : 0 ≤ ∫ x, (1 + ‖x‖) ^ N * ‖θ x‖ ∂μ := integral_nonneg fun _ ↦ by positivity
  refine ⟨S * (∫ x, (1 + ‖x‖) ^ N * ‖θ x‖ ∂μ).toNNReal, fun {b A} hbm hb {c} hc z y ↦ ?_⟩
  -- The integral of the weight against `θ_c` depends neither on `c` nor on `z`.
  have hi := (θ.integrable_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate (μ := μ) N
    hc.ne').comp_sub_right z
  have hI := (integral_sub_right_eq_self (μ := μ) (fun u ↦ (1 + |c| * ‖u‖) ^ N *
    ‖(|c ^ finrank ℝ V| • θ.dilate hc.ne' : 𝓢(V, ℂ)) u‖) z).trans
      (θ.integral_one_add_mul_norm_pow_mul_norm_abs_pow_finrank_smul_dilate N hc.ne')
  simp only [abs_of_pos hc, ← dist_eq_norm] at hi hI
  have h := fun x ↦ hS hc.ne' x y z
  simp only [abs_of_pos hc] at h
  set φ : 𝓢(V, ℂ) := |c ^ finrank ℝ V| • Φ.dilate hc.ne'
  set τ : 𝓢(V, ℂ) := |c ^ finrank ℝ V| • θ.dilate hc.ne'
  -- A bound of the first factor by the weight passes to the integral.
  have hle {g : V → ℂ} {M : ℝ} (hg : ∀ x, ‖g x‖ ≤ M * (1 + c * dist x z) ^ N) :
      ‖∫ x, b x * g x * τ (x - z) ∂μ‖ ≤ A * M * ∫ x, (1 + ‖x‖) ^ N * ‖θ x‖ ∂μ := by
    rw [← hI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul _) (hb.mono fun x hx ↦ ?_)
    rw [norm_mul, norm_mul, ← mul_assoc, mul_assoc (A : ℝ) M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hx (hg x) (norm_nonneg _) A.coe_nonneg) (norm_nonneg _)
  refine ⟨(hle fun x ↦ (h x).1).trans_eq ?_, fun y' hy ↦ ?_⟩
  · push_cast
    rw [Real.coe_toNNReal _ hI0]
    ring
  have hint (p : V) : Integrable (fun x ↦ b x * φ (x - p) * τ (x - z)) μ :=
    ((τ.integrable (μ := μ)).comp_sub_right z).bdd_mul (c := A * SchwartzMap.seminorm ℝ 0 0 φ)
      (hbm.mul (φ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (hb.mono fun x hx ↦ (norm_mul_le _ _).trans
        (mul_le_mul hx (φ.norm_le_seminorm ℝ _) (norm_nonneg _) A.coe_nonneg))
  rw [← integral_sub (hint y) (hint y')]
  simp only [← sub_mul, ← mul_sub]
  refine (hle fun x ↦ (h x).2 y' hy).trans_eq ?_
  push_cast
  rw [Real.coe_toNNReal _ hI0]
  ring

/-- **The kernel of a dyadic paraproduct is a standard kernel.** Let `Φ` and `θ` be Schwartz
functions on a real normed space `V` of finite dimension `n`, and let `μ` be an additive Haar
measure. There is `C` such that, for all `A ≥ 0` and all a.e. strongly measurable functions `b j`,
`j ∈ ℤ`, with `‖b j x‖ ≤ A` for almost every `x`, the kernel
`∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)` of the variables `z` and `y`, where
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`, is standard of growth exponent `n`, with constant `C * A` and
smoothness exponent `1`. -/
theorem _root_.SchwartzMap.exists_isStandardKernel_tsum_integral_mul_dilate (Φ θ : 𝓢(V, ℂ))
    (μ : Measure V) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ {b : ℤ → V → ℂ} {A : ℝ≥0}, (∀ j, AEStronglyMeasurable (b j) μ) →
      (∀ j, ∀ᵐ x ∂μ, ‖b j x‖ ≤ A) →
      letI Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
        |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
      IsStandardKernel (fun z y ↦ ∑' j, ∫ x, b j x * Q j Φ (x - y) * Q j θ (x - z) ∂μ)
        (finrank ℝ V) (C * A) 1 := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · refine ⟨0, fun _ _ ↦ ⟨one_pos, fun z y h ↦ (h (Subsingleton.elim z y)).elim, fun z y y' h ↦ ?_⟩⟩
    rw [Subsingleton.elim y' y, Subsingleton.elim z y, dist_self, mul_zero] at h
    exact (lt_irrefl _ h).elim
  obtain ⟨D₁, h₁⟩ := exists_norm_integral_mul_dilate_le μ Φ θ (finrank ℝ V + 2)
  obtain ⟨D₂, h₂⟩ := exists_norm_integral_mul_dilate_le μ θ Φ (finrank ℝ V + 2)
  obtain ⟨C, hC⟩ := exists_isStandardKernel_tsum_of_dyadic (X := V) (G := ℂ)
    (n := finrank ℝ V) (t := (finrank ℝ V + 2 : ℕ)) (Nat.cast_pos.2 finrank_pos) one_pos
    (by push_cast; linarith)
  refine ⟨C * max D₁ D₂, fun {b A} hbm hb ↦ ?_⟩
  have hD₁ : ((D₁ * A : ℝ≥0) : ℝ) ≤ (max D₁ D₂ * A : ℝ≥0) :=
    NNReal.coe_le_coe.2 (mul_le_mul_left (le_max_left _ _) A)
  have hD₂ : ((D₂ * A : ℝ≥0) : ℝ) ≤ (max D₁ D₂ * A : ℝ≥0) :=
    NNReal.coe_le_coe.2 (mul_le_mul_left (le_max_right _ _) A)
  have hj (j : ℤ) : (0 : ℝ) < 2 ^ j := zpow_pos two_pos j
  rw [mul_assoc C _ A]
  refine hC (A := max D₁ D₂ * A) (fun j z y _ ↦ ?_) (fun j z y y' hy ↦ ?_) fun j z y y' hy ↦ ?_
  · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]
    exact (h₁ (hbm j) (hb j) (hj j) z y).1.trans (by gcongr)
  · rw [Real.rpow_neg (by positivity), Real.rpow_one, ← Nat.cast_add_one, Real.rpow_natCast,
      Real.rpow_natCast]
    exact ((h₁ (hbm j) (hb j) (hj j) z y).2 y' hy).trans (by gcongr)
  · -- In the first variable the roles of `Φ` and `θ` are exchanged.
    rw [Real.rpow_neg (by positivity), Real.rpow_one, ← Nat.cast_add_one, Real.rpow_natCast,
      Real.rpow_natCast]
    have he (φ τ : 𝓢(V, ℂ)) (p : V) : ∫ x, b j x * φ (x - z) * τ (x - p) ∂μ =
        ∫ x, b j x * τ (x - p) * φ (x - z) ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ mul_right_comm _ _ _)
    rw [he, he]
    exact ((h₂ (hbm j) (hb j) (hj j) z y).2 y' hy).trans (by gcongr)

variable {μ : Measure V} [μ.IsAddHaarMeasure]

/-- **The kernel of a dyadic paraproduct.** Let `Φ` and `θ` be Schwartz functions on a real normed
space `V` of finite dimension `n`, let `μ` be an additive Haar measure, and let
`g_j x = |(2 ^ j) ^ n| * g (2 ^ j x)`. Let the functions `b j`, `j ∈ ℤ`, be a.e. strongly
measurable with `‖b j x‖ ≤ A` for almost every `x`, and let the bilinear form `P` satisfy
`P f g = ∑ j, ∫ x, b j x * (Φ_j ⋆ f) x * (θ_j ⋆ g) x` for all Schwartz functions `f` and `g`, with
a convergent sum. Then `P` has the off-diagonal kernel
`(z, y) ↦ ∑ j, ∫ x, b j x * Φ_j (x - y) * θ_j (x - z)`. -/
theorem hasOffDiagKernel_of_hasSum_integral_mul_convolution
    {Φ θ : 𝓢(V, ℂ)} {b : ℤ → V → ℂ} {A : ℝ≥0} {P : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}
    (hbm : ∀ j, AEStronglyMeasurable (b j) μ) (hb : ∀ j, ∀ᵐ x ∂μ, ‖b j x‖ ≤ A) :
    letI Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
      |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
    (∀ f g : 𝓢(V, ℂ), HasSum (fun j ↦ ∫ x, b j x * (Q j Φ ⋆[lsmul ℂ ℂ, μ] f : V → ℂ) x *
      (Q j θ ⋆[lsmul ℂ ℂ, μ] g : V → ℂ) x ∂μ) (P f g)) →
    HasOffDiagKernel P (fun z y ↦ ∑' j, ∫ x, b j x * Q j Φ (x - y) * Q j θ (x - z) ∂μ) μ := by
  intro hP
  refine ⟨fun f g hf hg hfg ↦ ?_⟩
  obtain hV | hV := subsingleton_or_nontrivial V
  · obtain rfl | hf0 := eq_or_ne f 0
    · simp
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hf0
    obtain rfl : g = 0 := SchwartzMap.ext fun z ↦ by_contra fun hz ↦
      Set.disjoint_left.1 hfg (subset_tsupport f (Function.mem_support.2 (by simpa using hy)))
        (subset_tsupport g (Function.mem_support.2 (by
          rw [Subsingleton.elim y z]
          simpa using hz)))
    simp
  obtain ⟨C, hC⟩ := Φ.exists_isStandardKernel_tsum_integral_mul_dilate θ μ
  obtain ⟨D, hD⟩ := exists_norm_integral_mul_dilate_le μ Φ θ (finrank ℝ V + 2)
  let Q (j : ℤ) (h : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
    |((2 : ℝ) ^ j) ^ finrank ℝ V| • h.dilate (zpow_ne_zero j two_ne_zero)
  have hQ (j : ℤ) : ∀ᵐ x ∂μ, ‖Q j Φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (Q j Φ) :=
    .of_forall ((Q j Φ).norm_le_seminorm ℝ)
  -- The supports have a positive distance, so the sum over `j` can be integrated term by term.
  obtain ⟨d, hd, hd'⟩ := exists_pos_forall_lt_edist hg.isCompact (isClosed_tsupport f) hfg.symm
  have hs := hasSum_integral_prod_mul_mul_of_dyadic (n := finrank ℝ V)
    (t := (finrank ℝ V + 2 : ℕ)) (A := D * A) (Nat.cast_pos.2 finrank_pos)
    (by push_cast; linarith) (NNReal.coe_pos.2 hd)
    (fun j z y _ ↦ (hD (hbm j) (hb j) (zpow_pos two_pos j : (0 : ℝ) < 2 ^ j) z y).1.trans_eq (by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast]))
    (f.integrable (μ := μ)) (g.integrable (μ := μ)) (fun z y hz hy ↦ by
      have h := (hd' z (subset_tsupport g hz) y (subset_tsupport f hy)).le
      rwa [edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h) fun j ↦
        integrable_prod_integral_mul_comp_sub_mul_comp_sub_mul_mul (hbm j) (hb j)
          (Q j Φ).continuous.aestronglyMeasurable (hQ j) (Q j θ).integrable f.integrable
          g.integrable
  -- By Fubini's theorem the terms are those of the series that defines `P`.
  have hF (j : ℤ) := integral_prod_integral_mul_comp_sub_mul_comp_sub_mul_mul (hbm j) (hb j)
    (Q j Φ).continuous.aestronglyMeasurable (hQ j) (Q j θ).integrable (f.integrable (μ := μ))
    (g.integrable (μ := μ))
  have hK := (hC hbm hb).continuousOn_uncurry
  have hc := hK.continuous_and_hasCompactSupport_kernel_mul_mul f.continuous g.continuous hf hg hfg
  exact ((hP f g).unique ((congrArg (HasSum · _) (funext hF)).mp hs)).trans
    (integral_prod _ (hc.1.integrable_of_hasCompactSupport hc.2))

end TauCeti
