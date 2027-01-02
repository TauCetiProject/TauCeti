/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.DyadicProduct
import TauCeti.Analysis.Fourier.FinsetSum
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Fourier.IntegrableUniqueness
import TauCeti.Analysis.Normed.Ring.DilationProduct
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.FourierChar
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Refinable functions and their Fourier transforms

A function `φ` on the line is refinable for a finite mask `(hₙ)` if `φ = ∑ₙ hₙ φ(2 · - n)` almost
everywhere. Compactly supported scaling functions of orthonormal multiresolution analyses are
refinable, and a refinable function is usually known only through its mask. This file reads off
properties of `φ` from the symbol `m(ξ) = ½ ∑ₙ hₙ e^{-2πinξ}` of the mask.

The Fourier transform turns the refinement equation into `φ̂(ξ) = m(ξ/2) φ̂(ξ/2)`. If the mask sums
to `2`, then `m(0) = 1`, and iterating gives the product formula
`φ̂(ξ) = (∏_{k ≥ 1} m(ξ/2ᵏ)) ∫ φ`. So the mask and the integral determine an integrable refinable
function. For the Haar mask `h₀ = h₁ = 1` this function is the indicator of `[0, 1)`, times the
integral.

If the modulus of the symbol has a majorant of the form `|m(ξ)| ≤ |cos (πξ)|ᴺ p(ξ)`, the first
factor contributes the decay `|ξ|^{-N}` to the product, since `∏_{1 ≤ k ≤ J} |cos (πξ/2ᵏ)|` is at
most `1 / |2ξ|` for `0 < |2ξ| ≤ 2ᴶ`. A bound `Bʳ` for the products `p(ξ) p(2ξ) ⋯ p(2ʳ⁻¹ξ)` limits
the growth of the rest to `|ξ|^{log₂ B}` for `|2ξ| ≥ 1`. Only the modulus of the symbol enters. For
an orthonormal scaling function it is often known explicitly when the symbol itself is not: all
Daubechies masks of the same order have the same `|m|`.

## Main definitions

* `TauCeti.IsRefinable s h φ`: `φ = ∑_{n ∈ s} hₙ φ(2 · - n)` almost everywhere.
* `TauCeti.refinementSymbol s h`: the symbol of the mask `(hₙ)_{n ∈ s}`.

## Main results

* `TauCeti.IsRefinable.fourier_eq_tprod_smul_integral`: the product formula for the Fourier
  transform of a refinable function.
* `TauCeti.IsRefinable.ae_eq_of_integral_eq`: integrable functions that are refinable for the same
  mask of sum `2` and have the same integral agree almost everywhere.
* `TauCeti.IsRefinable.ae_eq_indicator_Ico`, `TauCeti.ae_eq_indicator_Ico_of_integral_eq_one`: the
  refinable functions of the Haar mask.
* `TauCeti.IsRefinable.exists_norm_fourier_le`: decay of the Fourier transform of order
  `N - log₂ B`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §§2.7 and 2.10.
* I. Daubechies, *Ten Lectures on Wavelets*, CBMS-NSF Regional Conference Series in Applied
  Mathematics 61, SIAM, 1992, §§6.2 and 7.1.
-/

public section

open Filter Finset MeasureTheory Set
open scoped FourierTransform Real Topology

namespace TauCeti

/-! ### The refinement equation -/

section IsRefinable

variable {𝕜 E : Type*} {s : Finset ℤ} {h : ℤ → 𝕜} {φ ψ : ℝ → E}

section AddCommMonoid

variable [AddCommMonoid E]

/-- `φ` is refinable for the finite mask `(hₙ)_{n ∈ s}`: it satisfies the refinement equation
`φ(x) = ∑_{n ∈ s} hₙ φ(2x - n)` for almost every `x`. -/
def IsRefinable [SMul 𝕜 E] (s : Finset ℤ) (h : ℤ → 𝕜) (φ : ℝ → E) : Prop :=
  φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n • φ (2 * x - n)

/-- Unfolding `IsRefinable`. -/
theorem isRefinable_iff [SMul 𝕜 E] :
    IsRefinable s h φ ↔ φ =ᵐ[volume] fun x ↦ ∑ n ∈ s, h n • φ (2 * x - n) := Iff.rfl

/-- Refinability depends only on the almost everywhere class of the function. -/
theorem IsRefinable.congr_ae [SMul 𝕜 E] (hφ : IsRefinable s h φ) (hψ : φ =ᵐ[volume] ψ) :
    IsRefinable s h ψ := by
  have hmap (n : ℤ) : ∀ᵐ x : ℝ, φ (2 * x - n) = ψ (2 * x - n) :=
    ((measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume (two_ne_zero (α := ℝ)))).ae hψ
  filter_upwards [hφ, hψ, (ae_ball_iff s.countable_toSet).2 fun n _ ↦ hmap n] with x h₁ h₂ h₃
  rw [← h₂, h₁]
  exact sum_congr rfl fun n hn ↦ by rw [h₃ n hn]

/-- The zero function is refinable for every mask. -/
@[simp]
theorem isRefinable_zero [SMulZeroClass 𝕜 E] (s : Finset ℤ) (h : ℤ → 𝕜) :
    IsRefinable s h (0 : ℝ → E) := by
  simp [isRefinable_iff, Pi.zero_def]

/-- Sums of refinable functions are refinable. -/
theorem IsRefinable.add [DistribSMul 𝕜 E] (hφ : IsRefinable s h φ) (hψ : IsRefinable s h ψ) :
    IsRefinable s h (φ + ψ) := by
  filter_upwards [hφ, hψ] with x h₁ h₂
  simp only [Pi.add_apply, smul_add, sum_add_distrib, ← h₁, ← h₂]

/-- The image of a refinable function under an additive map `f` that is semilinear along `σ` is
refinable for the image of the mask under `σ`. -/
theorem IsRefinable.map {𝕜' F : Type*} [AddCommMonoid F] [SMul 𝕜 E] [SMul 𝕜' F]
    (hφ : IsRefinable s h φ) (f : E →+ F) (σ : 𝕜 → 𝕜') (hf : ∀ c x, f (c • x) = σ c • f x) :
    IsRefinable s (fun n ↦ σ (h n)) fun x ↦ f (φ x) := by
  filter_upwards [hφ] with x hx
  rw [hx]
  simp only [map_sum, hf]

/-- Scalar multiples of refinable functions are refinable. -/
theorem IsRefinable.const_smul {R : Type*} [SMul 𝕜 E] [DistribSMul R E] [SMulCommClass 𝕜 R E]
    (hφ : IsRefinable s h φ) (c : R) : IsRefinable s h (c • φ) :=
  hφ.map (DistribSMul.toAddMonoidHom E c) id fun a x ↦ (smul_comm a c x).symm

/-- The indicator function of `[0, 1)`, with any constant value, is refinable for the Haar mask
`h₀ = h₁ = 1`. -/
theorem isRefinable_indicator_Ico [Monoid 𝕜] [MulAction 𝕜 E] (c : E) :
    IsRefinable {0, 1} (fun _ ↦ (1 : 𝕜)) ((Ico (0 : ℝ) 1).indicator fun _ ↦ c) := by
  refine .of_forall fun x ↦ ?_
  beta_reduce
  have h₀ : 2 * x ∈ Ico (0 : ℝ) 1 ↔ x ∈ Ico (0 : ℝ) (1 / 2) := by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have h₁ : 2 * x - 1 ∈ Ico (0 : ℝ) 1 ↔ x ∈ Ico (1 / 2 : ℝ) 1 := by
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [sum_pair zero_ne_one]
  simp only [one_smul, Int.cast_zero, Int.cast_one, sub_zero, indicator_apply, h₀, h₁]
  simp only [Set.mem_Ico]
  split_ifs <;> first | (exfalso; grind) | simp

end AddCommMonoid

/-- Differences of refinable functions are refinable. -/
theorem IsRefinable.sub [AddCommGroup E] [DistribSMul 𝕜 E] (hφ : IsRefinable s h φ)
    (hψ : IsRefinable s h ψ) : IsRefinable s h (φ - ψ) := by
  filter_upwards [hφ, hψ] with x h₁ h₂
  simp only [Pi.sub_apply, smul_sub, sum_sub_distrib, ← h₁, ← h₂]

/-- A real refinable function is refinable as a complex function, for the same mask. -/
theorem IsRefinable.ofReal {h : ℤ → ℝ} {φ : ℝ → ℝ} (hφ : IsRefinable s h φ) :
    IsRefinable s (fun n ↦ (h n : ℂ)) fun x ↦ (φ x : ℂ) :=
  hφ.map Complex.ofRealHom.toAddMonoidHom Complex.ofReal (by simp)

end IsRefinable

/-! ### The symbol of a mask -/

/-- The symbol `m(ξ) = ½ ∑_{n ∈ s} hₙ e^{-2πinξ}` of the finite mask `(hₙ)_{n ∈ s}`. -/
noncomputable def refinementSymbol (s : Finset ℤ) (h : ℤ → ℂ) (ξ : ℝ) : ℂ :=
  (∑ n ∈ s, h n * 𝐞 (-(n * ξ))) / 2

variable {s : Finset ℤ} {h : ℤ → ℂ}

/-- Unfolding `refinementSymbol`. -/
theorem refinementSymbol_def (s : Finset ℤ) (h : ℤ → ℂ) (ξ : ℝ) :
    refinementSymbol s h ξ = (∑ n ∈ s, h n * 𝐞 (-(n * ξ))) / 2 := (rfl)

/-- The symbol at `0` is half the sum of the mask. -/
@[simp]
theorem refinementSymbol_zero (s : Finset ℤ) (h : ℤ → ℂ) :
    refinementSymbol s h 0 = (∑ n ∈ s, h n) / 2 := by
  simp [refinementSymbol_def]

/-- The symbol of a finite mask is continuous. -/
@[fun_prop]
theorem continuous_refinementSymbol (s : Finset ℤ) (h : ℤ → ℂ) :
    Continuous (refinementSymbol s h) := by
  simp only [funext (refinementSymbol_def s h)]
  fun_prop

/-- The symbol of a mask is `1`-periodic, since its frequencies are integers. -/
theorem refinementSymbol_periodic (s : Finset ℤ) (h : ℤ → ℂ) :
    Function.Periodic (refinementSymbol s h) 1 := by
  intro ξ
  have hn (n : ℤ) : 𝐞 (-(n * (ξ + 1))) = 𝐞 (-(n * ξ)) := by
    have h₁ : 𝐞 (((-n : ℤ) : ℝ)) = 1 := by
      rw [Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
    rw [show -(n * (ξ + 1)) = -(n * ξ) + ((-n : ℤ) : ℝ) by push_cast; ring,
      AddChar.map_add_eq_mul, h₁, mul_one]
  simp only [refinementSymbol_def, hn]

/-- The symbol of a finite mask is Lipschitz, with constant `π ∑ₙ |n hₙ|`. -/
theorem norm_refinementSymbol_sub_le (s : Finset ℤ) (h : ℤ → ℂ) (ξ η : ℝ) :
    ‖refinementSymbol s h ξ - refinementSymbol s h η‖ ≤
      (π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)|) * |ξ - η| := by
  rw [refinementSymbol_def, refinementSymbol_def, ← sub_div, ← sum_sub_distrib, norm_div,
    Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum, sum_mul, sum_mul]
  refine sum_le_sum fun n _ ↦ ?_
  rw [← mul_sub, norm_mul]
  calc ‖h n‖ * ‖(𝐞 (-(n * ξ)) : ℂ) - 𝐞 (-(n * η))‖
      ≤ ‖h n‖ * (2 * π * |-(n * ξ) - -(n * η)|) := by
        gcongr
        exact Real.norm_fourierChar_sub_fourierChar_le _ _
    _ = π * (‖h n‖ * |(n : ℝ)|) * |ξ - η| * 2 := by
        rw [show -(n * ξ) - -(n * η) = -(n * (ξ - η)) by ring, abs_neg, abs_mul]
        ring

/-- If the mask sums to `2`, the infinite product `∏_{k ≥ 1} m(ξ / 2ᵏ)` converges. -/
theorem multipliable_refinementSymbol (hsum : ∑ n ∈ s, h n = 2) (ξ : ℝ) :
    Multipliable fun k : ℕ ↦ refinementSymbol s h (ξ / 2 ^ (k + 1)) := by
  have hone : refinementSymbol s h 0 = 1 := by simp [hsum]
  have hgeom : Summable fun k : ℕ ↦ (π * ∑ n ∈ s, ‖h n‖ * |(n : ℝ)|) * |ξ| * (1 / 2) ^ (k + 1) :=
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  have hsub : Summable fun k : ℕ ↦ ‖refinementSymbol s h (ξ / 2 ^ (k + 1)) - 1‖ := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hk := norm_refinementSymbol_sub_le s h (ξ / 2 ^ (k + 1)) 0
    rw [hone, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))] at hk
    exact hk.trans_eq (by rw [one_div, inv_pow]; ring)
  simpa using multipliable_one_add_of_summable hsub

/-! ### The product formula -/

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : ℝ → E}

/-- The refinement equation on the Fourier side: `φ̂(ξ) = m(ξ/2) φ̂(ξ/2)`. It holds without
integrability, since the Fourier integral of a function that is not integrable is `0`. -/
theorem IsRefinable.fourier_eq_smul_fourier_half (hφ : IsRefinable s h φ) (ξ : ℝ) :
    𝓕 φ ξ = refinementSymbol s h (ξ / 2) • 𝓕 φ (ξ / 2) := by
  by_cases hint : Integrable φ
  swap
  · simp [Real.fourier_eq_zero_of_not_integrable hint]
  have hdil := fourier_comp_smul (∑ n ∈ s, fun x : ℝ ↦ h n • φ (x - n)) 2 ξ
  have hsum := s.fourier_sum_smul_comp_sub_const h (fun n : ℤ ↦ (n : ℝ)) hint (ξ / 2)
  simp only [Finset.sum_apply, smul_eq_mul, Module.finrank_self, pow_one, abs_two,
    inv_mul_eq_div] at hdil
  simp only [Real.inner_apply] at hsum
  rw [Real.fourier_congr_ae hφ, hdil, hsum, refinementSymbol_def, div_eq_inv_mul (∑ n ∈ s, _),
    ← smul_smul, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- The refinement equation on the Fourier side, iterated `J` times:
`φ̂(ξ) = m(ξ/2) ⋯ m(ξ/2ᴶ) φ̂(ξ/2ᴶ)`. -/
theorem IsRefinable.fourier_eq_prod_smul (hφ : IsRefinable s h φ) (J : ℕ) (ξ : ℝ) :
    𝓕 φ ξ = (∏ k ∈ range J, refinementSymbol s h (ξ / 2 ^ (k + 1))) • 𝓕 φ (ξ / 2 ^ J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih, prod_range_succ, mul_smul, hφ.fourier_eq_smul_fourier_half (ξ / 2 ^ J), div_div,
      ← pow_succ]

/-- **Product formula.** If the mask sums to `2`, the Fourier transform of a refinable function is
`φ̂(ξ) = (∏_{k ≥ 1} m(ξ/2ᵏ)) ∫ φ`. The product converges by
`TauCeti.multipliable_refinementSymbol`. -/
theorem IsRefinable.fourier_eq_tprod_smul_integral (hφ : IsRefinable s h φ)
    (hsum : ∑ n ∈ s, h n = 2) (ξ : ℝ) :
    𝓕 φ ξ = (∏' k : ℕ, refinementSymbol s h (ξ / 2 ^ (k + 1))) • ∫ x, φ x := by
  by_cases hint : Integrable φ
  swap
  · simp [Real.fourier_eq_zero_of_not_integrable hint, integral_undef hint]
  have hξ : Tendsto (fun J : ℕ ↦ ξ / 2 ^ J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlim := (multipliable_refinementSymbol hsum ξ).hasProd.tendsto_prod_nat.smul
    ((hint.continuous_fourier.tendsto 0).comp hξ)
  rw [Real.fourier_apply_zero] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun J ↦ hφ.fourier_eq_prod_smul J ξ) hlim

end Fourier

/-! ### Uniqueness and the Haar mask -/

section Uniqueness

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [CompleteSpace E] {h : ℤ → 𝕜} {φ ψ : ℝ → E}

/-- An integrable refinable function with integral zero vanishes almost everywhere, if the mask
sums to `2`. -/
theorem IsRefinable.ae_eq_zero_of_integral_eq_zero (hφ : IsRefinable s h φ)
    (hsum : ∑ n ∈ s, h n = 2) (hint : Integrable φ) (hzero : ∫ x, φ x = 0) :
    φ =ᵐ[volume] 0 := by
  -- Test against functionals and embed the scalars in `ℂ`, to use the Fourier transform.
  obtain ⟨t, ht, hφt⟩ := hint.aestronglyMeasurable.isSeparable_ae_range
  refine ae_eq_zero_of_forall_dual_of_isSeparable 𝕜 ht (fun ℓ ↦ ?_) hφt
  let J := RCLike.map 𝕜 ℂ
  have hJ (a : 𝕜) : J a = toComplexStarAlgHom 𝕜 a :=
    (congrFun (coe_toComplexStarAlgHom_eq_map 𝕜) a).symm
  have hℓ : Integrable fun x ↦ ℓ (φ x) := ℓ.integrable_comp hint
  have hg : Integrable fun x ↦ J (ℓ (φ x)) := J.integrable_comp hℓ
  have hgref : IsRefinable s (fun n ↦ J (h n)) fun x ↦ J (ℓ (φ x)) :=
    hφ.map ((J : 𝕜 →+ ℂ).comp (ℓ : E →+ 𝕜)) J fun c x ↦ by simp [hJ, -toComplexStarAlgHom_apply]
  have hgsum : ∑ n ∈ s, J (h n) = 2 := by
    rw [← map_sum, hsum, hJ, map_ofNat]
  have hgzero : ∫ x, J (ℓ (φ x)) = 0 := by
    rw [J.integral_comp_comm hℓ, ℓ.integral_comp_comm hint, hzero, map_zero, map_zero]
  have hF : 𝓕 (fun x ↦ J (ℓ (φ x))) = 0 := by
    ext ξ
    rw [hgref.fourier_eq_tprod_smul_integral hgsum, hgzero, smul_zero, Pi.zero_apply]
  filter_upwards [hg.ae_eq_zero_of_fourier_eq_zero hF] with x hx
  exact (map_eq_zero (toComplexStarAlgHom 𝕜)).1 ((hJ _).symm.trans hx)

/-- **Uniqueness of refinable functions.** Integrable functions that are refinable for the same
mask of sum `2` and have the same integral agree almost everywhere. -/
theorem IsRefinable.ae_eq_of_integral_eq (hφ : IsRefinable s h φ) (hψ : IsRefinable s h ψ)
    (hsum : ∑ n ∈ s, h n = 2) (hφi : Integrable φ) (hψi : Integrable ψ)
    (hint : ∫ x, φ x = ∫ x, ψ x) : φ =ᵐ[volume] ψ := by
  have hsub := (hφ.sub hψ).ae_eq_zero_of_integral_eq_zero hsum (hφi.sub hψi)
    (by simp [integral_sub hφi hψi, hint])
  filter_upwards [hsub] with x hx
  exact sub_eq_zero.1 hx

/-- An integrable refinable function of the Haar mask `h₀ = h₁ = 1` is its integral times the
indicator function of `[0, 1)`, almost everywhere. -/
theorem IsRefinable.ae_eq_indicator_Ico (hφ : IsRefinable {0, 1} (fun _ ↦ (1 : 𝕜)) φ)
    (hint : Integrable φ) : φ =ᵐ[volume] (Ico (0 : ℝ) 1).indicator fun _ ↦ ∫ x, φ x :=
  hφ.ae_eq_of_integral_eq (isRefinable_indicator_Ico _)
    (by rw [sum_pair zero_ne_one, one_add_one_eq_two]) hint
    ((integrable_indicator_iff measurableSet_Ico).2 (by simp))
    (by simp [integral_indicator measurableSet_Ico])

end Uniqueness

/-- **The Haar function.** A real function with `φ = φ(2 ·) + φ(2 · - 1)` almost everywhere and
integral `1` is the indicator function of `[0, 1)` almost everywhere. -/
theorem ae_eq_indicator_Ico_of_integral_eq_one {φ : ℝ → ℝ}
    (hφ : φ =ᵐ[volume] fun x ↦ φ (2 * x) + φ (2 * x - 1)) (hint : ∫ x, φ x = 1) :
    φ =ᵐ[volume] (Ico (0 : ℝ) 1).indicator 1 := by
  have href : IsRefinable {0, 1} (fun _ ↦ (1 : ℝ)) φ := by
    simpa [isRefinable_iff, sum_pair zero_ne_one] using hφ
  have h := href.ae_eq_indicator_Ico (.of_integral_ne_zero (by simp [hint]))
  rwa [hint] at h

/-! ### Decay of the Fourier transform -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {φ : ℝ → E} {N r : ℕ} {p : ℝ → ℝ}

/-- The bound `‖φ̂(ξ)‖ ≤ C |2ξ|^{β - N}` at the frequencies with `1 ≤ |2ξ|`, for
`C = max(1, 2^{rβ}) ∫ ‖φ‖`, if the products `p(ξ) p(2ξ) ⋯ p(2ʳ⁻¹ξ)` are at most `2^{rβ}`. -/
private theorem IsRefinable.norm_fourier_le_of_one_le (hφ : IsRefinable s h φ) {β : ℝ}
    (hr : r ≠ 0) (hm : ∀ ξ, ‖refinementSymbol s h ξ‖ ≤ |Real.cos (π * ξ)| ^ N * p ξ)
    (hp : ∀ ξ, |∏ i ∈ range r, p (2 ^ i * ξ)| ≤ ((2 : ℝ) ^ β) ^ r) {ξ : ℝ} (hξ : 1 ≤ 2 * |ξ|) :
    ‖𝓕 φ ξ‖ ≤ max (1 ^ β) ((2 ^ r) ^ β) * (∫ x, ‖φ x‖) * (2 * |ξ|) ^ (β - N) := by
  -- Iterate the refinement equation until the frequency is at most `1/2` in modulus.
  have hX : 0 < 2 * |ξ| := one_pos.trans_le hξ
  obtain ⟨q, hq₁, hq₂⟩ := exists_nat_pow_near hξ (one_lt_pow₀ (one_lt_two (α := ℝ)) hr)
  have hfac : ∏ k ∈ range (r * (q + 1)), |Real.cos (π * (ξ / 2 ^ (k + 1)))| ≤ (2 * |ξ|)⁻¹ := by
    have h := Real.norm_prod_one_add_fourierChar_div_two_mul_le (J := r * (q + 1)) (ξ := ξ)
      (by rw [pow_mul]; exact hq₂.le)
    rw [← one_div, le_div_iff₀ hX]
    simpa only [norm_prod, norm_div, Real.norm_one_add_fourierChar, Complex.norm_two, mul_neg,
      Real.cos_neg, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] using h
  have hgrow : (((2 : ℝ) ^ β) ^ r) ^ (q + 1) ≤ max (1 ^ β) ((2 ^ r) ^ β) * (2 * |ξ|) ^ β := by
    rw [Real.rpow_pow_comm two_pos.le, Real.rpow_pow_comm (by positivity)]
    refine Real.rpow_le_max_mul_rpow one_pos hX.le (by rw [one_mul]; exact hq₂.le) ?_ β
    rw [pow_succ, mul_comm]
    gcongr
  have hprod : ‖∏ k ∈ range (r * (q + 1)), refinementSymbol s h (ξ / 2 ^ (k + 1))‖ ≤
      (2 * |ξ|)⁻¹ ^ N * (((2 : ℝ) ^ β) ^ r) ^ (q + 1) := by
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hm _).trans ?_
    rw [prod_mul_distrib, Finset.prod_pow]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans ?_
    gcongr
    exact norm_prod_range_mul_div_pow_le (fun x ↦ (Real.norm_eq_abs _).trans_le (hp x)) _ _
  rw [hφ.fourier_eq_prod_smul (r * (q + 1)) ξ, norm_smul]
  calc _ ≤ ((2 * |ξ|)⁻¹ ^ N * (((2 : ℝ) ^ β) ^ r) ^ (q + 1)) * ∫ x, ‖φ x‖ := by
        gcongr
        exact Real.norm_fourier_le_integral_norm _ _
    _ ≤ ((2 * |ξ|)⁻¹ ^ N * (max (1 ^ β) ((2 ^ r) ^ β) * (2 * |ξ|) ^ β)) * ∫ x, ‖φ x‖ := by gcongr
    _ = _ := by
        rw [Real.rpow_sub hX, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
        ring

/-- **Decay of the Fourier transform of a refinable function.** Suppose that the symbol of the mask
satisfies `|m(ξ)| ≤ |cos (πξ)|ᴺ p(ξ)`, and that the products `p(ξ) p(2ξ) ⋯ p(2ʳ⁻¹ξ)` of `r ≥ 1`
dilates of the other factor are at most `Bʳ` in modulus. Then `‖φ̂(ξ)‖ ≤ C (1 + |ξ|)^{log₂ B - N}`.

For a symbol `m(ξ) = ((1 + e^{-2πiξ})/2)ᴺ L(ξ)` one can take `p = |L|`, since
`|1 + e^{-2πiξ}| = 2 |cos (πξ)|`. -/
theorem IsRefinable.exists_norm_fourier_le (hφ : IsRefinable s h φ) {B : ℝ} (hr : r ≠ 0)
    (hm : ∀ ξ, ‖refinementSymbol s h ξ‖ ≤ |Real.cos (π * ξ)| ^ N * p ξ)
    (hp : ∀ ξ, |∏ i ∈ range r, p (2 ^ i * ξ)| ≤ B ^ r) :
    ∃ C : ℝ, ∀ ξ, ‖𝓕 φ ξ‖ ≤ C * (1 + |ξ|) ^ (Real.logb 2 B - N) := by
  set β := Real.logb 2 B
  have hB : B ^ r ≤ ((2 : ℝ) ^ β) ^ r := by
    rcases eq_or_ne B 0 with rfl | hB
    · simp [hr, β]
    · rw [Real.rpow_logb_eq_abs two_pos (by norm_num) hB, ← abs_pow]
      exact le_abs_self _
  set K := max ((1 : ℝ) ^ β) ((2 ^ r) ^ β)
  have hK : 1 ≤ K := (Real.one_rpow _).ge.trans (le_max_left _ _)
  refine ⟨K * (∫ x, ‖φ x‖) * max ((2 / 3) ^ (β - N)) (2 ^ (β - N)), fun ξ ↦ ?_⟩
  have hξ := abs_nonneg ξ
  rw [mul_assoc]
  rcases le_total 1 (2 * |ξ|) with h1 | h1
  · refine (hφ.norm_fourier_le_of_one_le hr hm (fun ξ ↦ (hp ξ).trans hB) h1).trans ?_
    gcongr
    exact Real.rpow_le_max_mul_rpow (by norm_num) (by positivity) (by linarith) (by linarith) _
  · have hone := Real.rpow_le_max_mul_rpow (a := 2 / 3) (b := 2) (x := 1) (y := 1 + |ξ|)
      (by norm_num) (by positivity) (by linarith) (by linarith) (β - N)
    rw [Real.one_rpow] at hone
    calc ‖𝓕 φ ξ‖ ≤ 1 * (∫ x, ‖φ x‖) * 1 := by
          simpa using Real.norm_fourier_le_integral_norm φ ξ
      _ ≤ _ := by gcongr

end Decay

end TauCeti
