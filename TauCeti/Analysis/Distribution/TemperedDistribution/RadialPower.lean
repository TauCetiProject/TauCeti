/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Weighted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.MeasureTheory.Integral.RieszPotential.Fourier

/-!
# The Fourier transform of radial powers

The Riesz family normalizes the locally integrable powers `‖x‖ ^ z` so that the Fourier
transform interchanges parameters `z` and `-n - z`, where `n` is the real dimension.
In particular the family continues across the boundary of local integrability and gives
a multiple of the Dirac mass at `-n`.

On the common strip the two formulas agree by analytic continuation from the real
Riesz kernel formula `TauCeti.integral_rpow_mul_eq_integral_fourier`. Holomorphy of the
integrals follows from `TauCeti.differentiableOn_integral_mul_cpow` and the integrability
of Schwartz functions against singular power weights.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Definition 2.4.5 and Theorem 2.4.6,
  pp. 137–140.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set
open scoped Real SchwartzMap FourierTransform

namespace TauCeti

section Kernel

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The normalized Riesz kernel of complex degree `z` (Grafakos, Definition 2.4.5). -/
def rieszFun (z : ℂ) (x : V) : ℂ :=
  (π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2) * (‖x‖ : ℂ) ^ z

variable {V} in
/-- The pointwise formula for the Riesz kernel. -/
theorem rieszFun_apply (z : ℂ) (x : V) :
    rieszFun V z x =
      (π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2) * (‖x‖ : ℂ) ^ z :=
  (rfl)

end Kernel

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open TemperedDistribution

/-- The Riesz distribution `u_z`. Use the normalized kernel where locally integrable,
and the Fourier transform at the complementary parameter elsewhere. -/
def rieszDistribution (z : ℂ) : 𝓢'(V, ℂ) :=
  if -(finrank ℝ V : ℝ) < z.re then
    ofIntegrableWeighted (rieszFun V z) (⌈z.re⌉₊ + finrank ℝ V)
  else
    𝓕 (ofIntegrableWeighted (rieszFun V (-(finrank ℝ V : ℂ) - z))
      (⌈(-(finrank ℝ V : ℂ) - z).re⌉₊ + finrank ℝ V))

/-- On a zero-dimensional space the family vanishes, including at the pole of Gamma. -/
@[simp]
theorem rieszDistribution_of_subsingleton [Subsingleton V] (z : ℂ) :
    rieszDistribution V z = 0 := by
  have h (w : ℂ) : rieszFun V w = 0 := by
    funext x
    by_cases hw : w = 0
    · simp [rieszFun_apply, hw, finrank_zero_of_subsingleton]
    · simp [rieszFun_apply, Subsingleton.elim x 0, Complex.zero_cpow hw]
  simp [rieszDistribution, h]

variable {V} {z : ℂ}

/-- For `re z > -dim V`, the Riesz family is the weighted embedding of its kernel. -/
theorem rieszDistribution_eq_of_lt_re (hz : -(finrank ℝ V : ℝ) < z.re) :
    rieszDistribution V z = ofIntegrableWeighted (rieszFun V z) (⌈z.re⌉₊ + finrank ℝ V) := by
  rw [rieszDistribution, ite_eq_left hz]

/-- The defining weight of the Riesz distribution gives an absolutely integrable kernel
throughout the half-plane of local integrability. -/
theorem integrable_inv_one_add_norm_sq_pow_smul_rieszFun (hz : -(finrank ℝ V : ℝ) < z.re) :
    Integrable (fun x : V ↦ ((1 + ‖x‖ ^ 2) ^ (⌈z.re⌉₊ + finrank ℝ V))⁻¹ • rieszFun V z x) := by
  simp_rw [rieszFun_apply, ← mul_smul_comm]
  have hk : z.re + finrank ℝ V < 2 * ((⌈z.re⌉₊ + finrank ℝ V : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil z.re]
  exact (integrable_inv_one_add_norm_sq_pow_smul_norm_cpow hz hk).const_mul _

/-- In the half-plane `-dim V < re z` the Riesz distribution acts by integration. -/
@[simp]
theorem rieszDistribution_apply (hz : -(finrank ℝ V : ℝ) < z.re) (φ : 𝓢(V, ℂ)) :
    rieszDistribution V z φ = ∫ x, φ x * rieszFun V z x := by
  rw [rieszDistribution_eq_of_lt_re hz,
    ofIntegrableWeighted_apply (integrable_inv_one_add_norm_sq_pow_smul_rieszFun hz)]
  simp only [smul_eq_mul]

/-- Separate the normalization from the bare power integral. -/
theorem rieszDistribution_apply_eq_mul_integral (hz : -(finrank ℝ V : ℝ) < z.re)
    (φ : 𝓢(V, ℂ)) :
    rieszDistribution V z φ =
      (π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2) *
        ∫ x, φ x * (‖x‖ : ℂ) ^ z := by
  rw [rieszDistribution_apply hz, ← integral_const_mul]
  simp_rw [rieszFun_apply, mul_left_comm (φ _)]

/-- In degree zero the Riesz distribution is a constant times Lebesgue measure. -/
@[simp]
theorem rieszDistribution_zero :
    rieszDistribution V 0 =
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2)) •
        (volume : Measure V).toTemperedDistribution := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · ext φ; simp [finrank_zero_of_subsingleton]
  have hn : 0 < (finrank ℝ V : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := V))
  ext φ
  rw [rieszDistribution_apply_eq_mul_integral (by simpa using hn)]
  simp [Measure.toTemperedDistribution_apply]

private theorem rieszDistribution_eq_fourier_of_re_le (hz : z.re ≤ -(finrank ℝ V : ℝ)) :
    rieszDistribution V z = 𝓕 (rieszDistribution V (-(finrank ℝ V : ℂ) - z)) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp
  have hn : 0 < (finrank ℝ V : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := V))
  have hw : -(finrank ℝ V : ℝ) < (-(finrank ℝ V : ℂ) - z).re := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    linarith
  rw [rieszDistribution_eq_of_lt_re hw, rieszDistribution, ite_eq_right (not_lt.mpr hz)]

/-- At the endpoint of local integrability the Riesz distribution is a multiple of `δ₀`. -/
@[simp]
theorem rieszDistribution_neg_finrank :
    rieszDistribution V (-(finrank ℝ V : ℂ)) =
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2)) •
        delta (0 : V) := by
  rw [rieszDistribution_eq_fourier_of_re_le (by simp), sub_self, rieszDistribution_zero,
    FourierTransform.fourier_smul, ← fourierInv_delta_zero, FourierTransform.fourier_fourierInv_eq]

open scoped Classical in
private theorem differentiableAt_rieszDistribution_apply_of_lt_re
    (hz : -(finrank ℝ V : ℝ) < z.re) (φ : 𝓢(V, ℂ)) :
    DifferentiableAt ℂ (fun w ↦ rieszDistribution V w φ) z := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp
  -- Replace the radius at zero so that the base of the Mellin integral is positive everywhere.
  let a (x : V) := if x = 0 then (1 : ℝ) else ‖x‖
  have ha : ∀ x, 0 < a x := by
    intro x
    simp only [a]
    split
    · exact one_pos
    · exact norm_pos_iff.mpr ‹_›
  have he : a =ᵐ[volume] (fun x ↦ ‖x‖) :=
    (Measure.ae_ne volume 0).mono fun x hx ↦ ite_eq_right hx
  have hint := differentiableOn_integral_mul_cpow (F := φ) volume ha
    (α := -(finrank ℝ V : ℝ)) fun σ hσ ↦
      (φ.integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume hσ).congr
        (he.mono fun x hx ↦ by simp only [hx, mul_comm])
  have hU := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  let b (w : ℂ) := (w + finrank ℝ V) / 2
  have hb : Differentiable ℂ b := by unfold b; fun_prop
  have hπ : Differentiable ℂ (fun w ↦ (π : ℂ) ^ b w) :=
    hb.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  refine ((hπ.mul (Complex.differentiable_one_div_Gamma.comp hb)).differentiableAt.mul
    (hint.differentiableAt hU)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with w hw
  rw [rieszDistribution_apply_eq_mul_integral hw, div_eq_mul_inv]
  exact congrArg (_ * ·) (integral_congr_ae (he.mono fun x hx ↦ by simp only [hx]))

/-! ## Agreement on the strip -/

private theorem riesz_normalization {n : ℕ} {α : ℂ} (hα : α.re < n) :
    (π : ℂ) ^ (α / 2) / Complex.Gamma (α / 2) =
      (π : ℂ) ^ (((n : ℂ) - α) / 2) / Complex.Gamma (((n : ℂ) - α) / 2) *
        ((π : ℂ) ^ (α - n / 2) * Complex.Gamma (((n : ℂ) - α) / 2) /
          Complex.Gamma (α / 2)) := by
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (s := ((n : ℂ) - α) / 2)
    (by simp [sub_pos.mpr hα])
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_div_assoc, mul_comm ((π : ℂ) ^ (α - n / 2)), ← mul_assoc,
    div_mul_cancel₀ _ hΓ, ← Complex.cpow_add _ _ hπ]
  ring_nf

private theorem rieszDistribution_apply_ofReal {α : ℝ} (hα : 0 < α)
    (hn : α < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    rieszDistribution V ((α : ℂ) - finrank ℝ V) φ =
      rieszDistribution V (-(α : ℂ)) (𝓕 φ) := by
  have h₁ : -(finrank ℝ V : ℝ) < ((α : ℂ) - finrank ℝ V).re := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re]
    linarith
  have h₂ : -(finrank ℝ V : ℝ) < (-(α : ℂ)).re := by simpa
  have h := integral_rpow_mul_eq_integral_fourier hα hn φ
  simp only [Complex.ofReal_cpow (norm_nonneg _), Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_neg, mul_comm _ (φ _), mul_comm _ (𝓕 φ _)] at h
  have hA : (rieszPotentialConst (finrank ℝ V) α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rieszPotentialConst_pos hα hn).ne'
  have hc := riesz_normalization (n := finrank ℝ V) (α := α) hn
  have ha : (rieszPotentialConst (finrank ℝ V) α : ℂ) =
      (π : ℂ) ^ ((α : ℂ) - finrank ℝ V / 2) *
        Complex.Gamma (((finrank ℝ V : ℂ) - α) / 2) / Complex.Gamma ((α : ℂ) / 2) := by
    rw [rieszPotentialConst_def, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    push_cast
    rfl
  rw [← ha] at hc
  rw [rieszDistribution_apply_eq_mul_integral h₁, rieszDistribution_apply_eq_mul_integral h₂]
  rw [sub_add_cancel, neg_add_eq_sub, h, hc, mul_assoc, mul_inv_cancel_left₀ hA]

private theorem rieszDistribution_apply_strip {α : ℂ} (hα : 0 < α.re)
    (hn : α.re < finrank ℝ V) (φ : 𝓢(V, ℂ)) :
    rieszDistribution V (α - finrank ℝ V) φ = rieszDistribution V (-α) (𝓕 φ) := by
  let S := {w : ℂ | 0 < w.re} ∩ {w | w.re < finrank ℝ V}
  have hl : DifferentiableOn ℂ (fun w ↦ rieszDistribution V (w - finrank ℝ V) φ) S := by
    rintro w ⟨(hw : 0 < w.re), _⟩
    have hw' : -(finrank ℝ V : ℝ) < (w - finrank ℝ V : ℂ).re := by
      simp only [Complex.sub_re, Complex.natCast_re]
      linarith
    exact ((differentiableAt_rieszDistribution_apply_of_lt_re hw' φ).comp w
      (differentiableAt_id.sub_const _)).differentiableWithinAt
  have hr : DifferentiableOn ℂ (fun w ↦ rieszDistribution V (-w) (𝓕 φ)) S := by
    rintro w ⟨_, hw⟩
    have hw' : -(finrank ℝ V : ℝ) < (-w).re := by simpa
    exact ((differentiableAt_rieszDistribution_apply_of_lt_re hw' (𝓕 φ)).comp w
      differentiableAt_id.neg).differentiableWithinAt
  have hs : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have ht : ((α.re : ℝ) : ℂ) ∈ S := ⟨hα, hn⟩
  refine hl.eqOn_of_frequently_ofReal_eq hr hs
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected ht ?_ ⟨hα, hn⟩
  apply Eventually.frequently
  filter_upwards [nhdsWithin_le_nhds (Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
    (hs.mem_nhds ht))] with t ht
  exact rieszDistribution_apply_ofReal ht.1 ht.2 φ

/-- The Fourier formula gives a second integral representation on the entire left
half-plane, including the overlap with the locally integrable kernel. -/
private theorem rieszDistribution_eq_fourier_of_re_neg (hz : z.re < 0) :
    rieszDistribution V z = 𝓕 (rieszDistribution V (-(finrank ℝ V : ℂ) - z)) := by
  rcases le_or_gt z.re (-(finrank ℝ V : ℝ)) with h | h
  · exact rieszDistribution_eq_fourier_of_re_le h
  have h₁ : 0 < (z + finrank ℝ V : ℂ).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have h₂ : (z + finrank ℝ V : ℂ).re < finrank ℝ V := by simpa
  ext φ
  rw [TemperedDistribution.fourier_apply]
  simpa only [add_sub_cancel_right, neg_add_rev, ← sub_eq_add_neg] using
    rieszDistribution_apply_strip h₁ h₂ φ

/-- The Riesz family is entire when paired with any Schwartz function. -/
theorem differentiable_rieszDistribution_apply (φ : 𝓢(V, ℂ)) :
    Differentiable ℂ (fun z ↦ rieszDistribution V z φ) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp
  intro z
  rcases lt_or_ge (-(finrank ℝ V : ℝ)) z.re with h | h
  · exact differentiableAt_rieszDistribution_apply_of_lt_re h φ
  have hz := h.trans_lt (neg_neg_of_pos
    (Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := V))))
  have hw : -(finrank ℝ V : ℝ) < (-(finrank ℝ V : ℂ) - z).re := by
    simp [hz]
  refine ((differentiableAt_rieszDistribution_apply_of_lt_re hw (𝓕 φ)).comp z
    (differentiableAt_const _ |>.sub differentiableAt_id)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
  simp only [rieszDistribution_eq_fourier_of_re_neg hw, TemperedDistribution.fourier_apply,
    Function.comp_apply]

/-- **Fourier transform of the Riesz family** (Grafakos, Theorem 2.4.6).
For the kernel `exp(-2πi⟪x, ξ⟫)`, the complementary parameter is `-dim V - z`. -/
theorem fourier_rieszDistribution (z : ℂ) :
    𝓕 (rieszDistribution V z) = rieszDistribution V (-(finrank ℝ V : ℂ) - z) := by
  ext φ
  rw [TemperedDistribution.fourier_apply]
  -- The entire pairings agree already on the positive real ray by the defining branch.
  have hd : Differentiable ℂ (fun w ↦ rieszDistribution V (-(finrank ℝ V : ℂ) - w) φ) :=
    (differentiable_rieszDistribution_apply φ).comp (by fun_prop)
  refine congrFun ((differentiable_rieszDistribution_apply (𝓕 φ)).eq_of_ofReal_gt_eq hd
    (a := 0) ?_) z
  intro t ht
  have hw : (-(finrank ℝ V : ℂ) - t).re ≤ -(finrank ℝ V : ℝ) := by simp [ht.le]
  rw [rieszDistribution_eq_fourier_of_re_le hw, sub_sub_cancel, TemperedDistribution.fourier_apply]

/-! ## Unnormalized powers -/

/-- For any sufficient weight the distribution of a radial power differs from the
Riesz distribution only by the normalizing scalar. -/
theorem rieszDistribution_eq_smul_ofIntegrableWeighted {k : ℕ}
    (hz : -(finrank ℝ V : ℝ) < z.re) (hk : z.re + finrank ℝ V < 2 * k) :
    rieszDistribution V z =
      ((π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2)) •
        ofIntegrableWeighted (fun x : V ↦ (‖x‖ : ℂ) ^ z) k := by
  ext φ
  rw [rieszDistribution_apply_eq_mul_integral hz, _root_.smul_apply,
    ofIntegrableWeighted_apply (integrable_inv_one_add_norm_sq_pow_smul_norm_cpow hz hk)]
  simp only [smul_eq_mul]

/-- **Fourier transform of a complex power**. On the strip `0 < re α < n`, the transform
of `‖x‖^(-α)` is `π^(α-n/2) Γ((n-α)/2) / Γ(α/2)` times `‖ξ‖^(α-n)`. Both kernels
are locally integrable, and the common weight exponent `n` suffices at infinity. -/
theorem fourier_ofIntegrableWeighted_norm_cpow_neg {α : ℂ} (hα : 0 < α.re)
    (hn : α.re < finrank ℝ V) :
    𝓕 (ofIntegrableWeighted (fun x : V ↦ (‖x‖ : ℂ) ^ (-α)) (finrank ℝ V)) =
      ((π : ℂ) ^ (α - finrank ℝ V / 2) *
        Complex.Gamma (((finrank ℝ V : ℂ) - α) / 2) / Complex.Gamma (α / 2)) •
        ofIntegrableWeighted (fun x : V ↦ (‖x‖ : ℂ) ^ (α - finrank ℝ V)) (finrank ℝ V) := by
  have h := fourier_rieszDistribution (V := V) (-α)
  have h₁ : -(finrank ℝ V : ℝ) < (-α).re := by simpa
  have h₂ : -(finrank ℝ V : ℝ) < (α - finrank ℝ V : ℂ).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  rw [sub_neg_eq_add, neg_add_eq_sub] at h
  rw [rieszDistribution_eq_smul_ofIntegrableWeighted (k := finrank ℝ V) h₁
      (by simp only [Complex.neg_re]; linarith),
    rieszDistribution_eq_smul_ofIntegrableWeighted (k := finrank ℝ V) h₂
      (by simp only [Complex.sub_re, Complex.natCast_re]; linarith)] at h
  rw [FourierTransform.fourier_smul, neg_add_eq_sub, sub_add_cancel, riesz_normalization hn,
    mul_smul] at h
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (s := ((finrank ℝ V : ℂ) - α) / 2)
    (by simp [sub_pos.mpr hn])
  exact (smul_right_inj (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hπ)) hΓ)).mp h

end TauCeti
