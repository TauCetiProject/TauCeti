/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Norm
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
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

Every `u_z` is homogeneous of degree `z` (`TauCeti.isHomogeneous_rieszDistribution`): on the
half-plane of local integrability because its kernel is, and elsewhere because the Fourier
transform exchanges the degrees `w` and `-n - w`.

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
theorem _root_.Complex.rieszFun_apply (z : ℂ) (x : V) :
    rieszFun V z x =
      (π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2) * (‖x‖ : ℂ) ^ z :=
  (rfl)

variable {V} in
/-- The Riesz kernel of degree `z` scales by `‖c‖ ^ z` under multiplication by `c`. -/
theorem _root_.Complex.rieszFun_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    (z : ℂ) (c : 𝕜) (x : V) :
    rieszFun V z (c • x) = (‖c‖ : ℂ) ^ z * rieszFun V z x := by
  simp only [Complex.rieszFun_apply, ← normCpow_def, normCpow_smul]
  ring

variable {V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure] {z : ℂ}

/-- For any additive Haar measure, the Riesz kernel is integrable against the weight
`(1 + ‖x‖²)^(-k)` when `-dim V < re z < 2k - dim V`. -/
theorem integrable_inv_one_add_norm_sq_pow_smul_rieszFun {k : ℕ}
    (hz : -(finrank ℝ V : ℝ) < z.re) (hk : z.re + finrank ℝ V < 2 * k) :
    Integrable (fun x : V ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • rieszFun V z x) μ := by
  simp_rw [Complex.rieszFun_apply, ← normCpow_def, ← mul_smul_comm]
  exact (integrable_inv_one_add_norm_sq_pow_smul_normCpow hz hk).const_mul _

end Kernel

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open TemperedDistribution

/-- The Riesz distribution `u_z`. For `re z > -dim V`, the bare power `‖x‖ ^ z` is locally
integrable and `u_z` is given by the normalized kernel. Otherwise, `u_z` is the Fourier
transform of the normalized kernel at the complementary parameter `-dim V - z`. -/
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
    · simp [Complex.rieszFun_apply, hw, finrank_zero_of_subsingleton]
    · simp [Complex.rieszFun_apply, Subsingleton.elim x 0, Complex.zero_cpow hw]
  simp [rieszDistribution, h]

variable {V} {z : ℂ}

/-- For `re z > -dim V`, the Riesz family is the weighted embedding of its kernel. -/
theorem rieszDistribution_eq_of_lt_re (hz : -(finrank ℝ V : ℝ) < z.re) :
    rieszDistribution V z = ofIntegrableWeighted (rieszFun V z) (⌈z.re⌉₊ + finrank ℝ V) := by
  rw [rieszDistribution, ite_eq_left hz]

/-- In the half-plane `-dim V < re z` the Riesz distribution acts by integration. -/
@[simp]
theorem rieszDistribution_apply (hz : -(finrank ℝ V : ℝ) < z.re) (φ : 𝓢(V, ℂ)) :
    rieszDistribution V z φ = ∫ x, φ x * rieszFun V z x := by
  have hk : z.re + finrank ℝ V < 2 * ((⌈z.re⌉₊ + finrank ℝ V : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil z.re]
  rw [rieszDistribution_eq_of_lt_re hz,
    ofIntegrableWeighted_apply (integrable_inv_one_add_norm_sq_pow_smul_rieszFun hz hk)]
  simp only [smul_eq_mul]

/-- Separate the normalization from the bare power integral. -/
theorem rieszDistribution_apply_eq_mul_integral (hz : -(finrank ℝ V : ℝ) < z.re)
    (φ : 𝓢(V, ℂ)) :
    rieszDistribution V z φ =
      (π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2) *
        ∫ x, φ x * (‖x‖ : ℂ) ^ z := by
  rw [rieszDistribution_apply hz, ← integral_const_mul]
  simp_rw [Complex.rieszFun_apply, mul_left_comm (φ _)]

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

private theorem differentiableAt_rieszDistribution_apply_of_lt_re
    (hz : -(finrank ℝ V : ℝ) < z.re) (φ : 𝓢(V, ℂ)) :
    DifferentiableAt ℂ (fun w ↦ rieszDistribution V w φ) z := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp
  -- Replace the radius at zero so that the base of the Mellin integral is positive everywhere.
  obtain ⟨a, _, ha', he⟩ := measurable_norm.aemeasurable.exists_ae_eq_range_subset
    (μ := (volume : Measure V)) (t := Ioi (0 : ℝ))
    ((Measure.ae_ne volume 0).mono fun _ hx ↦ norm_pos_iff.mpr hx) ⟨1, one_pos⟩
  have ha (x : V) : 0 < a x := ha' (mem_range_self x)
  have hint := differentiableOn_integral_mul_cpow (F := φ) volume ha
    (α := -(finrank ℝ V : ℝ)) fun σ hσ ↦
      (φ.integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume hσ).congr
        (he.symm.mono fun x hx ↦ by simp only [hx, mul_comm])
  have hU := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hd := Complex.differentiable_Gammaℝ_inv.comp
    (differentiable_id.add_const (finrank ℝ V : ℂ))
  refine (hd.differentiableAt.mul (hint.differentiableAt hU)).congr_of_eventuallyEq ?_
  filter_upwards [hU] with w hw
  rw [rieszDistribution_apply_eq_mul_integral hw, Complex.pi_cpow_div_Gamma_eq_inv_Gammaℝ]
  exact congrArg (_ * ·) (integral_congr_ae (he.symm.mono fun x hx ↦ by simp only [hx]))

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
  let S := Complex.HadamardThreeLines.verticalStrip 0 (finrank ℝ V)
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
  have hs : IsOpen S := Complex.HadamardThreeLines.isOpen_verticalStrip _ _
  have ht : ((α.re : ℝ) : ℂ) ∈ S := ⟨hα, hn⟩
  refine hl.eqOn_of_frequently_ofReal_eq hr hs
    (Complex.HadamardThreeLines.convex_verticalStrip _ _).isPreconnected ht ?_ ⟨hα, hn⟩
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
theorem _root_.SchwartzMap.differentiable_rieszDistribution_apply (φ : 𝓢(V, ℂ)) :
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
theorem _root_.Complex.fourier_rieszDistribution (z : ℂ) :
    𝓕 (rieszDistribution V z) = rieszDistribution V (-(finrank ℝ V : ℂ) - z) := by
  ext φ
  rw [TemperedDistribution.fourier_apply]
  -- The entire pairings agree already on the positive real ray by the defining branch.
  have hd : Differentiable ℂ (fun w ↦ rieszDistribution V (-(finrank ℝ V : ℂ) - w) φ) :=
    φ.differentiable_rieszDistribution_apply.comp (by fun_prop)
  refine congrFun ((𝓕 φ).differentiable_rieszDistribution_apply.eq_of_ofReal_gt_eq hd
    (a := 0) ?_) z
  intro t ht
  have hw : (-(finrank ℝ V : ℂ) - t).re ≤ -(finrank ℝ V : ℝ) := by simp [ht.le]
  rw [rieszDistribution_eq_fourier_of_re_le hw, sub_sub_cancel, TemperedDistribution.fourier_apply]

/-! ## Homogeneity -/

/-- **Homogeneity of the Riesz family** (Grafakos, p. 137): `u_z` is homogeneous of
degree `z`. -/
theorem isHomogeneous_rieszDistribution (z : ℂ) : IsHomogeneous (rieszDistribution V z) z := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp
  have hn : 0 < (finrank ℝ V : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := V))
  -- In the half-plane of local integrability the kernel is homogeneous of degree `w`.
  have h (w : ℂ) (hw : -(finrank ℝ V : ℝ) < w.re) : IsHomogeneous (rieszDistribution V w) w := by
    rw [rieszDistribution_eq_of_lt_re hw]
    refine isHomogeneous_ofIntegrableWeighted fun a ha ↦ .of_forall fun x ↦ ?_
    rw [Complex.rieszFun_smul, Real.norm_of_nonneg ha.le, smul_eq_mul]
  rcases lt_or_ge (-(finrank ℝ V : ℝ)) z.re with hz | hz
  · exact h z hz
  -- Otherwise `u_z = 𝓕 u_{-n-z}`, and `-n - z` lies in the half-plane of local integrability.
  have hw : -(finrank ℝ V : ℝ) < (-(finrank ℝ V : ℂ) - z).re := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
    linarith
  simpa only [Complex.fourier_rieszDistribution, sub_sub_cancel] using
    isHomogeneous_fourier_iff.mpr (h _ hw)

/-! ## Unnormalized powers -/

/-- For any sufficient weight the distribution of a radial power differs from the
Riesz distribution only by the normalizing scalar. -/
theorem rieszDistribution_eq_smul_ofIntegrableWeighted {k : ℕ}
    (hz : -(finrank ℝ V : ℝ) < z.re) (hk : z.re + finrank ℝ V < 2 * k) :
    rieszDistribution V z =
      ((π : ℂ) ^ ((z + finrank ℝ V) / 2) / Complex.Gamma ((z + finrank ℝ V) / 2)) •
        ofIntegrableWeighted (normCpow z : V → ℂ) k := by
  ext φ
  rw [rieszDistribution_apply_eq_mul_integral hz, _root_.smul_apply,
    ofIntegrableWeighted_apply (integrable_inv_one_add_norm_sq_pow_smul_normCpow hz hk)]
  simp only [smul_eq_mul, normCpow_def]

/-- **Fourier transform of a complex power**. On the strip `0 < re α < n`, the transform
of `‖x‖^(-α)` is `π^(α-n/2) Γ((n-α)/2) / Γ(α/2)` times `‖ξ‖^(α-n)`. The two weight
exponents may be chosen independently, with `2k > n - re α` and `2l > re α`. -/
theorem fourier_ofIntegrableWeighted_normCpow_neg {α : ℂ} {k l : ℕ}
    (hα : 0 < α.re) (hn : α.re < finrank ℝ V)
    (hk : finrank ℝ V - α.re < 2 * k) (hl : α.re < 2 * l) :
    𝓕 (ofIntegrableWeighted (normCpow (-α) : V → ℂ) k) =
      ((π : ℂ) ^ (α - finrank ℝ V / 2) *
        Complex.Gamma (((finrank ℝ V : ℂ) - α) / 2) / Complex.Gamma (α / 2)) •
        ofIntegrableWeighted (normCpow (α - finrank ℝ V) : V → ℂ) l := by
  have h := (-α).fourier_rieszDistribution (V := V)
  have h₁ : -(finrank ℝ V : ℝ) < (-α).re := by simpa
  have h₂ : -(finrank ℝ V : ℝ) < (α - finrank ℝ V : ℂ).re := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  rw [sub_neg_eq_add, neg_add_eq_sub] at h
  rw [rieszDistribution_eq_smul_ofIntegrableWeighted (k := k) h₁
      (by simpa only [Complex.neg_re, neg_add_eq_sub] using hk),
    rieszDistribution_eq_smul_ofIntegrableWeighted (k := l) h₂
      (by simpa only [Complex.sub_re, Complex.natCast_re, sub_add_cancel] using hl)] at h
  rw [FourierTransform.fourier_smul, neg_add_eq_sub, sub_add_cancel, riesz_normalization hn,
    mul_smul, Complex.pi_cpow_div_Gamma_eq_inv_Gammaℝ] at h
  have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos (s := (finrank ℝ V : ℂ) - α)
    (by simp [sub_pos.mpr hn])
  exact (smul_right_inj (inv_ne_zero hΓ)).mp h

end TauCeti
