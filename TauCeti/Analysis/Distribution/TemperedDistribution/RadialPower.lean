/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Homogeneous
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Norm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Meromorphic.Continuation
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.MeasureTheory.Integral.RieszPotential.Fourier
import TauCeti.Analysis.Contour.Residue.ChangeOfVariables
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Fourier.Laplacian.Symbol
import TauCeti.Analysis.SpecialFunctions.Gamma.Residue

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

The integral `∫ φ(x) ‖x‖ ^ z dx` of a Schwartz function `φ` against a bare power, defined for
`re z > -n`, is `Γ_ℝ(z + n)` times the entire function `z ↦ u_z φ`. So its meromorphic
continuation has at most simple poles, all at the points `-n - 2k`, `k ∈ ℕ`. There the Riesz
distribution is a multiple of `Δᵏ δ₀`, and the residue is a multiple of `(Δᵏ φ)(0)`.

## Main results

* `Complex.fourier_rieszDistribution`: the Fourier transform of `u_z` is `u_{-n-z}`.
* `TauCeti.fourier_ofIntegrableWeighted_normCpow_neg`: the Fourier transform of `‖x‖ ^ (-α)`.
* `TauCeti.rieszDistribution_neg_finrank_sub_two_mul`: `u_{-n-2k}` as a multiple of `Δᵏ δ₀`.
* `SchwartzMap.meromorphicContinuation_integral_mul_norm_cpow_apply`: the meromorphic continuation
  of `z ↦ ∫ φ(x) ‖x‖ ^ z dx`.
* `SchwartzMap.residue_meromorphicContinuation_integral_mul_norm_cpow`: its residues at
  the points `-n - 2k`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Definition 2.4.5 and Theorem 2.4.6,
  pp. 137–140.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set
open scoped Real SchwartzMap FourierTransform Laplacian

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
    simp only [Complex.rieszFun_apply, ← normCpow_def, normCpow_smul, Real.norm_of_nonneg ha.le,
      smul_eq_mul]
    ring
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

/-! ## The poles of the integral of a radial power -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem laplacianSymbol_pow_eq (k : ℕ) (x : V) :
    ((laplacianSymbol x : ℝ) : ℂ) ^ k = (-(4 * π ^ 2)) ^ k * (‖x‖ : ℂ) ^ (2 * k : ℂ) := by
  rw [show (2 * k : ℂ) = ((2 * k : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, pow_mul,
    ← mul_pow, laplacianSymbol_apply]
  push_cast
  ring

/-- At the points `-n - 2k`, `n = dim V`, the Riesz distribution is a multiple of `Δᵏ δ₀`:
`u_{-n-2k} = (-1)ᵏ π^{n/2-k} (4ᵏ Γ(n/2+k))⁻¹ Δᵏ δ₀`. For `n = 0` both sides are zero. -/
theorem rieszDistribution_neg_finrank_sub_two_mul (k : ℕ) :
    rieszDistribution V (-(finrank ℝ V : ℂ) - 2 * k) =
      ((-1) ^ k * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 - k) /
        (4 ^ k * Complex.Gamma ((finrank ℝ V : ℂ) / 2 + k))) • Δ^[k] (delta (0 : V)) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · ext φ
    rcases k with _ | k
    · simp [finrank_zero_of_subsingleton]
    · have h (u : 𝓢'(V, ℂ)) : Δ u = 0 := by
        have : IsEmpty (Fin (finrank ℝ V)) := by
          rw [finrank_zero_of_subsingleton]; infer_instance
        rw [laplacian_eq_sum (stdOrthonormalBasis ℝ V), Finset.univ_eq_empty, Finset.sum_empty]
      rw [Function.iterate_succ_apply', h, rieszDistribution_of_subsingleton]
      simp
  have hn : 0 < (finrank ℝ V : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := V))
  have hz : -(finrank ℝ V : ℝ) < (2 * k : ℂ).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  ext φ
  have hint : (-(4 * π ^ 2) : ℂ) ^ k * ∫ x, 𝓕 φ x * (‖x‖ : ℂ) ^ (2 * k : ℂ) = (Δ^[k] φ) 0 := by
    rw [← φ.integral_laplacianSymbol_pow_smul_fourier, ← integral_const_mul]
    simp only [laplacianSymbol_pow_eq, smul_eq_mul, mul_assoc, mul_comm (𝓕 φ _)]
  rw [← Complex.fourier_rieszDistribution, TemperedDistribution.fourier_apply,
    rieszDistribution_apply_eq_mul_integral hz, smul_apply, iterate_laplacian_apply_apply,
    delta_apply, ← hint, smul_eq_mul, ← mul_assoc]
  congr 1
  have h2 : ((2 * k : ℂ) + finrank ℝ V) / 2 = (finrank ℝ V : ℂ) / 2 - k + (2 * k : ℕ) := by
    push_cast
    ring
  have h3 : (finrank ℝ V : ℂ) / 2 - k + (2 * k : ℕ) = (finrank ℝ V : ℂ) / 2 + k := by
    push_cast
    ring
  have h4 : (-1 : ℂ) ^ k * (-(4 * (π : ℂ) ^ 2)) ^ k = 4 ^ k * π ^ (2 * k) := by
    rw [← mul_pow, pow_mul, ← mul_pow]
    ring
  rw [h2, Complex.cpow_add _ _ hπ, Complex.cpow_natCast, h3, div_mul_eq_mul_div, mul_right_comm,
    h4, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero k (by norm_num : (4 : ℂ) ≠ 0)),
    mul_comm (_ ^ (2 * k))]

/-- At the endpoint of local integrability the Riesz distribution is a multiple of `δ₀`. -/
@[simp]
theorem rieszDistribution_neg_finrank :
    rieszDistribution V (-(finrank ℝ V : ℂ)) =
      ((π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) / Complex.Gamma ((finrank ℝ V : ℂ) / 2)) •
        delta (0 : V) := by
  simpa using rieszDistribution_neg_finrank_sub_two_mul (V := V) 0

section Residue

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem Gammaℝ_add_finrank_ne_zero_of_lt_re (hz : -(finrank ℝ V : ℝ) < z.re) :
    Complex.Gammaℝ (z + finrank ℝ V) ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem Gammaℝ_add_finrank_ne_zero (hz : ∀ k : ℕ, z ≠ -(finrank ℝ V : ℂ) - 2 * k) :
    Complex.Gammaℝ (z + finrank ℝ V) ≠ 0 := by
  rw [Ne, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact hz k (by linear_combination hk)

variable (V) in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem meromorphic_Gammaℝ_add_finrank :
    Meromorphic fun z ↦ Complex.Gammaℝ (z + finrank ℝ V) :=
  Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr meromorphic_Gammaℝ

variable (φ : 𝓢(V, ℂ))

/-- For `re z > -dim V`, the integral of `φ` against `‖x‖ ^ z` is the entire function
`z ↦ u_z φ` times the factor `Γ_ℝ(z + dim V)`. -/
theorem _root_.SchwartzMap.integral_mul_norm_cpow_eq_Gammaℝ_mul (hz : -(finrank ℝ V : ℝ) < z.re) :
    ∫ x, φ x * (‖x‖ : ℂ) ^ z = Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ := by
  rw [rieszDistribution_apply_eq_mul_integral hz, Complex.pi_cpow_div_Gamma_eq_inv_Gammaℝ,
    mul_inv_cancel_left₀ (Gammaℝ_add_finrank_ne_zero_of_lt_re hz)]

private theorem meromorphic_Gammaℝ_mul_rieszDistribution :
    Meromorphic fun z ↦ Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ := fun z ↦
  (meromorphic_Gammaℝ_add_finrank V z).mul
    (φ.differentiable_rieszDistribution_apply.analyticAt z).meromorphicAt

private theorem analyticAt_Gammaℝ_mul_rieszDistribution
    (hz : Complex.Gammaℝ (z + finrank ℝ V) ≠ 0) :
    AnalyticAt ℂ (fun z ↦ Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ) z :=
  (AnalyticAt.fun_comp (f := fun z : ℂ ↦ z + finrank ℝ V)
    (Complex.analyticAt_Gammaℝ_of_ne_zero hz) (by fun_prop)).mul
    (φ.differentiable_rieszDistribution_apply.analyticAt z)

variable (V) in
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem meromorphicOrderAt_Gammaℝ_add_finrank (k : ℕ) :
    meromorphicOrderAt (fun z ↦ Complex.Gammaℝ (z + finrank ℝ V)) (-(finrank ℝ V : ℂ) - 2 * k) =
      -1 := by
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    Complex.meromorphicOrderAt_Gammaℝ_eq_neg_one_iff]
  exact ⟨k, by ring⟩

private theorem analyticOnNhd_Gammaℝ_mul_rieszDistribution :
    AnalyticOnNhd ℂ (fun z ↦ Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ)
      {z | -(finrank ℝ V : ℝ) < z.re} := fun _ hz ↦
  analyticAt_Gammaℝ_mul_rieszDistribution φ (Gammaℝ_add_finrank_ne_zero_of_lt_re hz)

private theorem meromorphicContinuation_integral_apply
    (hz : AnalyticAt ℂ (fun z ↦ Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ) z) :
    meromorphicContinuation (-(finrank ℝ V : ℝ)) (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z) z =
      Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ :=
  meromorphicContinuation_apply (meromorphic_Gammaℝ_mul_rieszDistribution φ)
    (analyticOnNhd_Gammaℝ_mul_rieszDistribution φ)
    (fun _ hw ↦ (φ.integral_mul_norm_cpow_eq_Gammaℝ_mul hw).symm) hz

/-- **Meromorphic continuation of the integral of a radial power.** The canonical meromorphic
continuation of `z ↦ ∫ φ(x) ‖x‖ ^ z dx` from the half-plane `re z > -n`, `n = dim V`, has the value
`Γ_ℝ(z + n) u_z φ` at every `z` that is not one of the points `-n - 2k`, `k ∈ ℕ`. -/
theorem _root_.SchwartzMap.meromorphicContinuation_integral_mul_norm_cpow_apply
    (hz : ∀ k : ℕ, z ≠ -(finrank ℝ V : ℂ) - 2 * k) :
    meromorphicContinuation (-(finrank ℝ V : ℝ)) (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z) z =
      Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ :=
  meromorphicContinuation_integral_apply φ
    (analyticAt_Gammaℝ_mul_rieszDistribution φ (Gammaℝ_add_finrank_ne_zero hz))

private theorem meromorphicContinuation_integral_eventuallyEq (z : ℂ) :
    meromorphicContinuation (-(finrank ℝ V : ℝ)) (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z) =ᶠ[𝓝[≠] z]
      fun z ↦ Complex.Gammaℝ (z + finrank ℝ V) * rieszDistribution V z φ :=
  meromorphicContinuation_eventuallyEq (meromorphic_Gammaℝ_mul_rieszDistribution φ)
    (analyticOnNhd_Gammaℝ_mul_rieszDistribution φ)
    (fun _ hw ↦ (φ.integral_mul_norm_cpow_eq_Gammaℝ_mul hw).symm) z

/-- The meromorphic continuation of `z ↦ ∫ φ(x) ‖x‖ ^ z dx` agrees with the integral on the
half-plane `re z > -dim V`. -/
theorem _root_.SchwartzMap.meromorphicContinuation_integral_mul_norm_cpow_eq_integral
    (hz : -(finrank ℝ V : ℝ) < z.re) :
    meromorphicContinuation (-(finrank ℝ V : ℝ)) (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z) z =
      ∫ x, φ x * (‖x‖ : ℂ) ^ z := by
  rw [φ.integral_mul_norm_cpow_eq_Gammaℝ_mul hz]
  exact meromorphicContinuation_integral_apply φ
    (analyticOnNhd_Gammaℝ_mul_rieszDistribution φ z hz)

/-- The meromorphic continuation of `z ↦ ∫ φ(x) ‖x‖ ^ z dx` is analytic at every `z` that is not
one of the points `-n - 2k`, `n = dim V`, `k ∈ ℕ`. -/
theorem _root_.SchwartzMap.analyticAt_meromorphicContinuation_integral_mul_norm_cpow
    (hz : ∀ k : ℕ, z ≠ -(finrank ℝ V : ℂ) - 2 * k) :
    AnalyticAt ℂ (meromorphicContinuation (-(finrank ℝ V : ℝ))
      (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z)) z := by
  have h := analyticAt_Gammaℝ_mul_rieszDistribution φ (Gammaℝ_add_finrank_ne_zero hz)
  refine h.congr ?_
  filter_upwards [h.eventually_analyticAt] with w hw
  exact (meromorphicContinuation_integral_apply φ hw).symm

/-- The meromorphic continuation of `z ↦ ∫ φ(x) ‖x‖ ^ z dx` has at most simple poles. -/
theorem
    _root_.SchwartzMap.neg_one_le_meromorphicOrderAt_meromorphicContinuation_integral_mul_norm_cpow
    (z : ℂ) :
    -1 ≤ meromorphicOrderAt (meromorphicContinuation (-(finrank ℝ V : ℝ))
      (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z)) z := by
  by_cases hz : ∀ k : ℕ, z ≠ -(finrank ℝ V : ℂ) - 2 * k
  · exact le_trans (by decide)
      (φ.analyticAt_meromorphicContinuation_integral_mul_norm_cpow hz).meromorphicOrderAt_nonneg
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = -(finrank ℝ V : ℂ) - 2 * k := by simpa using hz
  have hu := φ.differentiable_rieszDistribution_apply.analyticAt (-(finrank ℝ V : ℂ) - 2 * k)
  rw [meromorphicOrderAt_congr (meromorphicContinuation_integral_eventuallyEq φ _), ← Pi.mul_def,
    meromorphicOrderAt_mul (meromorphic_Gammaℝ_add_finrank V _) hu.meromorphicAt,
    meromorphicOrderAt_Gammaℝ_add_finrank]
  exact le_add_of_nonneg_right hu.meromorphicOrderAt_nonneg

/-- **The residues of the integral of a radial power**. The residue at `z = -n - 2k`,
`n = dim V`, of the meromorphic continuation of `z ↦ ∫ φ(x) ‖x‖ ^ z dx` is
`2 π^{n/2} (4ᵏ k! Γ(n/2 + k))⁻¹ (Δᵏ φ)(0)`. For `n = 0` both sides are zero. -/
theorem _root_.SchwartzMap.residue_meromorphicContinuation_integral_mul_norm_cpow (k : ℕ) :
    Contour.residue (meromorphicContinuation (-(finrank ℝ V : ℝ))
        (fun z ↦ ∫ x, φ x * (‖x‖ : ℂ) ^ z)) (-(finrank ℝ V : ℂ) - 2 * k) =
      2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) /
        (4 ^ k * k.factorial * Complex.Gamma ((finrank ℝ V : ℂ) / 2 + k)) * (Δ^[k] φ) 0 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Contour.residue_congr_nhdsNE (meromorphicContinuation_integral_eventuallyEq φ _),
    Contour.residue_mul_of_neg_one_le (meromorphic_Gammaℝ_add_finrank V _)
      (meromorphicOrderAt_Gammaℝ_add_finrank V k).ge
      (φ.differentiable_rieszDistribution_apply.analyticAt _),
    Contour.residue_comp_add_const,
    show -(finrank ℝ V : ℂ) - 2 * k + finrank ℝ V = -(2 * k) by ring,
    Complex.residue_Gammaℝ_neg_two_mul_nat, rieszDistribution_neg_finrank_sub_two_mul, smul_apply,
    iterate_laplacian_apply_apply, delta_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  have h1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have h2 : (π : ℂ) ^ k * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 - k) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hπ, add_sub_cancel]
  rw [div_mul_div_comm, ← h2]
  congr 1
  · linear_combination 2 * (π : ℂ) ^ k * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 - k) * h1
  · ring

end Residue

end TauCeti
