/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.Space
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.DeBranges.Boundary
import TauCeti.Analysis.Complex.IsolatedZero
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Cauchy
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# The reproducing kernel of a de Branges space

The reproducing kernel of the de Branges space `B(E)` of a Hermite–Biehler function `E` is
`K_w(z) = (E(z) conj (E(w)) - E#(z) conj (E#(w))) / (2πi (conj w - z))`,
where `E#(z) = conj (E (conj z))`.

For `w` in the upper half-plane this is the Cauchy formula in `H²(ℂ₊)` for `F / E`, together with
the vanishing of the Cauchy integral of `F# / E` at `conj w`. Hermitian symmetry gives the values
`K_w(z)` at all `w` for `z` in the upper half-plane, and both sides are entire in `z`.

## Main definitions and results

* `TauCeti.deBrangesKernel`: the kernel, with `TauCeti.deBrangesKernel_of_ne` its quotient formula.
* `TauCeti.DeBrangesSpace.toFun_kerFun_one`: it is the reproducing kernel of `B(E)`.
* `TauCeti.DeBrangesSpace.norm_kerFun_one_sq` and
  `TauCeti.DeBrangesSpace.isGreatest_norm_apply_sq`: the diagonal value `K_w(w)` is the square of
  the norm of evaluation at `w`.
* `TauCeti.deBrangesKernel_ofReal_self` and `TauCeti.IsHermiteBiehler.re_deBrangesKernel_self_pos`:
  the diagonal value `K_x(x)` at a real point `x`, and its positivity where `E(x) ≠ 0`.

## References

* L. de Branges, *Hilbert spaces of entire functions*, Prentice–Hall, 1968, §19.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, §2.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace Real Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {E : ℂ → ℂ}

/-- **The de Branges kernel**
`K_w(z) = (E(z) conj (E(w)) - E#(z) conj (E#(w))) / (2πi (conj w - z))`,
where `E#(z) = conj (E (conj z))`. The numerator vanishes at `z = conj w`, and the kernel is defined
as a divided difference, so that it is entire in `z`; the quotient formula for `z ≠ conj w` is
`TauCeti.deBrangesKernel_of_ne`. -/
def deBrangesKernel (E : ℂ → ℂ) (w z : ℂ) : ℂ :=
  -(2 * π * I)⁻¹ *
    dslope (fun ζ ↦ E ζ * conj (E w) - conj (E (conj ζ)) * E (conj w)) (conj w) z

/-- The defining formula of `TauCeti.deBrangesKernel`. -/
theorem deBrangesKernel_def (E : ℂ → ℂ) (w z : ℂ) :
    deBrangesKernel E w z = -(2 * π * I)⁻¹ *
      dslope (fun ζ ↦ E ζ * conj (E w) - conj (E (conj ζ)) * E (conj w)) (conj w) z := (rfl)

/-- The quotient formula for the de Branges kernel off its removable singularity. -/
theorem deBrangesKernel_of_ne {w z : ℂ} (h : z ≠ conj w) :
    deBrangesKernel E w z =
      (E z * conj (E w) - conj (E (conj z)) * E (conj w)) / (2 * π * I * (conj w - z)) := by
  have h1 : z - conj w ≠ 0 := sub_ne_zero.2 h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [deBrangesKernel, dslope_of_ne _ h, slope_def_field, conj_conj,
    mul_comm (E (conj w)) (conj (E w)), sub_self, sub_zero, ← neg_sub z (conj w)]
  field_simp

/-- The value of the de Branges kernel at its removable singularity `z = conj w`. -/
theorem deBrangesKernel_conj_self (hE : Differentiable ℂ E) (w : ℂ) :
    deBrangesKernel E w (conj w) =
      (conj (deriv E w) * E (conj w) - deriv E (conj w) * conj (E w)) / (2 * π * I) := by
  have h : HasDerivAt (fun ζ ↦ E ζ * conj (E w) - conj (E (conj ζ)) * E (conj w))
      (deriv E (conj w) * conj (E w) - conj (deriv E w) * E (conj w)) (conj w) :=
    ((hE (conj w)).hasDerivAt.mul_const _).sub
      (HasDerivAt.mul_const (by simpa [Function.comp_def] using (hE w).hasDerivAt.conj_conj) _)
  rw [deBrangesKernel_def, dslope_same, h.deriv]
  ring

/-- The diagonal of the de Branges kernel on the real line: `K(x, x) = -Im (E'(x) conj (E(x))) / π`.
-/
theorem deBrangesKernel_ofReal_self (hE : Differentiable ℂ E) (x : ℝ) :
    deBrangesKernel E x x = (-(deriv E x * conj (E x)).im / π : ℝ) := by
  have h := deBrangesKernel_conj_self hE x
  rw [conj_ofReal] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 := sub_conj (deriv E x * conj (E x))
  rw [map_mul, conj_conj] at h1
  rw [h]
  push_cast at h1 ⊢
  field_simp
  linear_combination -h1

/-- The de Branges kernel is Hermitian: `conj (K_z(w)) = K_w(z)`. -/
theorem deBrangesKernel_conj_symm (hE : Differentiable ℂ E) (w z : ℂ) :
    conj (deBrangesKernel E z w) = deBrangesKernel E w z := by
  by_cases h : z = conj w
  · subst h
    have h1 := deBrangesKernel_conj_self hE (conj w)
    rw [conj_conj] at h1
    rw [h1, deBrangesKernel_conj_self hE]
    simp only [map_div₀, map_sub, map_mul, conj_conj, conj_I, conj_ofReal, map_ofNat]
    ring
  · have h' : w ≠ conj z := fun hw ↦ h (by rw [hw, conj_conj])
    rw [deBrangesKernel_of_ne h, deBrangesKernel_of_ne h']
    simp only [map_div₀, map_sub, map_mul, conj_conj, conj_I, conj_ofReal, map_ofNat]
    congr 1 <;> ring

/-- The de Branges kernel is entire in its second argument. -/
theorem differentiable_deBrangesKernel (hE : Differentiable ℂ E) (w : ℂ) :
    Differentiable ℂ (deBrangesKernel E w) := by
  have h : Differentiable ℂ fun ζ ↦ E ζ * conj (E w) - conj (E (conj ζ)) * E (conj w) :=
    (hE.mul_const _).sub (Differentiable.mul_const
      (fun z ↦ differentiableAt_conj_conj_iff.2 (hE (conj z))) _)
  exact (differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2
    h.differentiableOn)).const_mul _

/-- The kernel in terms of the real and imaginary parts of `E`: if `E = A - i C` with `A# = A` and
`C# = C`, where `A#(z) = conj (A (conj z))`, then
`K_w(z) = (A(z) conj (C(w)) - C(z) conj (A(w))) / (π (conj w - z))` for `z ≠ conj w`. -/
theorem deBrangesKernel_eq_of_eq_sub_I_mul {A C : ℂ → ℂ} (hA : ∀ z, conj (A (conj z)) = A z)
    (hC : ∀ z, conj (C (conj z)) = C z) (hE : ∀ z, E z = A z - I * C z) {w z : ℂ}
    (h : z ≠ conj w) :
    deBrangesKernel E w z =
      (A z * conj (C w) - C z * conj (A w)) / (π * (conj w - z)) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : conj w - z ≠ 0 := sub_ne_zero.2 h.symm
  have hA' : A (conj w) = conj (A w) := by rw [← hA w, conj_conj]
  have hC' : C (conj w) = conj (C w) := by rw [← hC w, conj_conj]
  rw [deBrangesKernel_of_ne h, hE, hE, hE, hE, hA', hC']
  simp only [map_sub, map_mul, conj_I, hA, hC]
  rw [div_eq_div_iff (by simp [hπ0, h2]) (mul_ne_zero hπ0 h2)]
  ring

namespace IsHermiteBiehler

/-- In the upper half-plane, `|E(z) c - E#(z) d| ≤ (|c| + |d|) |E(z)|`. -/
private theorem norm_sub_div_le (hE : IsHermiteBiehler E) {z : ℂ} (hz : 0 < z.im) (c d : ℂ) :
    ‖(E z * c - conj (E (conj z)) * d) / E z‖ ≤ ‖c‖ + ‖d‖ := by
  have h0 := norm_pos_iff.2 (hE.ne_zero hz)
  rw [norm_div, div_le_iff₀ h0]
  calc ‖E z * c - conj (E (conj z)) * d‖ ≤ ‖E z‖ * ‖c‖ + ‖E (conj z)‖ * ‖d‖ := by
        simpa using norm_sub_le (E z * c) (conj (E (conj z)) * d)
    _ ≤ ‖E z‖ * ‖c‖ + ‖E z‖ * ‖d‖ := by gcongr; exact (hE.norm_lt hz).le
    _ = _ := by ring

/-- The quotient `K_w / E` is `O(1 / |z - conj w|)` in the upper half-plane. -/
private theorem norm_deBrangesKernel_div_mul_sub_le (hE : IsHermiteBiehler E) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im) :
    ‖deBrangesKernel E w z / E z * (z - conj w)‖ ≤ (‖E w‖ + ‖E (conj w)‖) / (2 * π) := by
  have hπ : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hne : z ≠ conj w := fun h ↦ by
    rw [h, conj_im] at hz
    linarith
  have hne' : conj w - z ≠ 0 := sub_ne_zero.2 hne.symm
  have : deBrangesKernel E w z / E z * (z - conj w) =
      -((E z * conj (E w) - conj (E (conj z)) * E (conj w)) / E z / (2 * π * I)) := by
    rw [deBrangesKernel_of_ne hne]
    have := hE.ne_zero hz
    field_simp
    ring
  rw [this, norm_neg, norm_div, hπ]
  gcongr
  simpa using hE.norm_sub_div_le hz (conj (E w)) (E (conj w))

/-- The reflected quotient `K_w# / E` is `O(1 / |z - conj w|)` in the upper half-plane, away from
the removable singularity at `z = w`. -/
private theorem norm_conj_deBrangesKernel_conj_div_mul_sub_le (hE : IsHermiteBiehler E) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im) (hzw : w.im / 2 < ‖z - w‖) :
    ‖conj (deBrangesKernel E w (conj z)) / E z * (z - conj w)‖ ≤
      5 * ((‖E w‖ + ‖E (conj w)‖) / (2 * π)) := by
  have hπ : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hzw0 : z - w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hne : conj z ≠ conj w := fun h ↦ hzw0 (sub_eq_zero.2 (star_injective h))
  have : conj (deBrangesKernel E w (conj z)) / E z * (z - conj w) =
      -((E z * conj (E (conj w)) - conj (E (conj z)) * E w) / E z / (2 * π * I) *
        ((z - conj w) / (z - w))) := by
    have := hE.ne_zero hz
    rw [deBrangesKernel_of_ne hne]
    simp only [map_div₀, map_sub, map_mul, conj_conj, conj_I, conj_ofReal, map_ofNat]
    rw [← neg_sub z w]
    field_simp
    ring
  rw [this, norm_neg, norm_mul, norm_div _ (2 * π * I : ℂ), hπ, mul_comm (5 : ℝ)]
  gcongr
  · have h := hE.norm_sub_div_le hz (conj (E (conj w))) (E w)
    rwa [RCLike.norm_conj, add_comm] at h
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hzw0)]
    have h2 : ‖w - conj w‖ = 2 * w.im := by
      rw [sub_conj]
      simp [abs_of_pos hw]
    calc ‖z - conj w‖ ≤ ‖z - w‖ + ‖w - conj w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 5 * ‖z - w‖ := by rw [h2]; linarith

/-- For `w` in the upper half-plane, the kernel function `K_w` is a de Branges function. -/
private theorem memDeBranges_deBrangesKernel_of_im_pos (hE : IsHermiteBiehler E) {w : ℂ}
    (hw : 0 < w.im) :
    MemDeBranges E (deBrangesKernel E w) := by
  have hd := differentiable_deBrangesKernel hE.differentiable w
  have hE0 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) : E z ≠ 0 := hE.ne_zero hz
  have ha : (conj w).im < 0 := by simpa using hw
  have hd2 : DifferentiableOn ℂ (fun z ↦ conj (deBrangesKernel E w (conj z)) / E z)
      upperHalfPlaneSet := DifferentiableOn.div (fun z _ ↦ (differentiableAt_conj_conj_iff.2
        (hd (conj z))).differentiableWithinAt) hE.differentiable.differentiableOn hE0
  refine memDeBranges_iff.2 ⟨hd, .of_norm_mul_sub_le ha (hd.differentiableOn.div
    hE.differentiable.differentiableOn hE0) fun z hz ↦
      hE.norm_deBrangesKernel_div_mul_sub_le hw hz, ?_⟩
  -- The singularity at `w` is removable: near `w` use compactness, elsewhere the formula.
  have hK : closedBall w (w.im / 2) ⊆ upperHalfPlaneSet := fun z hz ↦ by
    have h1 := (abs_im_le_norm (z - w)).trans (mem_closedBall_iff_norm.1 hz)
    rw [sub_im] at h1
    have : 0 < z.im := by linarith [neg_abs_le (z.im - w.im)]
    exact this
  obtain ⟨D, hD⟩ := (isCompact_closedBall w (w.im / 2)).exists_bound_of_continuousOn
    ((hd2.mono hK).mul (differentiableOn_id.sub_const (conj w))).continuousOn
  refine .of_norm_mul_sub_le ha hd2
    (C := max D (5 * ((‖E w‖ + ‖E (conj w)‖) / (2 * π)))) fun z hz ↦ ?_
  by_cases hzK : z ∈ closedBall w (w.im / 2)
  · exact (hD z hzK).trans (le_max_left _ _)
  · rw [mem_closedBall_iff_norm, not_le] at hzK
    exact (hE.norm_conj_deBrangesKernel_conj_div_mul_sub_le hw hz hzK).trans (le_max_right _ _)

end IsHermiteBiehler

namespace DeBrangesSpace

variable [hE : Fact (IsHermiteBiehler E)]

/-- **The reproducing property at upper half-plane points**, from the Cauchy formula in `H²(ℂ₊)`. -/
private theorem inner_of_deBrangesKernel {w : ℂ} (hw : 0 < w.im) (F : DeBrangesSpace E) :
    ⟪of _ (hE.out.memDeBranges_deBrangesKernel_of_im_pos hw), F⟫_ℂ = toFun F w := by
  have hF := memDeBranges_toFun F
  have hEd := hE.out.differentiable
  have hE0 := hE.out.ne_zero_fun
  have hw' : w.im ≠ 0 := hw.ne'
  have hk := memLp_inv_ofReal_sub hw'
  have h1 := hF.memUpperHalfPlaneHardy_div.eq_integral_div_ofReal_sub (hF.ae_tendsto_div hEd) hw
  have h2 := hF.conj.memUpperHalfPlaneHardy_div.integral_div_ofReal_sub_conj_eq_zero
    (hF.conj.ae_tendsto_div hEd) hw
  have h3 : ∫ x : ℝ, conj (conj (toFun F x) / E x) / ((x : ℂ) - w) = 0 := by
    simpa [← integral_conj] using congrArg conj h2
  have hi1 : Integrable fun x : ℝ ↦ toFun F x / E x / ((x : ℂ) - w) := by
    simpa only [div_eq_mul_inv, Pi.mul_def] using (hF.memLp_div_ofReal hEd).integrable_mul hk
  have hi2 : Integrable fun x : ℝ ↦ conj (conj (toFun F x) / E x) / ((x : ℂ) - w) := by
    have h := (hF.conj.memLp_div_ofReal hEd).star
    exact (h.integrable_mul hk).congr (.of_forall fun x ↦ by simp [div_eq_mul_inv])
  calc ⟪of _ (hE.out.memDeBranges_deBrangesKernel_of_im_pos hw), F⟫_ℂ
      = ∫ x : ℝ, (2 * π * I)⁻¹ * (E w * (toFun F x / E x / ((x : ℂ) - w)) -
          conj (E (conj w)) * (conj (conj (toFun F x) / E x) / ((x : ℂ) - w))) := by
        rw [inner_eq]
        refine integral_congr_ae ?_
        filter_upwards [hEd.ae_ofReal_ne_zero hE0] with x hx
        have hxw : (x : ℂ) - w ≠ 0 := fun h ↦ hw' (by simpa using congrArg im h)
        have hxc : (x : ℂ) ≠ conj w := fun h ↦ hw' (by simpa using congrArg im h)
        have hcx : conj (E x) ≠ 0 := by simpa using hx
        have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        rw [toFun_of, deBrangesKernel_of_ne hxc]
        simp only [map_div₀, map_sub, map_mul, conj_conj, conj_I, conj_ofReal, map_ofNat]
        rw [← neg_sub (x : ℂ) w]
        field_simp
    _ = (2 * π * I)⁻¹ * (E w * (∫ x : ℝ, toFun F x / E x / ((x : ℂ) - w)) -
          conj (E (conj w)) * ∫ x : ℝ, conj (conj (toFun F x) / E x) / ((x : ℂ) - w)) := by
        simp only [integral_const_mul, integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    _ = E w * ((2 * π * I)⁻¹ * ∫ x : ℝ, toFun F x / E x / ((x : ℂ) - w)) := by
        rw [h3]
        ring
    _ = toFun F w := by rw [← h1, mul_div_cancel₀ _ (hE.out.ne_zero hw)]

/-- **The reproducing kernel of a de Branges space**: for every `w : ℂ`, the kernel vector at `w` is
the function `K_w(z) = (E(z) conj (E(w)) - E#(z) conj (E#(w))) / (2πi (conj w - z))`. -/
@[simp]
theorem toFun_kerFun_one (w : ℂ) :
    toFun (RKHS.kerFun (DeBrangesSpace E) w 1) = deBrangesKernel E w := by
  have hup {z : ℂ} (hz : 0 < z.im) :
      RKHS.kerFun (DeBrangesSpace E) z 1 =
        of _ (hE.out.memDeBranges_deBrangesKernel_of_im_pos hz) :=
    ext_inner_right ℂ fun F ↦ by
      rw [RKHS.kerFun_one_inner, coe_eq_toFun, inner_of_deBrangesKernel hz]
  -- Hermitian symmetry gives the formula in the upper half-plane, hence everywhere.
  have hsymm {z : ℂ} (hz : 0 < z.im) :
      toFun (RKHS.kerFun (DeBrangesSpace E) w 1) z = deBrangesKernel E w z := by
    rw [← coe_eq_toFun, ← RKHS.kerFun_one_inner, ← inner_conj_symm, RKHS.kerFun_one_inner,
      coe_eq_toFun, hup hz, toFun_of,
      deBrangesKernel_conj_symm hE.out.differentiable]
  exact (Complex.analyticOnNhd_univ_iff_differentiable.2
    (memDeBranges_toFun _).differentiable).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.2
      (differentiable_deBrangesKernel hE.out.differentiable w)) (z₀ := I)
    (eventually_of_mem (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp))
      fun z hz ↦ hsymm hz)

/-- The reproducing kernel of `B(E)`, in Mathlib's operator-valued form, is `K(z, w) = K_w(z)`. -/
@[simp]
theorem kernel_apply_one (z w : ℂ) :
    RKHS.kernel (DeBrangesSpace E) z w 1 = deBrangesKernel E w z := by
  rw [← RKHS.kerFun_apply, coe_eq_toFun, toFun_kerFun_one]

/-- `‖K_w‖² = K_w(w)`: the square of the norm of evaluation at `w` is the diagonal value. -/
theorem norm_kerFun_one_sq (w : ℂ) :
    ((‖RKHS.kerFun (DeBrangesSpace E) w 1‖ ^ 2 : ℝ) : ℂ) = deBrangesKernel E w w := by
  rw [← kernel_apply_one, RKHS.kernel_self_one_eq_norm_sq, ofReal_pow,
    RCLike.ofReal_eq_complex_ofReal]

/-- **The extremal property of the kernel**: `K_w(w)` is the maximum of `|F(w)|²` over the unit ball
of `B(E)`. -/
theorem isGreatest_norm_apply_sq (w : ℂ) :
    IsGreatest {r | ∃ F : DeBrangesSpace E, ‖F‖ ≤ 1 ∧ ‖toFun F w‖ ^ 2 = r}
      (deBrangesKernel E w w).re := by
  simpa only [kernel_apply_one, coe_eq_toFun, RCLike.re_eq_complex_re] using
    RKHS.isGreatest_norm_apply_sq (𝕜 := ℂ) (H := DeBrangesSpace E) w

end DeBrangesSpace

/-- For every `w : ℂ`, the kernel function `K_w` is a de Branges function. -/
theorem IsHermiteBiehler.memDeBranges_deBrangesKernel (hE : IsHermiteBiehler E) (w : ℂ) :
    MemDeBranges E (deBrangesKernel E w) := by
  have : Fact (IsHermiteBiehler E) := ⟨hE⟩
  rw [← DeBrangesSpace.toFun_kerFun_one]
  exact DeBrangesSpace.memDeBranges_toFun _

/-- The diagonal value `K(x, x)` of the de Branges kernel is positive at a real point where `E`
does not vanish. -/
theorem IsHermiteBiehler.re_deBrangesKernel_self_pos {x : ℝ} (hE : IsHermiteBiehler E)
    (hx : E x ≠ 0) : 0 < (deBrangesKernel E x x).re := by
  have : Fact (IsHermiteBiehler E) := ⟨hE⟩
  -- The kernel function at `i` does not vanish at `x`.
  have hne : (x : ℂ) ≠ conj I := fun h ↦ by simpa using congrArg im h
  have hK : deBrangesKernel E I x ≠ 0 := by
    rw [deBrangesKernel_of_ne hne]
    refine div_ne_zero (fun h ↦ ?_) (mul_ne_zero two_pi_I_ne_zero (sub_ne_zero.2 hne.symm))
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [conj_ofReal, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
      mul_right_inj' (norm_ne_zero_iff.2 hx)] at h1
    exact (hE.norm_lt (z := I) (by simp)).ne' h1
  have hk : RKHS.kerFun (DeBrangesSpace E) (x : ℂ) 1 ≠ 0 := fun h ↦ by
    have h1 := DeBrangesSpace.toFun_kerFun_one (E := E) (x : ℂ)
    rw [h] at h1
    have h2 : deBrangesKernel E x I = 0 := by simpa using (congrFun h1 I).symm
    exact hK (by rw [← deBrangesKernel_conj_symm hE.differentiable, h2, map_zero])
  rw [← DeBrangesSpace.norm_kerFun_one_sq, ofReal_re]
  exact pow_pos (norm_pos_iff.2 hk) 2

end TauCeti
