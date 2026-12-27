/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.PowSubstitution
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Puncture
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable

/-!
# Weak Cauchy–Riemann solutions across a branch point

Let `w : ℂ → V` read, after the substitution `y = x + zᵈ`, as a `C¹` map of `z`: `w (x + zᵈ) = U z`
on a disc `B(0, ρ')`. Such a `w` is continuous at the branch point `x`
(`TauCeti.continuousAt_of_forall_add_pow_eq`) and differentiable off it
(`TauCeti.differentiableAt_of_forall_add_pow_eq`), and its derivative has the singularity
`‖dw(y)‖ ≤ C ‖y - x‖ ^ (1 / d - 1)` of the branches through a power substitution
(`TauCeti.norm_fderiv_add_pow_eq_mul_rpow`), which is `Lᵖ` near `x` for the exponent
`p = 2 + 2 / d > 2` (`TauCeti.memLp_fderiv_ball_of_forall_add_pow_eq`). This file shows that a
weak solution of the nonlinear Cauchy–Riemann equation `∂ₛw + J(z, w) ∂ₜw = η(z, w)` on the
punctured disc `B(x, ρᵈ) \ {x}`, for `ρ < ρ'`, is then a weak solution on the whole disc
`B(x, ρᵈ)`, with the exponent `2 + 2 / d`
(`TauCeti.isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq`): the point `x` carries no part of the
weak derivative (`TauCeti.hasWeakFDerivOn_of_hasFDerivAt_off_countable`).

Since `p > 2`, interior elliptic regularity then makes `w` as regular as `J` and `η`
(`TauCeti.contDiffOn_ball_and_fderiv_apply_one_add_eq_of_isWeakCauchyRiemannOn`). This is how a
pseudoholomorphic curve `v` with `u = v ∘ π`, for a smooth curve `u` and a branched cover `π` of
local degree `d`, extends across a branch value of `π`: in a chart in which `π` reads as
`z ↦ zᵈ`, the coordinate expression of `v` is such a `w`. No energy bound is needed, unlike for
the removal of an arbitrary finite-energy puncture
(`TauCeti.SymplecticForm.exists_isWeakCauchyRiemannOn_update_of_finite_energy`).

## Main results

* `TauCeti.isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq`: a weak solution off the branch point
  is a weak solution across it, with the exponent `2 + 2 / d`.
* `TauCeti.contDiffAt_and_complexAntilinearPartL_add_eq_zero_of_add_pow`: for the linear equation
  `∂bar w + Z w = 0` with smooth `Z`, a `C¹` solution off the branch point is smooth at it and
  solves the equation there.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Proposition
  2.5.1 and its proof (the simple curve underlying a closed pseudoholomorphic curve).
-/

public section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL)
open scoped ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {w U : ℂ → V} {x : ℂ} {d : ℕ} {ρ ρ' : ℝ}

/-- **A weak solution off a branch point is a weak solution across it.** Let `d ≠ 0` and
`0 < ρ < ρ'`, and let `w (x + zᵈ) = U z` on the disc `B(0, ρ')`, for a map `U` of class `C¹` there.
If `w` solves `∂ₛw + J(z, w) ∂ₜw = η(z, w)` weakly on the punctured disc `B(x, ρᵈ) \ {x}`, for some
exponent, then it solves it weakly on the whole disc `B(x, ρᵈ)`, with the exponent `2 + 2 / d`. -/
theorem isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq [FiniteDimensional ℝ V] {q : ENNReal}
    (hd : d ≠ 0) (hρ : 0 < ρ) (hρρ' : ρ < ρ') (hU : ContDiffOn ℝ 1 U (ball 0 ρ'))
    (hw : ∀ z ∈ ball 0 ρ', w (x + z ^ d) = U z)
    (hcr : IsWeakCauchyRiemannOn q (ball x (ρ ^ d) \ {x}) J η w) :
    IsWeakCauchyRiemannOn (ENNReal.ofReal (2 + 2 / d)) (ball x (ρ ^ d)) J η w := by
  have hsub : ball x (ρ ^ d) ⊆ (fun z ↦ x + z ^ d) '' ball 0 ρ' := by
    rw [image_add_pow_ball hd x (hρ.trans hρρ').le]
    exact ball_subset_ball (pow_le_pow_left₀ hρ.le hρρ'.le d)
  have hderiv : ∀ y ∈ ball x (ρ ^ d) \ {x}, HasFDerivAt w (fderiv ℝ w y) y := fun y hy ↦
    (differentiableAt_of_forall_add_pow_eq hd isOpen_ball
      (fun z hz ↦ (hU.differentiableOn one_ne_zero z hz).differentiableAt
        (isOpen_ball.mem_nhds hz)) hw (hsub hy.1) hy.2).hasFDerivAt
  have hLp := memLp_fderiv_ball_of_forall_add_pow_eq hd hρ.le hρρ' hU hw ENNReal.ofReal_ne_top
    (by
      rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 + 2 / d)]
      exact two_add_two_div_mul_one_sub_inv_lt_two (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))
        le_rfl)
  have hcont : ContinuousOn w (ball x (ρ ^ d)) := by
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact (continuousAt_of_forall_add_pow_eq hd (hρ.trans hρρ') hw
        (hU.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (hρ.trans hρρ')))))
          |>.continuousWithinAt
    · exact (hderiv y ⟨hy, hyx⟩).continuousAt.continuousWithinAt
  -- The classical derivative is a weak derivative across `x`.
  have hweak : HasWeakFDerivOn volume ⟨ball x (ρ ^ d), isOpen_ball⟩ w (fderiv ℝ w) :=
    hasWeakFDerivOn_of_hasFDerivAt_off_countable (countable_singleton x) hcont
      (hLp.memLpLoc.locallyIntegrableOn
        (ENNReal.one_le_ofReal.2 (by linarith [show (0 : ℝ) ≤ 2 / d by positivity]))
        isOpen_ball.isLocallyClosed) hderiv
  -- Off `x`, it agrees almost everywhere with the weak derivative of the punctured solution.
  obtain ⟨-, -, D, hD, -, hae⟩ := isWeakCauchyRiemannOn_iff.1 hcr
  have hD' : D =ᵐ[volume.restrict (interior (ball x (ρ ^ d) \ {x}))] fderiv ℝ w :=
    hD.ae_eq (hweak.mono fun y hy ↦ (interior_subset hy).1)
  have hpunct : ∀ᵐ z ∂volume.restrict (interior (ball x (ρ ^ d) \ {x})),
      fderiv ℝ w z 1 + J z (w z) (fderiv ℝ w z I) = η z (w z) := by
    filter_upwards [hae, hD'] with z hz hDz
    rwa [← hDz]
  rw [(isOpen_ball.sdiff isClosed_singleton).interior_eq,
    ae_restrict_iff' (measurableSet_ball.diff (measurableSet_singleton x))] at hpunct
  refine (isWeakCauchyRiemannOn_iff_of_isOpen (Ω := ⟨ball x (ρ ^ d), isOpen_ball⟩)).2
    ⟨hcont, hcont.memLpLoc, fderiv ℝ w, hweak, hLp.memLpLoc, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (volume.ae_ne x),
    ae_restrict_of_ae hpunct] with z hz hzx hzw
  exact hzw ⟨hz, hzx⟩

/-! ### The linear equation -/

section Linear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- For a real linear map `L : ℂ → F` and an antilinear map `B`, the equation `L^{0,1} + B = 0` is
its value on the tangent vector `1`. With `L = dw` and `B = Z w` this turns `∂bar w + Z w = 0` into
the equation `∂ₛw + i ∂ₜw = -2 Z(w) 1`. -/
theorem _root_.ContinuousLinearMap.complexAntilinearPartL_add_eq_zero_iff {L B : ℂ →L[ℝ] F}
    (hB : B Complex.I = -(Complex.I • B 1)) :
    complexAntilinearPartL L + B = 0 ↔
      L 1 + ContinuousLinearMap.lsmul ℝ ℂ Complex.I (L Complex.I) = -((2 : ℝ) • B 1) := by
  have h₁ : (complexAntilinearPartL L + B) 1 = 0 ↔
      L 1 + ContinuousLinearMap.lsmul ℝ ℂ Complex.I (L Complex.I) = -((2 : ℝ) • B 1) := by
    rw [add_apply, ContinuousLinearMap.complexAntilinearPartL_apply_one,
      ← smul_eq_zero_iff_right (two_ne_zero (α := ℝ)), smul_add, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul, add_eq_zero_iff_eq_neg]
  rw [← h₁]
  refine ⟨fun h ↦ by rw [h, zero_apply], fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have hI : (complexAntilinearPartL L + B) Complex.I = 0 := by
    have := ContinuousLinearMap.complexAntilinearPartL_apply_I_smul L 1
    rw [smul_eq_mul, mul_one] at this
    rw [add_apply, this, hB, ← neg_add, ← smul_add, ← add_apply, h, smul_zero, neg_zero]
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
  rw [hv, map_add, map_smul, map_smul, h, hI, smul_zero, smul_zero, add_zero, zero_apply]

/-- **The linear Cauchy–Riemann equation across a branch point.** Let `w (z₀ + ζᵈ) = U ζ` for a `C¹`
map `U` near `0`, and let `w` be a `C¹` solution of `∂bar w + Z w = 0` on a punctured disc about
`z₀`, for a smooth zeroth-order term `Z` near `z₀`. Then `w` is a smooth solution near `z₀`. -/
theorem contDiffAt_and_complexAntilinearPartL_add_eq_zero_of_add_pow [FiniteDimensional ℝ F]
    {z₀ : ℂ} {d : ℕ} (hd : d ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {U w : ℂ → F}
    (hU : ContDiffOn ℝ 1 U (ball 0 ρ))
    (hw : ∀ ζ ∈ ball 0 ρ, w (z₀ + ζ ^ d) = U ζ) {Z : ℂ → F →L[ℝ] ℂ →L[ℝ] F} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Ω) (hZ : ContDiffOn ℝ ∞ Z Ω)
    (hZI : ∀ z ∈ Ω, ∀ v, Z z v Complex.I = -(Complex.I • Z z v 1))
    (hw₁ : ∀ ζ ∈ ball 0 ρ, ζ ≠ 0 → ContDiffAt ℝ 1 w (z₀ + ζ ^ d))
    (hcr : ∀ ζ ∈ ball 0 ρ, ζ ≠ 0 → complexAntilinearPartL (fderiv ℝ w (z₀ + ζ ^ d)) +
      Z (z₀ + ζ ^ d) (w (z₀ + ζ ^ d)) = 0) :
    ContDiffAt ℝ ∞ w z₀ ∧ complexAntilinearPartL (fderiv ℝ w z₀) + Z z₀ (w z₀) = 0 := by
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  -- Choose a radius `r` with `r ^ d ≤ ε`.
  set r := min (ρ / 2) (min 1 ε)
  have hr : 0 < r := lt_min (half_pos hρ) (lt_min one_pos hε)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hrε : r ^ d ≤ ε := (pow_le_of_le_one hr.le ((min_le_right _ _).trans (min_le_left _ _))
    hd).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbΩ : ball z₀ (r ^ d) ⊆ Ω := (ball_subset_ball hrε).trans hεΩ
  let J : ℂ → F → F →L[ℝ] F := fun _ _ ↦ ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let η : ℂ → F → F := fun z v ↦ -((2 : ℝ) • Z z v 1)
  -- Every point of the punctured disc is `z₀ + ζᵈ` for some `ζ ≠ 0`.
  have hsub : ∀ z ∈ ball z₀ (r ^ d) \ {z₀}, ∃ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 ∧ z₀ + ζ ^ d = z := by
    intro z hz
    have h := hz.1
    rw [← image_add_pow_ball hd z₀ hr.le] at h
    obtain ⟨ζ, hζ, rfl⟩ := h
    exact ⟨ζ, ball_subset_ball hrρ.le hζ, fun h0 ↦ hz.2 (by simp [h0, hd]), rfl⟩
  have hc : ContDiffOn ℝ 1 w (ball z₀ (r ^ d) \ {z₀}) := fun z hz ↦ by
    obtain ⟨ζ, hζ, h0, rfl⟩ := hsub z hz
    exact (hw₁ ζ hζ h0).contDiffWithinAt
  have heq : ∀ z ∈ ball z₀ (r ^ d) \ {z₀},
      fderiv ℝ w z 1 + J z (w z) (fderiv ℝ w z Complex.I) = η z (w z) := fun z hz ↦ by
    have hzΩ := hbΩ hz.1
    obtain ⟨ζ, hζ, h0, rfl⟩ := hsub z hz
    exact (ContinuousLinearMap.complexAntilinearPartL_add_eq_zero_iff (hZI _ hzΩ _)).1 (hcr ζ hζ h0)
  have hη : ContDiffOn ℝ ∞ (fun x : ℂ × F ↦ η x.1 x.2) (Ω ×ˢ univ) := by
    have h : ContDiffOn ℝ ∞ (fun x : ℂ × F ↦ Z x.1) (Ω ×ˢ univ) :=
      hZ.comp contDiffOn_fst fun x hx ↦ hx.1
    exact (((h.clm_apply contDiffOn_snd).clm_apply contDiffOn_const).const_smul (2 : ℝ)).neg
  have hweak := isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq hd hr hrρ hU hw
    (isWeakCauchyRiemannOn_of_contDiffOn (p := 2)
      (Ω := ⟨ball z₀ (r ^ d) \ {z₀}, isOpen_ball.sdiff isClosed_singleton⟩) hc heq)
  have hp : (2 : ENNReal) < ENNReal.ofReal (2 + 2 / d) := by
    have h : (0 : ℝ) < 2 / d := div_pos two_pos hd₀
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (add_pos two_pos h)]
    exact lt_add_of_pos_right 2 h
  have hrd : 0 < r ^ d := pow_pos hr d
  obtain ⟨hs, he⟩ := contDiffOn_ball_and_fderiv_apply_one_add_eq_of_isWeakCauchyRiemannOn
    (ℓ := ⊤) (J := J) (η := η) le_top hp hrd le_rfl (hΩ.prod isOpen_univ) contDiffOn_const hη
    (fun z hz ↦ ⟨hbΩ hz, mem_univ _⟩)
    (fun z _ v ↦ by simp [J, smul_smul]) hc heq hweak
  exact ⟨hs.contDiffAt (ball_mem_nhds _ hrd),
    (ContinuousLinearMap.complexAntilinearPartL_add_eq_zero_iff (hZI _ hz₀ _)).2
      (he z₀ (mem_ball_self hrd))⟩

end Linear

end TauCeti
