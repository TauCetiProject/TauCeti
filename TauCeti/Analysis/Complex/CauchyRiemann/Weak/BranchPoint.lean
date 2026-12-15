/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.PowSubstitution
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

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Proposition
  2.5.1 and its proof (the simple curve underlying a closed pseudoholomorphic curve).
-/

public section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology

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

end TauCeti
