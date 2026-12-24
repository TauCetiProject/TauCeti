/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# Hamiltonian perturbation data on the pair of pants

The pair-of-pants product of Hamiltonian Floer theory counts solutions of the perturbed
Cauchy–Riemann equation `(du - X_K)^{0,1} = 0` on the thrice-punctured sphere
`S = ℂ ∖ {0, 1}`, with positive (input) cylindrical ends at `0` and `1` and a negative (output)
cylindrical end at `∞`. The perturbation is a one-form `K` on `S` with values in smooth functions
on the target manifold `M`, which must equal `H_q(t) dt` in the end coordinates `(s, t)` of each
end `q` far out on the end, where `H_q` is the period-one Hamiltonian attached to that end.

This file constructs such a perturbation from any three smooth period-one Hamiltonians,
`TauCeti.Floer.pairOfPantsPerturbation`: on the end `q` it is `β(±s) H_q(t) dt` for a smooth
cutoff `β` vanishing for `±s ≤ 1` and equal to `1` for `±s ≥ 2`, and it vanishes off the three
ends. Its value at `w` is a real covector on `ℂ`, so the `ds` and `dt` components of its pullback
along an end lift `φ` are its values on `φ'(z)` and `φ'(z) i`. The results are:

* `TauCeti.Floer.contMDiffAt_pairOfPantsPerturbation`: the perturbation is smooth on `S × M`.
* `TauCeti.Floer.contMDiffAt_pairOfPantsPerturbation_family`: for Hamiltonians depending smoothly
  on parameters in a manifold, the perturbation is smooth jointly in the parameters.
* `TauCeti.Floer.pairOfPantsPerturbation_add`, `TauCeti.Floer.pairOfPantsPerturbation_smul`: the
  perturbation is linear in the end Hamiltonians.
* `TauCeti.Floer.pairOfPantsPerturbation_add_const`: adding functions `c_q` of time to the end
  Hamiltonians adds the perturbation of the target-independent Hamiltonians `c_q`, which does
  not depend on the target point (`TauCeti.Floer.pairOfPantsPerturbation_const_target`).
* `TauCeti.Floer.contDiffAt_pairOfPantsPerturbation_prod`: for a vector space target and `Cⁿ`
  Hamiltonians, the perturbation is `Cⁿ` jointly in the domain and target points.
* `TauCeti.Floer.pairOfPantsPerturbation_cylindricalEndLift_of_pos`: on the part `±s > 0` of the
  end `q` its pullback is the continuation datum `β(±s - 1) H_q(t) dt`.
* `TauCeti.Floer.pairOfPantsPerturbation_cylindricalEndLift`: on the part `±s ≥ 2` of the end `q`
  its pullback is `H_q(t) dt`, that is `K_s = 0` and `K_t = H_q(t)`.
* `TauCeti.Floer.pairOfPantsPerturbation_eq_smul_endAngularForm`: on the part `±s ≥ 2` of the
  end `q` the perturbation itself is `H_q(t) dt_q`, in terms of the angular form of the end.
* `TauCeti.Floer.pairOfPantsEndComponent H q v`: the component of the pullback along the tangent
  vector `v` of the cylinder, in the end coordinates of the end `q`, so that `K_s` and `K_t` are
  its components along `v = 1` and `v = i`; `TauCeti.Floer.pairOfPantsEndComponent_of_pos`
  computes them on the part `±s > 0` of the end, and
  `TauCeti.Floer.pairOfPantsEndComponent_I_of_two_le` gives `K_t = H_q(t)` where `±s ≥ 2`.
* `TauCeti.Floer.exists_cylindricalEndLift_of_pairOfPantsPerturbation_ne_zero`: it is supported
  in the parts `±s > 1` of the three ends, so it vanishes off the ends;
  `TauCeti.Floer.pairOfPantsPerturbation_eq_zero_of_forall_le` states this in end coordinates.
* `TauCeti.Floer.forall_update_zero`: switching off the Hamiltonian of one end, by replacing it
  with `0`, keeps every property shared by the end Hamiltonians and `0`, such as periodicity and
  smoothness.

The angular coordinate `t` of an end is defined only modulo `1`, which is why the Hamiltonians are
required to have period one: smoothness across the ray where the angular coordinate jumps is
`TauCeti.ThricePuncturedSphere.Puncture.contMDiffAt_comp_im_endCoord`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on perturbation data for the pair-of-pants product.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), on
  perturbation one-forms on punctured surfaces that agree with `H dt` on the ends.
-/

public noncomputable section

open Set Real Manifold Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {M : Type*}

/-- The Hamiltonian perturbation one-form on the pair of pants given by period-one Hamiltonians
`H q` on its three ends. At `w ∈ ℂ` and `x ∈ M` it is the covector
`∑ q, β(±s_q(w)) H_q(t_q(w), x) dt_q`, where `(s_q, t_q)` are the coordinates of the end `q`,
the sign is that of the end, and `β` is the smooth transition from `0` on `(-∞, 1]` to `1` on
`[2, ∞)`. -/
def pairOfPantsPerturbation (H : Puncture → ℝ → M → ℝ) (w : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  ∑ q, (smoothTransition (q.endSign * (q.endCoord w).re - 1) * H q (q.endCoord w).im x) •
    q.endAngularForm w

/-- The defining equation of the perturbation: the cutoff-weighted sum over the three ends of
`H_q(t_q(w), x) dt_q`. -/
theorem pairOfPantsPerturbation_def (H : Puncture → ℝ → M → ℝ) (w : ℂ) (x : M) :
    pairOfPantsPerturbation H w x =
      ∑ q, (smoothTransition (q.endSign * (q.endCoord w).re - 1) * H q (q.endCoord w).im x) •
        q.endAngularForm w := by
  rw [pairOfPantsPerturbation]

/-- The pair-of-pants perturbation is additive in the end Hamiltonians. -/
theorem pairOfPantsPerturbation_add (H G : Puncture → ℝ → M → ℝ) :
    pairOfPantsPerturbation (H + G) = pairOfPantsPerturbation H + pairOfPantsPerturbation G := by
  funext w x
  simp only [pairOfPantsPerturbation_def, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

/-- **Normalizing the end Hamiltonians.** Adding functions `c_q` of time to the end Hamiltonians
adds the pair-of-pants perturbation of the target-independent Hamiltonians `c_q`. -/
theorem pairOfPantsPerturbation_add_const (H : Puncture → ℝ → M → ℝ) (c : Puncture → ℝ → ℝ)
    (w : ℂ) (x : M) :
    pairOfPantsPerturbation (fun q t y ↦ H q t y + c q t) w x =
      pairOfPantsPerturbation H w x + pairOfPantsPerturbation (fun q t (_ : M) ↦ c q t) w x := by
  simp only [pairOfPantsPerturbation_def, mul_add, add_smul, Finset.sum_add_distrib]

/-- The pair-of-pants perturbation of target-independent Hamiltonians does not depend on the
target point. -/
theorem pairOfPantsPerturbation_const_target (c : Puncture → ℝ → ℝ) (w : ℂ) (x y : M) :
    pairOfPantsPerturbation (fun q t (_ : M) ↦ c q t) w x =
      pairOfPantsPerturbation (fun q t (_ : M) ↦ c q t) w y := by
  simp only [pairOfPantsPerturbation_def]

/-- The pair-of-pants perturbation is homogeneous in the end Hamiltonians. -/
theorem pairOfPantsPerturbation_smul (c : ℝ) (H : Puncture → ℝ → M → ℝ) :
    pairOfPantsPerturbation (c • H) = c • pairOfPantsPerturbation H := by
  funext w x
  simp only [pairOfPantsPerturbation_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
    mul_left_comm c]

variable {H : Puncture → ℝ → M → ℝ}

/-- Where the cutoff of the end `q` is nonzero, the point lies on the part `±s > 1` of that end,
and in particular it is not the center of the end. -/
theorem one_lt_endSign_mul_re_endCoord {q : Puncture} {w : ℂ}
    (h : smoothTransition (q.endSign * (q.endCoord w).re - 1) ≠ 0) :
    1 < q.endSign * (q.endCoord w).re ∧ w ≠ q.endCenter := by
  have h₁ : 1 < q.endSign * (q.endCoord w).re := by
    by_contra! h'
    exact h (smoothTransition.zero_of_nonpos (by linarith))
  refine ⟨h₁, fun hw => ?_⟩
  rw [hw, re_endCoord] at h₁
  norm_num at h₁

/-- The perturbation is supported in the parts `±s > 1` of the three ends. -/
theorem exists_cylindricalEndLift_of_pairOfPantsPerturbation_ne_zero {w : ℂ} {x : M}
    (h : pairOfPantsPerturbation H w x ≠ 0) :
    ∃ (q : Puncture) (z : ℂ), 1 < q.endSign * z.re ∧ q.cylindricalEndLift z = w := by
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc : smoothTransition (q.endSign * (q.endCoord w).re - 1) ≠ 0 :=
    fun hc => hq (by simp [hc])
  obtain ⟨h₁, hw⟩ := one_lt_endSign_mul_re_endCoord hc
  exact ⟨q, q.endCoord w, h₁, q.cylindricalEndLift_endCoord hw⟩

/-- The perturbation vanishes at every point where the signed longitudinal coordinate of every
end is at most `1`. -/
theorem pairOfPantsPerturbation_eq_zero_of_forall_le {w : ℂ}
    (h : ∀ q : Puncture, q.endSign * (q.endCoord w).re ≤ 1) (x : M) :
    pairOfPantsPerturbation H w x = 0 := by
  rw [pairOfPantsPerturbation_def]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [smoothTransition.zero_of_nonpos (by linarith [h q]), zero_mul, zero_smul]

/-- The pair-of-pants datum of a single end is the summand of that end. -/
theorem pairOfPantsPerturbation_single (q : Puncture) (G : ℝ → M → ℝ) (w : ℂ) (x : M) :
    pairOfPantsPerturbation (Pi.single q G) w x =
      (smoothTransition (q.endSign * (q.endCoord w).re - 1) * G (q.endCoord w).im x) •
        q.endAngularForm w := by
  rw [pairOfPantsPerturbation_def, Fintype.sum_eq_single q fun r hr => by
    simp [Pi.single_eq_of_ne hr], Pi.single_eq_same]

/-- Replacing the Hamiltonian `H_p` of one end by `0` keeps every property `P` shared by the end
Hamiltonians `H q` and by `0`, such as periodicity and smoothness. -/
theorem forall_update_zero {P : (ℝ → M → ℝ) → Prop} (h₀ : P 0) (hH : ∀ q, P (H q))
    (p q : Puncture) : P (Function.update H p 0 q) :=
  (Function.forall_update_iff H fun _ => P).2 ⟨h₀, fun q _ => hH q⟩ q

/-- The perturbation vanishes at the center of every end. The centers are the punctures `0` and
`1`, where every signed longitudinal coordinate is at most `0`. -/
theorem pairOfPantsPerturbation_endCenter (q : Puncture) (x : M) :
    pairOfPantsPerturbation H q.endCenter x = 0 := by
  refine pairOfPantsPerturbation_eq_zero_of_forall_le (fun r => ?_) x
  have h : 0 ≤ Real.log 2 / (2 * π) := by have := Real.log_nonneg one_le_two; positivity
  cases q <;> cases r <;> simp [re_endCoord, neg_div] <;> linarith

/-- On the part `±s > 0` of the end `q`, the cutoff of every other end `r` vanishes, since the
parts `±s > 0` of distinct ends are disjoint. -/
@[simp]
theorem smoothTransition_endCoord_cylindricalEndLift_eq_zero {q r : Puncture} (hrq : r ≠ q)
    {z : ℂ} (hz : 0 < q.endSign * z.re) :
    smoothTransition (r.endSign * (r.endCoord (q.cylindricalEndLift z)).re - 1) = 0 := by
  by_contra hc
  obtain ⟨h₁, hw⟩ := one_lt_endSign_mul_re_endCoord hc
  exact cylindricalEndLift_ne_cylindricalEndLift (z := z) (z' := r.endCoord _) hrq.symm
    hz (by linarith) (r.cylindricalEndLift_endCoord hw).symm

/-- **The perturbation on an end.** On the part `±s > 0` of the end `q`, the pullback of the
perturbation along the end lift `φ` is the continuation datum `β(±s - 1) H_q(t) dt`: it sends a
tangent vector `v` of the cylinder to `Im v · β(±s - 1) H_q(t)`. -/
theorem pairOfPantsPerturbation_cylindricalEndLift_of_pos {q : Puncture}
    (hH : Function.Periodic (H q) 1) {z : ℂ} (hz : 0 < q.endSign * z.re) (x : M) (v : ℂ) :
    pairOfPantsPerturbation H (q.cylindricalEndLift z) x (deriv q.cylindricalEndLift z * v) =
      v.im * (smoothTransition (q.endSign * z.re - 1) * H q z.im x) := by
  rw [pairOfPantsPerturbation, Finset.sum_eq_single q]
  · rw [smul_apply, endAngularForm_cylindricalEndLift, re_endCoord_cylindricalEndLift,
      apply_im_endCoord_cylindricalEndLift hH, smul_eq_mul, mul_comm]
  · intro r _ hr
    simp [smoothTransition_endCoord_cylindricalEndLift_eq_zero hr hz]
  · simp

/-- **The perturbation is `H_q(t) dt` far out on each end.** On the part `±s ≥ 2` of the end `q`,
the pullback of the perturbation along the end lift `φ` sends a tangent vector `v` of the
cylinder to `Im v · H_q(t)`: its `ds` component (`v = 1`) vanishes and its `dt` component
(`v = i`) is `H_q(t)`. -/
theorem pairOfPantsPerturbation_cylindricalEndLift {q : Puncture}
    (hH : Function.Periodic (H q) 1) {z : ℂ} (hz : 2 ≤ q.endSign * z.re) (x : M) (v : ℂ) :
    pairOfPantsPerturbation H (q.cylindricalEndLift z) x (deriv q.cylindricalEndLift z * v) =
      v.im * H q z.im x := by
  rw [pairOfPantsPerturbation_cylindricalEndLift_of_pos hH (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- **The perturbation is `H_r(t_r) dt_r` far out on each end.** At a point `w` of the part
`±s ≥ 2` of the end `r`, the perturbation is the angular form of `r` scaled by the Hamiltonian
`H_r` at the angular coordinate of `w`. -/
theorem pairOfPantsPerturbation_eq_smul_endAngularForm {r : Puncture} {w : ℂ}
    (hw : 2 ≤ r.endSign * (r.endCoord w).re) (x : M) :
    pairOfPantsPerturbation H w x = H r (r.endCoord w).im x • r.endAngularForm w := by
  rw [pairOfPantsPerturbation_def, Finset.sum_eq_single r,
    smoothTransition.one_of_one_le (by linarith), one_mul]
  · -- The cutoffs of the other ends vanish, since distinct ends are disjoint.
    intro s _ hs
    have hc : smoothTransition (s.endSign * (s.endCoord w).re - 1) = 0 := by
      by_contra hc
      obtain ⟨h₁, hs'⟩ := one_lt_endSign_mul_re_endCoord hc
      have hr : w ≠ r.endCenter :=
        r.ne_endCenter_of_endSign_mul_re_endCoord_pos (two_pos.trans_le hw)
      exact cylindricalEndLift_ne_cylindricalEndLift hs.symm (by linarith) (by linarith)
        ((r.cylindricalEndLift_endCoord hr).trans (s.cylindricalEndLift_endCoord hs').symm)
    simp [hc]
  · simp

variable {q : Puncture}

/-- The component of the pair-of-pants perturbation along the tangent vector `v` of the cylinder,
in the end coordinates `z = (s, t)` of the end `q`: the pullback of the perturbation along the end
lift `φ`, evaluated at the point `s + i t` on `v`. The components `K_s` and `K_t` of the pulled-back
datum `K_s ds + K_t dt` are those along `v = 1` and `v = i`. -/
def pairOfPantsEndComponent (H : Puncture → ℝ → M → ℝ) (q : Puncture) (v : ℂ) (z : ℝ × ℝ)
    (x : M) : ℝ :=
  pairOfPantsPerturbation H (q.cylindricalEndLift ⟨z.1, z.2⟩) x
    (deriv q.cylindricalEndLift ⟨z.1, z.2⟩ * v)

theorem pairOfPantsEndComponent_def (H : Puncture → ℝ → M → ℝ) (q : Puncture) (v : ℂ)
    (z : ℝ × ℝ) (x : M) :
    pairOfPantsEndComponent H q v z x =
      pairOfPantsPerturbation H (q.cylindricalEndLift ⟨z.1, z.2⟩) x
        (deriv q.cylindricalEndLift ⟨z.1, z.2⟩ * v) :=
  (rfl)

/-- On the part `±s > 0` of the end `q`, the component of the perturbation along `v` is
`Im v · β(±s - 1) H_q(t)`. -/
theorem pairOfPantsEndComponent_of_pos (hH : Function.Periodic (H q) 1) {z : ℝ × ℝ}
    (hz : 0 < q.endSign * z.1) (v : ℂ) (x : M) :
    pairOfPantsEndComponent H q v z x =
      v.im * (smoothTransition (q.endSign * z.1 - 1) * H q z.2 x) :=
  pairOfPantsPerturbation_cylindricalEndLift_of_pos hH hz x v

/-- On the part `±s > 0` of the end `q`, the `ds` component of the perturbation vanishes. -/
theorem pairOfPantsEndComponent_one_of_pos {z : ℝ × ℝ}
    (hz : 0 < q.endSign * z.1) (x : M) : pairOfPantsEndComponent H q 1 z x = 0 := by
  rw [pairOfPantsEndComponent_def, pairOfPantsPerturbation, Finset.sum_eq_single q]
  · rw [smul_apply, endAngularForm_cylindricalEndLift]
    simp
  · intro r _ hr
    simp [smoothTransition_endCoord_cylindricalEndLift_eq_zero (z := ⟨z.1, z.2⟩) hr hz]
  · simp

/-- On the part `±s > 0` of the end `q`, the `dt` component of the perturbation is
`β(±s - 1) H_q(t)`. -/
theorem pairOfPantsEndComponent_I_of_pos (hH : Function.Periodic (H q) 1) {z : ℝ × ℝ}
    (hz : 0 < q.endSign * z.1) (x : M) :
    pairOfPantsEndComponent H q Complex.I z x =
      smoothTransition (q.endSign * z.1 - 1) * H q z.2 x := by
  simp [pairOfPantsEndComponent_of_pos hH hz]

/-- On the part `±s ≥ 2` of the end `q`, where the cutoff is `1`, the `dt` component of the
perturbation is `H_q(t)`. -/
theorem pairOfPantsEndComponent_I_of_two_le (hH : Function.Periodic (H q) 1) {z : ℝ × ℝ}
    (hz : 2 ≤ q.endSign * z.1) : pairOfPantsEndComponent H q Complex.I z = H q z.2 := by
  funext x
  rw [pairOfPantsEndComponent_I_of_pos hH (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The part `±s > 0` of the end `q`, in end coordinates, is open. -/
private theorem isOpen_endSign_mul_fst_pos (q : Puncture) :
    IsOpen {z : ℝ × ℝ | 0 < q.endSign * z.1} :=
  isOpen_lt continuous_const (continuous_const.mul continuous_fst)

/-- Near a point of the part `±s > 0` of the end `q`, the components of the perturbation are those
of the continuation datum `β(±s - 1) H_q(t) dt`. -/
theorem eventuallyEq_pairOfPantsEndComponent (hH : Function.Periodic (H q) 1) {z : ℝ × ℝ}
    (hz : 0 < q.endSign * z.1) :
    pairOfPantsEndComponent H q 1 =ᶠ[𝓝 z] (fun _ _ ↦ 0) ∧
      pairOfPantsEndComponent H q Complex.I =ᶠ[𝓝 z]
        fun w x ↦ smoothTransition (q.endSign * w.1 - 1) * H q w.2 x := by
  have h := (isOpen_endSign_mul_fst_pos q).mem_nhds hz
  refine ⟨?_, ?_⟩ <;> filter_upwards [h] with w hw <;> funext x
  exacts [pairOfPantsEndComponent_one_of_pos hw x, pairOfPantsEndComponent_I_of_pos hH hw x]

/-! ### The supports of the end weights -/

/-- The weight `β(s₀(w) - 1)` of the end at `0` vanishes off the disc `‖w‖ < exp (-2π) / 2`. -/
theorem smoothTransition_endCoord_zero_eq_zero_of_le_norm {w : ℂ}
    (hw : Real.exp (-(2 * π)) / 2 ≤ ‖w‖) :
    smoothTransition ((zero.endCoord w).re - 1) = 0 :=
  smoothTransition.zero_of_nonpos (by linarith [re_endCoord_zero_le_one hw])

/-- At the center `0` of the end at `0`, where the end coordinate takes the junk longitudinal value
`0` (from `Complex.log 0 = 0`), the weight `β(s₀ - 1)` of the end vanishes. -/
@[simp]
theorem smoothTransition_endCoord_zero_zero : smoothTransition ((zero.endCoord 0).re - 1) = 0 := by
  have h0 : (zero.endCoord 0).re = 0 := by simpa using re_endCoord_endCenter zero
  rw [h0, zero_sub, smoothTransition.zero_of_nonpos (by norm_num)]

/-- The weight `β(s₀((w - c) / a) - 1)` of the input end with center `c` and scale `a` vanishes off
the disc `‖w - c‖ < ‖a‖ exp (-2π) / 2`. -/
theorem smoothTransition_endCoord_zero_eq_zero_of_le_norm_sub {c a w : ℂ}
    (h : ‖a‖ * Real.exp (-(2 * π)) / 2 ≤ ‖w - c‖) :
    smoothTransition ((zero.endCoord ((w - c) / a)).re - 1) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [div_zero, smoothTransition_endCoord_zero_zero]
  · refine smoothTransition_endCoord_zero_eq_zero_of_le_norm ?_
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 ha)]
    linarith

/-- The weight `β(-s_∞(w) - 1)` of the end at `∞` vanishes on the disc `‖w‖ ≤ 2 exp (2π)`. -/
theorem smoothTransition_neg_endCoord_inf_eq_zero_of_norm_le {w : ℂ}
    (h : ‖w‖ ≤ 2 * Real.exp (2 * π)) :
    smoothTransition (-(inf.endCoord w).re - 1) = 0 :=
  smoothTransition.zero_of_nonpos
    (by linarith [neg_re_endCoord_inf_le zero_le_one (w := w) (by rwa [mul_one])])

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]

/-- Away from the center of the end `q`, the shifted cutoff `β(±s_q - c)` is `C^n` along a `C^n`
family `f` of points of `ℂ` and a `C^n` family `c` of shifts. -/
theorem contMDiffAt_smoothTransition_endCoord_comp {F G' N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G'] {I' : ModelWithCorners ℝ F G'} [TopologicalSpace N]
    [ChartedSpace G' N] {n : WithTop ℕ∞} [ENat.LEInfty n] (q : Puncture) {f : N → ℂ}
    {c : N → ℝ} {y₀ : N} (hf : ContMDiffAt I' 𝓘(ℝ, ℂ) n f y₀) (hc : ContMDiffAt I' 𝓘(ℝ) n c y₀)
    (hq : f y₀ ≠ q.endCenter) :
    ContMDiffAt I' 𝓘(ℝ) n
      (fun y => smoothTransition (q.endSign * (q.endCoord (f y)).re - c y)) y₀ :=
  (((smoothTransition.contDiff (n := ⊤)).of_le ENat.LEInfty.out).contDiffAt.comp (f y₀, c y₀)
    (((contDiffAt_const.mul (q.contDiffAt_re_endCoord hq)).comp (f y₀, c y₀) contDiffAt_fst).sub
      contDiffAt_snd)).contMDiffAt.comp y₀ (hf.prodMk_space hc)

/-- Away from the center of the end `q`, the shifted cutoff `β(±s_q - c)` is `C^n` as a function
on `ℂ × M` which ignores the point of `M`. -/
theorem contMDiffAt_smoothTransition_endCoord {n : ℕ∞} (q : Puncture) (c : ℝ) {w : ℂ}
    (hw : w ≠ q.endCenter) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℝ) n
      (fun p : ℂ × M => smoothTransition (q.endSign * (q.endCoord p.1).re - c)) (w, x) :=
  contMDiffAt_smoothTransition_endCoord_comp q contMDiffAt_fst contMDiffAt_const hw

/-- **The perturbation is smooth.** For Hamiltonians of period one which are `C^n` on `ℝ × M`,
the perturbation is `C^n` on `S × M`, where `S = ℂ ∖ {0, 1}` is the thrice-punctured sphere. -/
theorem contMDiffAt_pairOfPantsPerturbation {n : ℕ∞} (hH : ∀ q, Function.Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (Function.uncurry (H q)))
    (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => pairOfPantsPerturbation H p.1 p.2) ((w : ℂ), x) := by
  simp only [pairOfPantsPerturbation]
  refine contMDiffAt_finsetSum fun q _ => ?_
  have hw : (w : ℂ) ≠ q.endCenter := ne_endCenter w.property q
  have hf : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : ℂ × M => q.endAngularForm p.1) ((w : ℂ), x) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := q.endAngularForm) _
      (q.contDiffAt_endAngularForm hw).contMDiffAt contMDiffAt_fst
  exact ((contMDiffAt_smoothTransition_endCoord q 1 hw x).smul
    (q.contMDiffAt_comp_im_endCoord (hH q) (hHs q) hw x)).smul hf

/-- **The perturbation depends smoothly on parameters.** For Hamiltonians of period one which are
`C^n` jointly in the time, a parameter `y` in a manifold `P` and the target point, the perturbation
is `C^n` jointly in the parameter, the point of `S` and the target point. -/
theorem contMDiffAt_pairOfPantsPerturbation_family {E' G' P : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace G'] {J : ModelWithCorners ℝ E' G'} [TopologicalSpace P]
    [ChartedSpace G' P] {n : ℕ∞} {H : P → Puncture → ℝ → M → ℝ}
    (hH : ∀ y q, Function.Periodic (H y q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod (J.prod I)) 𝓘(ℝ) n
      fun p : ℝ × (P × M) => H p.2.1 q p.1 p.2.2)
    (y : P) (w : ThricePuncturedSphere) (x : M) :
    ContMDiffAt (J.prod (𝓘(ℝ, ℂ).prod I)) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n
      (fun p : P × (ℂ × M) => pairOfPantsPerturbation (H p.1) p.2.1 p.2.2) (y, ((w : ℂ), x)) := by
  -- The parameter is regarded as a coordinate of the target manifold `P × M`.
  have h := (contMDiffAt_pairOfPantsPerturbation (H := fun q τ (z : P × M) => H z.1 q τ z.2)
    (fun q τ => funext fun z => congrFun (hH z.1 q τ) z.2) hHs w (y, x)).comp
      (f := fun p : P × (ℂ × M) => (p.2.1, (p.1, p.2.2))) (y, ((w : ℂ), x))
      ((contMDiffAt_snd.fst).prodMk (contMDiffAt_fst.prodMk contMDiffAt_snd.snd))
  simpa only [Function.comp_def, pairOfPantsPerturbation_def] using h

/-- The perturbation is `Cⁿ` jointly in the domain point of `S` and the target point, for
`Cⁿ` Hamiltonians. -/
theorem contDiffAt_pairOfPantsPerturbation_prod {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {H : Puncture → ℝ → V → ℝ} {n : ℕ∞} (hH : ∀ q, Function.Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ n (Function.uncurry (H q))) {w : ℂ} (hw : w ≠ 0 ∧ w ≠ 1) (x : V) :
    ContDiffAt ℝ n (fun p : ℂ × V => pairOfPantsPerturbation H p.1 p.2) (w, x) := by
  exact (contMDiffAt_prod_modelWithCornersSelf_iff.1 (contMDiffAt_pairOfPantsPerturbation hH
    (fun q => contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) ⟨w, hw⟩ x)).contDiffAt

end TauCeti.Floer
