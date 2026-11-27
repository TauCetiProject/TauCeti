/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Removing the first-order jet of a map of the strip along a boundary line

Let `h` be a `C¹` map of the plane commuting with the deck translation `(x, y) ↦ (x + 1, y)` and
fixing the line `y = 0` pointwise, such as the lift of a diffeomorphism of the closed annulus
`(ℝ / ℤ) × [0, 1]` fixing a boundary circle pointwise. Along the line its differential is upper
triangular, `Dh (x, 0) = [[1, a(x)], [0, b(x)]]`, with `b > 0` when `h` is a local diffeomorphism
mapping the strip `ℝ × [0, 1]` into itself. This file deforms `h` into a map tangent to the
identity along the line, which is the input of the collar straightening of
`TauCeti.exists_pos_forall_injOn_stripCollarStraightening`.

The deformation is `h ∘ K_t`, `t ∈ [0, 1]`, where `K_t = V_t ∘ S_t`
(`TauCeti.stripJetCorrection α β w ε t`) is the composite of the two triangular maps

* `S_t (x, y) = (x + t α(x) ε w(y / ε), y)` (`TauCeti.stripEdgeShear`), a shear along the
  horizontal lines, and
* `V_t (x, y) = (x, y + t (β(x) - 1) ε w(y / ε))` (`TauCeti.stripEdgeScaling`), a rescaling of the
  vertical lines near the line `y = 0`.

Here `α` and `β` are functions of period `1` (in the application `β > 0`), `w` is a compactly
supported profile with `w(0) = 0` and `w'(0) = 1`, and `ε > 0` is a width. Both maps fix the line
`y = 0` pointwise and are the identity outside the collar of the line on which `w(y / ε) ≠ 0`.
Along the line the differential of `K_t` is `[[1, t α(x)], [0, 1 + t (β(x) - 1)]]`
(`TauCeti.hasFDerivAt_stripJetCorrection_mk_zero`). So when `Dh (x, 0)` sends `(α(x), β(x))` to
the vertical unit vector, that is `β = 1 / b` and `α = -a / b`, the map `h ∘ K_1` is tangent to
the identity along the line (`TauCeti.hasFDerivAt_comp_stripJetCorrection_one_mk_zero`).

The point is that each `K_t` is a bijection of the plane mapping the strip onto itself, with
invertible differential everywhere (`TauCeti.exists_pos_forall_bijective_stripJetCorrection`).
The shear `S_t` moves each horizontal line by a lift of a circle map whose derivative
`1 + t ε w(y / ε) α'(x)` is positive once `ε` is small. The rescaling `V_t` moves each vertical line
by a map of derivative `1 + t (β(x) - 1) w'(y / ε)`, which does not improve as `ε` shrinks, since
`w'(y / ε)` takes every value of `w'` on the collar. It is positive for `t ∈ [0, 1]` when
`1 + (β(x) - 1) w'(u) > 0` for all `x` and `u`. When `β` is large the profile `w` has to fall back
to zero slowly; `TauCeti.exists_stripJetCorrection_profile` constructs, for every compact range
`[m, M]` of values of `β` with `m > 0`, a smooth profile with this property, of the form
`w(u) = arctan(u) φ(u / L)` for a bump function `φ` and a large `L`.

Finally `TauCeti.exists_stripJetCorrection_hasFDerivAt_comp_one` assembles these pieces: for a
`C^(n + 1)` map `h` as above, with `n ≥ 1`, it supplies `C^n` data `α`, `β` of period `1` and a
smooth profile `w` for which the maps `K_t` form an isotopy of the strip, equal to the identity
outside a prescribed collar, ending at a map `K_1` with `h ∘ K_1` tangent to the identity along the
line.

## Main definitions

* `TauCeti.stripEdgeShear α w ε t`: the shear `(x, y) ↦ (x + t α(x) ε w(y / ε), y)`.
* `TauCeti.stripEdgeScaling β w ε t`: the rescaling `(x, y) ↦ (x, y + t (β(x) - 1) ε w(y / ε))`.
* `TauCeti.stripJetCorrection α β w ε t`: their composite `K_t`.

## Main results

* `TauCeti.hasFDerivAt_stripJetCorrection_mk_zero`: the differential of `K_t` along the line
  `y = 0`.
* `TauCeti.hasFDerivAt_comp_stripJetCorrection_one_mk_zero`: `h ∘ K_1` is tangent to the identity
  along the line when `Dh` sends `(α, β)` to `(0, 1)` there.
* `TauCeti.exists_periodic_fderiv_mk_zero_apply_eq`: such `α`, `β > 0` exist, of period `1`.
* `TauCeti.exists_pos_forall_bijective_stripJetCorrection`: for small `ε` and `t ∈ [0, 1]`, the
  map `K_t` is a bijection of the plane preserving the strip, equal to the identity outside a
  given collar, with invertible differential.
* `TauCeti.exists_stripJetCorrection_profile`: profiles adapted to a range of values of `β`.
* `TauCeti.exists_stripJetCorrection_hasFDerivAt_comp_one`: the jet removal for a map `h` of the
  strip fixing the line `y = 0` pointwise.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace TauCeti

/-- The **edge shear** `S_t (x, y) = (x + t α(x) ε w(y / ε), y)` of the plane, with slope function
`α`, profile `w`, width `ε` and time `t`. It preserves every horizontal line, and it is the identity
on the line `y = 0` when `w(0) = 0` and wherever `w(y / ε) = 0`. -/
def stripEdgeShear (α w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * α p.1 * (ε * w (p.2 / ε)), p.2)

/-- The **edge rescaling** `V_t (x, y) = (x, y + t (β(x) - 1) ε w(y / ε))` of the plane, with scale
function `β`, profile `w`, width `ε` and time `t`. It preserves every vertical line, and when
`w(0) = 0` and `w'(0) = 1` it multiplies the vertical direction along the line `y = 0` by
`1 + t (β(x) - 1)`. -/
def stripEdgeScaling (β w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + t * (β p.1 - 1) * (ε * w (p.2 / ε)))

/-- The **jet correction** `K_t = V_t ∘ S_t` of the strip along the line `y = 0`: the edge shear
followed by the edge rescaling. Along the line its differential is
`[[1, t α(x)], [0, 1 + t (β(x) - 1)]]` (`TauCeti.hasFDerivAt_stripJetCorrection_mk_zero`). -/
def stripJetCorrection (α β w : ℝ → ℝ) (ε t : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  stripEdgeScaling β w ε t ∘ stripEdgeShear α w ε t

variable {α β w : ℝ → ℝ} {ε t : ℝ}

/-- The defining formula of the edge shear. -/
theorem stripEdgeShear_apply (α w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) :
    stripEdgeShear α w ε t p = (p.1 + t * α p.1 * (ε * w (p.2 / ε)), p.2) :=
  (rfl)

/-- The defining formula of the edge rescaling. -/
theorem stripEdgeScaling_apply (β w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) :
    stripEdgeScaling β w ε t p = (p.1, p.2 + t * (β p.1 - 1) * (ε * w (p.2 / ε))) :=
  (rfl)

/-- The jet correction is the composite of the edge rescaling with the edge shear. -/
theorem stripJetCorrection_def (α β w : ℝ → ℝ) (ε t : ℝ) :
    stripJetCorrection α β w ε t = stripEdgeScaling β w ε t ∘ stripEdgeShear α w ε t :=
  (rfl)

/-- The jet correction is the edge shear followed by the edge rescaling. -/
theorem stripJetCorrection_apply (α β w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) :
    stripJetCorrection α β w ε t p = stripEdgeScaling β w ε t (stripEdgeShear α w ε t p) :=
  (rfl)

/-- The edge shear preserves every horizontal line. -/
@[simp]
theorem stripEdgeShear_snd (α w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) :
    (stripEdgeShear α w ε t p).2 = p.2 :=
  (rfl)

/-- The edge rescaling preserves every vertical line. -/
@[simp]
theorem stripEdgeScaling_fst (β w : ℝ → ℝ) (ε t : ℝ) (p : ℝ × ℝ) :
    (stripEdgeScaling β w ε t p).1 = p.1 :=
  (rfl)

/-- At time `0` the jet correction is the identity. -/
@[simp]
theorem stripJetCorrection_zero (α β w : ℝ → ℝ) (ε : ℝ) : stripJetCorrection α β w ε 0 = id := by
  ext1 p
  simp [stripJetCorrection_apply, stripEdgeShear_apply, stripEdgeScaling_apply]

/-- Where the profile vanishes, the jet correction is the identity. -/
theorem stripJetCorrection_of_eq_zero {p : ℝ × ℝ} (hp : w (p.2 / ε) = 0) :
    stripJetCorrection α β w ε t p = p := by
  simp [stripJetCorrection_apply, stripEdgeShear_apply, stripEdgeScaling_apply, hp]

/-- The jet correction fixes the line `y = 0` pointwise when the profile vanishes at `0`. -/
theorem stripJetCorrection_mk_zero (hw0 : w 0 = 0) (x : ℝ) :
    stripJetCorrection α β w ε t (x, 0) = (x, 0) :=
  stripJetCorrection_of_eq_zero (by simpa using hw0)

/-- The jet correction for data `α`, `β` of period `1` commutes with the deck translations. -/
theorem stripJetCorrection_add_int (hα : Periodic α 1) (hβ : Periodic β 1) (p : ℝ × ℝ) (k : ℤ) :
    stripJetCorrection α β w ε t (p + ((k : ℝ), 0)) =
      stripJetCorrection α β w ε t p + ((k : ℝ), 0) := by
  have hα' : α (p.1 + k) = α p.1 := by simpa using hα.int_mul k p.1
  simp only [stripJetCorrection_apply, stripEdgeShear_apply, stripEdgeScaling_apply,
    Prod.fst_add, Prod.snd_add, add_zero, hα']
  have hβ' : β (p.1 + k + t * α p.1 * (ε * w (p.2 / ε))) =
      β (p.1 + t * α p.1 * (ε * w (p.2 / ε))) := by
    rw [add_right_comm]
    simpa using hβ.int_mul k (p.1 + t * α p.1 * (ε * w (p.2 / ε)))
  ext
  · simp only [Prod.mk_add_mk]
    ring
  · simp only [hβ', Prod.mk_add_mk, add_zero]

/-- The jet correction is `C^n` jointly in the time and the point when `α`, `β` and the profile
are. -/
theorem contDiff_stripJetCorrection {n : WithTop ℕ∞} (hα : ContDiff ℝ n α)
    (hβ : ContDiff ℝ n β) (hw : ContDiff ℝ n w) (ε : ℝ) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripJetCorrection α β w ε q.1 q.2 := by
  simp only [stripJetCorrection_apply, stripEdgeShear_apply, stripEdgeScaling_apply,
    div_eq_mul_inv]
  fun_prop

/-! ### The two triangular factors -/

/-- The edge shear is differentiable at `p` when `α` is differentiable at `p.1` and the profile is
differentiable at `p.2 / ε`. -/
theorem differentiableAt_stripEdgeShear {p : ℝ × ℝ} (hα : DifferentiableAt ℝ α p.1)
    (hw : DifferentiableAt ℝ w (p.2 / ε)) : DifferentiableAt ℝ (stripEdgeShear α w ε t) p := by
  rw [show stripEdgeShear α w ε t = _ from funext (stripEdgeShear_apply α w ε t)]
  have hc : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 / ε) p := by fun_prop
  exact (differentiableAt_fst.add (((hα.comp p differentiableAt_fst).const_mul t).mul
    ((hw.comp p hc).const_mul ε))).prodMk differentiableAt_snd

/-- The edge rescaling is differentiable at `p` when `β` is differentiable at `p.1` and the profile
is differentiable at `p.2 / ε`. -/
theorem differentiableAt_stripEdgeScaling {p : ℝ × ℝ} (hβ : DifferentiableAt ℝ β p.1)
    (hw : DifferentiableAt ℝ w (p.2 / ε)) : DifferentiableAt ℝ (stripEdgeScaling β w ε t) p := by
  rw [show stripEdgeScaling β w ε t = _ from funext (stripEdgeScaling_apply β w ε t)]
  have hc : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.2 / ε) p := by fun_prop
  exact differentiableAt_fst.prodMk (differentiableAt_snd.add
    ((((hβ.comp p differentiableAt_fst).sub_const 1).const_mul t).mul ((hw.comp p hc).const_mul ε)))

/-- The rescaled profile `s ↦ ε w(s / ε)` has derivative `w'(y / ε)` at `y`. -/
private theorem hasDerivAt_mul_comp_div {y : ℝ} (hw : DifferentiableAt ℝ w (y / ε))
    (hε : ε ≠ 0) : HasDerivAt (fun s ↦ ε * w (s / ε)) (deriv w (y / ε)) y := by
  have h : HasDerivAt (fun s ↦ w (s / ε)) (deriv w (y / ε) * (1 / ε)) y :=
    hw.hasDerivAt.comp y ((hasDerivAt_id' y).div_const ε)
  convert h.const_mul ε using 1
  field_simp

/-- The derivative of the edge shear along a horizontal line is `1 + t α'(x) ε w(y / ε)`. -/
theorem hasDerivAt_stripEdgeShear_fst {x : ℝ} (hα : DifferentiableAt ℝ α x) (t y : ℝ) :
    HasDerivAt (fun x ↦ (stripEdgeShear α w ε t (x, y)).1)
      (1 + t * deriv α x * (ε * w (y / ε))) x := by
  have h : HasDerivAt (fun x ↦ x + t * α x * (ε * w (y / ε)))
      (1 + t * deriv α x * (ε * w (y / ε))) x :=
    (hasDerivAt_id' x).add ((hα.hasDerivAt.const_mul t).mul_const (ε * w (y / ε)))
  simpa only [stripEdgeShear_apply] using h

/-- The derivative of the edge rescaling along a vertical line is `1 + t (β(x) - 1) w'(y / ε)`. -/
theorem hasDerivAt_stripEdgeScaling_snd {y : ℝ} (hw : DifferentiableAt ℝ w (y / ε))
    (hε : ε ≠ 0) (t x : ℝ) :
    HasDerivAt (fun y ↦ (stripEdgeScaling β w ε t (x, y)).2)
      (1 + t * (β x - 1) * deriv w (y / ε)) y := by
  have h : HasDerivAt (fun y ↦ y + t * (β x - 1) * (ε * w (y / ε)))
      (1 + t * (β x - 1) * deriv w (y / ε)) y :=
    (hasDerivAt_id' y).add ((hasDerivAt_mul_comp_div hw hε).const_mul (t * (β x - 1)))
  simpa only [stripEdgeScaling_apply] using h

/-- Where its derivative `1 + t α'(x) ε w(y / ε)` is positive, the edge shear is strictly
increasing along the horizontal line at height `y`. -/
theorem strictMono_stripEdgeShear_fst (hα : Differentiable ℝ α) {y : ℝ}
    (hpos : ∀ x, 0 < 1 + t * deriv α x * (ε * w (y / ε))) :
    StrictMono fun x ↦ (stripEdgeShear α w ε t (x, y)).1 :=
  strictMono_of_deriv_pos fun x ↦ (hasDerivAt_stripEdgeShear_fst (hα x) t y).deriv ▸ hpos x

/-- Where its derivative `1 + t (β(x) - 1) w'(y / ε)` is positive, the edge rescaling is strictly
increasing along the vertical line through `x`. -/
theorem strictMono_stripEdgeScaling_snd (hw : Differentiable ℝ w) (hε : ε ≠ 0) {x : ℝ}
    (hpos : ∀ y, 0 < 1 + t * (β x - 1) * deriv w (y / ε)) :
    StrictMono fun y ↦ (stripEdgeScaling β w ε t (x, y)).2 :=
  strictMono_of_deriv_pos fun y ↦ (hasDerivAt_stripEdgeScaling_snd (hw _) hε t x).deriv ▸ hpos y

/-- For `α` of period `1` and a positive derivative `1 + t α'(x) ε w(y / ε)`, the edge shear is a
bijection of the plane: along each horizontal line it is a strictly increasing continuous lift of
a degree one circle map. -/
theorem bijective_stripEdgeShear (hα : Differentiable ℝ α) (hαp : Periodic α 1)
    (hpos : ∀ x y, 0 < 1 + t * deriv α x * (ε * w (y / ε))) :
    Bijective (stripEdgeShear α w ε t) := by
  have hsurj (y : ℝ) : Surjective fun x ↦ (stripEdgeShear α w ε t (x, y)).1 := by
    let f : CircleDeg1Lift :=
      { toFun := fun x ↦ (stripEdgeShear α w ε t (x, y)).1
        monotone' := (strictMono_stripEdgeShear_fst hα (hpos · y)).monotone
        map_add_one' := fun x ↦ by
          simp only [stripEdgeShear_apply, hαp x]
          ring }
    have hc : Continuous α := hα.continuous
    have hf : Continuous f := by
      simp only [f, CircleDeg1Lift.coe_mk, OrderHom.coe_mk, stripEdgeShear_apply]
      fun_prop
    simpa only [f, CircleDeg1Lift.coe_mk, OrderHom.coe_mk] using f.continuous_iff_surjective.1 hf
  refine ⟨fun ⟨x, y⟩ ⟨x', y'⟩ hpq ↦ ?_, fun q ↦ ?_⟩
  · obtain rfl : y = y' := congrArg Prod.snd hpq
    rw [(strictMono_stripEdgeShear_fst hα (hpos · y)).injective (congrArg Prod.fst hpq)]
  · obtain ⟨x, hx⟩ := hsurj q.2 q.1
    exact ⟨(x, q.2), Prod.ext hx rfl⟩

/-- For a positive derivative `1 + t (β(x) - 1) w'(y / ε)` and a compactly supported profile, the
edge rescaling is a bijection of the plane: along each vertical line it is strictly increasing and
moves points by a bounded amount. -/
theorem bijective_stripEdgeScaling (hw : Differentiable ℝ w) (hwc : HasCompactSupport w)
    (hε : ε ≠ 0) (hpos : ∀ x y, 0 < 1 + t * (β x - 1) * deriv w (y / ε)) :
    Bijective (stripEdgeScaling β w ε t) := by
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hwc
  have hsurj (x : ℝ) : Surjective fun y ↦ (stripEdgeScaling β w ε t (x, y)).2 := by
    set C := |t * (β x - 1) * ε| * W
    have hC (y : ℝ) : |t * (β x - 1) * (ε * w (y / ε))| ≤ C := by
      rw [← mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_left (hW _) (abs_nonneg _)
    have hcont : Continuous w := hw.continuous
    refine Continuous.surjective (by simp only [stripEdgeScaling_apply]; fun_prop)
      (tendsto_atTop_mono (fun y ↦ ?_) (tendsto_atTop_add_const_right _ (-C) tendsto_id))
      (tendsto_atBot_mono (fun y ↦ ?_) (tendsto_atBot_add_const_right _ C tendsto_id))
    · have := (abs_le.1 (hC y)).1
      simp only [stripEdgeScaling_apply, id]
      linarith
    · have := (abs_le.1 (hC y)).2
      simp only [stripEdgeScaling_apply, id]
      linarith
  refine ⟨fun ⟨x, y⟩ ⟨x', y'⟩ hpq ↦ ?_, fun q ↦ ?_⟩
  · obtain rfl : x = x' := congrArg Prod.fst hpq
    rw [(strictMono_stripEdgeScaling_snd hw hε (hpos x)).injective (congrArg Prod.snd hpq)]
  · obtain ⟨y, hy⟩ := hsurj q.1 q.2
    exact ⟨(q.1, y), Prod.ext rfl hy⟩

/-- A continuous linear map of the plane preserving the first coordinate is lower triangular, so
it is invertible when its diagonal entry `(L (0, 1)).2` is nonzero
(`ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq`). -/
private theorem isInvertible_of_fst_apply_eq {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h₁ : ∀ v, (L v).1 = v.1) (h₂ : (L (0, 1)).2 ≠ 0) : L.IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_of_fst_comp_eq (ContinuousLinearMap.ext h₁)).2
    (ContinuousLinearMap.isInvertible_iff_ne_zero.2 fun h ↦ h₂ ?_)
  simpa using congr($h 1)

/-- A continuous linear map of the plane preserving the second coordinate is upper triangular, so
it is invertible when its diagonal entry `(L (1, 0)).1` is nonzero. Swapping the coordinates
reduces this to `TauCeti.isInvertible_of_fst_apply_eq`. -/
private theorem isInvertible_of_snd_apply_eq {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h₂ : ∀ v, (L v).2 = v.2) (h₁ : (L (1, 0)).1 ≠ 0) : L.IsInvertible := by
  set e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have h : ((e : ℝ × ℝ →L[ℝ] ℝ × ℝ) ∘L L ∘L (e : ℝ × ℝ →L[ℝ] ℝ × ℝ)).IsInvertible :=
    isInvertible_of_fst_apply_eq (fun v ↦ by simpa [e] using h₂ v.swap) (by simpa [e] using h₁)
  simpa only [ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] using h

/-- Where `1 + t α'(x) ε w(y / ε)` is positive, the differential of the edge shear is invertible:
it is upper triangular with diagonal entries this derivative and `1`. -/
theorem isInvertible_fderiv_stripEdgeShear {p : ℝ × ℝ} (hα : DifferentiableAt ℝ α p.1)
    (hw : DifferentiableAt ℝ w (p.2 / ε)) (hpos : 0 < 1 + t * deriv α p.1 * (ε * w (p.2 / ε))) :
    (fderiv ℝ (stripEdgeShear α w ε t) p).IsInvertible := by
  have hL := (differentiableAt_stripEdgeShear (t := t) hα hw).hasFDerivAt
  refine isInvertible_of_snd_apply_eq (fun v ↦ ?_) ?_
  · -- The second component of the shear is the height.
    have h := hL.snd
    simp only [stripEdgeShear_snd] at h
    exact congr($(h.unique hasFDerivAt_snd) v)
  · -- Along the horizontal direction the first component moves at the positive slope.
    have h := hL.fst.comp_hasDerivAt p.1 (hasDerivAt_prodMk_left p.1 p.2)
    exact (h.unique (hasDerivAt_stripEdgeShear_fst (w := w) (ε := ε) hα t p.2)).trans_ne hpos.ne'

/-- Where `1 + t (β(x) - 1) w'(y / ε)` is positive, the differential of the edge rescaling is
invertible: it is lower triangular with diagonal entries `1` and this derivative. -/
theorem isInvertible_fderiv_stripEdgeScaling {p : ℝ × ℝ} (hβ : DifferentiableAt ℝ β p.1)
    (hw : DifferentiableAt ℝ w (p.2 / ε)) (hε : ε ≠ 0)
    (hpos : 0 < 1 + t * (β p.1 - 1) * deriv w (p.2 / ε)) :
    (fderiv ℝ (stripEdgeScaling β w ε t) p).IsInvertible := by
  have hL := (differentiableAt_stripEdgeScaling (t := t) hβ hw).hasFDerivAt
  refine isInvertible_of_fst_apply_eq (fun v ↦ ?_) ?_
  · -- The first component of the rescaling is the abscissa.
    have h := hL.fst
    simp only [stripEdgeScaling_fst] at h
    exact congr($(h.unique hasFDerivAt_fst) v)
  · -- Along the vertical direction the second component moves at the positive slope.
    have h := hL.snd.comp_hasDerivAt p.2 (hasDerivAt_prodMk_right p.1 p.2)
    exact (h.unique (hasDerivAt_stripEdgeScaling_snd (β := β) hw hε t p.1)).trans_ne hpos.ne'

/-- When the edge rescaling is increasing along the vertical lines and the profile vanishes at
`0` and `1 / ε`, the jet correction maps the strip `ℝ × [0, 1]` onto itself and its complement
onto its complement: along each vertical line the rescaling fixes the heights `0` and `1`. -/
theorem preimage_stripJetCorrection_univ_prod_Icc (hw : Differentiable ℝ w) (hε : ε ≠ 0)
    (hpos : ∀ x y, 0 < 1 + t * (β x - 1) * deriv w (y / ε)) (hw0 : w 0 = 0)
    (hw1 : w (1 / ε) = 0) :
    stripJetCorrection α β w ε t ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 := by
  have key (x y : ℝ) : (stripEdgeScaling β w ε t (x, y)).2 ∈ Icc 0 1 ↔ y ∈ Icc 0 1 := by
    have hmono := strictMono_stripEdgeScaling_snd (β := β) hw hε (hpos x)
    have e₀ := hmono.le_iff_le (a := 0) (b := y)
    have e₁ := hmono.le_iff_le (a := y) (b := 1)
    simp only [stripEdgeScaling_apply, zero_div, hw0, hw1, mul_zero, add_zero] at e₀ e₁
    exact and_congr e₀ e₁
  ext p
  have hSp : stripEdgeShear α w ε t p = ((stripEdgeShear α w ε t p).1, p.2) :=
    Prod.ext rfl (stripEdgeShear_snd α w ε t p)
  simp only [mem_preimage, mem_prod, mem_univ, true_and, stripJetCorrection_apply]
  rw [hSp]
  exact key _ p.2

/-- When the slopes `1 + t α'(x) ε w(y / ε)` of the edge shear and `1 + t (β(x) - 1) w'(y / ε)` of
the edge rescaling are positive, the jet correction has invertible differential everywhere. -/
theorem isInvertible_fderiv_stripJetCorrection (hα : Differentiable ℝ α)
    (hβ : Differentiable ℝ β) (hw : Differentiable ℝ w) (hε : ε ≠ 0)
    (hS : ∀ x y, 0 < 1 + t * deriv α x * (ε * w (y / ε)))
    (hV : ∀ x y, 0 < 1 + t * (β x - 1) * deriv w (y / ε)) (p : ℝ × ℝ) :
    (fderiv ℝ (stripJetCorrection α β w ε t) p).IsInvertible := by
  rw [stripJetCorrection_def, fderiv_comp p (differentiableAt_stripEdgeScaling (hβ _) (hw _))
    (differentiableAt_stripEdgeShear (hα _) (hw _))]
  exact (isInvertible_fderiv_stripEdgeScaling (hβ _) (hw _) hε (hV _ _)).comp
    (isInvertible_fderiv_stripEdgeShear (hα _) (hw _) (hS _ _))

/-! ### The differential along the line `y = 0` -/

/-- A map fixing the line `y = 0` pointwise has differential fixing its direction `(1, 0)` at the
points of the line where it is differentiable: this is the partial derivative of
`TauCeti.fderiv_apply_mk_one_zero` along the line. -/
private theorem fderiv_mk_zero_apply_one_zero {h : ℝ × ℝ → ℝ × ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h (x, 0)) (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) :
    fderiv ℝ h (x, 0) (1, 0) = (1, 0) := by
  rw [fderiv_apply_mk_one_zero hh]
  simpa only [hfix] using (hasDerivAt_prodMk_left x (0 : ℝ)).deriv

/-- The jet correction is differentiable at the points of the line `y = 0`. -/
private theorem differentiableAt_stripJetCorrection_mk_zero {x : ℝ}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) (hw : DifferentiableAt ℝ w 0)
    (hw0 : w 0 = 0) : DifferentiableAt ℝ (stripJetCorrection α β w ε t) (x, 0) := by
  have hw' : DifferentiableAt ℝ w ((x, (0 : ℝ)).2 / ε) := by simpa using hw
  have hV := differentiableAt_stripEdgeScaling (p := (x, 0)) (t := t) hβ hw'
  have hS0 : stripEdgeShear α w ε t (x, 0) = (x, 0) := by simp [stripEdgeShear_apply, hw0]
  rw [← hS0] at hV
  exact hV.comp (x, 0) (differentiableAt_stripEdgeShear hα hw')

/-- Along the vertical line through a point `(x, 0)`, the jet correction has velocity
`(t α(x), 1 + t (β(x) - 1))` at `(x, 0)`. -/
private theorem hasDerivAt_stripJetCorrection_mk {x : ℝ} (hβ : DifferentiableAt ℝ β x)
    (hw0 : w 0 = 0) (hw1 : deriv w 0 = 1) (hε : ε ≠ 0) :
    HasDerivAt (fun s ↦ stripJetCorrection α β w ε t (x, s))
      (t * α x, 1 + t * (β x - 1)) 0 := by
  have hw' : DifferentiableAt ℝ w (0 / ε) := by
    simpa using differentiableAt_of_deriv_ne_zero (hw1.trans_ne one_ne_zero)
  have hc : HasDerivAt (fun s ↦ ε * w (s / ε)) 1 0 := by
    simpa [hw1] using hasDerivAt_mul_comp_div hw' hε
  have h₁ : HasDerivAt (fun s ↦ x + t * α x * (ε * w (s / ε))) (t * α x * 1) 0 :=
    (hc.const_mul (t * α x)).const_add x
  have hβ' : DifferentiableAt ℝ β (x + t * α x * (ε * w (0 / ε))) := by simpa [hw0] using hβ
  have hA := ((hβ'.hasDerivAt.comp 0 h₁).sub_const 1).const_mul t
  have h₂ : HasDerivAt (fun s ↦ s + t * (β (x + t * α x * (ε * w (s / ε))) - 1) * (ε * w (s / ε)))
      _ 0 := (hasDerivAt_id' 0).add (hA.mul hc)
  simp only [stripJetCorrection_apply, stripEdgeShear_apply, stripEdgeScaling_apply]
  convert h₁.prodMk h₂ using 1
  simp [hw0]

/-- **The differential of the jet correction along the line `y = 0`.** At `(x, 0)` the jet
correction has differential `v ↦ v + v.2 (t α(x), t (β(x) - 1))`, the upper triangular matrix
`[[1, t α(x)], [0, 1 + t (β(x) - 1)]]`, when `w(0) = 0` and `w'(0) = 1`. -/
theorem hasFDerivAt_stripJetCorrection_mk_zero {x : ℝ} (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) (hw0 : w 0 = 0) (hw1 : deriv w 0 = 1) (hε : ε ≠ 0) :
    HasFDerivAt (stripJetCorrection α β w ε t)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((t * α x, t * (β x - 1)) : ℝ × ℝ)) (x, 0) := by
  have hL := (differentiableAt_stripJetCorrection_mk_zero (ε := ε) (t := t) hα hβ
    (differentiableAt_of_deriv_ne_zero (hw1.trans_ne one_ne_zero)) hw0).hasFDerivAt
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  -- The differential is determined by its values on `(1, 0)` and `(0, 1)`.
  have h₁ := fderiv_mk_zero_apply_one_zero (hL.differentiableAt)
    (stripJetCorrection_mk_zero (α := α) (β := β) (ε := ε) (t := t) hw0)
  have hc : HasDerivAt (fun s : ℝ ↦ ((x, s) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const 0 x).prodMk (hasDerivAt_id' 0)
  have h₂ := (hL.comp_hasDerivAt (0 : ℝ) hc).unique
    (hasDerivAt_stripJetCorrection_mk (α := α) (t := t) hβ hw0 hw1 hε)
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hv, map_add, map_smul, map_smul, h₁, h₂]
  ext <;> simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero, Prod.mk_add_mk, zero_add, add_zero]
  ring

/-- **The jet correction removes the first-order jet.** Let `h` fix the line `y = 0` pointwise and
be differentiable at `(x, 0)`, with `Dh (x, 0)` sending `(α(x), β(x))` to the vertical unit vector
`(0, 1)`. Then `h ∘ K_1` is tangent to the identity at `(x, 0)`. -/
theorem hasFDerivAt_comp_stripJetCorrection_one_mk_zero {h : ℝ × ℝ → ℝ × ℝ} {x : ℝ}
    (hh : DifferentiableAt ℝ h (x, 0)) (hfix : ∀ x : ℝ, h (x, 0) = (x, 0))
    (hjet : fderiv ℝ h (x, 0) (α x, β x) = (0, 1)) (hα : DifferentiableAt ℝ α x)
    (hβ : DifferentiableAt ℝ β x) (hw0 : w 0 = 0) (hw1 : deriv w 0 = 1) (hε : ε ≠ 0) :
    HasFDerivAt (h ∘ stripJetCorrection α β w ε 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0) := by
  have hK := hasFDerivAt_stripJetCorrection_mk_zero (t := 1) hα hβ hw0 hw1 hε
  have hh' : HasFDerivAt h (fderiv ℝ h (x, 0)) (stripJetCorrection α β w ε 1 (x, 0)) := by
    rw [stripJetCorrection_mk_zero hw0]
    exact hh.hasFDerivAt
  refine (hh'.comp (x, 0) hK).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : v + v.2 • ((1 * α x, 1 * (β x - 1)) : ℝ × ℝ) =
      v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((α x, β x) : ℝ × ℝ) := by
    obtain ⟨a, b⟩ := v
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd']
  rw [hv, map_add, map_smul, map_smul, fderiv_mk_zero_apply_one_zero hh hfix, hjet]
  ext <;> simp

/-- **The inverse normal jet of a map of the strip.** Let `h` be a `C^(n + 1)` map of the plane
commuting with the deck translations, fixing the line `y = 0` pointwise and mapping the strip
`ℝ × [0, 1]` into itself, with invertible differential along the line. Then there are `C^n`
functions `α`, `β` of period `1`, with `β > 0`, such that `Dh (x, 0)` sends `(α(x), β(x))` to the
vertical unit vector `(0, 1)`. Writing `Dh (x, 0) (0, 1) = (a(x), b(x))`, they are `β = 1 / b` and
`α = -a / b`; here `b ≥ 0` because `h` maps the strip into itself, and `b ≠ 0` because `Dh (x, 0)`
is invertible. -/
theorem exists_periodic_fderiv_mk_zero_apply_eq {n : WithTop ℕ∞} {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (n + 1) h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) (hstrip : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hinv : ∀ x : ℝ, (fderiv ℝ h (x, 0)).IsInvertible) :
    ∃ α β : ℝ → ℝ, ContDiff ℝ n α ∧ ContDiff ℝ n β ∧ Periodic α 1 ∧ Periodic β 1 ∧
      (∀ x, 0 < β x) ∧ ∀ x, fderiv ℝ h (x, 0) (α x, β x) = (0, 1) := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  -- The normal column `N(x) = Dh (x, 0) (0, 1) = (a(x), b(x))` of the differential.
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ × ℝ, ∀ x, N x = fderiv ℝ h (x, 0) (0, 1) := ⟨_, fun _ ↦ rfl⟩
  have hNc : ContDiff ℝ n N := by
    rw [funext hN]
    exact ((hh.fderiv_right le_rfl).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  have hNp : Periodic N 1 := fun x ↦ by
    rw [hN, hN, fderiv_add_fst_of_apply_add_eq_add (fun p ↦ by simpa using hper p 1) x 0]
  have h₁ (x : ℝ) : fderiv ℝ h (x, 0) (1, 0) = (1, 0) := fderiv_mk_zero_apply_one_zero (hd _) hfix
  -- Since `h` maps the strip into itself, the height `(h (x, s)).2` is minimal at `s = 0` on
  -- `[0, 1]`, so `b(x) ≥ 0`.
  have hb₀ (x : ℝ) : 0 ≤ (N x).2 := by
    have hc : HasDerivAt (fun s : ℝ ↦ ((x, s) : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const 0 x).prodMk (hasDerivAt_id' 0)
    have hφ : HasDerivAt (fun s ↦ (h (x, s)).2) (N x).2 0 := by
      rw [hN]
      exact (hd (x, 0)).hasFDerivAt.snd.comp_hasDerivAt 0 hc
    have hmin : IsLocalMinOn (fun s ↦ (h (x, s)).2) (Icc 0 1) 0 :=
      IsMinOn.isLocalMinOn fun s hs ↦ by
        simpa [hfix] using (hstrip (mk_mem_prod (mem_univ x) hs)).2.1
    simpa using hmin.hasFDerivWithinAt_nonneg hφ.hasDerivWithinAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset (y := (1 : ℝ)) (by simp [segment_eq_Icc]))
  -- Invertibility rules out `b(x) = 0`, which would make `(0, 1)` and `(a(x), 0)` have the same
  -- image.
  have hb (x : ℝ) : 0 < (N x).2 := by
    refine (hb₀ x).lt_of_ne fun h0 ↦ ?_
    have heq : fderiv ℝ h (x, 0) (0, 1) = fderiv ℝ h (x, 0) ((N x).1 • (1, 0)) := by
      rw [map_smul, h₁, ← hN]
      ext <;> simp [← h0]
    simpa using congrArg Prod.snd ((hinv x).injective heq)
  refine ⟨fun x ↦ -(N x).1 / (N x).2, fun x ↦ ((N x).2)⁻¹,
    hNc.fst.neg.div hNc.snd fun x ↦ (hb x).ne', hNc.snd.inv fun x ↦ (hb x).ne',
    fun x ↦ by simp only [hNp x], fun x ↦ by simp only [hNp x], fun x ↦ inv_pos.2 (hb x),
    fun x ↦ ?_⟩
  have hv : ((-(N x).1 / (N x).2, ((N x).2)⁻¹) : ℝ × ℝ) =
      (-(N x).1 / (N x).2) • ((1, 0) : ℝ × ℝ) + ((N x).2)⁻¹ • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hb' := (hb x).ne'
  rw [hv, map_add, map_smul, map_smul, h₁, ← hN]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_add]
    field_simp

/-! ### Profiles -/

/-- The scalar estimate behind `TauCeti.exists_stripJetCorrection_profile`: if `A ∈ [0, 1]` and
`|B| ≤ δ` for the tolerance `δ = min m (|M| + 1)⁻¹ / 2`, then `1 + (b - 1) (A + B) > 0` for every
`b ∈ [m, M]`, `m > 0`. -/
private theorem one_add_sub_one_mul_add_pos {m M b A B : ℝ} (hm : 0 < m) (hb : b ∈ Icc m M)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hB : |B| ≤ min m (|M| + 1)⁻¹ / 2) :
    0 < 1 + (b - 1) * (A + B) := by
  set δ := min m (|M| + 1)⁻¹ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδm : δ ≤ m / 2 := by rw [hδ]; gcongr; exact min_le_left _ _
  have hδM : δ * (|M| + 1) ≤ 1 / 2 := by
    have : δ ≤ (|M| + 1)⁻¹ / 2 := by rw [hδ]; gcongr; exact min_le_right _ _
    calc δ * (|M| + 1) ≤ (|M| + 1)⁻¹ / 2 * (|M| + 1) := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨hB₁, hB₂⟩ := abs_le.1 hB
  rcases le_or_gt b 1 with hb1 | hb1
  · -- For `b ≤ 1`, `1 + (b - 1) (A + B) ≥ b - δ ≥ m / 2`.
    nlinarith [mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hA1),
      mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hB₂), hb.1]
  · -- For `b > 1`, `1 + (b - 1) (A + B) ≥ 1 - (|M| + 1) δ ≥ 1 / 2`.
    have hbM : b - 1 ≤ |M| + 1 := by linarith [hb.2, le_abs_self M]
    nlinarith [mul_nonneg (sub_nonneg.2 hb1.le) hA0,
      mul_nonneg (sub_nonneg.2 hb1.le) (neg_le_iff_add_nonneg.1 hB₁),
      mul_le_mul_of_nonneg_left hbM hδ0.le]

/-- **Profiles for the jet correction.** For every range `[m, M]` of scale factors with `m > 0`
there is a smooth compactly supported profile `w` with `w(0) = 0` and `w'(0) = 1` such that
`1 + (b - 1) w'(u) > 0` for all `b ∈ [m, M]` and all `u`. Then the edge rescaling of a scale
function with values in `[m, M]` is increasing along the vertical lines for every width and every
time `t ∈ [0, 1]`. The profile is `w(u) = arctan(u) φ(u / L)` for a bump function `φ` equal to `1`
near `0` and a large `L`: its derivative is within any prescribed `δ > 0` of
`φ(u / L) / (1 + u²) ∈ [0, 1]`. -/
theorem exists_stripJetCorrection_profile {m M : ℝ} (hm : 0 < m) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ w 0 = 0 ∧ deriv w 0 = 1 ∧
      ∀ b ∈ Icc m M, ∀ u, 0 < 1 + (b - 1) * deriv w u := by
  -- A smooth bump function `φ`, equal to `1` at `0`, with values in `[0, 1]`.
  obtain ⟨φ, hφ, hφc, hφ0, hφ01⟩ : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      φ 0 = 1 ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := by
    let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨φ, φ.contDiff, φ.hasCompactSupport,
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le),
      fun x ↦ ⟨φ.nonneg, φ.le_one⟩⟩
  obtain ⟨C, hC⟩ := (hφ.continuous_deriv (by simp)).bounded_above_of_compact_support hφc.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- The tolerance `δ` and the stretching factor `L`, with `(π / 2) C / L ≤ δ`.
  set δ := min m (|M| + 1)⁻¹ / 2
  have hδ0 : 0 < δ := by positivity
  set L := (Real.pi * C + 1) / δ with hL
  have hL0 : 0 < L := by positivity
  have hderiv (u : ℝ) : HasDerivAt (fun u ↦ Real.arctan u * φ (u / L))
      (1 / (1 + u ^ 2) * φ (u / L) + Real.arctan u * (deriv φ (u / L) * (1 / L))) u := by
    have hφd : HasDerivAt φ (deriv φ (u / L)) (u / L) :=
      (hφ.differentiable (by simp) (u / L)).hasDerivAt
    have h₂ : HasDerivAt (fun u ↦ φ (u / L)) (deriv φ (u / L) * (1 / L)) u :=
      hφd.comp u ((hasDerivAt_id' u).div_const L)
    exact (Real.hasDerivAt_arctan u).mul h₂
  refine ⟨fun u ↦ Real.arctan u * φ (u / L), Real.contDiff_arctan.mul
    (hφ.comp (contDiff_id.div_const L)), ?_, by simp, ?_, fun b hb u ↦ ?_⟩
  · have : (fun u ↦ Real.arctan u * φ (u / L)) = Real.arctan * fun u ↦ φ (L⁻¹ • u) := by
      funext u
      simp [div_eq_inv_mul]
    rw [this]
    exact (hφc.comp_smul (inv_ne_zero hL0.ne')).mul_left
  · rw [(hderiv 0).deriv]
    simp [hφ0]
  -- The derivative is `A + B` with `A ∈ [0, 1]` and `|B| ≤ δ`.
  rw [(hderiv u).deriv]
  set A := 1 / (1 + u ^ 2) * φ (u / L)
  set B := Real.arctan u * (deriv φ (u / L) * (1 / L))
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (hφ01 _).1
  have hA1 : A ≤ 1 := by
    have h1 : 1 / (1 + u ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg u]
    calc A ≤ 1 * 1 := mul_le_mul h1 (hφ01 _).2 (hφ01 _).1 zero_le_one
      _ = 1 := one_mul 1
  have hB : |B| ≤ δ := by
    have harctan : |Real.arctan u| ≤ Real.pi / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan u).le, (Real.arctan_lt_pi_div_two u).le⟩
    have hφ' : |deriv φ (u / L)| ≤ C := by simpa using hC (u / L)
    calc |B| = |Real.arctan u| * |deriv φ (u / L)| / L := by
          rw [abs_mul, abs_mul, abs_div, abs_one, abs_of_pos hL0]; ring
      _ ≤ Real.pi / 2 * C / L := by gcongr
      _ ≤ δ := by
          rw [div_le_iff₀ hL0, hL, mul_div_cancel₀ _ hδ0.ne']
          nlinarith [Real.pi_pos]
  exact one_add_sub_one_mul_add_pos hm hb hA0 hA1 hB

/-! ### The jet correction is an isotopy of the strip -/

/-- **The jet correction is an isotopy of the strip.** Let `α` be a `C¹` function of period `1`,
`β` differentiable, and `w` a compactly supported `C¹` profile with `w(0) = 0` and
`1 + (β(x) - 1) w'(u) > 0` for all `x` and `u`. For every `η > 0` and every small width `ε`, each
jet correction `K_t`, `t ∈ [0, 1]`, is a bijection of the plane with invertible differential,
mapping the strip `ℝ × [0, 1]` onto itself (and its complement onto its complement) and equal to
the identity outside the collar `|y| < η`. -/
theorem exists_pos_forall_bijective_stripJetCorrection (hα : ContDiff ℝ 1 α)
    (hαp : Periodic α 1) (hβ : Differentiable ℝ β) (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) (hw0 : w 0 = 0) (hpos : ∀ x u, 0 < 1 + (β x - 1) * deriv w u)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc (0 : ℝ) 1,
      Bijective (stripJetCorrection α β w ε t) ∧
      stripJetCorrection α β w ε t ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 ∧
      (∀ p : ℝ × ℝ, η ≤ |p.2| → stripJetCorrection α β w ε t p = p) ∧
      ∀ p, (fderiv ℝ (stripJetCorrection α β w ε t) p).IsInvertible := by
  -- The constants: `|w| ≤ W`, `|α'| ≤ A`, and `w` vanishes outside `(-R, R)`.
  have hαd : Differentiable ℝ α := hα.differentiable one_ne_zero
  have hwd : Differentiable ℝ w := hw.differentiable one_ne_zero
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hwc
  have hαp' : Periodic (deriv α) 1 := hαp.deriv
  obtain ⟨A, hA⟩ :=
    (hαp'.isBounded_of_continuous one_ne_zero (hα.continuous_deriv le_rfl)).exists_norm_le
  obtain ⟨R, hR, hwR⟩ := hwc.exists_pos_le_norm
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA _ (mem_range_self 0))
  refine ⟨min (min η 1 / R) (1 / (2 * (W * A + 1))), by positivity, fun ε hε t ht ↦ ?_⟩
  obtain ⟨hε0, hεle⟩ := hε
  -- The profile vanishes at heights at least `min η 1 ≥ R ε`.
  have hvan (y : ℝ) (hy : min η 1 ≤ |y|) : w (y / ε) = 0 := by
    have : R * ε ≤ min η 1 := by
      have := (le_div_iff₀' hR).1 (hεle.trans (min_le_left _ _))
      linarith
    exact hwR _ (by rw [Real.norm_eq_abs, abs_div, abs_of_pos hε0, le_div_iff₀ hε0]; linarith)
  -- The slope of the shear along horizontal lines is at least `1 / 2`.
  have hS (x y : ℝ) : 0 < 1 + t * deriv α x * (ε * w (y / ε)) := by
    have hα' : |deriv α x| ≤ A := by simpa using hA _ (mem_range_self x)
    have hw' : |w (y / ε)| ≤ W := by simpa using hW (y / ε)
    have ht' : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    have hε' : ε * (2 * (W * A + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (hεle.trans (min_le_right _ _))
    have : |t * deriv α x * (ε * w (y / ε))| ≤ 1 / 2 := by
      calc |t * deriv α x * (ε * w (y / ε))| = |t| * |deriv α x| * (ε * |w (y / ε)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε0]
        _ ≤ 1 * A * (ε * W) := by gcongr
        _ ≤ 1 / 2 := by nlinarith
    linarith [(abs_le.1 this).1]
  -- The slope of the rescaling along vertical lines is `(1 - t) + t (1 + (β(x) - 1) w'(y / ε))`.
  have hV (x y : ℝ) : 0 < 1 + t * (β x - 1) * deriv w (y / ε) := by
    have := hpos x (y / ε)
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · nlinarith [ht.2]
  refine ⟨(bijective_stripEdgeScaling hwd hwc hε0.ne' hV).comp
    (bijective_stripEdgeShear hαd hαp hS), ?_,
    fun p hp ↦ stripJetCorrection_of_eq_zero (hvan _ ((min_le_left _ _).trans hp)), fun p ↦ ?_⟩
  · exact preimage_stripJetCorrection_univ_prod_Icc hwd hε0.ne' hV hw0 (hvan 1 (by simp))
  · exact isInvertible_fderiv_stripJetCorrection hαd hβ hwd hε0.ne' hS hV p

/-- **Removing the first-order jet of a map of the strip along a boundary line.** Let `h` be a
`C^(n + 1)` map of the plane, `n ≥ 1`, commuting with the deck translations, fixing the line
`y = 0` pointwise and mapping the strip `ℝ × [0, 1]` into itself, with invertible differential
along the line. For every `η > 0` there are `C^n` data `α`, `β` of period `1`, a smooth profile `w`
with `w(0) = 0` and a width `ε > 0` such that the jet corrections `K_t`, `t ∈ [0, 1]`, are
bijections of the plane with invertible differential, mapping the strip onto itself and equal to
the identity outside the collar `|y| < η`, and `h ∘ K_1` is tangent to the identity along the
line. The family `K_t` is `C^n` jointly in `t` and the point
(`TauCeti.contDiff_stripJetCorrection`), fixes the line pointwise
(`TauCeti.stripJetCorrection_mk_zero`) and commutes with the deck translations
(`TauCeti.stripJetCorrection_add_int`); so `h ∘ K_t` deforms `h` into a map `h ∘ K_1` satisfying
the hypotheses `hfix` and `hedge` of `TauCeti.exists_pos_forall_injOn_stripCollarStraightening`.
Injectivity on the strip, which that theorem also requires, passes from `h` to `h ∘ K_1` because
`K_1` maps the strip bijectively onto itself. -/
theorem exists_stripJetCorrection_hasFDerivAt_comp_one {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (n + 1) h)
    (hper : ∀ (p : ℝ × ℝ) (k : ℤ), h (p + ((k : ℝ), 0)) = h p + ((k : ℝ), 0))
    (hfix : ∀ x : ℝ, h (x, 0) = (x, 0)) (hstrip : MapsTo h (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1))
    (hinv : ∀ x : ℝ, (fderiv ℝ h (x, 0)).IsInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ (α β w : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ n α ∧ ContDiff ℝ n β ∧ ContDiff ℝ ∞ w ∧
      Periodic α 1 ∧ Periodic β 1 ∧ w 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Bijective (stripJetCorrection α β w ε t) ∧
        stripJetCorrection α β w ε t ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 ∧
        (∀ p : ℝ × ℝ, η ≤ |p.2| → stripJetCorrection α β w ε t p = p) ∧
        ∀ p, (fderiv ℝ (stripJetCorrection α β w ε t) p).IsInvertible) ∧
      ∀ x : ℝ, HasFDerivAt (h ∘ stripJetCorrection α β w ε 1)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0) := by
  obtain ⟨α, β, hα, hβ, hαp, hβp, hβ0, hjet⟩ :=
    exists_periodic_fderiv_mk_zero_apply_eq hh hper hfix hstrip hinv
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  -- The continuous periodic function `β > 0` takes values in a compact range `[m, M]`, `m > 0`.
  have hrange := hβp.compact_of_continuous one_ne_zero hβ.continuous
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hrange.exists_isMinOn (range_nonempty β) continuousOn_id
  obtain ⟨M, hM⟩ := hrange.isBounded.bddAbove
  obtain ⟨w, hw, hwc, hw0, hw1, hwpos⟩ := exists_stripJetCorrection_profile (M := M) (hβ0 x₀)
  have hw₁ : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast le_top)
  obtain ⟨ε, hε, hK⟩ := exists_pos_forall_bijective_stripJetCorrection (hα.of_le hn) hαp
    (hβ.differentiable hn0) hw₁ hwc hw0
    (fun x u ↦ hwpos _ ⟨hx₀ (mem_range_self x), hM (mem_range_self x)⟩ u) hη
  refine ⟨α, β, w, ε, hε, hα, hβ, hw, hαp, hβp, hw0, fun t ht ↦ hK ε ⟨hε, le_rfl⟩ t ht,
    fun x ↦ ?_⟩
  exact hasFDerivAt_comp_stripJetCorrection_one_mk_zero (hh.differentiable (by simp) _) hfix
    (hjet x) (hα.differentiable hn0 x) (hβ.differentiable hn0 x) hw0 hw1 hε.ne'

end TauCeti
