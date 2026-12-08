/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Collar.JetRemoval
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Removing the first-order jet of a map of the strip along a segment

Let `h` be a `C¹` map of the plane fixing the segment `{0} × [0, 1]` pointwise and equal to the
identity on the collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the strip `ℝ × [0, 1]`, such as the
lift of a diffeomorphism of the closed annulus `(ℝ / ℤ) × [0, 1]` which is the identity near the
boundary and fixes a radial arc. Along the segment its differential is lower triangular,
`Dh (0, y) = [[b(y), 0], [c(y), 1]]`, and `b > 0` when the differential is invertible there. This
file deforms `h` into a map tangent to the identity along the segment, without changing it near
the boundary lines or away from the integer translates of the segment.

The deformation is `h ∘ K_t`, `t ∈ [0, 1]`, where `K_t = V_t ∘ S_t`
(`TauCeti.stripSegmentJetCorrection α β P t`) is the composite of the two triangular maps

* `S_t (x, y) = (x, y + t α(y) P(x))` (`TauCeti.stripSegmentShear`), a shear along the vertical
  lines, and
* `V_t (x, y) = (x + t (β(y) - 1) P(x), y)` (`TauCeti.stripSegmentScaling`), a rescaling of the
  horizontal lines near the integers.

Here `P` is a weight of period `1` with `P(0) = 0` and `P'(0) = 1`, supported near the integers,
and `α`, `β` are functions with `α = 0` and `β = 1` near `y = 0` and `y = 1`. Both maps fix the
vertical lines `x = k` through the zeros of `P` pointwise, commute with the deck translations
`(x, y) ↦ (x + 1, y)` (`TauCeti.stripSegmentJetCorrection_add_int`), and are the identity where
`P` vanishes and on the collars where `α = 0` and `β = 1`. Along the segment the differential of
`K_t` is `[[1 + t (β(y) - 1), 0], [t α(y), 1]]`
(`TauCeti.hasFDerivAt_stripSegmentJetCorrection_mk`). So when `Dh (0, y)` sends `(β(y), α(y))`
to the horizontal unit vector, that is `β = 1 / b` and `α = -c / b`, the map `h ∘ K_1` is tangent
to the identity along the segment
(`TauCeti.hasFDerivAt_comp_stripSegmentJetCorrection_one_zero_mk`).

Transposing coordinates, the shear `S_t` is an edge rescaling `TauCeti.stripEdgeScaling` and the
rescaling `V_t` is an edge shear `TauCeti.stripEdgeShear`, both with width `1`, so the
bijectivity and invertibility statements of the boundary-line jet removal of
`TauCeti.Geometry.Symplectic.Annulus.Collar.JetRemoval` apply to them. As there, the rescaling
`V_t` moves each horizontal line by a map of derivative `1 + t (β(y) - 1) P'(x)`, which does not
improve as the support of `P` shrinks; the weight is built from the profiles of
`TauCeti.exists_stripJetCorrection_profile` as `P(x) = ε w((x - round x) / ε)`
(`TauCeti.exists_stripSegmentJetCorrection_weight`), whose derivative takes only values of `w'`.

Finally `TauCeti.exists_stripSegmentJetCorrection_hasFDerivAt_comp_one` assembles these pieces:
for a `C^(n + 1)` map `h` as above, with `n ≥ 1`, it supplies `C^n` data `α`, `β` and a smooth
weight `P` for which the maps `K_t` form an isotopy of the strip, equal to the identity on the
collars and outside a prescribed neighbourhood of the segments `ℤ × [0, 1]`, ending at a map `K_1`
with `h ∘ K_1` tangent to the identity along the segment.

## Main definitions

* `TauCeti.stripSegmentShear α P t`: the shear `(x, y) ↦ (x, y + t α(y) P(x))`.
* `TauCeti.stripSegmentScaling β P t`: the rescaling `(x, y) ↦ (x + t (β(y) - 1) P(x), y)`.
* `TauCeti.stripSegmentJetCorrection α β P t`: their composite `K_t`.

## Main results

* `TauCeti.hasFDerivAt_stripSegmentJetCorrection_mk`: the differential of `K_t` along a vertical
  line through a zero of `P`.
* `TauCeti.hasFDerivAt_comp_stripSegmentJetCorrection_one_zero_mk`: `h ∘ K_1` is tangent to the
  identity along the segment when `Dh` sends `(β, α)` to `(1, 0)` there.
* `TauCeti.exists_fderiv_zero_mk_apply_eq`: such `α`, `β > 0` exist, equal to `0` and `1` near
  the boundary lines.
* `TauCeti.exists_stripSegmentJetCorrection_weight`: periodic weights with small values whose
  derivative takes only values of a given profile.
* `TauCeti.exists_pos_forall_bijective_stripSegmentJetCorrection`: for a small weight and
  `t ∈ [0, 1]`, the map `K_t` is a bijection of the plane preserving the strip, with invertible
  differential.
* `TauCeti.exists_stripSegmentJetCorrection_hasFDerivAt_comp_one`: the jet removal for a map `h`
  of the strip fixing the segment `{0} × [0, 1]` pointwise.

## References

* D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626.
-/

public section

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace TauCeti

/-- The **segment shear** `S_t (x, y) = (x, y + t α(y) P(x))` of the plane, with slope function
`α`, weight `P` and time `t`. It preserves every vertical line, and it is the identity on the
vertical lines through the zeros of `P`. -/
def stripSegmentShear (α P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + t * α p.2 * P p.1)

/-- The **segment rescaling** `V_t (x, y) = (x + t (β(y) - 1) P(x), y)` of the plane, with scale
function `β`, weight `P` and time `t`. It preserves every horizontal line, and when `P(0) = 0` and
`P'(0) = 1` it multiplies the horizontal direction along the line `x = 0` by `1 + t (β(y) - 1)`. -/
def stripSegmentScaling (β P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * (β p.2 - 1) * P p.1, p.2)

/-- The **segment jet correction** `K_t = V_t ∘ S_t` of the strip along the vertical lines through
the zeros of `P`: the segment shear followed by the segment rescaling. Along such a line its
differential is `[[1 + t (β(y) - 1), 0], [t α(y), 1]]`
(`TauCeti.hasFDerivAt_stripSegmentJetCorrection_mk`). -/
def stripSegmentJetCorrection (α β P : ℝ → ℝ) (t : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  stripSegmentScaling β P t ∘ stripSegmentShear α P t

variable {α β P : ℝ → ℝ} {t : ℝ}

/-- The defining formula of the segment shear. -/
theorem stripSegmentShear_apply (α P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    stripSegmentShear α P t p = (p.1, p.2 + t * α p.2 * P p.1) :=
  (rfl)

/-- The defining formula of the segment rescaling. -/
theorem stripSegmentScaling_apply (β P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    stripSegmentScaling β P t p = (p.1 + t * (β p.2 - 1) * P p.1, p.2) :=
  (rfl)

/-- The segment jet correction is the composite of the segment rescaling with the segment
shear. -/
theorem stripSegmentJetCorrection_def (α β P : ℝ → ℝ) (t : ℝ) :
    stripSegmentJetCorrection α β P t = stripSegmentScaling β P t ∘ stripSegmentShear α P t :=
  (rfl)

/-- The segment jet correction is the segment shear followed by the segment rescaling. -/
theorem stripSegmentJetCorrection_apply (α β P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    stripSegmentJetCorrection α β P t p =
      stripSegmentScaling β P t (stripSegmentShear α P t p) :=
  (rfl)

/-- The segment shear preserves every vertical line. -/
@[simp]
theorem stripSegmentShear_fst (α P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (stripSegmentShear α P t p).1 = p.1 :=
  (rfl)

/-- The segment rescaling preserves every horizontal line. -/
@[simp]
theorem stripSegmentScaling_snd (β P : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    (stripSegmentScaling β P t p).2 = p.2 :=
  (rfl)

/-- Transposing coordinates, the segment shear is an edge rescaling of width `1`. -/
theorem stripSegmentShear_eq_stripEdgeScaling (α P : ℝ → ℝ) (t : ℝ) :
    stripSegmentShear α P t = stripEdgeScaling (fun x ↦ P x + 1) α 1 t := by
  funext p
  simp only [stripSegmentShear_apply, stripEdgeScaling_apply, add_sub_cancel_right, div_one,
    one_mul]
  ring_nf

/-- Transposing coordinates, the segment rescaling is an edge shear of width `1`. -/
theorem stripSegmentScaling_eq_stripEdgeShear (β P : ℝ → ℝ) (t : ℝ) :
    stripSegmentScaling β P t = stripEdgeShear P (fun y ↦ β y - 1) 1 t := by
  funext p
  simp only [stripSegmentScaling_apply, stripEdgeShear_apply, div_one, one_mul]
  ring_nf

/-- At time `0` the segment jet correction is the identity. -/
@[simp]
theorem stripSegmentJetCorrection_zero (α β P : ℝ → ℝ) :
    stripSegmentJetCorrection α β P 0 = id := by
  ext1 p
  simp [stripSegmentJetCorrection_apply, stripSegmentShear_apply, stripSegmentScaling_apply]

/-- Where the weight vanishes, the segment jet correction is the identity. -/
theorem stripSegmentJetCorrection_of_eq_zero {p : ℝ × ℝ} (hp : P p.1 = 0) :
    stripSegmentJetCorrection α β P t p = p := by
  simp [stripSegmentJetCorrection_apply, stripSegmentShear_apply, stripSegmentScaling_apply, hp]

/-- On the horizontal lines where `α = 0` and `β = 1`, the segment jet correction is the
identity. -/
theorem stripSegmentJetCorrection_of_eq {p : ℝ × ℝ} (hα : α p.2 = 0) (hβ : β p.2 = 1) :
    stripSegmentJetCorrection α β P t p = p := by
  simp [stripSegmentJetCorrection_apply, stripSegmentShear_apply, stripSegmentScaling_apply, hα,
    hβ]

/-- The segment jet correction for a weight of period `1` commutes with the deck translations. -/
theorem stripSegmentJetCorrection_add_int (hP : Periodic P 1) (p : ℝ × ℝ) (k : ℤ) :
    stripSegmentJetCorrection α β P t (p + ((k : ℝ), 0)) =
      stripSegmentJetCorrection α β P t p + ((k : ℝ), 0) := by
  have hP' : P (p.1 + k) = P p.1 := by simpa using hP.int_mul k p.1
  simp only [stripSegmentJetCorrection_apply, stripSegmentShear_apply, stripSegmentScaling_apply,
    Prod.fst_add, Prod.snd_add, add_zero, hP', Prod.mk_add_mk]
  ext
  · simp only
    ring
  · simp

/-- The segment jet correction fixes the vertical lines `x = k`, `k ∈ ℤ`, pointwise for a weight
of period `1` vanishing at `0`. -/
theorem stripSegmentJetCorrection_intCast_mk (hP : Periodic P 1) (hP0 : P 0 = 0) (k : ℤ)
    (y : ℝ) : stripSegmentJetCorrection α β P t ((k : ℝ), y) = ((k : ℝ), y) :=
  stripSegmentJetCorrection_of_eq_zero (by simpa using (hP.int_mul_eq k).trans hP0)

/-- The segment jet correction is `C^n` jointly in the time and the point when `α`, `β` and the
weight are. -/
theorem contDiff_stripSegmentJetCorrection {n : WithTop ℕ∞} (hα : ContDiff ℝ n α)
    (hβ : ContDiff ℝ n β) (hP : ContDiff ℝ n P) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ ↦ stripSegmentJetCorrection α β P q.1 q.2 := by
  simp only [stripSegmentJetCorrection_apply, stripSegmentShear_apply, stripSegmentScaling_apply]
  fun_prop

/-! ### The two triangular factors -/

/-- The segment shear is differentiable at `p` when `α` is differentiable at `p.2` and the weight
at `p.1`. -/
theorem differentiableAt_stripSegmentShear {p : ℝ × ℝ} (hα : DifferentiableAt ℝ α p.2)
    (hP : DifferentiableAt ℝ P p.1) : DifferentiableAt ℝ (stripSegmentShear α P t) p := by
  rw [show stripSegmentShear α P t = _ from funext (stripSegmentShear_apply α P t)]
  exact differentiableAt_fst.prodMk (differentiableAt_snd.add
    (((hα.comp p differentiableAt_snd).const_mul t).mul (hP.comp p differentiableAt_fst)))

/-- The segment rescaling is differentiable at `p` when `β` is differentiable at `p.2` and the
weight at `p.1`. -/
theorem differentiableAt_stripSegmentScaling {p : ℝ × ℝ} (hβ : DifferentiableAt ℝ β p.2)
    (hP : DifferentiableAt ℝ P p.1) : DifferentiableAt ℝ (stripSegmentScaling β P t) p := by
  rw [show stripSegmentScaling β P t = _ from funext (stripSegmentScaling_apply β P t)]
  exact (differentiableAt_fst.add ((((hβ.comp p differentiableAt_snd).sub_const 1).const_mul
    t).mul (hP.comp p differentiableAt_fst))).prodMk differentiableAt_snd

/-- The derivative of the segment shear along a vertical line is `1 + t P(x) α'(y)`. -/
theorem hasDerivAt_stripSegmentShear_snd {y : ℝ} (hα : DifferentiableAt ℝ α y) (t x : ℝ) :
    HasDerivAt (fun y ↦ (stripSegmentShear α P t (x, y)).2) (1 + t * P x * deriv α y) y := by
  have h : HasDerivAt (fun y ↦ y + t * α y * P x) (1 + t * deriv α y * P x) y :=
    (hasDerivAt_id' y).add ((hα.hasDerivAt.const_mul t).mul_const (P x))
  simpa only [stripSegmentShear_apply, mul_right_comm t] using h

/-- Where its derivative `1 + t P(x) α'(y)` is positive, the segment shear is strictly increasing
along the vertical line through `x`. -/
theorem strictMono_stripSegmentShear_snd (hα : Differentiable ℝ α) {x : ℝ}
    (hpos : ∀ y, 0 < 1 + t * P x * deriv α y) :
    StrictMono fun y ↦ (stripSegmentShear α P t (x, y)).2 :=
  strictMono_of_deriv_pos fun y ↦ (hasDerivAt_stripSegmentShear_snd (hα y) t x).deriv ▸ hpos y

/-- For a compactly supported slope function and a positive derivative `1 + t P(x) α'(y)`, the
segment shear is a bijection of the plane: along each vertical line it is strictly increasing and
moves points by a bounded amount. -/
theorem bijective_stripSegmentShear (hα : Differentiable ℝ α) (hαc : HasCompactSupport α)
    (hpos : ∀ x y, 0 < 1 + t * P x * deriv α y) : Bijective (stripSegmentShear α P t) := by
  rw [stripSegmentShear_eq_stripEdgeScaling]
  exact bijective_stripEdgeScaling hα hαc one_ne_zero fun x y ↦ by simpa using hpos x y

/-- For a weight of period `1` and a positive derivative `1 + t (β(y) - 1) P'(x)`, the segment
rescaling is a bijection of the plane: along each horizontal line it is a strictly increasing
continuous lift of a degree one circle map. -/
theorem bijective_stripSegmentScaling (hP : Differentiable ℝ P) (hPp : Periodic P 1)
    (hpos : ∀ x y, 0 < 1 + t * (β y - 1) * deriv P x) : Bijective (stripSegmentScaling β P t) := by
  rw [stripSegmentScaling_eq_stripEdgeShear]
  exact bijective_stripEdgeShear hP hPp fun x y ↦ by
    simpa only [div_one, one_mul, mul_right_comm t] using hpos x y

/-- When the segment shear is increasing along the vertical lines and the slope function vanishes
at `0` and `1`, the preimage of the strip `ℝ × [0, 1]` under the segment jet correction is the
strip, so it maps the strip into itself and its complement into its complement: along each
vertical line the shear fixes the heights `0` and `1`. -/
theorem preimage_stripSegmentJetCorrection_univ_prod_Icc (hα : Differentiable ℝ α)
    (hpos : ∀ x y, 0 < 1 + t * P x * deriv α y) (hα0 : α 0 = 0) (hα1 : α 1 = 0) :
    stripSegmentJetCorrection α β P t ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 := by
  ext ⟨x, y⟩
  have hmono := strictMono_stripSegmentShear_snd hα (hpos x)
  have e₀ := hmono.le_iff_le (a := 0) (b := y)
  have e₁ := hmono.le_iff_le (a := y) (b := 1)
  simp only [stripSegmentShear_apply, hα0, hα1, mul_zero, zero_mul, add_zero] at e₀ e₁
  simp only [mem_preimage, mem_prod, mem_univ, true_and, stripSegmentJetCorrection_apply,
    stripSegmentScaling_snd, mem_Icc]
  exact and_congr e₀ e₁

/-- When the slopes `1 + t P(x) α'(y)` of the segment shear and `1 + t (β(y) - 1) P'(x)` of the
segment rescaling are nonzero, the segment jet correction has invertible differential
everywhere. -/
theorem isInvertible_fderiv_stripSegmentJetCorrection (hα : Differentiable ℝ α)
    (hβ : Differentiable ℝ β) (hP : Differentiable ℝ P)
    (hS : ∀ x y, 1 + t * P x * deriv α y ≠ 0) (hV : ∀ x y, 1 + t * (β y - 1) * deriv P x ≠ 0)
    (p : ℝ × ℝ) : (fderiv ℝ (stripSegmentJetCorrection α β P t) p).IsInvertible := by
  rw [stripSegmentJetCorrection_def, fderiv_comp p (differentiableAt_stripSegmentScaling (hβ _)
    (hP _)) (differentiableAt_stripSegmentShear (hα _) (hP _))]
  have hV' : (fderiv ℝ (stripSegmentScaling β P t) (stripSegmentShear α P t p)).IsInvertible := by
    rw [stripSegmentScaling_eq_stripEdgeShear]
    exact isInvertible_fderiv_stripEdgeShear (hP _) ((hβ _).sub_const 1) (by
      simpa only [div_one, one_mul, mul_right_comm t] using hV _ _)
  have hS' : (fderiv ℝ (stripSegmentShear α P t) p).IsInvertible := by
    rw [stripSegmentShear_eq_stripEdgeScaling]
    exact isInvertible_fderiv_stripEdgeScaling ((hP _).add_const 1) (hα _) one_ne_zero (by
      simpa using hS _ _)
  exact hV'.comp hS'

/-! ### The differential along a vertical line -/

/-- Along the horizontal line through a point `(x, y)` with `P(x) = 0` and `P'(x) = 1`, the
segment jet correction has velocity `(1 + t (β(y) - 1), t α(y))` at `(x, y)`. -/
private theorem hasDerivAt_stripSegmentJetCorrection_mk_fst {x y : ℝ}
    (hβ : DifferentiableAt ℝ β y) (hP0 : P x = 0) (hP1 : HasDerivAt P 1 x) :
    HasDerivAt (fun s ↦ stripSegmentJetCorrection α β P t (s, y))
      (1 + t * (β y - 1), t * α y) x := by
  have hg : HasDerivAt (fun s ↦ y + t * α y * P s) (t * α y * 1) x :=
    (hP1.const_mul (t * α y)).const_add y
  have hgx : y = y + t * α y * P x := by simp [hP0]
  have hA := ((hβ.hasDerivAt.comp_of_eq x hg hgx).sub_const 1).mul hP1
  have h₁ : HasDerivAt (fun s ↦ s + t * ((β (y + t * α y * P s) - 1) * P s)) _ x :=
    (hasDerivAt_id' x).add (hA.const_mul t)
  simp only [stripSegmentJetCorrection_apply, stripSegmentShear_apply, stripSegmentScaling_apply]
  convert h₁.prodMk hg using 1
  · funext s
    simp only [mul_assoc]
  · simp [hP0]

/-- **The differential of the segment jet correction along a vertical line.** At a point `(x, y)`
with `P(x) = 0` and `P'(x) = 1`, such as `(0, y)`, the segment jet correction has differential
`v ↦ v + v.1 (t (β(y) - 1), t α(y))`, the lower triangular matrix
`[[1 + t (β(y) - 1), 0], [t α(y), 1]]`. -/
theorem hasFDerivAt_stripSegmentJetCorrection_mk {x y : ℝ} (hα : DifferentiableAt ℝ α y)
    (hβ : DifferentiableAt ℝ β y) (hP0 : P x = 0) (hP1 : HasDerivAt P 1 x) :
    HasFDerivAt (stripSegmentJetCorrection α β P t)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((t * (β y - 1), t * α y) : ℝ × ℝ))
      (x, y) := by
  have hS0 : stripSegmentShear α P t (x, y) = (x, y) := by simp [stripSegmentShear_apply, hP0]
  have hd : DifferentiableAt ℝ (stripSegmentJetCorrection α β P t) (x, y) := by
    have hV := differentiableAt_stripSegmentScaling (p := (x, y)) (t := t) hβ
      hP1.differentiableAt
    rw [← hS0] at hV
    exact hV.comp (x, y) (differentiableAt_stripSegmentShear hα hP1.differentiableAt)
  have hL := hd.hasFDerivAt
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  -- The differential is determined by its values on `(1, 0)` and `(0, 1)`.
  have h₁ := (hasDerivAt_slice_left hd).unique
    (hasDerivAt_stripSegmentJetCorrection_mk_fst (α := α) (t := t) hβ hP0 hP1)
  have h₂ := (hasDerivAt_slice_right hd).unique ((hasDerivAt_prodMk_right x y).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ stripSegmentJetCorrection_of_eq_zero (p := (x, s)) hP0))
  obtain ⟨a, b⟩ := v
  rw [(fderiv ℝ (stripSegmentJetCorrection α β P t) (x, y)).apply_mk_eq_smul_add_smul, h₁, h₂]
  ext <;> simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', Prod.smul_mk, smul_eq_mul,
    mul_one, mul_zero, Prod.mk_add_mk, add_zero]
  · ring
  · ring

/-- **The segment jet correction removes the first-order jet.** Let `h` fix `(0, y)` and be
differentiable there, with `Dh (0, y)` fixing the vertical unit vector `(0, 1)` and sending
`(β(y), α(y))` to the horizontal unit vector `(1, 0)`. Then `h ∘ K_1` is tangent to the identity at
`(0, y)` for a weight with `P(0) = 0` and `P'(0) = 1`. -/
theorem hasFDerivAt_comp_stripSegmentJetCorrection_one_zero_mk {h : ℝ × ℝ → ℝ × ℝ} {y : ℝ}
    (hh : DifferentiableAt ℝ h (0, y)) (hcol : fderiv ℝ h (0, y) (0, 1) = (0, 1))
    (hjet : fderiv ℝ h (0, y) (β y, α y) = (1, 0)) (hα : DifferentiableAt ℝ α y)
    (hβ : DifferentiableAt ℝ β y) (hP0 : P 0 = 0) (hP1 : HasDerivAt P 1 0) :
    HasFDerivAt (h ∘ stripSegmentJetCorrection α β P 1) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (0, y) := by
  have hK := hasFDerivAt_stripSegmentJetCorrection_mk (t := 1) hα hβ hP0 hP1
  have hh' : HasFDerivAt h (fderiv ℝ h (0, y)) (stripSegmentJetCorrection α β P 1 (0, y)) := by
    rw [stripSegmentJetCorrection_of_eq_zero (by simpa using hP0)]
    exact hh.hasFDerivAt
  refine (hh'.comp (0, y) hK).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv : v + v.1 • ((1 * (β y - 1), 1 * α y) : ℝ × ℝ) =
      v.1 • ((β y, α y) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    obtain ⟨a, b⟩ := v
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst']
  rw [hv, map_add, map_smul, map_smul, hjet, hcol]
  ext <;> simp

/-! ### The inverse horizontal jet -/

/-- A function equal to `f` on `[0, 1]` and to `0` outside is `C^n` when `f` is `C^n` on `(0, 1)`
and vanishes on the collars `[0, δ]` and `[1 - δ, 1]`. -/
private theorem contDiff_ite_mem_Icc {n : WithTop ℕ∞} {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ y ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ n f y)
    (h0 : ∀ y ∈ Icc (0 : ℝ) 1, y ≤ δ ∨ 1 - δ ≤ y → f y = 0) :
    ContDiff ℝ n fun y ↦ if y ∈ Icc (0 : ℝ) 1 then f y else 0 := by
  have hzero (y : ℝ) (hy : y ≤ δ ∨ 1 - δ ≤ y) : (if y ∈ Icc (0 : ℝ) 1 then f y else 0) = 0 := by
    split_ifs with h
    exacts [h0 y h hy, rfl]
  refine contDiff_iff_contDiffAt.2 fun y₀ ↦ ?_
  rcases lt_or_ge y₀ δ with hy₀ | hy₀
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_lt_nhds hy₀ |>.mono fun y hy ↦ hzero y (Or.inl hy.le))
  rcases lt_or_ge (1 - δ) y₀ with hy₁ | hy₁
  · exact contDiffAt_const.congr_of_eventuallyEq
      (eventually_gt_nhds hy₁ |>.mono fun y hy ↦ hzero y (Or.inr hy.le))
  · have hmem : y₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine (hf y₀ hmem).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
    simp only [Ioo_subset_Icc_self hy, ↓reduceIte]

/-- A map fixing the segment `{0} × [0, 1]` pointwise has differential fixing its direction
`(0, 1)` at the points of the segment where it is differentiable. -/
private theorem fderiv_zero_mk_apply_zero_one {h : ℝ × ℝ → ℝ × ℝ} {y : ℝ}
    (hh : DifferentiableAt ℝ h (0, y)) (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y))
    (hy : y ∈ Icc (0 : ℝ) 1) : fderiv ℝ h (0, y) (0, 1) = (0, 1) := by
  have h₁ := (hasDerivAt_slice_right hh).hasDerivWithinAt (s := Icc 0 1)
  have h₂ : HasDerivWithinAt (fun s ↦ h (0, s)) ((0 : ℝ), (1 : ℝ)) (Icc 0 1) y :=
    (hasDerivAt_prodMk_right (0 : ℝ) y).hasDerivWithinAt.congr (fun s hs ↦ hseg s hs) (hseg y hy)
  exact (uniqueDiffOn_Icc zero_lt_one y hy).eq_deriv _ h₁ h₂

/-- A map equal to the identity on the collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the strip has
differential fixing the horizontal direction `(1, 0)` at the points `(0, y)` of the collars. -/
private theorem fderiv_zero_mk_apply_one_zero_of_collar {h : ℝ × ℝ → ℝ × ℝ} {y δ : ℝ}
    (hh : DifferentiableAt ℝ h (0, y))
    (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → h p = p)
    (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ δ ∨ 1 - δ ≤ y) : fderiv ℝ h (0, y) (1, 0) = (1, 0) := by
  rw [fderiv_apply_mk_one_zero hh]
  have : (fun s ↦ h (s, (0, y).2)) = fun s ↦ (s, y) :=
    funext fun s ↦ hcollar (s, y) (mk_mem_prod (mem_univ s) hy) hyc
  rw [this]
  exact (hasDerivAt_prodMk_left (0 : ℝ) y).deriv

/-- For a `C¹` map fixing the segment `{0} × [0, 1]` pointwise, equal to the identity on the
collars of the strip and with invertible differential along the segment, the horizontal
component `b(y)` of `Dh (0, y) (1, 0)` is positive for `y ∈ [0, 1]`: invertibility rules out
`b(y) = 0`, which would give `(1, 0)` and `(0, c(y))` the same image, and `b(0) = 1`. -/
private theorem fst_fderiv_zero_mk_apply_one_zero_pos {h : ℝ × ℝ → ℝ × ℝ} {y δ : ℝ}
    (hh : ContDiff ℝ 1 h) (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) (hδ : 0 < δ)
    (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → h p = p)
    (hinv : ∀ y ∈ Icc (0 : ℝ) 1, (fderiv ℝ h (0, y)).IsInvertible) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 < (fderiv ℝ h (0, y) (1, 0)).1 := by
  have hd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hb₀ (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : (fderiv ℝ h (0, z) (1, 0)).1 ≠ 0 := fun h0 ↦ by
    have heq : fderiv ℝ h (0, z) (1, 0) =
        fderiv ℝ h (0, z) ((fderiv ℝ h (0, z) (1, 0)).2 • (0, 1)) := by
      rw [map_smul, fderiv_zero_mk_apply_zero_one (hd _) hseg hz]
      ext <;> simp [h0]
    simpa using congrArg Prod.fst ((hinv z hz).injective heq)
  have hc : Continuous fun z : ℝ ↦ (fderiv ℝ h (0, z) (1, 0)).1 :=
    (((hh.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const).fst
  by_contra! hneg
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy.1 hc.continuousOn
    ⟨hneg, by rw [fderiv_zero_mk_apply_one_zero_of_collar (hd _) hcollar
      (left_mem_Icc.2 zero_le_one) (Or.inl hδ.le)]; exact zero_le_one⟩
  exact hb₀ z ⟨hz.1, hz.2.trans hy.2⟩ hz0

/-- **The inverse horizontal jet of a map of the strip along a segment.** Let `h` be a
`C^(n + 1)` map of the plane fixing the segment `{0} × [0, 1]` pointwise, equal to the identity on
the collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the strip and with invertible differential along
the segment. Then there are `C^n` functions `α`, `β`, with `β > 0` and with `α = 0`, `β = 1` on
`y ≤ δ` and on `y ≥ 1 - δ`, such that `Dh (0, y)` sends `(β(y), α(y))` to the horizontal unit
vector `(1, 0)` for `y ∈ [0, 1]`. Writing `Dh (0, y) (1, 0) = (b(y), c(y))`, they are `β = 1 / b`
and `α = -c / b` on `[0, 1]`; here `b ≠ 0` because `Dh (0, y)` is invertible and fixes `(0, 1)`,
and `b > 0` because `b = 1` on the collars. -/
theorem exists_fderiv_zero_mk_apply_eq {n : WithTop ℕ∞} {h : ℝ × ℝ → ℝ × ℝ}
    (hh : ContDiff ℝ (n + 1) h) (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) {δ : ℝ}
    (hδ : 0 < δ) (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → h p = p)
    (hinv : ∀ y ∈ Icc (0 : ℝ) 1, (fderiv ℝ h (0, y)).IsInvertible) :
    ∃ α β : ℝ → ℝ, ContDiff ℝ n α ∧ ContDiff ℝ n β ∧ (∀ y, 0 < β y) ∧
      (∀ y, y ≤ δ ∨ 1 - δ ≤ y → α y = 0 ∧ β y = 1) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, fderiv ℝ h (0, y) (β y, α y) = (1, 0) := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  -- The horizontal column `N(y) = Dh (0, y) (1, 0) = (b(y), c(y))` of the differential.
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ × ℝ, ∀ y, N y = fderiv ℝ h (0, y) (1, 0) := ⟨_, fun _ ↦ rfl⟩
  have hNc : ContDiff ℝ n N := by
    rw [funext hN]
    exact ((hh.fderiv_right le_rfl).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const
  have hcol (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : fderiv ℝ h (0, y) (0, 1) = (0, 1) :=
    fderiv_zero_mk_apply_zero_one (hd _) hseg hy
  have hN₁ (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hyc : y ≤ δ ∨ 1 - δ ≤ y) : N y = (1, 0) := by
    rw [hN]
    exact fderiv_zero_mk_apply_one_zero_of_collar (hd _) hcollar hy hyc
  have hb (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 < (N y).1 := by
    rw [hN]
    exact fst_fderiv_zero_mk_apply_one_zero_pos (hh.of_le le_add_self) hseg hδ hcollar hinv hy
  have hcd (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ n f) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      ContDiffAt ℝ n (fun y ↦ f (N y) / (N y).1) y :=
    (hf.comp hNc).contDiffAt.div hNc.fst.contDiffAt (hb y (Ioo_subset_Icc_self hy)).ne'
  refine ⟨fun y ↦ if y ∈ Icc (0 : ℝ) 1 then -(N y).2 / (N y).1 else 0,
    fun y ↦ 1 + if y ∈ Icc (0 : ℝ) 1 then 1 / (N y).1 - 1 else 0,
    contDiff_ite_mem_Icc hδ (hcd (fun z ↦ -z.2) (by fun_prop)) fun y hy hyc ↦ by
      simp [hN₁ y hy hyc],
    contDiff_const.add (contDiff_ite_mem_Icc hδ (fun y hy ↦ (hcd (fun _ ↦ 1) contDiff_const y
      hy).sub contDiffAt_const) fun y hy hyc ↦ by simp [hN₁ y hy hyc]),
    fun y ↦ ?_, fun y hyc ↦ ?_, fun y hy ↦ ?_⟩
  · dsimp only
    split_ifs with hy
    · have := hb y hy
      simp only [add_sub_cancel]
      positivity
    · simp
  · dsimp only
    split_ifs with hy
    · simp [hN₁ y hy hyc]
    · simp
  · simp only [hy, ↓reduceIte, add_sub_cancel]
    have hb' := (hb y hy).ne'
    rw [(fderiv ℝ h (0, y)).apply_mk_eq_smul_add_smul, hcol y hy, ← hN]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      field_simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      field_simp
      ring

/-! ### Weights -/

/-- Where a profile `w` vanishes at distance at least `R` from `0`, with `R ε < 1 / 2`, the
periodic weight `x ↦ ε w((x - round x) / ε)` agrees near each `x₀` with the rescaled profile
centred at the integer `round x₀`. -/
private theorem eventuallyEq_mul_comp_sub_round {w : ℝ → ℝ} {R ε : ℝ} (hε : 0 < ε)
    (hεR : R * ε < 1 / 2) (hwR : ∀ u : ℝ, R ≤ ‖u‖ → w u = 0) (x₀ : ℝ) :
    (fun x ↦ ε * w ((x - round x) / ε)) =ᶠ[𝓝 x₀] fun x ↦ ε * w ((x - round x₀) / ε) := by
  have hvan (u : ℝ) (hu : R * ε ≤ |u|) : w (u / ε) = 0 :=
    hwR _ (by rw [Real.norm_eq_abs, abs_div, abs_of_pos hε, le_div_iff₀ hε]; linarith)
  filter_upwards [Metric.ball_mem_nhds x₀ (sub_pos.2 hεR)] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  by_cases hr : round x = round x₀
  · simp [hr]
  -- Otherwise `x` is close to a half-integer, where both expressions vanish.
  have h1 : (1 : ℝ) ≤ |(round x : ℝ) - round x₀| := by
    have : (1 : ℤ) ≤ |round x - round x₀| := Int.one_le_abs (sub_ne_zero.2 hr)
    exact_mod_cast this
  have h₁ := abs_sub_round x
  have h₂ := abs_sub_round x₀
  have h₃ := abs_sub_le (round x : ℝ) x (round x₀)
  have h₄ := abs_sub_le x x₀ (round x₀)
  rw [abs_sub_comm (round x : ℝ) x] at h₃
  have hx₁ : R * ε ≤ |x - round x| := by linarith
  have hx₂ : R * ε ≤ |x - round x₀| := by linarith
  simp [hvan _ hx₁, hvan _ hx₂]

/-- **Weights for the segment jet correction.** Let `w` be a smooth compactly supported profile
with `w(0) = 0` and `w'(0) = 1`. For every bound `κ > 0` and every width `η > 0` there is a smooth
weight `P` of period `1` with `P(0) = 0`, `P'(0) = 1` and `|P| ≤ κ`, vanishing at distance at
least `η` from the integers, whose derivative takes only values of `w'`. It is
`P(x) = ε w((x - round x) / ε)` for a small `ε > 0`. -/
theorem exists_stripSegmentJetCorrection_weight {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hw0 : w 0 = 0) (hw1 : deriv w 0 = 1) {κ η : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ Periodic P 1 ∧ P 0 = 0 ∧ HasDerivAt P 1 0 ∧
      (∀ x, |P x| ≤ κ) ∧ (∀ x, ∃ u, deriv P x = deriv w u) ∧
      ∀ x : ℝ, η ≤ |x - round x| → P x = 0 := by
  -- The constants: `|w| ≤ W`, and `w` vanishes outside `(-R, R)`.
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hwc
  obtain ⟨R, hR, hwR⟩ := hwc.exists_pos_le_norm
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  -- A width `ε` with `R ε < min η (1 / 2)` and `W ε ≤ κ`.
  set ε := min (min η (1 / 2) / (2 * R)) (κ / (W + 1))
  have hε0 : 0 < ε := by positivity
  have hεR : R * ε < min η (1 / 2) := by
    have : ε ≤ min η (1 / 2) / (2 * R) := min_le_left _ _
    have h2 : R * ε ≤ min η (1 / 2) / 2 := by
      calc R * ε ≤ R * (min η (1 / 2) / (2 * R)) := by gcongr
        _ = min η (1 / 2) / 2 := by field_simp
    have : 0 < min η (1 / 2) := by positivity
    linarith
  have hεW : ε * W ≤ κ := by
    have : ε ≤ κ / (W + 1) := min_le_right _ _
    calc ε * W ≤ κ / (W + 1) * W := by gcongr
      _ ≤ κ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  set P : ℝ → ℝ := fun x ↦ ε * w ((x - round x) / ε) with hP
  have hloc := eventuallyEq_mul_comp_sub_round hε0
    (hεR.trans_le (min_le_right η (1 / 2))) hwR
  have hderiv (x₀ : ℝ) : HasDerivAt P (deriv w ((x₀ - round x₀) / ε)) x₀ := by
    have hw' := (hw.differentiable (by simp) ((x₀ - round x₀) / ε)).hasDerivAt
    have hg : HasDerivAt (fun x ↦ (x - round x₀) / ε) (1 / ε) x₀ :=
      ((hasDerivAt_id' x₀).sub_const _).div_const ε
    have := (hw'.comp x₀ hg).const_mul ε
    rw [show ε * (deriv w ((x₀ - round x₀) / ε) * (1 / ε)) = deriv w ((x₀ - round x₀) / ε) by
      field_simp] at this
    exact this.congr_of_eventuallyEq (hloc x₀)
  refine ⟨P, contDiff_iff_contDiffAt.2 fun x₀ ↦ ?_, fun x ↦ ?_, by simp [hP, hw0], ?_,
    fun x ↦ ?_, fun x ↦ ⟨_, (hderiv x).deriv⟩, fun x hx ↦ ?_⟩
  · exact (contDiffAt_const.mul (hw.contDiffAt.comp x₀
      ((contDiffAt_id.sub contDiffAt_const).div_const ε))).congr_of_eventuallyEq (hloc x₀)
  · simp [hP, round_add_one]
  · simpa [hw1] using hderiv 0
  · rw [hP, abs_mul, abs_of_pos hε0]
    exact (mul_le_mul_of_nonneg_left (by simpa using hW _) hε0.le).trans hεW
  · refine mul_eq_zero_of_right _ (hwR _ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hε0, le_div_iff₀ hε0]
    linarith [min_le_left η (1 / 2)]

/-! ### The segment jet correction is an isotopy of the strip -/

/-- **The segment jet correction is an isotopy of the strip.** Let `α` be a compactly supported
`C¹` function vanishing at `0` and `1`, and `β` differentiable. There is a bound `κ > 0` such that
for every differentiable weight `P` of period `1` with `|P| ≤ κ` and `1 + (β(y) - 1) P'(x) > 0` for
all `x` and `y`, each segment jet correction `K_t`, `t ∈ [0, 1]`, is a bijection of the plane with
invertible differential, mapping the strip `ℝ × [0, 1]` onto itself (and its complement onto its
complement). -/
theorem exists_pos_forall_bijective_stripSegmentJetCorrection (hα : ContDiff ℝ 1 α)
    (hαc : HasCompactSupport α) (hα0 : α 0 = 0) (hα1 : α 1 = 0) (hβ : Differentiable ℝ β) :
    ∃ κ > 0, ∀ P : ℝ → ℝ, Differentiable ℝ P → Periodic P 1 → (∀ x, |P x| ≤ κ) →
      (∀ x y, 0 < 1 + (β y - 1) * deriv P x) → ∀ t ∈ Icc (0 : ℝ) 1,
        Bijective (stripSegmentJetCorrection α β P t) ∧
        stripSegmentJetCorrection α β P t ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 ∧
        ∀ p, (fderiv ℝ (stripSegmentJetCorrection α β P t) p).IsInvertible := by
  -- The constant: `|α'| ≤ A`.
  have hαd : Differentiable ℝ α := hα.differentiable one_ne_zero
  obtain ⟨A, hA⟩ := (hα.continuous_deriv le_rfl).bounded_above_of_compact_support hαc.deriv
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨1 / (2 * (A + 1)), by positivity, fun P hP hPp hPκ hpos t ht ↦ ?_⟩
  -- The slope of the shear along vertical lines is at least `1 / 2`.
  have hS (x y : ℝ) : 0 < 1 + t * P x * deriv α y := by
    have hα' : |deriv α y| ≤ A := by simpa using hA y
    have ht' : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    have hκA : 1 / (2 * (A + 1)) * A ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    have : |t * P x * deriv α y| ≤ 1 / 2 := by
      calc |t * P x * deriv α y| = |t| * |P x| * |deriv α y| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (1 / (2 * (A + 1))) * A := by gcongr; exact hPκ x
        _ ≤ 1 / 2 := by linarith
    linarith [(abs_le.1 this).1]
  -- The slope of the rescaling along horizontal lines is
  -- `(1 - t) + t (1 + (β(y) - 1) P'(x))`.
  have hV (x y : ℝ) : 0 < 1 + t * (β y - 1) * deriv P x := by
    have := hpos x y
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · nlinarith [ht.2]
  refine ⟨(bijective_stripSegmentScaling hP hPp hV).comp (bijective_stripSegmentShear hαd hαc hS),
    preimage_stripSegmentJetCorrection_univ_prod_Icc hαd hS hα0 hα1, fun p ↦ ?_⟩
  exact isInvertible_fderiv_stripSegmentJetCorrection hαd hβ hP (fun x y ↦ (hS x y).ne')
    (fun x y ↦ (hV x y).ne') p

/-- **Removing the first-order jet of a map of the strip along a segment.** Let `h` be a
`C^(n + 1)` map of the plane, `n ≥ 1`, fixing the segment `{0} × [0, 1]` pointwise, equal to the
identity on the collars `ℝ × [0, δ]` and `ℝ × [1 - δ, 1]` of the strip `ℝ × [0, 1]`, with invertible
differential along the segment. For every `η > 0` there are `C^n` data `α`, `β` and a smooth weight
`P` of period `1` with `P(0) = 0` such that the segment jet corrections `K_t`, `t ∈ [0, 1]`, are
bijections of the plane with invertible differential, mapping the strip onto itself, equal to the
identity at distance at least `η` from the vertical lines `x = k`, `k ∈ ℤ`, and on the horizontal
bands `y ≤ δ` and `y ≥ 1 - δ`, and `h ∘ K_1` is tangent to the identity along the segment.

The family `K_t` is `C^n` jointly in `t` and the point
(`TauCeti.contDiff_stripSegmentJetCorrection`), fixes the lines `x = k` pointwise
(`TauCeti.stripSegmentJetCorrection_intCast_mk`) and commutes with the deck translations
(`TauCeti.stripSegmentJetCorrection_add_int`). So `h ∘ K_t` deforms `h`, without changing it on the
collars or away from the segments `ℤ × [0, 1]`, into a map which still fixes the segment
`{0} × [0, 1]` pointwise and is tangent to the identity along it. When `h` commutes with the deck
translations, so does every `h ∘ K_t`. -/
theorem exists_stripSegmentJetCorrection_hasFDerivAt_comp_one {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiff ℝ (n + 1) h)
    (hseg : ∀ y ∈ Icc (0 : ℝ) 1, h (0, y) = (0, y)) {δ : ℝ} (hδ : 0 < δ)
    (hcollar : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, p.2 ≤ δ ∨ 1 - δ ≤ p.2 → h p = p)
    (hinv : ∀ y ∈ Icc (0 : ℝ) 1, (fderiv ℝ h (0, y)).IsInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ α β P : ℝ → ℝ, ContDiff ℝ n α ∧ ContDiff ℝ n β ∧ ContDiff ℝ ∞ P ∧ Periodic P 1 ∧
      P 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Bijective (stripSegmentJetCorrection α β P t) ∧
        stripSegmentJetCorrection α β P t ⁻¹' (univ ×ˢ Icc 0 1) = univ ×ˢ Icc 0 1 ∧
        (∀ p : ℝ × ℝ, η ≤ |p.1 - round p.1| ∨ p.2 ≤ δ ∨ 1 - δ ≤ p.2 →
          stripSegmentJetCorrection α β P t p = p) ∧
        ∀ p, (fderiv ℝ (stripSegmentJetCorrection α β P t) p).IsInvertible) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, HasFDerivAt (h ∘ stripSegmentJetCorrection α β P 1)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0, y) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨α, β, hα, hβ, hβ0, hcol, hjet⟩ := exists_fderiv_zero_mk_apply_eq hh hseg hδ hcollar hinv
  -- Outside `[0, 1]` the scale function is `1 = β 0`, so its values lie in the range `[m, M]` of
  -- its values on `[0, 1]`, with `m > 0`.
  have hout (y : ℝ) (hy : y ∉ Icc (0 : ℝ) 1) : y ≤ δ ∨ 1 - δ ≤ y := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with hy | hy
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  have hβ01 : β 0 = 1 := (hcol 0 (Or.inl hδ.le)).2
  obtain ⟨y₀, -, hy₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hβ.continuous.continuousOn
  obtain ⟨y₁, -, hy₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hβ.continuous.continuousOn
  have hrange (y : ℝ) : β y ∈ Icc (β y₀) (β y₁) := by
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · exact ⟨hy₀ hy, hy₁ hy⟩
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      rw [(hcol y (hout y hy)).2]
      exact ⟨hβ01 ▸ hy₀ h0, hβ01 ▸ hy₁ h0⟩
  obtain ⟨w, hw, hwc, hw0, hw1, hwpos⟩ := exists_stripJetCorrection_profile (M := β y₁) (hβ0 y₀)
  -- The slope function vanishes outside `[δ, 1 - δ]`.
  have hαc : HasCompactSupport α := HasCompactSupport.intro isCompact_Icc fun y hy ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    exact (hcol y (hy.imp le_of_lt le_of_lt)).1
  obtain ⟨κ, hκ, hK⟩ := exists_pos_forall_bijective_stripSegmentJetCorrection (hα.of_le hn) hαc
    (hcol 0 (Or.inl hδ.le)).1 (hcol 1 (Or.inr (by linarith))).1 (hβ.differentiable hn0)
  obtain ⟨P, hP, hPp, hP0, hP1, hPκ, hPw, hPη⟩ :=
    exists_stripSegmentJetCorrection_weight hw hwc hw0 hw1 hκ hη
  refine ⟨α, β, P, hα, hβ, hP, hPp, hP0, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hbij, hpre, hinv'⟩ := hK P (hP.differentiable (by simp)) hPp hPκ
      (fun x y ↦ by obtain ⟨u, hu⟩ := hPw x; rw [hu]; exact hwpos _ (hrange y) u) t ht
    refine ⟨hbij, hpre, fun p hp ↦ ?_, hinv'⟩
    rcases hp with hp | hp
    · exact stripSegmentJetCorrection_of_eq_zero (hPη _ hp)
    · exact stripSegmentJetCorrection_of_eq (hcol _ hp).1 (hcol _ hp).2
  · exact hasFDerivAt_comp_stripSegmentJetCorrection_one_zero_mk
      ((hh.differentiable (by simp)) _)
      (fderiv_zero_mk_apply_zero_one ((hh.differentiable (by simp)) _) hseg hy) (hjet y hy)
      (hα.differentiable hn0 y) (hβ.differentiable hn0 y) hP0 hP1

end TauCeti
