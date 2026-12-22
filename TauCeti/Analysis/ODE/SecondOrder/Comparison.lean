/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple

/-!
# Comparison and stability for second-order boundary value problems

For `L u = ε u'' + a u' + b u` with `ε > 0`, we prove comparison and stability on compact
intervals; these are the estimates used for singularly perturbed boundary value problems.
The weak comparison principle assumes bounded drift; the convection and dissipative
estimates use strict barriers and need no upper drift bound. The small-parameter estimate
allows a zeroth-order coefficient bounded above by an exponential change of variable. The
`_of_layer` variants allow a residual `P + Q e^{-γ (x - l) / ε}` concentrated in a boundary layer at
`l`, which moves the solution only by `O(ε)`; they bound the error of composite approximations of
boundary layer problems.

## Main results

* `TauCeti.le_of_bvpOperator_le_bvpOperator`: the weak comparison principle.
* `TauCeti.nonneg_of_bvpOperator_neg`: strict comparison, for an arbitrary drift.
* `TauCeti.abs_le_of_convection`, `TauCeti.abs_le_of_dissipative`,
  `TauCeti.abs_le_of_convection_of_small`: stability estimates.
* `TauCeti.abs_le_of_dissipative_of_layer`, `TauCeti.abs_le_of_convection_of_small_of_layer`:
  stability estimates for a residual with a boundary-layer part.

## References

H.-G. Roos, M. Stynes and L. Tobiska, *Robust Numerical Methods for Singularly Perturbed
Differential Equations*, 2nd ed., 2008, Part I, §1.1: Lemma 1.1, p. 10; (1.7), p. 16;
Remark 1.6, p. 17. Their operator has the opposite sign.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {ε l r : ℝ} {a b u : ℝ → ℝ}

/-- Normalizing the second-order operator gives the lower-order Laplacian operator. -/
private theorem bvpOperator_div (hε : ε ≠ 0) {v : ℝ → ℝ} {x : ℝ} :
    bvpOperator ε a b v x / ε = Laplacian.laplacian v x +
      fderiv ℝ v x (a x / ε) - (-b x / ε) * v x := by
  rw [bvpOperator_def, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    fderiv_eq_smul_deriv, smul_eq_mul]
  field_simp
  ring

/-- **The comparison principle.** For `ε > 0`, bounded `a` on `(l, r)` and `b ≤ 0` on `(l, r)`,
let `v` and `ψ` be continuous on `[l, r]` and `C²` on `(l, r)`. If
`bvpOperator ε a b ψ ≤ bvpOperator ε a b v` on `(l, r)`, `v l ≤ ψ l` and `v r ≤ ψ r`, then
`v ≤ ψ` on `[l, r]`. This is the weak comparison principle for `Δ + (a / ε) ∇ - (-b / ε)` on
the interval. -/
theorem le_of_bvpOperator_le_bvpOperator {v ψ : ℝ → ℝ} (hε : 0 < ε)
    (ha : ∃ A, ∀ x ∈ Ioo l r, |a x| ≤ A)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hv : ContinuousOn v (Icc l r))
    (hv' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 v x) (hψ : ContinuousOn ψ (Icc l r))
    (hψ' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 ψ x)
    (hvL : ∀ x ∈ Ioo l r, bvpOperator ε a b ψ x ≤ bvpOperator ε a b v x)
    (hvl : v l ≤ ψ l) (hvr : v r ≤ ψ r) : ∀ x ∈ Icc l r, v x ≤ ψ x := by
  obtain ⟨A, hA⟩ := ha
  intro x hx
  refine le_of_laplacian_add_fderiv_sub_mul_le_laplacian_add_fderiv_sub_mul_of_le_frontier
    (c := fun y ↦ -b y / ε) (b := fun y ↦ a y / ε) (β := A / ε) isCompact_Icc hv hψ
    (fun y hy ↦ hv' y (by simpa using hy)) (fun y hy ↦ hψ' y (by simpa using hy))
    (fun y hy ↦ div_nonneg (neg_nonneg.mpr (hb0 y (by simpa using hy))) hε.le)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
  · rw [norm_div, Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using hA y (by simpa using hy)) hε.le
  · simpa only [bvpOperator_div hε.ne'] using
      div_le_div_of_nonneg_right (hvL y (by simpa using hy)) hε.le
  · rw [frontier_Icc (hx.1.trans hx.2)] at hy
    rcases hy with rfl | rfl
    exacts [hvl, hvr]

/-- **The minimum principle.** For `ε > 0`, bounded `a` on `(l, r)` and `b ≤ 0` on `(l, r)`, a
function `u` continuous on `[l, r]` and `C²` on `(l, r)` with `bvpOperator ε a b u ≤ 0` there,
`u l ≥ 0` and `u r ≥ 0` is nonnegative on `[l, r]`. -/
theorem nonneg_of_bvpOperator_nonpos (hε : 0 < ε)
    (ha : ∃ A, ∀ x ∈ Ioo l r, |a x| ≤ A)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hu : ContinuousOn u (Icc l r))
    (hu' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo l r, bvpOperator ε a b u x ≤ 0) (h0 : 0 ≤ u l) (h1 : 0 ≤ u r) :
    ∀ x ∈ Icc l r, 0 ≤ u x :=
  le_of_bvpOperator_le_bvpOperator (v := 0) hε ha hb0 continuousOn_const
    (fun _ _ ↦ contDiffAt_const) hu hu' (fun x hx ↦ by rw [bvpOperator_zero]; exact hL x hx)
    h0 h1

/-- A comparison with `ψ` for every function whose operator is at least `-R` on `(l, r)` gives
`|w| ≤ ψ` on `[l, r]` for `|bvpOperator ε a b w| ≤ R`, applied to `w` and to `-w`. The bound `R`
may vary with the point. -/
private theorem abs_le_of_forall_le {R w ψ : ℝ → ℝ}
    (hbound : ∀ v : ℝ → ℝ, ContinuousOn v (Icc l r) → (∀ x ∈ Ioo l r, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ Ioo l r, -R x ≤ bvpOperator ε a b v x) → v l ≤ ψ l → v r ≤ ψ r →
      ∀ x ∈ Icc l r, v x ≤ ψ x)
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R x) (hl : |w l| ≤ ψ l) (hr : |w r| ≤ ψ r) :
    ∀ x ∈ Icc l r, |w x| ≤ ψ x := by
  intro x hx
  refine abs_le.mpr ⟨?_, hbound w hw hw' (fun y hy ↦ ?_)
    ((le_abs_self _).trans hl) ((le_abs_self _).trans hr) x hx⟩
  · have h := hbound (-w) hw.neg (fun y hy ↦ (hw' y hy).neg) (fun y hy ↦ by
      rw [bvpOperator_neg]; linarith [hR y hy, le_abs_self (bvpOperator ε a b w y)])
      ((neg_le_abs _).trans hl) ((neg_le_abs _).trans hr) x hx
    simpa using neg_le_neg h
  · linarith [hR y hy, neg_abs_le (bvpOperator ε a b w y)]

/-- **Comparison with a barrier.** If `bvpOperator ε a b ψ ≤ -R` and `|bvpOperator ε a b w| ≤ R` on
`(l, r)`, with `a` bounded there and `b ≤ 0` there, and `|w| ≤ ψ` at `l` and `r`, then `|w| ≤ ψ` on
`[l, r]`. -/
theorem abs_le_of_bvpOperator_le_neg {R : ℝ} {w ψ : ℝ → ℝ} (hε : 0 < ε)
    (ha : ∃ A, ∀ x ∈ Ioo l r, |a x| ≤ A)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x) (hψ : ContinuousOn ψ (Icc l r))
    (hψ' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 ψ x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R)
    (hψR : ∀ x ∈ Ioo l r, bvpOperator ε a b ψ x ≤ -R) (h0 : |w l| ≤ ψ l)
    (h1 : |w r| ≤ ψ r) : ∀ x ∈ Icc l r, |w x| ≤ ψ x :=
  abs_le_of_forall_le (R := fun _ ↦ R) (fun _ hv hv' hvL ↦
    le_of_bvpOperator_le_bvpOperator hε ha hb0 hv hv' hψ hψ' fun y hy ↦ (hψR y hy).trans (hvL y hy))
    hw hw' hR h0 h1

/-- Strict comparison: a continuous function on `[l, r]`, `C²` on `(l, r)`, with
strictly negative operator and nonnegative endpoint values is nonnegative when `ε > 0`
and `b ≤ 0`. No boundedness hypothesis on the drift is needed. -/
theorem nonneg_of_bvpOperator_neg (hε : 0 < ε)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hu : ContinuousOn u (Icc l r))
    (hu' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo l r, bvpOperator ε a b u x < 0) (hl : 0 ≤ u l) (hr : 0 ≤ u r) :
    ∀ x ∈ Icc l r, 0 ≤ u x := by
  intro x hx
  by_contra hn
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hu
  have huz : u z < 0 := (hmin hx).trans_lt (lt_of_not_ge hn)
  have hzi : z ∈ Ioo l r := ⟨lt_of_le_of_ne hz.1 (by
    intro h; subst z; exact (hl.trans_lt huz).false), lt_of_le_of_ne hz.2 (by
    intro h; subst z; exact (hr.trans_lt huz).false)⟩
  refine not_isLocalMin_of_laplacian_add_fderiv_neg (v := a z / ε) (hu' z hzi) ?_
    (hmin.isLocalMin (Icc_mem_nhds hzi.1 hzi.2))
  have h := div_neg_of_neg_of_pos (hL z hzi) hε
  rw [bvpOperator_div hε.ne'] at h
  have hc : -b z / ε * u z ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (neg_nonneg.mpr (hb0 z hzi)) hε.le) huz.le
  linarith

/-- If `|L w x| ≤ R x` and `L ψ x < -R x` in the interior, and `|w| ≤ ψ` at the endpoints,
then `|w| ≤ ψ` on the closed interval, for `ε > 0` and `b ≤ 0`. The drift is arbitrary, and the
bound `R` may vary with the point. -/
theorem abs_le_of_bvpOperator_lt_neg {R w ψ : ℝ → ℝ} (hε : 0 < ε)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x) (hψ : ContinuousOn ψ (Icc l r))
    (hψ' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 ψ x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R x)
    (hψR : ∀ x ∈ Ioo l r, bvpOperator ε a b ψ x < -R x)
    (hl : |w l| ≤ ψ l) (hr : |w r| ≤ ψ r) : ∀ x ∈ Icc l r, |w x| ≤ ψ x := by
  refine abs_le_of_forall_le (fun v hv hv' hvL hvl hvr ↦ ?_) hw hw' hR hl hr
  have h := nonneg_of_bvpOperator_neg (u := ψ - v) hε hb0 (hψ.sub hv)
    (fun y hy ↦ (hψ' y hy).sub (hv' y hy)) (fun y hy ↦ by
      rw [bvpOperator_sub (hψ' y hy) (hv' y hy)]
      linarith [hψR y hy, hvL y hy]) (sub_nonneg.mpr hvl) (sub_nonneg.mpr hvr)
  exact fun x hx ↦ sub_nonneg.mp (h x hx)

/-- **Stability for a convection term** `a ≥ α > 0` and `b ≤ 0`, for every `ε > 0`: if
`|bvpOperator ε a b w| ≤ R` on `(l, r)`, then `|w x| ≤ max (|w l|, |w r|) + R (r - x) / α`
on `[l, r]`. The barrier is the right side. -/
theorem abs_le_of_convection {α R : ℝ} {w : ℝ → ℝ} (hε : 0 < ε) (hα : 0 < α)
    (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc l r, |w x| ≤ max |w l| |w r| + R * (r - x) / α := by
  rcases le_or_gt r l with hrl | hlr
  · -- A degenerate interval is the single point `l = r`.
    intro x hx
    obtain rfl : r = x := le_antisymm (hrl.trans hx.1) hx.2
    simp
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR ((l + r) / 2) (by constructor <;> linarith))
  intro x hx
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η := δ / (r + 1 - x)
  have hη : 0 < η := div_pos hδ (by linarith [hx.2])
  have h := abs_le_of_bvpOperator_lt_neg
    (ψ := fun y ↦ max |w l| |w r| + R * (r - y) / α + η * (r + 1 - y)) hε hb0 hw hw'
    (by fun_prop) (by intro y _; fun_prop) hR (fun y hy ↦ ?_) ?_ ?_ x hx
  · simpa [η, ne_of_gt (show 0 < r + 1 - x by linarith [hx.2])] using h
  · have hd (z : ℝ) : HasDerivAt
        (fun y ↦ max |w l| |w r| + R * (r - y) / α + η * (r + 1 - y))
        (-(R / α) - η) z := by
      convert (((((hasDerivAt_id z).const_sub r).const_mul R).div_const α).const_add
        (max |w l| |w r|)).fun_add (((hasDerivAt_id z).const_sub (r + 1)).const_mul η)
        using 1
      · funext t; rfl
      · ring
    rw [bvpOperator_eq_of_hasDerivAt (.of_forall hd) (hasDerivAt_const y _)]
    have h₂ : R ≤ a y * (R / α) := by
      calc R = α * (R / α) := by field_simp
        _ ≤ a y * (R / α) := mul_le_mul_of_nonneg_right (haα y hy) (div_nonneg hR0 hα.le)
    have h₃ : b y * (max |w l| |w r| + R * (r - y) / α + η * (r + 1 - y)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hb0 y hy)
        (by positivity [sub_nonneg.mpr hy.2.le, show 0 < r + 1 - y by linarith [hy.2]])
    have : 0 < a y * η := mul_pos (hα.trans_le (haα y hy)) hη
    nlinarith
  · have : 0 ≤ R * (r - l) / α := by positivity [sub_nonneg.mpr hlr.le]
    have : 0 ≤ η * (r + 1 - l) := by positivity [show 0 < r + 1 - l by linarith]
    linarith [le_max_left |w l| |w r|]
  · simpa using (le_max_right |w l| |w r|).trans (le_add_of_nonneg_right hη.le)

/-- **Stability for a dissipative zeroth-order term** `b ≤ -β < 0`, for every `ε > 0` and every
drift `a`: if `|bvpOperator ε a b w| ≤ R` on `(l, r)`, then
`|w x| ≤ max (|w l|, |w r|) + R / β` on `[l, r]`. The barrier is the constant on the right. -/
theorem abs_le_of_dissipative {β R : ℝ} {w : ℝ → ℝ} (hlr : l < r) (hε : 0 < ε) (hβ : 0 < β)
    (hbβ : ∀ x ∈ Ioo l r, b x ≤ -β)
    (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc l r, |w x| ≤ max |w l| |w r| + R / β := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR ((l + r) / 2) (by constructor <;> linarith))
  have hm : 0 ≤ max |w l| |w r| := le_max_of_le_left (abs_nonneg _)
  have hRβ : 0 ≤ R / β := div_nonneg hR0 hβ.le
  intro x hx
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  refine abs_le_of_bvpOperator_lt_neg (ψ := fun _ ↦ max |w l| |w r| + R / β + δ) hε
    (fun y hy ↦ (hbβ y hy).trans (by linarith)) hw hw' continuousOn_const
    (fun _ _ ↦ contDiffAt_const) hR (fun y hy ↦ ?_)
    (by linarith [le_max_left |w l| |w r|]) (by linarith [le_max_right |w l| |w r|]) x hx
  rw [bvpOperator_const]
  have h₁ := mul_le_mul_of_nonneg_right (hbβ y hy)
    (show 0 ≤ max |w l| |w r| + R / β + δ by positivity)
  have h₂ : β * (R / β) = R := by field_simp
  have h₃ : 0 < β * δ := mul_pos hβ hδ
  nlinarith

/-- The zeroth-order coefficient after the exponential change of variable `e^{k x} w`,
`k = (B + 1) / α`, is at most `-1/2` where `a ≥ α > 0` and `b ≤ B`, `B ≥ 0`, once
`ε ≤ α² / (2 (B + 1)²)`. -/
private theorem expWeight_coeff_le {α B a' b' : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (ha : α ≤ a') (hb : b' ≤ B) :
    ε * ((B + 1) / α) ^ 2 - a' * ((B + 1) / α) + b' ≤ -(1 / 2) := by
  have hk : 0 < (B + 1) / α := div_pos (by linarith) hα
  have hεk : ε * ((B + 1) / α) ^ 2 ≤ 1 / 2 := by
    calc ε * ((B + 1) / α) ^ 2 ≤ α ^ 2 / (2 * (B + 1) ^ 2) * ((B + 1) / α) ^ 2 :=
          mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = 1 / 2 := by field_simp
  have h₁ : α * ((B + 1) / α) = B + 1 := mul_div_cancel₀ _ hα.ne'
  have h₂ := mul_le_mul_of_nonneg_right ha hk.le
  linarith

/-- Stability for `a ≥ α > 0` and `b ≤ B`, with `B ≥ 0`, on `(l, r)` when
`ε ≤ α² / (2 (B + 1)²)`. The exponential weight is normalized at `l`, and the bound
is `exp ((B + 1) / α * (r - l))` times the boundary and residual bound. -/
theorem abs_le_of_convection_of_small {α B R : ℝ} {w : ℝ → ℝ}
    (hlr : l < r) (hε : 0 < ε) (hα : 0 < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hB : 0 ≤ B) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2))
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc l r,
      |w x| ≤ Real.exp ((B + 1) / α * (r - l)) * (max |w l| |w r| + 2 * R) := by
  let k := (B + 1) / α
  have hk : 0 < k := div_pos (by linarith) hα
  have hk1 : 1 ≤ Real.exp (k * (r - l)) := Real.one_le_exp (by positivity)
  intro x hx
  have h := abs_le_of_dissipative (a := fun y ↦ a y - 2 * ε * k)
    (b := fun y ↦ ε * k ^ 2 - a y * k + b y)
    (w := fun y ↦ Real.exp (k * y + -(k * l)) * w y) (β := 1 / 2)
    (R := Real.exp (k * (r - l)) * R) hlr hε (by norm_num)
    (fun y hy ↦ expWeight_coeff_le hα hB hsmall (haα y hy) (hbB y hy))
    ((by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (k * y + -(k * l)))).continuousOn.mul hw)
    (fun y hy ↦ (by fun_prop : ContDiffAt ℝ 2
      (fun y : ℝ ↦ Real.exp (k * y + -(k * l))) y).mul (hw' y hy)) (fun y hy ↦ by
      rw [bvpOperator_exp_mul _ _ _ (hw' y hy), abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.2])) (hR y hy)
        (abs_nonneg _) (Real.exp_pos _).le) x hx
  have hel : k * l + -(k * l) = 0 := by ring
  have her : k * r + -(k * l) = k * (r - l) := by ring
  simp only [hel, her, Real.exp_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  have hmax : max |w l| (Real.exp (k * (r - l)) * |w r|) ≤
      Real.exp (k * (r - l)) * max |w l| |w r| := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) hk1) le_rfl
  have hwx : |w x| ≤ Real.exp (k * x + -(k * l)) * |w x| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by nlinarith [hx.1]))
  have hdiv : Real.exp (k * (r - l)) * R / (1 / 2) = Real.exp (k * (r - l)) * (2 * R) := by ring
  rw [hdiv] at h
  linarith

/-- The layer barrier `c + D e^{-γ (y - l) / ε}` for a drift `a ≥ α` and a zeroth-order coefficient
`b ≤ -β ≤ 0`: its image is at most `-β c - D γ (α - γ) / ε e^{-γ (y - l) / ε}`. -/
private theorem bvpOperator_layerBarrier_le {α β γ c D y : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (ha : α ≤ a y) (hb : b y ≤ -β) (hc : 0 ≤ c) (hD : 0 ≤ D) :
    bvpOperator ε a b (fun y ↦ c + D * Real.exp (-γ * (y - l) / ε)) y ≤
      -(β * c) - D * (γ * (α - γ) / ε) * Real.exp (-γ * (y - l) / ε) := by
  have hφ (y : ℝ) : HasDerivAt (fun y ↦ Real.exp (-γ * (y - l) / ε))
      (Real.exp (-γ * (y - l) / ε) * (-γ / ε)) y :=
    ((((hasDerivAt_id y).sub_const l).const_mul (-γ)).div_const ε).exp.congr_deriv
      (by simp only [id]; field_simp)
  rw [bvpOperator_eq_of_hasDerivAt (.of_forall fun y ↦ ((hφ y).const_mul D).const_add c)
    (((hφ y).mul_const (-γ / ε)).const_mul D)]
  set φ := Real.exp (-γ * (y - l) / ε)
  have hDφ : 0 ≤ D * φ := mul_nonneg hD (Real.exp_pos _).le
  have h₁ : ε * (D * (φ * (-γ / ε) * (-γ / ε))) + a y * (D * (φ * (-γ / ε))) =
      D * φ * (γ * (γ - a y)) / ε := by
    field_simp; ring
  have h₂ : D * φ * (γ * (γ - a y)) / ε ≤ D * φ * (γ * (γ - α)) / ε :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) hγ) hDφ) hε.le
  have h₃ : D * φ * (γ * (γ - α)) / ε = -(D * (γ * (α - γ) / ε) * φ) := by ring
  have h₄ : b y * (c + D * φ) ≤ -(β * c) := by nlinarith
  linarith

/-- **Stability for a dissipative zeroth-order term with a boundary-layer residual.** Let
`a ≥ α` and `b ≤ -β < 0` on `(l, r)`, and `0 < γ < α`. If
`|bvpOperator ε a b w x| ≤ P + Q e^{-γ (x - l) / ε}` on `(l, r)` with `P, Q ≥ 0`, then on `[l, r]`

`|w x| ≤ max (|w l|, |w r|) + P / β + Q ε / (γ (α - γ)) e^{-γ (x - l) / ε}`,

for every `ε > 0`. A residual of size `Q` concentrated in a layer of width `ε` at `l` thus moves
`w` only by `O(ε)`. For `Q = 0` the bound is that of `TauCeti.abs_le_of_dissipative`. -/
theorem abs_le_of_dissipative_of_layer {α β γ P Q : ℝ} {w : ℝ → ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hγ : 0 < γ) (hγα : γ < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x) (hbβ : ∀ x ∈ Ioo l r, b x ≤ -β)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ P + Q * Real.exp (-γ * (x - l) / ε)) :
    ∀ x ∈ Icc l r, |w x| ≤
      max |w l| |w r| + P / β + Q * ε / (γ * (α - γ)) * Real.exp (-γ * (x - l) / ε) := by
  set m := max |w l| |w r|
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  set D := Q * ε / (γ * (α - γ)) with hD
  have hD0 : 0 ≤ D := div_nonneg (mul_nonneg hQ hε.le) (mul_pos hγ (sub_pos.2 hγα)).le
  intro x hx
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hc0 : 0 ≤ m + P / β + δ := by positivity
  have hφ (y : ℝ) : 0 ≤ D * Real.exp (-γ * (y - l) / ε) := mul_nonneg hD0 (Real.exp_pos _).le
  have h := abs_le_of_bvpOperator_lt_neg (ψ := fun y ↦ (m + P / β + δ) +
      D * Real.exp (-γ * (y - l) / ε)) hε (fun y hy ↦ (hbβ y hy).trans (neg_nonpos.2 hβ.le)) hw
    hw' (by fun_prop) (fun y _ ↦ by fun_prop) hR (fun y hy ↦ ?_) ?_ ?_ x hx
  · linarith
  · refine (bvpOperator_layerBarrier_le hε hβ.le hγ.le (haα y hy) (hbβ y hy) hc0 hD0).trans_lt ?_
    have h₁ : D * (γ * (α - γ) / ε) = Q := by
      rw [hD]; field_simp [(sub_pos.2 hγα).ne']
    have h₂ : β * (m + P / β + δ) = β * m + P + β * δ := by field_simp
    rw [h₁, h₂]
    nlinarith [mul_pos hβ hδ]
  · linarith [le_max_left |w l| |w r|, hφ l, div_nonneg hP hβ.le]
  · linarith [le_max_right |w l| |w r|, hφ r, div_nonneg hP hβ.le]

/-- **Stability for small `ε` with a boundary-layer residual.** Let `a ≥ α > 0` and `b ≤ B`, with
`B ≥ 0`, on `(l, r)`, let `0 < γ < α`, and let `ε` be small: `ε ≤ α² / (2 (B + 1)²)` and
`ε ≤ α (α - γ) / (4 (B + 1))`. If `|bvpOperator ε a b w x| ≤ P + Q e^{-γ (x - l) / ε}` on `(l, r)`
with `P, Q ≥ 0`, then on `[l, r]`

`|w x| ≤ e^{(B + 1) (r - l) / α} (max (|w l|, |w r|) + 2 P + 2 Q ε / (γ (α - γ)) e^{-γ (x - l) / ε})`.

So a residual of size `Q`, concentrated in a layer of width `ε` at `l`, moves `w` only by `O(ε)`.
For `Q = 0` the bound is that of `TauCeti.abs_le_of_convection_of_small`. -/
theorem abs_le_of_convection_of_small_of_layer {α B γ P Q : ℝ} {w : ℝ → ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγα : γ < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hB : 0 ≤ B) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (hsmall' : ε ≤ α * (α - γ) / (4 * (B + 1)))
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ P + Q * Real.exp (-γ * (x - l) / ε)) :
    ∀ x ∈ Icc l r, |w x| ≤ Real.exp ((B + 1) / α * (r - l)) *
      (max |w l| |w r| + 2 * P + 2 * Q * ε / (γ * (α - γ)) * Real.exp (-γ * (x - l) / ε)) := by
  -- After the change of variable `v = e^{k (y - l)} w`, `k = (B + 1) / α`, the drift is at least
  -- `(α + γ) / 2` and the zeroth-order coefficient at most `-1/2`.
  have hα : 0 < α := hγ.trans hγα
  let k := (B + 1) / α
  have hk : 0 < k := div_pos (by linarith) hα
  have hεk' : 2 * ε * k ≤ (α - γ) / 2 := by
    calc 2 * ε * k ≤ 2 * (α * (α - γ) / (4 * (B + 1))) * k := by gcongr
      _ = (α - γ) / 2 := by dsimp [k]; field_simp; ring
  intro x hx
  have hK1 : 1 ≤ Real.exp (k * (r - l)) :=
    Real.one_le_exp (mul_nonneg hk.le (sub_nonneg.2 (hx.1.trans hx.2)))
  have h := abs_le_of_dissipative_of_layer (a := fun y ↦ a y - 2 * ε * k)
    (b := fun y ↦ ε * k ^ 2 - a y * k + b y)
    (w := fun y ↦ Real.exp (k * y + -(k * l)) * w y) (α := (α + γ) / 2) (β := 1 / 2)
    (P := Real.exp (k * (r - l)) * P) (Q := Real.exp (k * (r - l)) * Q) hε (by norm_num) hγ
    (by linarith) (fun y hy ↦ by linarith [haα y hy])
    (fun y hy ↦ expWeight_coeff_le hα hB hsmall (haα y hy) (hbB y hy))
    (by positivity) (by positivity)
    ((by fun_prop : Continuous (fun y : ℝ ↦ Real.exp (k * y + -(k * l)))).continuousOn.mul hw)
    (fun y hy ↦ (by fun_prop : ContDiffAt ℝ 2
      (fun y : ℝ ↦ Real.exp (k * y + -(k * l))) y).mul (hw' y hy)) (fun y hy ↦ by
      rw [bvpOperator_exp_mul _ _ _ (hw' y hy), abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ Real.exp (k * (r - l)) * (P + Q * Real.exp (-γ * (y - l) / ε)) :=
            mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.2])) (hR y hy) (abs_nonneg _)
              (Real.exp_pos _).le
        _ = _ := by ring) x hx
  simp only [add_neg_cancel, Real.exp_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    show k * r + -(k * l) = k * (r - l) by ring] at h
  have hwx : |w x| ≤ Real.exp (k * x + -(k * l)) * |w x| :=
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by nlinarith [hx.1]))
  have hmax : max |w l| (Real.exp (k * (r - l)) * |w r|) ≤
      Real.exp (k * (r - l)) * max |w l| |w r| := by
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    exact max_le_max (le_mul_of_one_le_left (abs_nonneg _) hK1) le_rfl
  have hγ' : (α + γ) / 2 - γ = (α - γ) / 2 := by ring
  rw [hγ'] at h
  have : Real.exp (k * (r - l)) * Q * ε / (γ * ((α - γ) / 2)) =
      Real.exp (k * (r - l)) * (2 * Q * ε / (γ * (α - γ))) := by
    field_simp
  rw [this] at h
  have : Real.exp (k * (r - l)) * P / (1 / 2) = Real.exp (k * (r - l)) * (2 * P) := by ring
  rw [this] at h
  nlinarith

end TauCeti
