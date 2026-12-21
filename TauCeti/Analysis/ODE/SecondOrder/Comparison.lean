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
allows a zeroth-order coefficient bounded above by an exponential change of variable.

## Main results

* `TauCeti.le_of_bvpOperator_le_bvpOperator`: the weak comparison principle.
* `TauCeti.nonneg_of_bvpOperator_neg`: strict comparison, for an arbitrary drift.
* `TauCeti.nonneg_of_bvpOperator_nonpos_of_four_mul_le_sq`,
  `TauCeti.abs_le_of_abs_bvpOperator_le_neg`: comparison for drift `a ≥ α ≥ 0` and a zeroth-order
  coefficient `b ≤ B` of either sign, when `4 ε B ≤ α²`.
* `TauCeti.abs_le_of_convection`, `TauCeti.abs_le_of_dissipative`,
  `TauCeti.abs_le_of_convection_of_small`: stability estimates.
* `TauCeti.abs_le_of_convection_of_small_of_layer`: stability for a residual with a layer term
  `Q e^{-α (x - l)/(2 ε)}`, whose contribution gains a factor `ε`.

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
`|w| ≤ ψ` on `[l, r]` for `|bvpOperator ε a b w| ≤ R`, applied to `w` and to `-w`. -/
private theorem abs_le_of_forall_le {R : ℝ} {w ψ : ℝ → ℝ}
    (hbound : ∀ v : ℝ → ℝ, ContinuousOn v (Icc l r) → (∀ x ∈ Ioo l r, ContDiffAt ℝ 2 v x) →
      (∀ x ∈ Ioo l r, -R ≤ bvpOperator ε a b v x) → v l ≤ ψ l → v r ≤ ψ r →
      ∀ x ∈ Icc l r, v x ≤ ψ x)
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) (hl : |w l| ≤ ψ l) (hr : |w r| ≤ ψ r) :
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
  abs_le_of_forall_le (fun _ hv hv' hvL ↦ le_of_bvpOperator_le_bvpOperator hε ha hb0 hv hv' hψ hψ'
    fun y hy ↦ (hψR y hy).trans (hvL y hy)) hw hw' hR h0 h1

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

/-- If `|L w| ≤ R` and `L ψ < -R` in the interior, and `|w| ≤ ψ` at the endpoints,
then `|w| ≤ ψ` on the closed interval, for `ε > 0` and `b ≤ 0`. The drift is arbitrary. -/
theorem abs_le_of_bvpOperator_lt_neg {R : ℝ} {w ψ : ℝ → ℝ} (hε : 0 < ε)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x) (hψ : ContinuousOn ψ (Icc l r))
    (hψ' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 ψ x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R)
    (hψR : ∀ x ∈ Ioo l r, bvpOperator ε a b ψ x < -R)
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

/-- Upper bound on the zeroth-order coefficient after the exponential change of unknown. -/
private theorem shiftedCoeff_le {α B x : ℝ} (hε : 0 < ε) (hα : 0 ≤ α) (ha : α ≤ a x)
    (hb : b x ≤ B) :
    ε * (α / (2 * ε)) ^ 2 - a x * (α / (2 * ε)) + b x ≤ B - α ^ 2 / (4 * ε) := by
  calc
    _ ≤ ε * (α / (2 * ε)) ^ 2 - α * (α / (2 * ε)) + B := by gcongr
    _ = _ := by field_simp; ring

/-- **Comparison for a zeroth-order term of either sign.** Let `ε > 0`, `a ≥ α ≥ 0` and `b ≤ B` on
`(l, r)`, with `4 ε B ≤ α²`. A function `u` continuous on `[l, r]` and `C²` on `(l, r)` with
`bvpOperator ε a b u ≤ 0` there, `u l ≥ 0` and `u r ≥ 0` is nonnegative on `[l, r]`. No upper bound
on the drift `a` is needed. -/
theorem nonneg_of_bvpOperator_nonpos_of_four_mul_le_sq {α B : ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (haα : ∀ x ∈ Ioo l r, α ≤ a x) (hbB : ∀ x ∈ Ioo l r, b x ≤ B) (hB : 4 * ε * B ≤ α ^ 2)
    (hu : ContinuousOn u (Icc l r)) (hu' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo l r, bvpOperator ε a b u x ≤ 0) (h0 : 0 ≤ u l) (h1 : 0 ≤ u r) :
    ∀ x ∈ Icc l r, 0 ≤ u x := by
  -- The weight `e^{k x}` with `k = α / (2 ε)` makes the zeroth-order coefficient nonpositive and
  -- keeps the drift nonnegative; `C - (x - l)²` is then a strict supersolution.
  intro x hx
  have hlr : l ≤ r := hx.1.trans hx.2
  let k := α / (2 * ε)
  have hk : 2 * ε * k = α := by dsimp only [k]; field_simp
  let C := (r - l) ^ 2 + 1
  have hC (y : ℝ) (hy : y ∈ Icc l r) : 0 < C - (y - l) ^ 2 := by
    have := pow_le_pow_left₀ (sub_nonneg.2 hy.1) (sub_le_sub_right hy.2 l) 2
    dsimp only [C]
    linarith
  have hb' (y : ℝ) (hy : y ∈ Ioo l r) : ε * k ^ 2 - a y * k + b y ≤ 0 := by
    refine (shiftedCoeff_le hε hα (haα y hy) (hbB y hy)).trans (sub_nonpos.2 ?_)
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hwu (y : ℝ) (hy : y ∈ Ioo l r) :
      ContDiffAt ℝ 2 (fun y ↦ Real.exp (k * y + 0) * u y) y :=
    (by fun_prop : ContDiffAt ℝ 2 (fun y : ℝ ↦ Real.exp (k * y + 0)) y).mul (hu' y hy)
  have hpert (δ : ℝ) (hδ : 0 < δ) : 0 ≤ Real.exp (k * x + 0) * u x + δ * (C - (x - l) ^ 2) := by
    refine nonneg_of_bvpOperator_neg (a := fun y ↦ a y - 2 * ε * k)
      (b := fun y ↦ ε * k ^ 2 - a y * k + b y)
      (u := (fun y ↦ Real.exp (k * y + 0) * u y) + fun y ↦ δ * (C - (y - l) ^ 2)) hε hb'
      (((by fun_prop : Continuous fun y : ℝ ↦ Real.exp (k * y + 0)).continuousOn.mul hu).add
        (by fun_prop)) (fun y hy ↦ (hwu y hy).add (by fun_prop)) (fun y hy ↦ ?_) ?_ ?_ x hx
    · have hd (z : ℝ) : HasDerivAt (fun y ↦ δ * (C - (y - l) ^ 2)) (δ * (-(2 * (z - l)))) z := by
        simpa using ((((hasDerivAt_id z).sub_const l).fun_pow 2).const_sub C).const_mul δ
      have hd' : HasDerivAt (fun z ↦ δ * (-(2 * (z - l)))) (δ * (-2)) y := by
        simpa using ((((hasDerivAt_id y).sub_const l).const_mul 2).fun_neg).const_mul δ
      rw [bvpOperator_add (hwu y hy) (by fun_prop), bvpOperator_exp_mul _ _ _ (hu' y hy),
        bvpOperator_eq_of_hasDerivAt (.of_forall hd) hd', hk]
      have h₁ := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k * y + 0)).le (hL y hy)
      have h₂ := mul_nonneg hδ.le
        (mul_nonneg (sub_nonneg.2 (haα y hy)) (sub_nonneg.2 hy.1.le))
      have h₃ := mul_nonpos_of_nonpos_of_nonneg (hb' y hy)
        (mul_nonneg hδ.le (hC y (Ioo_subset_Icc_self hy)).le)
      nlinarith [mul_pos hε hδ]
    · exact add_nonneg (mul_nonneg (Real.exp_pos _).le h0)
        (mul_nonneg hδ.le (hC l (left_mem_Icc.2 hlr)).le)
    · exact add_nonneg (mul_nonneg (Real.exp_pos _).le h1)
        (mul_nonneg hδ.le (hC r (right_mem_Icc.2 hlr)).le)
  refine nonneg_of_mul_nonneg_right (le_of_forall_pos_le_add fun η hη ↦ ?_)
    (Real.exp_pos (k * x + 0))
  simpa [div_mul_cancel₀ _ (hC x hx).ne'] using hpert (η / (C - (x - l) ^ 2)) (div_pos hη (hC x hx))

/-- **Comparison with a barrier, for a zeroth-order term of either sign.** Let `ε > 0`, `a ≥ α ≥ 0`
and `b ≤ B` on `(l, r)`, with `4 ε B ≤ α²`. Suppose `w` and `ψ` are continuous on
`[l, r]` and `C²` on `(l, r)`. If `|bvpOperator ε a b w| ≤ -bvpOperator ε a b ψ` on
`(l, r)` and `|w| ≤ ψ` at `l` and `r`, then `|w| ≤ ψ` on `[l, r]`. -/
theorem abs_le_of_abs_bvpOperator_le_neg {α B : ℝ} {w ψ : ℝ → ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (haα : ∀ x ∈ Ioo l r, α ≤ a x) (hbB : ∀ x ∈ Ioo l r, b x ≤ B) (hB : 4 * ε * B ≤ α ^ 2)
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hψ : ContinuousOn ψ (Icc l r)) (hψ' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 ψ x)
    (hL : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ -bvpOperator ε a b ψ x)
    (hl : |w l| ≤ ψ l) (hr : |w r| ≤ ψ r) : ∀ x ∈ Icc l r, |w x| ≤ ψ x := by
  intro x hx
  have h₁ := nonneg_of_bvpOperator_nonpos_of_four_mul_le_sq hε hα haα hbB hB
    (hψ.sub hw) (fun y hy ↦ (hψ' y hy).sub (hw' y hy)) (fun y hy ↦ by
      rw [bvpOperator_sub (hψ' y hy) (hw' y hy)]
      linarith [(abs_le.1 (hL y hy)).1])
    (sub_nonneg.2 (abs_le.1 hl).2) (sub_nonneg.2 (abs_le.1 hr).2) x hx
  have h₂ := nonneg_of_bvpOperator_nonpos_of_four_mul_le_sq hε hα haα hbB hB
    (hw.add hψ) (fun y hy ↦ (hw' y hy).add (hψ' y hy)) (fun y hy ↦ by
      rw [bvpOperator_add (hw' y hy) (hψ' y hy)]
      linarith [(abs_le.1 (hL y hy)).2])
    (neg_le_iff_add_nonneg.1 (abs_le.1 hl).1) (neg_le_iff_add_nonneg.1 (abs_le.1 hr).1) x hx
  exact abs_le.2 ⟨neg_le_iff_add_nonneg.2 h₂, sub_nonneg.1 h₁⟩

/-- The layer function `e^{-κ y + d}` with `κ = α / (2 ε)` satisfies
`bvpOperator ε a b (8 ε / α² e^{-κ y + d}) ≤ -e^{-κ y + d}` where `a ≥ α > 0` and `b ≤ B`,
provided `ε > 0` and `8 ε B ≤ α²`. -/
private theorem bvpOperator_layer_le {α B x d : ℝ} (hε : 0 < ε) (hα : 0 < α) (ha : α ≤ a x)
    (hb : b x ≤ B) (hB : 8 * ε * B ≤ α ^ 2) :
    8 * ε / α ^ 2 * bvpOperator ε a b (fun y ↦ Real.exp (-(α / (2 * ε)) * y + d)) x ≤
      -Real.exp (-(α / (2 * ε)) * x + d) := by
  have hc : ε * (-(α / (2 * ε))) ^ 2 + a x * -(α / (2 * ε)) + b x ≤ -(α ^ 2 / (8 * ε)) := by
    rw [neg_sq, mul_neg, ← sub_eq_add_neg]
    refine (shiftedCoeff_le hε hα.le ha hb).trans ?_
    have h₁ : B ≤ α ^ 2 / (8 * ε) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have h₂ : α ^ 2 / (4 * ε) = 2 * (α ^ 2 / (8 * ε)) := by field_simp; norm_num
    linarith
  rw [bvpOperator_exp]
  calc _ ≤ 8 * ε / α ^ 2 * (-(α ^ 2 / (8 * ε)) * Real.exp (-(α / (2 * ε)) * x + d)) := by gcongr
    _ = _ := by field_simp

/-- The decreasing exponential `e^{k (r - y)}` with `k = (B + 1) / α` satisfies
`bvpOperator ε a b (2 e^{k (r - y)}) ≤ -1` at `x ≤ r` where `a ≥ α > 0` and `b ≤ B`,
provided `B ≥ 0` and `ε ≤ α² / (2 (B + 1)²)`. -/
private theorem two_mul_bvpOperator_exp_le {α B x : ℝ} (hα : 0 < α) (ha : α ≤ a x)
    (hB : 0 ≤ B) (hb : b x ≤ B) (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (hx : x ≤ r) :
    2 * bvpOperator ε a b (fun y ↦ Real.exp (-((B + 1) / α) * y + (B + 1) / α * r)) x ≤ -1 := by
  have hk : α * ((B + 1) / α) = B + 1 := mul_div_cancel₀ _ hα.ne'
  have hk0 : 0 ≤ (B + 1) / α := by positivity
  have hεk : ε * ((B + 1) / α) ^ 2 ≤ 1 / 2 := by
    calc ε * ((B + 1) / α) ^ 2 ≤ α ^ 2 / (2 * (B + 1) ^ 2) * ((B + 1) / α) ^ 2 := by gcongr
      _ = 1 / 2 := by field_simp
  have hc : ε * (-((B + 1) / α)) ^ 2 + a x * -((B + 1) / α) + b x ≤ -(1 / 2) := by
    rw [neg_sq]
    linarith [mul_le_mul_of_nonneg_right ha hk0]
  have he : 1 ≤ Real.exp (-((B + 1) / α) * x + (B + 1) / α * r) :=
    Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hx hk0])
  rw [bvpOperator_exp]
  linarith [mul_le_mul_of_nonneg_right hc (zero_le_one.trans he)]

/-- **Stability with a layer term in the residual.** Let `a ≥ α > 0` and `b ≤ B`, with `B ≥ 0`, on
`(l, r)`, and `0 < ε ≤ α² / (2 (B + 1)²)`.
Suppose `w` is continuous on `[l, r]` and `C²` on `(l, r)`. If
`|bvpOperator ε a b w x| ≤ P + Q e^{-α (x - l)/(2 ε)}` on `(l, r)` with `P, Q ≥ 0`, then on `[l, r]`
`|w x| ≤ e^{(B + 1) (r - x)/α} (max (|w l|, |w r|) + 2 P) + (8 ε / α²) Q e^{-α (x - l)/(2 ε)}`.
The layer term contributes to the bound with an additional factor `ε`. -/
theorem abs_le_of_convection_of_small_of_layer {α B P Q : ℝ} {w : ℝ → ℝ}
    (hε : 0 < ε) (hα : 0 < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hB : 0 ≤ B) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2)) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r,
      |bvpOperator ε a b w x| ≤ P + Q * Real.exp (-(α / (2 * ε)) * (x - l))) :
    ∀ x ∈ Icc l r,
      |w x| ≤ Real.exp ((B + 1) / α * (r - x)) * (max |w l| |w r| + 2 * P) +
        8 * ε / α ^ 2 * Q * Real.exp (-(α / (2 * ε)) * (x - l)) := by
  let k := (B + 1) / α
  let κ := α / (2 * ε)
  let m := max |w l| |w r| + 2 * P
  have hm : 0 ≤ m := by positivity
  have hsq : ε * (2 * (B + 1) ^ 2) ≤ α ^ 2 := (le_div_iff₀ (by positivity)).1 hsmall
  have h8 : 8 * ε * B ≤ α ^ 2 := by nlinarith [mul_nonneg hε.le (sq_nonneg (B - 1))]
  -- The barrier, a multiple of `e^{k (r - x)}` plus a multiple of the layer function.
  let ψ : ℝ → ℝ := (m • fun y ↦ Real.exp (-k * y + k * r)) +
    (8 * ε / α ^ 2 * Q) • fun y ↦ Real.exp (-κ * y + κ * l)
  have hψ (y : ℝ) : ψ y = Real.exp (k * (r - y)) * m +
      8 * ε / α ^ 2 * Q * Real.exp (-κ * (y - l)) := by
    simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
  have hψ₁ (y : ℝ) : ContDiffAt ℝ 2 (m • fun y ↦ Real.exp (-k * y + k * r)) y := by fun_prop
  have hψ₂ (y : ℝ) :
      ContDiffAt ℝ 2 ((8 * ε / α ^ 2 * Q) • fun y ↦ Real.exp (-κ * y + κ * l)) y := by fun_prop
  have hψ' (y : ℝ) : ContDiffAt ℝ 2 ψ y := (hψ₁ y).add (hψ₂ y)
  have hbd (y : ℝ) (hy : y ∈ Icc l r) (hwy : |w y| ≤ max |w l| |w r|) : |w y| ≤ ψ y := by
    have h₁ : 1 ≤ Real.exp (k * (r - y)) :=
      Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.2 hy.2))
    have h₂ : 0 ≤ 8 * ε / α ^ 2 * Q * Real.exp (-κ * (y - l)) := by positivity
    have h₃ : |w y| ≤ m := hwy.trans (le_add_of_nonneg_right (by positivity))
    rw [hψ]
    linarith [le_mul_of_one_le_left hm h₁, h₃]
  intro x hx
  rw [← hψ]
  refine abs_le_of_abs_bvpOperator_le_neg hε hα.le haα hbB (by nlinarith [mul_nonneg hε.le hB])
    hw hw' (fun y _ ↦ (hψ' y).continuousAt.continuousWithinAt) (fun y _ ↦ hψ' y) (fun y hy ↦ ?_)
    (hbd l (left_mem_Icc.2 (hx.1.trans hx.2)) (le_max_left _ _))
    (hbd r (right_mem_Icc.2 (hx.1.trans hx.2)) (le_max_right _ _)) x hx
  refine (hR y hy).trans (le_neg_of_le_neg ?_)
  have h₁ := mul_le_mul_of_nonneg_left
    (two_mul_bvpOperator_exp_le hα (haα y hy) hB (hbB y hy) hsmall hy.2.le) hm
  have h₂ := mul_le_mul_of_nonneg_left
    (bvpOperator_layer_le (d := κ * l) hε hα (haα y hy) (hbB y hy) h8) hQ
  have h₃ : 2 * P ≤ m := le_add_of_nonneg_left (by positivity)
  rw [bvpOperator_add (hψ₁ y) (hψ₂ y), bvpOperator_const_smul, bvpOperator_const_smul,
    show -(α / (2 * ε)) * (y - l) = -κ * y + κ * l by ring]
  linarith [h₃]

/-- Stability for `a ≥ α > 0` and `b ≤ B`, with `B ≥ 0`, on `(l, r)` when
`ε ≤ α² / (2 (B + 1)²)`. The exponential weight is normalized at `r`, and the bound
is `exp ((B + 1) / α * (r - l))` times the boundary and residual bound. -/
theorem abs_le_of_convection_of_small {α B R : ℝ} {w : ℝ → ℝ}
    (hlr : l < r) (hε : 0 < ε) (hα : 0 < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hB : 0 ≤ B) (hbB : ∀ x ∈ Ioo l r, b x ≤ B)
    (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2))
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc l r,
      |w x| ≤ Real.exp ((B + 1) / α * (r - l)) * (max |w l| |w r| + 2 * R) := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR ((l + r) / 2) (by constructor <;> linarith))
  intro x hx
  have h := abs_le_of_convection_of_small_of_layer (Q := 0) hε hα haα hB hbB hsmall hR0 le_rfl
    hw hw' (fun y hy ↦ by simpa using hR y hy) x hx
  simp only [mul_zero, zero_mul, add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 r) (by positivity)

end TauCeti
