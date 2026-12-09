/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SecondOrder.Operator
import TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple

/-!
# Comparison and stability for singularly perturbed boundary value problems

For `L u = ε u'' + a u' + b u`, we prove comparison and stability on compact intervals.
The weak comparison principle assumes bounded drift; the convection and dissipative
estimates use strict barriers and need no upper drift bound. The small-parameter estimate
allows a bounded zeroth-order coefficient of either sign by an exponential change of variable.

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

/-- **The comparison principle.** For `ε > 0`, bounded `a` on `(l, r)` and `b ≤ 0` on `(l, r)`, a
function `u` continuous on `[l, r]` and `C²` on `(l, r)` with `bvpOperator ε a b u ≤ 0` there,
`u l ≥ 0` and `u r ≥ 0` is nonnegative on
`[l, r]`. This is the weak minimum principle for `Δ + (a / ε) ∇ - (-b / ε)` on the interval. -/
theorem nonneg_of_bvpOperator_nonpos (hε : 0 < ε)
    (ha : ∃ A, ∀ x ∈ Ioo l r, |a x| ≤ A)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hu : ContinuousOn u (Icc l r))
    (hu' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 u x)
    (hL : ∀ x ∈ Ioo l r, bvpOperator ε a b u x ≤ 0) (h0 : 0 ≤ u l) (h1 : 0 ≤ u r) :
    ∀ x ∈ Icc l r, 0 ≤ u x := by
  obtain ⟨A, hA⟩ := ha
  intro x hx
  refine ge_of_laplacian_add_fderiv_le_mul_ge_frontier (K := Icc l r)
    (c := fun y ↦ -b y / ε) (b := fun y ↦ a y / ε) (β := A / ε) isCompact_Icc le_rfl
    hu (fun y hy ↦ hu' y (by simpa using hy)) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
  · exact div_nonneg (neg_nonneg.mpr (hb0 y (by simpa using hy))) hε.le
  · rw [norm_div, Real.norm_of_nonneg hε.le]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using hA y (by simpa using hy)) hε.le
  · have h := div_nonpos_of_nonpos_of_nonneg (hL y (by simpa using hy)) hε.le
    rw [bvpOperator_div hε.ne'] at h
    linarith
  · rw [frontier_Icc (hx.1.trans hx.2)] at hy
    rcases hy with rfl | rfl
    exacts [h0, h1]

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
    (h1 : |w r| ≤ ψ r) : ∀ x ∈ Icc l r, |w x| ≤ ψ x := by
  obtain ⟨A, hA⟩ := ha
  have hcompare {v : ℝ → ℝ} (hv : ContinuousOn v (Icc l r))
      (hv' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 v x)
      (hvL : ∀ x ∈ Ioo l r, bvpOperator ε a b ψ x ≤ bvpOperator ε a b v x)
      (hvl : v l ≤ ψ l) (hvr : v r ≤ ψ r) : ∀ x ∈ Icc l r, v x ≤ ψ x := by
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
  intro x hx
  refine abs_le.mpr ⟨?_, hcompare hw hw' (fun y hy ↦ ?_)
    ((le_abs_self _).trans h0) ((le_abs_self _).trans h1) x hx⟩
  · have h := hcompare hw.neg (fun y hy ↦ (hw' y hy).neg) (fun y hy ↦ by
      rw [bvpOperator_neg]
      linarith [hψR y hy, hR y hy, le_abs_self (bvpOperator ε a b w y)])
      ((neg_le_abs _).trans h0) ((neg_le_abs _).trans h1) x hx
    simpa using neg_le_neg h
  · linarith [hψR y hy, hR y hy, neg_abs_le (bvpOperator ε a b w y)]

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
  have hlocal := hmin.isLocalMin (Icc_mem_nhds hzi.1 hzi.2)
  have hd : deriv u z = 0 := hlocal.deriv_eq_zero
  have hdd : 0 ≤ iteratedDeriv 2 u z := by
    simpa only [InnerProductSpace.laplacian_eq_iteratedDeriv_real] using
      laplacian_nonneg_of_isLocalMin (hu' z hzi) hlocal
  have hb : 0 ≤ b z * u z := mul_nonneg_of_nonpos_of_nonpos (hb0 z hzi) huz.le
  have h := hL z hzi
  rw [bvpOperator_def, hd, mul_zero, add_zero] at h
  nlinarith [mul_nonneg hε.le hdd]

/-- If `|L w| ≤ R` and `L ψ < -R` in the interior, and `|w| ≤ ψ` at the endpoints,
then `|w| ≤ ψ` on the closed interval, for `ε > 0` and `b ≤ 0`. The drift is arbitrary. -/
theorem abs_le_of_bvpOperator_lt_neg {R : ℝ} {w ψ : ℝ → ℝ} (hε : 0 < ε)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x) (hψ : ContinuousOn ψ (Icc l r))
    (hψ' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 ψ x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R)
    (hψR : ∀ x ∈ Ioo l r, bvpOperator ε a b ψ x < -R)
    (hl : |w l| ≤ ψ l) (hr : |w r| ≤ ψ r) : ∀ x ∈ Icc l r, |w x| ≤ ψ x := by
  have hbound {v : ℝ → ℝ} (hv : ContinuousOn v (Icc l r))
      (hv' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 v x)
      (hvL : ∀ x ∈ Ioo l r, -R ≤ bvpOperator ε a b v x)
      (hvl : v l ≤ ψ l) (hvr : v r ≤ ψ r) : ∀ x ∈ Icc l r, v x ≤ ψ x := by
    have h := nonneg_of_bvpOperator_neg (u := ψ - v) hε hb0 (hψ.sub hv)
      (fun y hy ↦ (hψ' y hy).sub (hv' y hy)) (fun y hy ↦ by
        rw [bvpOperator_sub (hψ' y hy) (hv' y hy)]
        linarith [hψR y hy, hvL y hy]) (sub_nonneg.mpr hvl) (sub_nonneg.mpr hvr)
    exact fun x hx ↦ sub_nonneg.mp (h x hx)
  intro x hx
  refine abs_le.mpr ⟨?_, hbound hw hw' (fun y hy ↦ ?_)
    ((le_abs_self _).trans hl) ((le_abs_self _).trans hr) x hx⟩
  · have h := hbound hw.neg (fun y hy ↦ (hw' y hy).neg) (fun y hy ↦ by
      rw [bvpOperator_neg]; linarith [hR y hy, le_abs_self (bvpOperator ε a b w y)])
      ((neg_le_abs _).trans hl) ((neg_le_abs _).trans hr) x hx
    simpa using neg_le_neg h
  · linarith [hR y hy, neg_abs_le (bvpOperator ε a b w y)]

/-- **Stability for a convection term** `a ≥ α > 0` and `b ≤ 0`, for every `ε > 0`: if
`|bvpOperator ε a b w| ≤ R` on `(l, r)`, then `|w x| ≤ max (|w l|, |w r|) + R (r - x) / α`
on `[l, r]`. The barrier is the right side. -/
theorem abs_le_of_convection {α R : ℝ} {w : ℝ → ℝ} (hlr : l < r) (hε : 0 < ε) (hα : 0 < α)
    (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hb0 : ∀ x ∈ Ioo l r, b x ≤ 0) (hw : ContinuousOn w (Icc l r))
    (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc l r, |w x| ≤ max |w l| |w r| + R * (r - x) / α := by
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

/-- Stability for `a ≥ α > 0` and `|b| ≤ B` on `[l, r]` when
`ε ≤ α² / (2 (B + 1)²)`. The exponential weight is normalized at `l`, and the bound
is `exp ((B + 1) / α * (r - l))` times the boundary and residual bound. -/
theorem abs_le_of_convection_of_small {α B R : ℝ} {w : ℝ → ℝ}
    (hlr : l < r) (hε : 0 < ε) (hα : 0 < α) (haα : ∀ x ∈ Ioo l r, α ≤ a x)
    (hbB : ∀ x ∈ Ioo l r, |b x| ≤ B) (hsmall : ε ≤ α ^ 2 / (2 * (B + 1) ^ 2))
    (hw : ContinuousOn w (Icc l r)) (hw' : ∀ x ∈ Ioo l r, ContDiffAt ℝ 2 w x)
    (hR : ∀ x ∈ Ioo l r, |bvpOperator ε a b w x| ≤ R) :
    ∀ x ∈ Icc l r,
      |w x| ≤ Real.exp ((B + 1) / α * (r - l)) * (max |w l| |w r| + 2 * R) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbB ((l + r) / 2) (by constructor <;> linarith))
  let k := (B + 1) / α
  have hk : 0 < k := div_pos (by linarith) hα
  have hk1 : 1 ≤ Real.exp (k * (r - l)) := Real.one_le_exp (by positivity)
  have hεk : ε * k ^ 2 ≤ 1 / 2 := by
    calc ε * k ^ 2 ≤ α ^ 2 / (2 * (B + 1) ^ 2) * k ^ 2 :=
          mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = 1 / 2 := by dsimp [k]; field_simp
  intro x hx
  have h := abs_le_of_dissipative (a := fun y ↦ a y - 2 * ε * k)
    (b := fun y ↦ ε * k ^ 2 - a y * k + b y)
    (w := fun y ↦ Real.exp (k * y + -(k * l)) * w y) (β := 1 / 2)
    (R := Real.exp (k * (r - l)) * R) hlr hε (by norm_num) (fun y hy ↦ by
      have h₁ : α * k = B + 1 := mul_div_cancel₀ _ hα.ne'
      have h₂ := mul_le_mul_of_nonneg_right (haα y hy) hk.le
      linarith [le_abs_self (b y), hbB y hy])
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

end TauCeti
