/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Scalar differential inequalities for normal strips

For the density of a normal strip on a surface, the Jacobi equation has the form
`f'' = -K * f` wherever the density is positive. Nonpositive curvature ensures that a strip
with nonnegative initial density derivative stays positive. A lower curvature bound
`-μ² ≤ K` and an initial bound `f' 0 ≤ μ * f 0` give the Riccati inequality
`f' ≤ μ * f` and an exponential upper bound.
-/

public section

namespace TauCeti

open Real Set

variable {f f' f'' : ℝ → ℝ} {b μ : ℝ}

/-- A function that is convex wherever it is positive remains above its initial tangent if it
starts positive and its initial derivative is nonnegative. Its derivative remains at least the
initial derivative. -/
theorem add_mul_le_of_deriv_deriv_nonneg_of_pos (hf : ContinuousOn f (Icc 0 b))
    (hf₀ : 0 < f 0) (hf'₀ : 0 ≤ f' 0)
    (hd : ∀ r ∈ Icc 0 b, 0 < f r → HasDerivAt f (f' r) r ∧ HasDerivAt f' (f'' r) r ∧ 0 ≤ f'' r)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    f 0 + f' 0 * t ≤ f t ∧ f' 0 ≤ f' t := by
  have hbound {c : ℝ} (hc : ∀ r ∈ Icc 0 c, 0 < f r) (hcb : c ≤ b) :
      ∀ r ∈ Icc 0 c, f 0 + f' 0 * r ≤ f r ∧ f' 0 ≤ f' r := by
    have hsub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc le_rfl hcb
    have hd' (r : ℝ) (hr : r ∈ Icc 0 c) := hd r (hsub hr) (hc r hr)
    have hconv := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 c) (hf.mono hsub)
      (fun r hr ↦ (hd' r (interior_subset hr)).1.hasDerivWithinAt)
      (fun r hr ↦ (hd' r (interior_subset hr)).2.1.hasDerivWithinAt)
      (fun r hr ↦ (hd' r (interior_subset hr)).2.2)
    intro r hr
    have h0 : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hr.1.trans hr.2⟩
    rcases hr.1.eq_or_lt with h | hrpos
    · simp [← h]
    have hs := hconv.le_slope_of_hasDerivAt h0 hr hrpos (hd' 0 h0).1
    rw [slope_def_field, sub_zero, le_div_iff₀ hrpos] at hs
    have hm := hconv.monotoneOn_deriv (fun x hx ↦ (hd' x hx).1.differentiableAt) h0 hr hr.1
    rw [(hd' 0 h0).1.deriv, (hd' r hr).1.deriv] at hm
    exact ⟨by linarith, hm⟩
  by_cases hneg : ∃ r ∈ Icc 0 b, f r ≤ 0
  · exfalso
    let Z := Icc 0 b ∩ f ⁻¹' Iic 0
    have hZc : IsClosed Z := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZne : Z.Nonempty := let ⟨r, hr, hr0⟩ := hneg; ⟨r, hr, hr0⟩
    have hZbdd : BddBelow Z := ⟨0, fun r hr ↦ hr.1.1⟩
    let τ := sInf Z
    have hτ : τ ∈ Z := hZc.csInf_mem hZne hZbdd
    have hτpos : 0 < τ := lt_of_le_of_ne hτ.1.1 (fun h ↦ not_le_of_gt hf₀ (h ▸ hτ.2))
    have hpos : ∀ r ∈ Ico 0 τ, 0 < f r := fun r hr ↦ by
      by_contra! hle
      exact hr.2.not_ge (csInf_le hZbdd ⟨⟨hr.1, hr.2.le.trans hτ.1.2⟩, hle⟩)
    have hlow : ∀ r ∈ Ico 0 τ, f 0 ≤ f r := fun r hr ↦
      (le_add_of_nonneg_right (mul_nonneg hf'₀ hr.1)).trans
        ((hbound (fun s hs ↦ hpos s ⟨hs.1, hs.2.trans_lt hr.2⟩)
          (hr.2.le.trans hτ.1.2) r ⟨hr.1, le_rfl⟩).1)
    have hcont := (hf τ hτ.1).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hτ.1.2))
    have hcl : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτpos.ne]
      exact ⟨hτpos.le, le_rfl⟩
    have hτlow := ContinuousWithinAt.closure_le hcl continuousWithinAt_const hcont hlow
    exact not_le_of_gt (hf₀.trans_le hτlow) hτ.2
  · push Not at hneg
    exact hbound hneg le_rfl t ht

/-- If the second derivative of `f` is bounded above by `μ² f` on `[0, b]` and
`f'(0) ≤ μ f(0)`, then `f' ≤ μ f` and `f(t) ≤ f(0) exp(μ t)` on the interval. -/
theorem deriv_le_mul_and_le_mul_exp_of_secondDeriv_le_sq_mul
    (hf' : ∀ r ∈ Icc 0 b, HasDerivAt f (f' r) r)
    (hf'' : ∀ r ∈ Icc 0 b, HasDerivAt f' (f'' r) r)
    (hbound : ∀ r ∈ Icc 0 b, f'' r ≤ μ ^ 2 * f r)
    (h0 : f' 0 ≤ μ * f 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    f' t ≤ μ * f t ∧ f t ≤ f 0 * rexp (μ * t) := by
  have hW (r : ℝ) (hr : r ∈ Icc 0 b) :
      HasDerivAt (fun x ↦ rexp (μ * x) * (f' x - μ * f x))
        (rexp (μ * r) * (f'' r - μ ^ 2 * f r)) r := by
    have he : HasDerivAt (fun x ↦ rexp (μ * x)) (rexp (μ * r) * μ) r := by
      simpa using ((hasDerivAt_id r).const_mul μ).exp
    exact (he.mul ((hf'' r hr).sub ((hf' r hr).const_mul μ))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hanti : AntitoneOn (fun x ↦ rexp (μ * x) * (f' x - μ * f x)) (Icc 0 b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
      (fun r hr ↦ (hW r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hW r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hbound r (interior_subset hr))))
  have hfirst (r : ℝ) (hr : r ∈ Icc 0 b) : f' r ≤ μ * f r := by
    have h := hanti ⟨le_rfl, ht.1.trans ht.2⟩ hr hr.1
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (h.trans (sub_nonpos.mpr h0)) (Real.exp_pos _))
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun r hr ↦ (hf' r (hsub hr)).continuousAt.continuousWithinAt
  have hexp := le_gronwallBound_of_liminf_deriv_right_le (K := μ) (ε := 0) hcont
    (fun r hr q hq ↦ by
      have hd := (hf' r (hsub (Ico_subset_Icc_self hr))).hasDerivWithinAt (s := Ici r)
      simpa only [slope_def_field, div_eq_inv_mul] using hd.liminf_right_slope_le hq)
    (le_rfl (a := f 0)) (fun r hr ↦ by
      simpa only [add_zero] using hfirst r (hsub (Ico_subset_Icc_self hr)))
  exact ⟨hfirst t ht, by simpa only [gronwallBound_ε0, sub_zero] using hexp t ⟨ht.1, le_rfl⟩⟩

end TauCeti
