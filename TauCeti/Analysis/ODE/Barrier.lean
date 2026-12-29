/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Monotone.Basic
-- Private: monotonicity from the derivative, and the derivative of the norm.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Crossing an annulus costs energy

Let `γ` solve `γ' = V(γ)` on a time interval, and let `f` decrease along `γ` at rate at least `c`
times the speed `‖V‖` while `γ` is in the annulus `s < dist w x < r`. Then `f + c * dist (·) x` is
antitone along `γ` while it is in the annulus, so a crossing of the annulus costs at least
`c * (r - s)` of `f`. Only the times of the interval matter, so the estimate applies to a curve
on a manifold read in a chart during the crossing, as well as to a global integral curve.

## Main results

* `TauCeti.antitoneOn_add_mul_dist`: along a curve solving `γ' = V(γ)` and avoiding `x`, on which
  `f` decreases at rate at least `c ‖V‖`, the function `f + c * dist (·) x` is antitone.
* `TauCeti.mul_sub_le_sub_of_dist_le_of_le_dist`: a curve solving `γ' = V(γ)` on a time interval,
  along which `f` decreases at rate at least `c ‖V‖` on an annulus, loses at least `c` times the
  width of the annulus in crossing it.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x : E}

/-- Let `γ` be continuous on `[a, b]` and solve `γ' = V(γ)` on `(a, b)`, and let `f ∘ γ` be
continuous on `[a, b]`. If on `(a, b)` the curve avoids `x` and `f` decreases at rate at least `c`
times the speed `‖V‖`, then `f + c * dist (·) x` is antitone along `γ` on `[a, b]`: the value of
`f` drops at least `c` times as fast as the curve can move away from `x`. -/
theorem antitoneOn_add_mul_dist {V : E → E} {γ : ℝ → E} {c a b : ℝ}
    (hγc : ContinuousOn γ (Icc a b)) (hfc : ContinuousOn (fun τ ↦ f (γ τ)) (Icc a b))
    (hγ : ∀ τ ∈ Ioo a b, HasDerivAt γ (V (γ τ)) τ)
    (hf : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ f (γ τ)) (hc : 0 ≤ c)
    (hann : ∀ τ ∈ Ioo a b, γ τ ≠ x ∧ c * ‖V (γ τ)‖ ≤ -fderiv ℝ f (γ τ) (V (γ τ))) :
    AntitoneOn (fun τ ↦ f (γ τ) + c * dist (γ τ) x) (Icc a b) := by
  simp only [dist_eq_norm]
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun τ ↦ fderiv ℝ f (γ τ) (V (γ τ)) + c * fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ)))
  · exact hfc.add (continuousOn_const.mul ((hγc.sub continuousOn_const).norm))
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hnorm : HasDerivAt (fun σ ↦ ‖γ σ - x‖)
        (fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ))) τ :=
      ((contDiffAt_norm ℝ (sub_ne_zero.2 (hann τ hτ).1)).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt τ ((hγ τ hτ).sub_const x)
    exact (((hf τ hτ).hasFDerivAt.comp_hasDerivAt τ (hγ τ hτ)).add
      (hnorm.const_mul c)).hasDerivWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    -- The derivative of the norm has operator norm at most one.
    have hL : fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ)) ≤ ‖V (γ τ)‖ :=
      calc fderiv ℝ (‖·‖) (γ τ - x) (V (γ τ))
          ≤ ‖fderiv ℝ (‖·‖) (γ τ - x)‖ * ‖V (γ τ)‖ :=
            (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ 1 * ‖V (γ τ)‖ := by
            gcongr
            simpa using norm_fderiv_le_of_lipschitz ℝ (f := fun v : E ↦ ‖v‖)
              (x₀ := γ τ - x) lipschitzWith_one_norm
        _ = ‖V (γ τ)‖ := one_mul _
    nlinarith [(hann τ hτ).2]

/-- **Crossing an annulus costs energy.** Let `γ` be continuous on `[a, b]` and solve `γ' = V(γ)` on
`(a, b)`, with `f ∘ γ` continuous and antitone on `[a, b]`. Suppose that `γ` starts within distance
`s` of `x`, stays within distance `r` of `x` before the time `b` and is at distance at least `r` at
`b`. If `f` decreases at rate at least `c` times the speed `‖V‖` on the annulus `s < dist w x < r`,
then `f` drops by at least `c * (r - s)` between the times `a` and `b`. -/
theorem mul_sub_le_sub_of_dist_le_of_le_dist {V : E → E} {γ : ℝ → E}
    {a b s r c : ℝ} (hab : a ≤ b) (hγc : ContinuousOn γ (Icc a b))
    (hfc : ContinuousOn (fun τ ↦ f (γ τ)) (Icc a b))
    (hanti : AntitoneOn (fun τ ↦ f (γ τ)) (Icc a b))
    (hγ : ∀ τ ∈ Ioo a b, HasDerivAt γ (V (γ τ)) τ)
    (hf : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ f (γ τ)) (hc : 0 ≤ c)
    (hbar : ∀ w, s < dist w x → dist w x < r → c * ‖V w‖ ≤ -fderiv ℝ f w (V w))
    (has : dist (γ a) x ≤ s) (hlt : ∀ τ ∈ Ico a b, dist (γ τ) x < r)
    (hrb : r ≤ dist (γ b) x) :
    c * (r - s) ≤ f (γ a) - f (γ b) := by
  -- `a'` is the last time before `b` at which `γ` is within distance `s` of `x`.
  set B : Set ℝ := {τ ∈ Icc a b | dist (γ τ) x ≤ s}
  have hBc : IsClosed B := (continuous_dist.comp_continuousOn
    (hγc.prodMk continuousOn_const)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hBbdd : BddAbove B := ⟨b, fun τ hτ ↦ hτ.1.2⟩
  have haB : sSup B ∈ B := hBc.csSup_mem ⟨a, ⟨le_rfl, hab⟩, has⟩ hBbdd
  set a' := sSup B
  have hafter : ∀ τ, a' < τ → τ ≤ b → s < dist (γ τ) x := fun τ hτ hτb ↦ by
    by_contra! hh
    exact (not_le.2 hτ) (le_csSup hBbdd ⟨⟨haB.1.1.trans hτ.le, hτb⟩, hh⟩)
  -- Between `a'` and `b` the curve crosses the annulus, losing `c * (r - s)` of `f`.
  have hs0 : 0 ≤ s := dist_nonneg.trans has
  have hsub : Icc a' b ⊆ Icc a b := Icc_subset_Icc haB.1.1 le_rfl
  have hIoo {τ : ℝ} (hτ : τ ∈ Ioo a' b) : τ ∈ Ioo a b := ⟨haB.1.1.trans_lt hτ.1, hτ.2⟩
  have hF := antitoneOn_add_mul_dist (x := x) (hγc.mono hsub) (hfc.mono hsub)
    (fun τ hτ ↦ hγ τ (hIoo hτ)) (fun τ hτ ↦ hf τ (hIoo hτ)) hc (fun τ hτ ↦
    ⟨fun hEq ↦ by linarith [hafter τ hτ.1 hτ.2.le, dist_eq_zero.2 hEq],
      hbar _ (hafter τ hτ.1 hτ.2.le) (hlt τ ⟨(hIoo hτ).1.le, hτ.2⟩)⟩)
    ⟨le_rfl, haB.1.2⟩ ⟨haB.1.2, le_rfl⟩ haB.1.2
  have hfa' : f (γ a') ≤ f (γ a) := hanti ⟨le_rfl, hab⟩ haB.1 haB.1.1
  have hcb : c * r ≤ c * dist (γ b) x := mul_le_mul_of_nonneg_left hrb hc
  have hca : c * dist (γ a') x ≤ c * s := mul_le_mul_of_nonneg_left haB.2 hc
  linarith

end TauCeti
