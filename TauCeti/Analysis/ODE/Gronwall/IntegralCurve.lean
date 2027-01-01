/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Discrete
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Two-sided Grönwall comparison of integral curves

For two integral curves of the same spatially Lipschitz field, their distance at one time
controls their distance at any other time in a closed interval. The same holds for approximate
solutions, whose velocities differ from the field by bounded residuals. The estimates follow from
`TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le` applied to the difference of the curves and
do not require completeness of the state space. The same lemma bounds a single integral curve of a
field of linear growth, and shows that an integral curve cannot enter or leave the kernel of a
linear map `ℓ` if the field `W` satisfies `‖ℓ (W z)‖ ≤ K ‖ℓ z‖`. The same argument applies to a
function `β` which solves a homogeneous linear equation `D β (W) = M β` along the curve.

## Main results

* `TauCeti.dist_le_gronwallBound_of_approx_trajectories_of_mem`: the distance between two
  approximate solutions with residuals at most `εf` and `εg` is at most
  `gronwallBound δ K (εf + εg) |t - t₀|`.
* `IsIntegralCurveOn.dist_le_mul_exp_of_mem`, `IsIntegralCurveOn.dist_le_mul_exp`: the distance
  between two integral curves grows at most exponentially.
* `IsIntegralCurveOn.norm_le_of_norm_le`: the a priori bound
  `‖y t‖ ≤ exp (K |t - s|) ‖y s‖ + B₀ · gronwallBound 0 K 1 |t - s|` on an integral curve of a
  field with `‖w t z‖ ≤ K ‖z‖ + B₀`, from any reference time `s` in the interval.
* `IsIntegralCurveOn.apply_eq_zero_iff`: a linear map `ℓ` with `‖ℓ (W z)‖ ≤ K ‖ℓ z‖` vanishes
  always or never along an integral curve of `W`.
* `IsIntegralCurveOn.apply_eq_zero_iff_of_fderivWithin_eq`: a solution `β` of a homogeneous linear
  equation `D β (W) = M β` vanishes always or never along an integral curve of `W`.
* `IsIntegralCurveOn.apply_nonneg`: the sign of a linear form `ℓ` with `|ℓ (W z)| ≤ K |ℓ z|` does
  not change along an integral curve of `W`.
-/

public section

open Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Comparison of approximate solutions in both time directions.** On `[a, b]`, let `f` and `g`
have velocities `f'` and `g'` within `εf` and `εg` of a field `v` which is uniformly Lipschitz on
time-dependent sets containing both curves. If they are at distance at most `δ` at a time
`t₀ ∈ [a, b]`, then at every `t ∈ [a, b]` they are at distance at most
`gronwallBound δ K (εf + εg) |t - t₀|`. This is the two-sided form of
`dist_le_of_approx_trajectories_ODE_of_mem`. -/
theorem TauCeti.dist_le_gronwallBound_of_approx_trajectories_of_mem {v : ℝ → E → E}
    {f f' g g' : ℝ → E} {a b t₀ δ εf εg : ℝ} {K : ℝ≥0} {S : ℝ → Set E} (ht₀ : t₀ ∈ Icc a b)
    (hLip : ∀ t ∈ Icc a b, LipschitzOnWith K (v t) (S t))
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf_bound : ∀ t ∈ Icc a b, dist (f' t) (v t (f t)) ≤ εf) (hfS : ∀ t ∈ Icc a b, f t ∈ S t)
    (hg : ∀ t ∈ Icc a b, HasDerivWithinAt g (g' t) (Icc a b) t)
    (hg_bound : ∀ t ∈ Icc a b, dist (g' t) (v t (g t)) ≤ εg) (hgS : ∀ t ∈ Icc a b, g t ∈ S t)
    (hδ : dist (f t₀) (g t₀) ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    dist (f t) (g t) ≤ gronwallBound δ K (εf + εg) |t - t₀| := by
  rw [dist_eq_norm] at hδ ⊢
  refine norm_le_gronwallBound_of_norm_derivWithin_le (f := fun r ↦ f r - g r) ht₀
    (fun r hr ↦ (hf r hr).sub (hg r hr)) hδ (fun r hr ↦ ?_) t ht
  rw [← dist_eq_norm, ← dist_eq_norm]
  linarith [dist_triangle4_right (f' r) (g' r) (v r (f r)) (v r (g r)), hf_bound r hr,
    hg_bound r hr, (hLip r hr).dist_le_mul _ (hfS r hr) _ (hgS r hr)]

/-- The distance between two integral curves grows at most exponentially in either time direction
if the field is uniformly Lipschitz on time-dependent sets containing both curves. -/
theorem IsIntegralCurveOn.dist_le_mul_exp_of_mem {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    {a b : ℝ} {K : ℝ≥0} {S : ℝ → Set E}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hLip : ∀ r ∈ Icc a b, LipschitzOnWith K (v r) (S r))
    (hγ₁ : ∀ r ∈ Icc a b, γ₁ r ∈ S r) (hγ₂ : ∀ r ∈ Icc a b, γ₂ r ∈ S r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ s) (γ₂ s) * Real.exp (K * |t - s|) := by
  simpa only [add_zero, gronwallBound_ε0] using
    TauCeti.dist_le_gronwallBound_of_approx_trajectories_of_mem (εf := 0) (εg := 0) hs hLip
      h₁ (fun _ _ ↦ (dist_self _).le) hγ₁ h₂ (fun _ _ ↦ (dist_self _).le) hγ₂ le_rfl ht

/-- The distance between two integral curves of a spatially Lipschitz field grows at most
exponentially, in either time direction from any reference time in the interval. -/
theorem IsIntegralCurveOn.dist_le_mul_exp {v : ℝ → E → E} {γ₁ γ₂ : ℝ → E}
    {a b : ℝ} {K : ℝ≥0}
    (h₁ : IsIntegralCurveOn γ₁ v (Icc a b)) (h₂ : IsIntegralCurveOn γ₂ v (Icc a b))
    (hLip : ∀ r ∈ Icc a b, LipschitzWith K (v r))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ s) (γ₂ s) * Real.exp (K * |t - s|) :=
  h₁.dist_le_mul_exp_of_mem h₂ (S := fun _ ↦ univ) (fun r hr ↦ (hLip r hr).lipschitzOnWith)
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hs ht

/-- **A priori bound on an integral curve.** If `‖w t z‖ ≤ K ‖z‖ + B₀` for `t ∈ [a, b]` and every
`z`, an integral curve `y` of `w` on `[a, b]` satisfies
`‖y t‖ ≤ exp (K |t - s|) ‖y s‖ + B₀ · gronwallBound 0 K 1 |t - s|` for all `s, t ∈ [a, b]`. -/
theorem IsIntegralCurveOn.norm_le_of_norm_le {w : ℝ → E → E} {y : ℝ → E} {K B₀ a b : ℝ}
    (hy : IsIntegralCurveOn y w (Icc a b)) (hw : ∀ t ∈ Icc a b, ∀ z, ‖w t z‖ ≤ K * ‖z‖ + B₀)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖y t‖ ≤ Real.exp (K * |t - s|) * ‖y s‖ + B₀ * gronwallBound 0 K 1 |t - s| := by
  have h := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hs hy le_rfl
    (fun r hr => hw r hr _) t ht
  rwa [TauCeti.gronwallBound_eq_mul_exp_add_mul, mul_comm (‖y s‖)] at h

section Invariance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : E → E} {K : ℝ} {γ : ℝ → E}
  {s : Set ℝ} {t₀ t : ℝ}

/-- **Invariance of the kernel of a linear map.** If `‖ℓ (W z)‖ ≤ K ‖ℓ z‖` for all `z`, then along
an integral curve of `W` on a preconnected set of times `ℓ` vanishes either always or never. -/
theorem IsIntegralCurveOn.apply_eq_zero_iff (hγ : IsIntegralCurveOn γ (fun _ ↦ W) s)
    (hs : IsPreconnected s) (ℓ : E →L[ℝ] F) (hW : ∀ z, ‖ℓ (W z)‖ ≤ K * ‖ℓ z‖) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : ℓ (γ t) = 0 ↔ ℓ (γ t₀) = 0 := by
  have key {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : ℓ (γ a) = 0) : ℓ (γ b) = 0 := by
    have hsub : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha hb
    exact TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (fun r hr ↦ ℓ.hasFDerivAt.comp_hasDerivWithinAt r ((hγ r (hsub hr)).mono hsub))
      (fun r _ ↦ hW (γ r)) left_mem_uIcc h b right_mem_uIcc
  exact ⟨key ht ht₀, key ht₀ ht⟩

/-- **Propagation of zeros along an integral curve.** Let `β` solve the homogeneous linear equation
`D β (W) = M β` on a set `C`, where the derivative is taken within `D ⊇ C` and the coefficient `M`
is continuous on `C`. Then along an integral curve of `W` which stays in `C`, on a preconnected set
of times, `β` vanishes either always or never. -/
theorem IsIntegralCurveOn.apply_eq_zero_iff_of_fderivWithin_eq {C D : Set E} {β : E → F}
    {M : E → F →L[ℝ] F} (hγ : IsIntegralCurveOn γ (fun _ ↦ W) s) (hs : IsPreconnected s)
    (hγC : MapsTo γ s C) (hCD : C ⊆ D) (hβ : ∀ q ∈ C, DifferentiableWithinAt ℝ β D q)
    (hM : ContinuousOn M C) (hβM : ∀ q ∈ C, fderivWithin ℝ β D q (W q) = M q (β q)) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : β (γ t) = 0 ↔ β (γ t₀) = 0 := by
  have key {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : β (γ a) = 0) : β (γ b) = 0 := by
    have hsub : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha hb
    have hC : MapsTo γ (uIcc a b) C := hγC.mono_left hsub
    obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hM.comp (hγ.continuousOn.mono hsub) hC)
    refine TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (f := β ∘ γ)
      (f' := fun r ↦ M (γ r) (β (γ r))) (K := K) (fun r hr ↦ ?_)
      (fun r hr ↦ (M (γ r)).le_of_opNorm_le (hK r hr) _) left_mem_uIcc h b right_mem_uIcc
    rw [← hβM (γ r) (hC hr)]
    exact (hβ (γ r) (hC hr)).hasFDerivWithinAt.comp_hasDerivWithinAt r
      ((hγ r (hsub hr)).mono hsub) (hC.mono_right hCD)
  exact ⟨key ht ht₀, key ht₀ ht⟩

/-- **Invariance of a half-space.** If `|ℓ (W z)| ≤ K |ℓ z|` for all `z`, for a linear form `ℓ`,
then the sign of `ℓ` does not change along an integral curve of `W` on a preconnected set of
times. -/
theorem IsIntegralCurveOn.apply_nonneg (hγ : IsIntegralCurveOn γ (fun _ ↦ W) s)
    (hs : IsPreconnected s) (ℓ : E →L[ℝ] ℝ) (hW : ∀ z, ‖ℓ (W z)‖ ≤ K * ‖ℓ z‖) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) (h₀ : 0 ≤ ℓ (γ t₀)) : 0 ≤ ℓ (γ t) := by
  by_contra! h
  -- Otherwise `ℓ` vanishes somewhere in between, hence always.
  obtain ⟨r, hr, hr0⟩ := hs.intermediate_value ht ht₀
    (ℓ.continuous.comp_continuousOn hγ.continuousOn) ⟨h.le, h₀⟩
  exact h.ne ((hγ.apply_eq_zero_iff hs ℓ hW hr ht).2 hr0)

end Invariance

end
