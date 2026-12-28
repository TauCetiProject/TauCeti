/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import TauCeti.Topology.Compactness.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Uniform derivative bounds on a strip of the plane

Let `k l : ℝ × ℝ → Y` be `C¹` maps on a strip `|u.1| < r` into a real normed space. Suppose both
have derivative `A` along the segment `{0} × [a, b]`, agree off the slab `a ≤ u.2 ≤ b`, and that
the derivative of `l` is invariant under translation in the second coordinate. Then on a thinner
strip both derivatives are within `ε` of `A` (`TauCeti.exists_pos_forall_norm_fderiv_sub_lt`).

Over the compact segment this is continuity of the derivatives together with the tube lemma
(`IsCompact.eventually_forall_of_forall_eventually`). Off the slab the derivative of `k` is that of
`l`, which is read back at one of the ends of the segment by the translation invariance.

A map on `(a, b) × ℝ` whose derivative has norm at most `C` has slices that vary
`C`-Lipschitz continuously in the first coordinate
(`TauCeti.dist_le_mul_abs_sub_of_norm_fderiv_le`), by the mean value inequality.

A map whose derivative is exponentially close to that of a stationary cylinder `(s, t) ↦ y(t)` as
`s → ∞` has derivative in `s` tending to zero, uniformly in `t`
(`TauCeti.tendstoUniformly_fderiv_apply_one_zero_of_norm_le_exp`).

This is the uniform estimate behind straightening a concordance near an arc: there `k` and `l` are
the concordance and the standard strip read in coordinates, which agree near the two ends of the
time interval.
-/

public section

open Set

namespace TauCeti

/-- **Uniform derivative bounds on a strip.** Let `k` and `l` be `C¹` on the strip `|u.1| < r`,
equal off the slab `a ≤ u.2 ≤ b`, with derivative `A` along the segment `{0} × [a, b]`, and with
the derivative of `l` independent of the second coordinate. Then on a thinner strip both
derivatives are within `ε` of `A`. -/
theorem exists_pos_forall_norm_fderiv_sub_lt {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {k l : ℝ × ℝ → Y} {r a b ε : ℝ} {A : ℝ × ℝ →L[ℝ] Y} (hr : 0 < r)
    (hab : a ≤ b) (hε : 0 < ε) (hkC : ContDiffOn ℝ 1 k {u | |u.1| < r})
    (hlC : ContDiffOn ℝ 1 l {u | |u.1| < r})
    (hkl : ∀ u : ℝ × ℝ, |u.1| < r → (u.2 < a ∨ b < u.2) → k u = l u)
    (hlt : ∀ (u : ℝ × ℝ) (s : ℝ), fderiv ℝ l (u + (0, s)) = fderiv ℝ l u)
    (hkA : ∀ t ∈ Icc a b, fderiv ℝ k (0, t) = A) (hlA : ∀ t ∈ Icc a b, fderiv ℝ l (0, t) = A) :
    ∃ ρ > 0, ρ ≤ r ∧ ∀ u : ℝ × ℝ, |u.1| < ρ →
      ‖fderiv ℝ k u - A‖ < ε ∧ ‖fderiv ℝ l u - A‖ < ε := by
  set W : Set (ℝ × ℝ) := {u | |u.1| < r}
  have hW : IsOpen W := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  -- Over the segment `{0} × [a, b]` this is continuity of the derivatives.
  obtain ⟨ρ₁, hρ₁, hρ₁O⟩ := isCompact_Icc.exists_pos_forall_norm_lt
      (Q := fun θ t => ((θ, t) : ℝ × ℝ) ∈ W ∩ (fun u => (fderiv ℝ k u, fderiv ℝ l u)) ⁻¹'
        {q | ‖q.1 - A‖ < ε ∧ ‖q.2 - A‖ < ε}) fun t ht =>
      IsOpen.mem_nhds (x := ((0 : ℝ), t))
        (((hkC.continuousOn_fderiv_of_isOpen hW le_rfl).prodMk
          (hlC.continuousOn_fderiv_of_isOpen hW le_rfl)).isOpen_inter_preimage hW
          ((isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_const))
            continuous_const).inter
            (isOpen_lt (continuous_norm.comp (continuous_snd.sub continuous_const))
              continuous_const)))
      ⟨by simpa [W] using hr, by simp [hkA t ht, hlA t ht, hε]⟩
  simp only [Real.norm_eq_abs] at hρ₁O
  refine ⟨min ρ₁ r, lt_min hρ₁ hr, min_le_right _ _, fun u hu => ?_⟩
  have hu₁ : |u.1| < ρ₁ := hu.trans_le (min_le_left _ _)
  by_cases ht : u.2 ∈ Icc a b
  · exact (hρ₁O hu₁ u.2 ht).2
  -- Off `[a, b]` the two maps agree near `u`, and the derivative of `l` is read at `a` or `b`.
  have hev (O : Set (ℝ × ℝ)) (hO : IsOpen O) (huO : u ∈ O)
      (hO' : ∀ v ∈ O, v.2 < a ∨ b < v.2) : fderiv ℝ k u = fderiv ℝ l u := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(hO.inter hW).mem_nhds ⟨huO, hu.trans_le (min_le_right _ _)⟩] with v hv
    exact hkl v hv.2 (hO' v hv.1)
  rcases not_and_or.1 ht with h0 | h1
  · have hlu : fderiv ℝ l u = fderiv ℝ l (u.1, a) := by simpa using hlt (u.1, a) (u.2 - a)
    rw [hev {v | v.2 < a} (isOpen_lt continuous_snd continuous_const) (not_le.1 h0)
      (fun v hv => Or.inl hv), hlu]
    have := (hρ₁O hu₁ a ⟨le_rfl, hab⟩).2.2
    exact ⟨this, this⟩
  · have hlu : fderiv ℝ l u = fderiv ℝ l (u.1, b) := by simpa using hlt (u.1, b) (u.2 - b)
    rw [hev {v | b < v.2} (isOpen_lt continuous_const continuous_snd) (not_le.1 h1)
      (fun v hv => Or.inr hv), hlu]
    have := (hρ₁O hu₁ b ⟨hab, le_rfl⟩).2.2
    exact ⟨this, this⟩

/-- On a strip `(a, b) × ℝ` where the derivative of `u` is bounded by `C ≥ 0`, the loops depend
`C`-Lipschitz continuously on `s` in the uniform distance. -/
theorem dist_le_mul_abs_sub_of_norm_fderiv_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {u : ℝ × ℝ → V} {a b C : ℝ}
    (hu : DifferentiableOn ℝ u (Ioo a b ×ˢ univ)) (hC : ∀ z ∈ Ioo a b ×ˢ univ, ‖fderiv ℝ u z‖ ≤ C)
    {s σ : ℝ} (hs : s ∈ Ioo a b) (hσ : σ ∈ Ioo a b) (t : ℝ) :
    dist (u (s, t)) (u (σ, t)) ≤ C * |s - σ| := by
  have h := ((convex_Ioo a b).prod convex_univ).norm_image_sub_le_of_norm_fderiv_le (f := u)
    (fun z hz ↦ hu.differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)) hC (x := (σ, t)) (y := (s, t))
    ⟨hσ, mem_univ t⟩ ⟨hs, mem_univ t⟩
  rwa [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
    Real.norm_eq_abs, ← dist_eq_norm] at h

/-- If the derivative of a map on the strip is exponentially close to that of a stationary
cylinder, `(σ, τ) ↦ τ X(t)` at `(s, t)`, as `s → ∞`, then its derivative in `s` tends to zero,
uniformly in `t`. -/
theorem tendstoUniformly_fderiv_apply_one_zero_of_norm_le_exp {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {v : ℝ × ℝ → V} {X : ℝ → V} {C κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ s in Filter.atTop, ∀ t, ‖fderiv ℝ v (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * Real.exp (-(κ * s))) :
    TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t) (1, 0)) (fun _ ↦ 0) Filter.atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [h, (Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).eventually_lt_const hε]
    with s hs hsε t
  rw [dist_zero_left]
  refine lt_of_le_of_lt ?_ hsε
  have h' := (fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)).le_opNorm (1, 0)
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', zero_smul, sub_zero, Prod.norm_mk, norm_one, norm_zero,
    zero_le_one, sup_of_le_left, mul_one] at h'
  exact h'.trans (hs t)

end TauCeti
