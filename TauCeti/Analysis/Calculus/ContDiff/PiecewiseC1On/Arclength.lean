/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Calculus.ContDiff.Arclength
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# The arclength parametrization of a piecewise `C¹` curve

Let `γ` be piecewise `C¹` on `[a, b]`, with values in a real normed space, with `deriv γ t = 0` for
only finitely many `t ∈ [a, b]`. Such `t` include every point where `γ` is not differentiable, such
as a corner, since there `deriv γ` is `0` by convention; `a` and `b` are among them exactly when
`deriv γ` vanishes there. At each such `t` let the unit tangent `‖γ'‖⁻¹ • γ'` have a limit from the
right if `t < b`, and from the left if `a < t`. Then its natural parameterization
`naturalParameterization γ (Icc a b) a` is piecewise `C¹` on the length interval
(`IsPiecewiseC1On.isPiecewiseC1On_naturalParameterization`), with speed one: off a finite set of
breakpoints, on every nondegenerate closed piece with no breakpoint inside, it is `C¹` and its
derivative within the piece has norm one
(`IsPiecewiseC1On.exists_breakpoints_naturalParameterization`). Since `γ` is its natural
parameterization composed with its cumulative variation on `[a, b]`
(`LocallyBoundedVariationOn.naturalParameterization_variationOnFromTo`), a curve that stops, such as
`t ↦ t³` at `0`, is thus a piecewise `C¹` curve with speed one composed with a monotone change of
parameter. The arclength is computed on the ordered interval `Set.Icc a b`, from `a`: for `b < a`
that interval is empty and the length interval is the point `0`, so the results then say nothing
about the curve run backwards from `a` to `b`.

The proof works on the pieces of `[a, b]` between consecutive breakpoints and zeros of `deriv γ`,
on the image of each of which the natural parameterization is `C¹` with speed one
(`LocallyBoundedVariationOn.contDiffOn_naturalParameterization`).
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {a b : ℝ}

/-- At a point `e` of a `C¹` piece `[q, q']`, `q < q'`, the unit tangent `‖γ'‖⁻¹ • γ'` has a limit
along `l`: if `deriv γ e = 0`, by `h`; otherwise `γ` is differentiable at `e`, and `hlim` gives the
unit vector of the derivative as the limit. -/
private theorem exists_tendsto_unitTangent {q q' e : ℝ} {l : Filter ℝ} (hqq' : q < q')
    (he : e ∈ Icc q q')
    (hlim : derivWithin γ (Icc q q') e ≠ 0 → Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) l
      (𝓝 (‖derivWithin γ (Icc q q') e‖⁻¹ • derivWithin γ (Icc q q') e)))
    (h : deriv γ e = 0 → ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) l (𝓝 v)) :
    ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) l (𝓝 v) := by
  by_cases h0 : deriv γ e = 0
  · exact h h0
  rw [← (differentiableAt_of_deriv_ne_zero h0).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hqq' e he)] at h0
  exact ⟨_, hlim h0⟩

/-- **The arclength parametrization of a curve with limiting directions.** Let `γ` be piecewise
`C¹` on `[a, b]`, with `deriv γ t = 0` for only finitely many `t ∈ [a, b]`, among them every point
where `γ` is not differentiable. At each such `t` let the unit tangent `‖γ'‖⁻¹ • γ'` have a limit
from the right if `t < b`, and from the left if `a < t`. Then its natural parameterization, the
arclength being computed on `Set.Icc a b` from `a`, is piecewise `C¹` on the length interval
`[0, L]`, with speed one: there is a finite set of breakpoints in `(0, L)` such that on every
nondegenerate closed interval in `[0, L]` with no breakpoint inside, it is `C¹` and its derivative
within the interval has norm one. For `b < a` the length interval is the point `0`. -/
theorem IsPiecewiseC1On.exists_breakpoints_naturalParameterization (hγ : IsPiecewiseC1On γ a b)
    (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v)) :
    ∃ p : Finset ℝ, ↑p ⊆ Ioo 0 (eVariationOn γ (Icc a b)).toReal ∧
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc 0 (eVariationOn γ (Icc a b)).toReal →
        Disjoint (↑p : Set ℝ) (Ioo c d) →
          ContDiffOn ℝ 1 (naturalParameterization γ (Icc a b) a) (Icc c d) ∧
            ∀ t ∈ Icc c d,
              ‖derivWithin (naturalParameterization γ (Icc a b) a) (Icc c d) t‖ = 1 := by
  classical
  set θ := variationOnFromTo γ (Icc a b) a
  set L := (eVariationOn γ (Icc a b)).toReal with hLdef
  rcases lt_or_ge b a with hba | hab
  · -- An empty parameter interval has a one-point length interval.
    refine ⟨∅, by simp, fun c d hcd hsub _ ↦ absurd (hsub (right_mem_Icc.2 hcd.le)).2 ?_⟩
    rw [hLdef, eVariationOn.subsingleton γ (by simp [Icc_eq_empty hba.not_ge]),
      ENNReal.toReal_zero]
    exact not_le.2 ((hsub (left_mem_Icc.2 hcd.le)).1.trans_lt hcd)
  have hθb : θ b = L := variationOnFromTo.eq_toReal_eVariationOn_Icc γ a b
  obtain ⟨p, hp, hpieces⟩ := hγ.exists_breakpoints
  rw [min_eq_left hab, max_eq_right hab] at hp
  -- The times that bound the pieces: the ends, the breakpoints and the stops.
  set Q : Finset ℝ := insert a (insert b (p ∪ hZ.toFinset)) with hQdef
  have hQ (x : ℝ) (hx : x ∈ Q) : x ∈ Icc a b := by
    simp only [hQdef, Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset,
      mem_ofPred_eq] at hx
    rcases hx with rfl | rfl | hx | hx
    exacts [left_mem_Icc.2 hab, right_mem_Icc.2 hab, Ioo_subset_Icc_self (hp hx), hx.1]
  refine ⟨(Q.image θ).filter (· ∈ Ioo 0 L), fun x hx ↦ (Finset.mem_filter.1 hx).2,
    fun c d hcd hsub hdisj ↦ ?_⟩
  have hc : c ∈ Icc 0 L := hsub (left_mem_Icc.2 hcd.le)
  have hd : d ∈ Icc 0 L := hsub (right_mem_Icc.2 hcd.le)
  obtain ⟨q, hqQ, q', hq'Q, hqq', hθq, hθq', hgap⟩ := Finset.exists_consecutive_of_notMem_Ioo
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    (fun x hx ↦ (hQ x hx).1) hcd
    ((variationOnFromTo.self _ _ _).trans_le hc.1) (hd.2.trans_eq hθb.symm) fun x hx hx' ↦
      Set.disjoint_left.1 hdisj (Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_image_of_mem θ hx, hc.1.trans_lt hx'.1, hx'.2.trans_le hd.2⟩)) hx'
  have hsub' : Icc q q' ⊆ Icc a b := Icc_subset_Icc (hQ q hqQ).1 (hQ q' hq'Q).2
  have hC := hpieces q q' (uIcc_of_le hab ▸ hsub') (Set.disjoint_left.2 fun x hx ↦ hgap x
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))))
  obtain ⟨v, hv⟩ := exists_tendsto_unitTangent hqq' (left_mem_Icc.2 hqq'.le)
    (hC.tendsto_unitTangent_nhdsGT le_rfl)
    (hright q ⟨(hQ q hqQ).1, hqq'.trans_le (hQ q' hq'Q).2⟩)
  obtain ⟨w, hw⟩ := exists_tendsto_unitTangent hqq' (right_mem_Icc.2 hqq'.le)
    (hC.tendsto_unitTangent_nhdsLT le_rfl)
    (hleft q' ⟨(hQ q hqQ).1.trans_lt hqq', (hQ q' hq'Q).2⟩)
  obtain ⟨hCD, h1⟩ :=
    hγ.boundedVariationOn_Icc.locallyBoundedVariationOn.contDiffOn_naturalParameterization
      (left_mem_Icc.2 hab) hsub' hC (fun t ht h0 ↦ hgap t (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (hZ.mem_toFinset.2 ⟨hsub' (Ioo_subset_Icc_self ht), h0⟩)))) ht) hqq' hv hw
  have hcdsub : Icc c d ⊆ Icc (θ q) (θ q') := Icc_subset_Icc hθq hθq'
  refine ⟨hCD.mono hcdsub, fun t ht ↦ ?_⟩
  rw [derivWithin_subset hcdsub (uniqueDiffOn_Icc hcd t ht)
    (hCD.differentiableOn one_ne_zero t (hcdsub ht))]
  exact h1 t (hcdsub ht)

/-- **The arclength parametrization of a curve with limiting directions is piecewise `C¹`.** Under
the hypotheses of `IsPiecewiseC1On.exists_breakpoints_naturalParameterization`, the natural
parameterization of `γ`, the arclength being computed on `Set.Icc a b` from `a`, is piecewise `C¹`
on the length interval `[0, L]`; for `b < a` that interval is the point `0`. -/
theorem IsPiecewiseC1On.isPiecewiseC1On_naturalParameterization (hγ : IsPiecewiseC1On γ a b)
    (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v)) :
    IsPiecewiseC1On (naturalParameterization γ (Icc a b) a) 0
      (eVariationOn γ (Icc a b)).toReal := by
  obtain ⟨p, hp, hpieces⟩ := hγ.exists_breakpoints_naturalParameterization hZ hright hleft
  have hL : (0 : ℝ) ≤ (eVariationOn γ (Icc a b)).toReal := ENNReal.toReal_nonneg
  refine IsPiecewiseC1On.of_breakpoints ?_ p (by rwa [min_eq_left hL, max_eq_right hL])
    fun c d hsub hdisj ↦ ?_
  · rw [uIcc_of_le hL]
    exact hγ.continuousOn_Icc.continuousOn_naturalParameterization
  rcases lt_or_ge c d with hcd | hdc
  · exact (hpieces c d hcd (uIcc_of_le hL ▸ hsub) hdisj).1
  -- A degenerate piece has at most one point.
  intro x hx
  rw [(subsingleton_Icc_of_ge hdc).eq_singleton_of_mem hx]
  exact contDiffWithinAt_singleton

end TauCeti
