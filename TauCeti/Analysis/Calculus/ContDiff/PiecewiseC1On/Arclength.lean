/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Order.Interval.Finite
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# The arclength parametrization of a piecewise `C¹` curve

Let `γ` be piecewise `C¹` on `[a, b]`, with values in a real normed space, with speed vanishing
at only finitely many times, at each of which its unit tangent `‖γ'‖⁻¹ • γ'` has one-sided limits.
Then its natural parameterization `naturalParameterization γ (Icc a b) a` is piecewise `C¹` on the
length interval: off a finite set of breakpoints it is `C¹` with speed one on every closed piece
(`IsPiecewiseC1On.exists_breakpoints_naturalParameterization`). Since `γ` is its natural
parameterization composed with its cumulative variation on `[a, b]`
(`LocallyBoundedVariationOn.naturalParameterization_variationOnFromTo`), a curve that stops, such
as `t ↦ t³` at `0`, is thus a piecewise `C¹` curve with speed one composed with a monotone change of
parameter.

The proof works on the pieces of `[a, b]` between consecutive breakpoints and stops of `γ`. On such
a piece the cumulative variation `θ` of `γ` is
strictly increasing with derivative `‖γ'‖` inside
(`LocallyBoundedVariationOn.hasDerivAt_variationOnFromTo`). The natural parameterization is
`γ ∘ θ⁻¹` there, with derivative the unit tangent of `γ` read through `θ⁻¹`, and the one-sided
limits of the unit tangent make it `C¹` up to the ends of the piece
(`TauCeti.contDiffOn_Icc_of_continuous_jet`).
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {a b q q' : ℝ}

/-- On a `C¹` piece `[q, q']` with derivative vanishing nowhere inside, the unit tangent
`‖γ'‖⁻¹ • γ'` extends from `(q, q')` to a continuous function of norm one on `[q, q']`, when it has
one-sided limits `v` at `q` and `w` at `q'`. -/
private theorem exists_continuousOn_unitTangent (hqq' : q < q') (hC : ContDiffOn ℝ 1 γ (Icc q q'))
    (hne : ∀ t ∈ Ioo q q', deriv γ t ≠ 0) {v w : E}
    (hv : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] q) (𝓝 v))
    (hw : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] q') (𝓝 w)) :
    ∃ U : ℝ → E, ContinuousOn U (Icc q q') ∧ (∀ x ∈ Icc q q', ‖U x‖ = 1) ∧
      ∀ x ∈ Ioo q q', U x = ‖deriv γ x‖⁻¹ • deriv γ x := by
  set u : ℝ → E := fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t with hudef
  set U : ℝ → E := fun x ↦ if x = q then v else if x = q' then w else u x with hUdef
  have hUIoo (x : ℝ) (hx : x ∈ Ioo q q') : U x = u x := by
    simp only [hUdef, hx.1.ne', hx.2.ne, ite_false]
  have hunorm (x : ℝ) (hx : x ∈ Ioo q q') : ‖u x‖ = 1 := by
    simp only [hudef, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x hx))]
  have hUq : U q = v := by simp only [hUdef, ite_true]
  have hUq' : U q' = w := by simp only [hUdef, hqq'.ne', ite_false, ite_true]
  refine ⟨U, fun x hx ↦ ?_, fun x hx ↦ ?_, hUIoo⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | h
    · rw [continuousWithinAt_Icc_iff_Ici hqq', ← continuousWithinAt_Ioi_iff_Ici,
        ContinuousWithinAt, hUq]
      exact hv.congr' (by filter_upwards [Ioo_mem_nhdsGT hqq'] with y hy using (hUIoo y hy).symm)
    rcases eq_or_lt_of_le hx.2 with rfl | h'
    · rw [continuousWithinAt_Icc_iff_Iic hqq', ← continuousWithinAt_Iio_iff_Iic,
        ContinuousWithinAt, hUq']
      exact hw.congr' (by filter_upwards [Ioo_mem_nhdsLT hqq'] with y hy using (hUIoo y hy).symm)
    have hdc : ContinuousAt (deriv γ) x :=
      ((hC.continuousOn_derivWithin (uniqueDiffOn_Icc hqq') le_rfl).continuousAt
        (Icc_mem_nhds h h')).congr (by
          filter_upwards [Ioo_mem_nhds h h'] with y hy
          exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2))
    refine (((hdc.norm.inv₀ (norm_ne_zero_iff.2 (hne x ⟨h, h'⟩))).smul hdc).congr ?_)
      |>.continuousWithinAt
    filter_upwards [Ioo_mem_nhds h h'] with y hy using (hUIoo y hy).symm
  · rcases eq_or_lt_of_le hx.1 with rfl | h
    · rw [hUq, ← mem_sphere_zero_iff_norm]
      refine Metric.isClosed_sphere.mem_of_tendsto hv ?_
      filter_upwards [Ioo_mem_nhdsGT hqq'] with t ht
      exact mem_sphere_zero_iff_norm.2 (hunorm t ht)
    rcases eq_or_lt_of_le hx.2 with rfl | h'
    · rw [hUq', ← mem_sphere_zero_iff_norm]
      refine Metric.isClosed_sphere.mem_of_tendsto hw ?_
      filter_upwards [Ioo_mem_nhdsLT hqq'] with t ht
      exact mem_sphere_zero_iff_norm.2 (hunorm t ht)
    rw [hUIoo x ⟨h, h'⟩]
    exact hunorm x ⟨h, h'⟩

/-- Inside the image of a `C¹` piece `[q, q']` of `[a, b]` under the cumulative variation, the
natural parameterization has as derivative the unit tangent `‖γ'‖⁻¹ • γ'` read through a
continuous inverse `ψ` of the cumulative variation on the piece. -/
private theorem hasDerivAt_naturalParameterization_of_mem_Ioo
    (hBV : BoundedVariationOn γ (Icc a b)) (hab : a ≤ b) (hsub : Icc q q' ⊆ Icc a b)
    (hC : ContDiffOn ℝ 1 γ (Icc q q')) (hne : ∀ t ∈ Ioo q q', deriv γ t ≠ 0)
    {ψ : ℝ → ℝ} {σ₀ σ₁ σ : ℝ} (hψ : MapsTo ψ (Icc σ₀ σ₁) (Icc q q'))
    (hθψ : ∀ s ∈ Icc σ₀ σ₁, variationOnFromTo γ (Icc a b) a (ψ s) = s) (hσ : σ ∈ Ioo σ₀ σ₁)
    (hψσ : ψ σ ∈ Ioo q q') (hψc : ContinuousAt ψ σ) :
    HasDerivAt (naturalParameterization γ (Icc a b) a)
      (‖deriv γ (ψ σ)‖⁻¹ • deriv γ (ψ σ)) σ := by
  have hlbv := hBV.locallyBoundedVariationOn
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hmem : Icc σ₀ σ₁ ∈ 𝓝 σ := Icc_mem_nhds hσ.1 hσ.2
  have hψ' := (hlbv.hasDerivAt_variationOnFromTo ha hsub hC hψσ).of_local_left_inverse hψc
    (norm_ne_zero_iff.2 (hne _ hψσ)) (eventually_of_mem hmem hθψ)
  have hγ' : HasDerivAt γ (deriv γ (ψ σ)) (ψ σ) :=
    ((hC.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hψσ.1 hψσ.2)).hasDerivAt
  refine (hγ'.scomp σ hψ').congr_of_eventuallyEq (eventually_of_mem hmem fun s hs ↦ ?_)
  conv_lhs => rw [← hθψ s hs]
  exact hlbv.naturalParameterization_variationOnFromTo ha (hsub (hψ hs))

/-- At the left end `q` of a `C¹` piece `[q, q']`, the unit tangent has a limit from the right,
given one where the derivative vanishes. -/
private theorem exists_tendsto_unitTangent_nhdsGT (hqq' : q < q')
    (hC : ContDiffOn ℝ 1 γ (Icc q q'))
    (h : deriv γ q = 0 → ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] q) (𝓝 v)) :
    ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] q) (𝓝 v) := by
  by_cases h0 : deriv γ q = 0
  · exact h h0
  have hw := (differentiableAt_of_deriv_ne_zero h0).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hqq' q (left_mem_Icc.2 hqq'.le))
  have hlim := hC.tendsto_deriv_nhdsGT le_rfl hqq'
  rw [hw] at hlim
  exact ⟨_, ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h0)).smul
    continuousAt_id).tendsto.comp hlim⟩

/-- At the right end `q'` of a `C¹` piece `[q, q']`, the unit tangent has a limit from the left,
given one where the derivative vanishes. -/
private theorem exists_tendsto_unitTangent_nhdsLT (hqq' : q < q')
    (hC : ContDiffOn ℝ 1 γ (Icc q q'))
    (h : deriv γ q' = 0 → ∃ w, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] q') (𝓝 w)) :
    ∃ w, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] q') (𝓝 w) := by
  by_cases h0 : deriv γ q' = 0
  · exact h h0
  have hw := (differentiableAt_of_deriv_ne_zero h0).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hqq' q' (right_mem_Icc.2 hqq'.le))
  have hlim := hC.tendsto_deriv_nhdsLT le_rfl hqq'
  rw [hw] at hlim
  exact ⟨_, ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h0)).smul
    continuousAt_id).tendsto.comp hlim⟩

/-- On a `C¹` piece `[q, q']` of `[a, b]` with derivative vanishing nowhere inside, and with
one-sided limits of the unit tangent at its ends where the derivative vanishes there, the natural
parameterization is `C¹` with a derivative of norm one on every nondegenerate closed interval
inside the image of the piece under the cumulative variation. -/
private theorem contDiffOn_naturalParameterization_of_piece
    (hBV : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b)
    (hqq' : q < q') (hsub : Icc q q' ⊆ Icc a b) (hC : ContDiffOn ℝ 1 γ (Icc q q'))
    (hne : ∀ t ∈ Ioo q q', deriv γ t ≠ 0)
    (hright : deriv γ q = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] q) (𝓝 v))
    (hleft : deriv γ q' = 0 →
      ∃ w, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] q') (𝓝 w))
    {c d : ℝ} (hcd : c < d) (hcdsub : Icc c d ⊆
      Icc (variationOnFromTo γ (Icc a b) a q) (variationOnFromTo γ (Icc a b) a q')) :
    ContDiffOn ℝ 1 (naturalParameterization γ (Icc a b) a) (Icc c d) ∧
      ∀ t ∈ Icc c d, ‖derivWithin (naturalParameterization γ (Icc a b) a) (Icc c d) t‖ = 1 := by
  set θ := variationOnFromTo γ (Icc a b) a
  set Γ := naturalParameterization γ (Icc a b) a
  have hlbv := hBV.locallyBoundedVariationOn
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hθcont : ContinuousOn θ (Icc q q') := fun t ht ↦
    ((hBV.continuousWithinAt_variationOnFromTo_iff ha (hsub ht)).2 (hcont t (hsub ht))).mono hsub
  -- The inverse `ψ` of `θ` on the piece.
  have hθmono := hlbv.strictMonoOn_variationOnFromTo_of_deriv_ne_zero ha hsub hne
  have hsurj : SurjOn θ (Icc q q') (Icc (θ q) (θ q')) := intermediate_value_Icc hqq'.le hθcont
  have hψmem := hsurj.mapsTo_invFunOn
  have hθψ := hsurj.rightInvOn_invFunOn
  have hψIoo := hsurj.mapsTo_invFunOn_Ioo
  have hψcont := hθmono.continuousOn_invFunOn_Icc hθcont
  set ψ := Function.invFunOn θ (Icc q q')
  obtain ⟨v, hv⟩ := exists_tendsto_unitTangent_nhdsGT hqq' hC hright
  obtain ⟨w, hw⟩ := exists_tendsto_unitTangent_nhdsLT hqq' hC hleft
  obtain ⟨U, hUcont, hUnorm, hUIoo⟩ := exists_continuousOn_unitTangent hqq' hC hne hv hw
  have hΓcont : ContinuousOn Γ (Icc (θ q) (θ q')) :=
    ((hcont.mono hsub).comp hψcont hψmem).congr fun σ hσ ↦ by
      conv_lhs => rw [← hθψ hσ]
      exact hlbv.naturalParameterization_variationOnFromTo ha (hsub (hψmem hσ))
  have hDcont : ContinuousOn (U ∘ ψ) (Icc (θ q) (θ q')) := hUcont.comp hψcont hψmem
  have hderiv (σ : ℝ) (hσ : σ ∈ Ioo (θ q) (θ q')) : HasDerivAt Γ ((U ∘ ψ) σ) σ := by
    rw [Function.comp_apply, hUIoo _ (hψIoo hσ)]
    exact hasDerivAt_naturalParameterization_of_mem_Ioo hBV hab hsub hC hne hψmem hθψ hσ
      (hψIoo hσ) ((hψcont σ (Ioo_subset_Icc_self hσ)).continuousAt (Icc_mem_nhds hσ.1 hσ.2))
  have hCD : ContDiffOn ℝ 1 Γ (Icc (θ q) (θ q')) := by
    refine contDiffOn_Icc_of_continuous_jet (J := fun j ↦ if j = 0 then Γ else U ∘ ψ)
      (fun _ _ ↦ by simp) (fun j hj ↦ ?_) (fun j hj x hx ↦ ?_)
    · interval_cases j
      · simpa using hΓcont
      · simpa using hDcont
    · interval_cases j
      simpa using hderiv x hx
  refine ⟨hCD.mono hcdsub, fun t ht ↦ ?_⟩
  rw [((hasDerivWithinAt_Icc_of_continuousOn hΓcont hDcont hderiv (hcdsub ht)).mono
    hcdsub).derivWithin (uniqueDiffOn_Icc hcd t ht)]
  exact hUnorm _ (hψmem (hcdsub ht))

/-- **The arclength parametrization of a curve with limiting directions.** Let `γ` be piecewise
`C¹` on `[a, b]`, with speed vanishing at only finitely many times, at each of which its unit
tangent `‖γ'‖⁻¹ • γ'` has one-sided limits. Then its natural parameterization is piecewise `C¹` on
the length interval `[0, L]`, with speed one: off a finite set of breakpoints in `(0, L)`, it is
`C¹` with a derivative of norm one on every closed piece. -/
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
  set θ := variationOnFromTo γ (Icc a b) a with hθdef
  set L := (eVariationOn γ (Icc a b)).toReal with hLdef
  rcases lt_or_ge b a with hba | hab
  · -- An empty parameter interval has a one-point length interval.
    refine ⟨∅, by simp, fun c d hcd hsub _ ↦ absurd hcd (not_lt.2 ?_)⟩
    have hL0 : L = 0 := by
      rw [hLdef, eVariationOn.subsingleton γ (by simp [Icc_eq_empty hba.not_ge]),
        ENNReal.toReal_zero]
    exact ((hsub (right_mem_Icc.2 hcd.le)).2.trans_eq hL0).trans
      (hsub (left_mem_Icc.2 hcd.le)).1
  have hBV := hγ.boundedVariationOn_Icc
  have hθb : θ b = L := by
    simp only [hθdef, hLdef, variationOnFromTo.eq_of_le _ _ hab, inter_self]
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
  refine contDiffOn_naturalParameterization_of_piece hBV
    hγ.continuousOn_Icc hab hqq' hsub'
    (hpieces q q' (uIcc_of_le hab ▸ hsub') (Set.disjoint_left.2 fun x hx ↦ hgap x
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))))
    (fun t ht h0 ↦ hgap t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (hZ.mem_toFinset.2 ⟨hsub' (Ioo_subset_Icc_self ht), h0⟩)))) ht)
    (hright q ⟨(hQ q hqQ).1, hqq'.trans_le (hQ q' hq'Q).2⟩)
    (hleft q' ⟨(hQ q hqQ).1.trans_lt hqq', (hQ q' hq'Q).2⟩) hcd (Icc_subset_Icc hθq hθq')

end TauCeti
