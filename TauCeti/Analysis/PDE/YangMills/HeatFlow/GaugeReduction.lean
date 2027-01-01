/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.PDE.YangMills.HeatFlow.Basic
import TauCeti.Analysis.ODE.DysonSeries.ContDiff
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Reduction of the Yang–Mills heat flow to the local caloric gauge

Let `A` be a connection on `J × E`, smooth up to the boundary, where `J` is an interval of heat
times containing `0`, for instance `[0, S)`. The solution `O` of
```
∂_sO = O A_s,   O(0, x) = 1
```
is smooth on `J × E` with invertible values, and the `s`-component of the gauge transform `O·A`
is `O A_s O⁻¹ - (∂_sO) O⁻¹ = 0`. So every covariant Yang–Mills heat flow is gauge equivalent to one
in the local caloric gauge `A_s = 0`, by a gauge transformation which is the identity at `s = 0` and
is unique up to gauge transformations independent of `s`.

The solution `O` is the Dyson series of `s ↦ A_s(s, x)`. Smoothness up to the boundary follows from
the smooth dependence of the Dyson series on parameters, after a smooth extension of `A_s` across
the ends of a compact slab.

## Main definitions

* `TauCeti.localCaloricTransformation`: the gauge transformation `O`.

## Main results

* `TauCeti.contDiffOn_localCaloricTransformation`, `TauCeti.isUnit_localCaloricTransformation`,
  `TauCeti.hasDerivWithinAt_localCaloricTransformation`,
  `TauCeti.localCaloricTransformation_mem_unitary`.
* `TauCeti.eq_mul_localCaloricTransformation`,
  `TauCeti.eq_mul_localCaloricTransformation_of_gaugeAction`: uniqueness of the gauge transformation
  up to gauge transformations independent of `s`.
* `TauCeti.exists_contDiffOn_eqOn_gaugeAction`: the gauge transform is smooth up to the boundary.
* `TauCeti.IsCovariantYangMillsHeatFlow.exists_localCaloric`: the reduction of a covariant
  Yang–Mills heat flow to the local caloric gauge.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 5.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff Ring Topology

namespace TauCeti

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The gauge transformation `O` with `∂_sO = O A_s` and `O(0, x) = 1`, as the Dyson series of
`s ↦ A_s(s, x)`. -/
def localCaloricTransformation (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) (z : ℝ × E) : 𝔸 :=
  dysonSeries (fun s ↦ A (s, z.2) (1, 0)) z.1

theorem localCaloricTransformation_def (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) (z : ℝ × E) :
    localCaloricTransformation A z = dysonSeries (fun s ↦ A (s, z.2) (1, 0)) z.1 :=
  (rfl)

@[simp]
theorem localCaloricTransformation_zero (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) (x : E) :
    localCaloricTransformation A (0, x) = 1 := by
  simp [localCaloricTransformation_def]

variable {J : Set ℝ} {A : ℝ × E → ℝ × E →L[ℝ] 𝔸}

/-! ### Compact slabs -/

/-- Every point of an interval `J` containing `0` has a neighborhood in `J` that is a compact
interval containing `0`. -/
private theorem exists_Icc_mem_nhdsWithin (hJ : J.OrdConnected) (h0 : 0 ∈ J) {s : ℝ}
    (hs : s ∈ J) : ∃ a b : ℝ, Icc a b ⊆ J ∧ 0 ∈ Icc a b ∧ s ∈ Icc a b ∧ Icc a b ∈ 𝓝[J] s := by
  obtain ⟨b, hb, hsb, hbn⟩ : ∃ b ∈ J, s ≤ b ∧ Iic b ∈ 𝓝[J] s := by
    by_cases h : ∃ r ∈ J, s < r
    · obtain ⟨r, hr, hsr⟩ := h
      exact ⟨r, hr, hsr.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hsr)⟩
    · push Not at h
      exact ⟨s, hs, le_rfl, mem_of_superset self_mem_nhdsWithin h⟩
  obtain ⟨a, ha, has, han⟩ : ∃ a ∈ J, a ≤ s ∧ Ici a ∈ 𝓝[J] s := by
    by_cases h : ∃ r ∈ J, r < s
    · obtain ⟨r, hr, hsr⟩ := h
      exact ⟨r, hr, hsr.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hsr)⟩
    · push Not at h
      exact ⟨s, hs, le_rfl, mem_of_superset self_mem_nhdsWithin h⟩
  refine ⟨min a 0, max b 0, hJ.out (by rcases min_choice a 0 with h | h <;> rwa [h])
    (by rcases max_choice b 0 with h | h <;> rwa [h]), ⟨min_le_right _ _, le_max_right _ _⟩,
    ⟨(min_le_left _ _).trans has, hsb.trans (le_max_left _ _)⟩, ?_⟩
  filter_upwards [hbn, han] with r hr hr'
  exact ⟨(min_le_left _ _).trans hr', (mem_Iic.1 hr).trans (le_max_left _ _)⟩

/-- On a compact interval `K` containing `0`, the path `s ↦ A_s(s, x)` agrees with a path continuous
on `ℝ` whose values are values of `A_s(·, x)` on `K`. -/
private theorem exists_continuous_eqOn (hA : ContinuousOn A (J ×ˢ univ)) (x : E) {a b : ℝ}
    (hab : Icc a b ⊆ J) (h0 : 0 ∈ Icc a b) :
    ∃ q : ℝ → 𝔸, Continuous q ∧ (∀ s, ∃ r ∈ Icc a b, q s = A (r, x) (1, 0)) ∧
      EqOn (fun s ↦ A (s, x) (1, 0)) q (Icc a b) := by
  have hle : a ≤ b := h0.1.trans h0.2
  have hp : ContinuousOn (fun s ↦ A (s, x) (1, 0)) (Icc a b) :=
    (hA.comp (by fun_prop) fun s hs ↦ ⟨hab hs, mem_univ x⟩).clm_apply continuousOn_const
  exact ⟨fun s ↦ A (projIcc a b hle s, x) (1, 0),
    hp.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (projIcc a b hle s).property,
    fun s ↦ ⟨projIcc a b hle s, (projIcc a b hle s).property, rfl⟩,
    fun s hs ↦ by simp only [projIcc_of_mem hle hs]⟩

/-- On a compact interval containing `0`, the gauge transformation is the Dyson series of any path
which agrees there with `s ↦ A_s(s, x)`. -/
private theorem eqOn_dysonSeries {q : ℝ → 𝔸} {x : E} {a b : ℝ} (h0 : 0 ∈ Icc a b)
    (hq : EqOn (fun s ↦ A (s, x) (1, 0)) q (Icc a b)) :
    EqOn (fun s ↦ localCaloricTransformation A (s, x)) (dysonSeries q) (Icc a b) :=
  fun _ hs ↦ dysonSeries_congr (hq.mono (ordConnected_Icc.uIcc_subset h0 hs))

/-! ### The gauge transformation -/

section Transformation

variable [CompleteSpace 𝔸]

/-- The gauge transformation to the local caloric gauge has invertible values. -/
theorem isUnit_localCaloricTransformation (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hA : ContinuousOn A (J ×ˢ univ)) {s : ℝ} (hs : s ∈ J) (x : E) :
    IsUnit (localCaloricTransformation A (s, x)) := by
  obtain ⟨a, b, hab, h0, hs, -⟩ := exists_Icc_mem_nhdsWithin hJ h0 hs
  obtain ⟨q, hq, -, hAq⟩ := exists_continuous_eqOn hA x hab h0
  rw [show localCaloricTransformation A (s, x) = dysonSeries q s from eqOn_dysonSeries h0 hAq hs]
  exact isUnit_dysonSeries hq s

/-- The gauge transformation to the local caloric gauge solves `∂_sO = O A_s` on `J`. -/
theorem hasDerivWithinAt_localCaloricTransformation (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hA : ContinuousOn A (J ×ˢ univ)) {s : ℝ} (hs : s ∈ J) (x : E) :
    HasDerivWithinAt (fun r ↦ localCaloricTransformation A (r, x))
      (localCaloricTransformation A (s, x) * A (s, x) (1, 0)) J s := by
  obtain ⟨a, b, hab, h0, hs, hn⟩ := exists_Icc_mem_nhdsWithin hJ h0 hs
  obtain ⟨q, hq, -, hAq⟩ := exists_continuous_eqOn hA x hab h0
  have heq := eqOn_dysonSeries h0 hAq
  have h := (hasDerivAt_dysonSeries hq s).hasDerivWithinAt (s := J)
  rw [← heq hs, ← hAq hs] at h
  exact h.congr_of_eventuallyEq (heq.eventuallyEq_of_mem hn) (heq hs)

/-- If `A_s` is skew-adjoint, the gauge transformation to the local caloric gauge is unitary. -/
theorem localCaloricTransformation_mem_unitary [StarRing 𝔸] [ContinuousStar 𝔸]
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hA : ContinuousOn A (J ×ˢ univ)) {s : ℝ} (hs : s ∈ J)
    {x : E} (hskew : ∀ r ∈ J, star (A (r, x) (1, 0)) = -A (r, x) (1, 0)) :
    localCaloricTransformation A (s, x) ∈ unitary 𝔸 := by
  obtain ⟨a, b, hab, h0, hs, -⟩ := exists_Icc_mem_nhdsWithin hJ h0 hs
  obtain ⟨q, hq, hval, hAq⟩ := exists_continuous_eqOn hA x hab h0
  rw [show localCaloricTransformation A (s, x) = dysonSeries q s from eqOn_dysonSeries h0 hAq hs]
  refine dysonSeries_mem_unitary hq (fun r ↦ ?_) s
  obtain ⟨r', hr', hr⟩ := hval r
  rw [hr, hskew r' (hab hr')]

/-- The gauge transformation to the local caloric gauge is smooth on `J × E`, up to the boundary. -/
theorem contDiffOn_localCaloricTransformation [CompleteSpace E] (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hA : ContDiffOn ℝ ∞ A (J ×ˢ univ)) :
    ContDiffOn ℝ ∞ (localCaloricTransformation A) (J ×ˢ univ) := by
  rintro ⟨s, x⟩ ⟨hs, -⟩
  obtain ⟨a, b, hab, h0, hs', hn⟩ := exists_Icc_mem_nhdsWithin hJ h0 hs
  obtain ⟨g, hg, hgA⟩ := HalfSpaceExtension.exists_contDiff_eqOn_Icc_prod (n := ⊤)
    (f := fun z : ℝ × E ↦ A z (1, 0)) ((hA.mono (prod_mono_left hab)).clm_apply contDiffOn_const)
  have hO : ContDiff ℝ ∞ fun z : ℝ × E ↦ dysonSeries (fun s ↦ g (s, z.2)) z.1 :=
    (contDiff_parametric_dysonSeries (p := fun (x : E) s ↦ g (s, x))
      (hg.comp (contDiff_snd.prodMk contDiff_fst))).comp (contDiff_snd.prodMk contDiff_fst)
  have heq : EqOn (localCaloricTransformation A)
      (fun z : ℝ × E ↦ dysonSeries (fun s ↦ g (s, z.2)) z.1) (Icc a b ×ˢ univ) := fun z hz ↦
    eqOn_dysonSeries h0 (fun r hr ↦ (hgA (x := (r, z.2)) ⟨hr, mem_univ z.2⟩).symm) hz.1
  refine hO.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem ?_) (heq ⟨hs', mem_univ x⟩)
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hn univ_mem

/-- **Uniqueness up to `s`-independent gauge transformations.** If `O'(·, x)` is continuous on `J`
and `∂_sO' = O' A_s` at the interior times, then `O'(s, x) = O'(0, x) O(s, x)`. -/
theorem eq_mul_localCaloricTransformation (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hA : ContinuousOn A (J ×ˢ univ)) {x : E} {O' : ℝ → 𝔸} (hO' : ContinuousOn O' J)
    (hd : ∀ s ∈ interior J, HasDerivAt O' (O' s * A (s, x) (1, 0)) s) {s : ℝ} (hs : s ∈ J) :
    O' s = O' 0 * localCaloricTransformation A (s, x) := by
  obtain ⟨a, b, hab, h0, hs, -⟩ := exists_Icc_mem_nhdsWithin hJ h0 hs
  obtain ⟨q, hq, -, hAq⟩ := exists_continuous_eqOn hA x hab h0
  rw [show localCaloricTransformation A (s, x) = dysonSeries q s from eqOn_dysonSeries h0 hAq hs]
  -- The inverse `V` of the Dyson series of `q` solves `V' = -q V`, so `O' V` is constant.
  have hV (r : ℝ) := hasDerivAt_dysonSeriesLeft hq.neg r
  have hcont : ContinuousOn (fun r ↦ O' r * dysonSeriesLeft (-q) r) (Icc a b) :=
    (hO'.mono hab).mul (continuous_dysonSeriesLeft hq.neg).continuousOn
  have hconst : O' s * dysonSeriesLeft (-q) s = O' 0 := by
    rcases (h0.1.trans h0.2).eq_or_lt with rfl | hlt
    · obtain rfl : s = 0 := by rw [Icc_self, mem_singleton_iff] at h0 hs; rw [h0, hs]
      simp
    have hderiv : ∀ r ∈ Ioo a b, HasDerivAt (fun r ↦ O' r * dysonSeriesLeft (-q) r) 0 r := by
      intro r hr
      refine ((hd r (interior_mono hab (by rwa [interior_Icc]))).mul (hV r)).congr_deriv ?_
      rw [show A (r, x) (1, 0) = q r from hAq (Ioo_subset_Icc_self hr)]
      simp [mul_assoc]
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hderiv r hr).differentiableAt.differentiableWithinAt)
      fun r hr ↦ (hderiv r hr).deriv
    have hcl : EqOn (fun r ↦ O' r * dysonSeriesLeft (-q) r) (fun _ ↦ c) (Icc a b) :=
      EqOn.of_subset_closure hc hcont continuousOn_const Ioo_subset_Icc_self
        (closure_Ioo hlt.ne).ge
    simpa using (hcl hs).trans (hcl h0).symm
  have hinv := dysonSeriesLeft_mul_dysonSeries_neg hq.neg s
  rw [neg_neg] at hinv
  rw [← hconst, mul_assoc, hinv, mul_one]

/-- **Uniqueness of the reduction.** Every gauge transformation `O'`, smooth on `J × E` with
invertible values, for which the `s`-component of `O'·A` vanishes at the interior times is the
product `O'(0, x) O(s, x)` of a gauge transformation independent of `s` and
`O = localCaloricTransformation A`. -/
theorem eq_mul_localCaloricTransformation_of_gaugeAction (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hA : ContinuousOn A (J ×ˢ univ)) {O' : ℝ × E → 𝔸} (hO' : ContDiffOn ℝ ∞ O' (J ×ˢ univ))
    (hu : ∀ z ∈ J ×ˢ univ, IsUnit (O' z))
    (hz : ∀ z ∈ interior J ×ˢ univ, gaugeAction ℝ O' A z (1, 0) = 0) {s : ℝ} (hs : s ∈ J) (x : E) :
    O' (s, x) = O' (0, x) * localCaloricTransformation A (s, x) := by
  refine eq_mul_localCaloricTransformation (O' := fun r ↦ O' (r, x)) hJ h0 hA
    (hO'.continuousOn.comp (by fun_prop) fun r hr ↦ ⟨hr, mem_univ x⟩) (fun r hr ↦ ?_) hs
  have hmem : (r, x) ∈ interior J ×ˢ (univ : Set E) := ⟨hr, mem_univ x⟩
  have hd : DifferentiableAt ℝ O' (r, x) := (hO'.contDiffAt (prod_mem_nhds
    (mem_interior_iff_mem_nhds.1 hr) univ_mem)).differentiableAt (by simp)
  rw [← (gaugeAction_apply_eq_zero_iff_fderiv_eq (hu _ ⟨interior_subset hr, mem_univ x⟩) A (1, 0)).1
    (hz _ hmem)]
  exact HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, x)) r hd.hasFDerivAt
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))

end Transformation

/-! ### The gauge transform up to the boundary -/

/-- **The gauge transform is smooth up to the boundary.** On a set `S` with unique derivatives, let
the connection `A` and the gauge transformation `O` be smooth, with `O` invertible. Then the gauge
transform `O·A` in the interior of `S` is the restriction of a connection smooth on `S`. -/
theorem exists_contDiffOn_eqOn_gaugeAction [HasSummableGeomSeries 𝔸] {S : Set E}
    (hS : UniqueDiffOn ℝ S) {A : E → E →L[ℝ] 𝔸} {O : E → 𝔸} (hA : ContDiffOn ℝ ∞ A S)
    (hO : ContDiffOn ℝ ∞ O S) (hu : ∀ x ∈ S, IsUnit (O x)) :
    ∃ A' : E → E →L[ℝ] 𝔸, ContDiffOn ℝ ∞ A' S ∧ EqOn A' (gaugeAction ℝ O A) (interior S) := by
  have hinv : ContDiffOn ℝ ∞ (fun x ↦ (O x)⁻¹ʳ) S := fun x hx ↦ by
    obtain ⟨u, hxu⟩ := hu x hx
    exact ContDiffAt.comp_contDiffWithinAt x (hxu ▸ contDiffAt_ringInverse ℝ u) (hO x hx)
  have hdO : ContDiffOn ℝ ∞ (fderivWithin ℝ O S) S := hO.fderivWithin hS (by simp)
  refine ⟨fun x ↦ ((mul ℝ 𝔸).flip (O x)⁻¹ʳ ∘L mul ℝ 𝔸 (O x)) ∘L A x -
    (mul ℝ 𝔸).flip (O x)⁻¹ʳ ∘L fderivWithin ℝ O S x, ?_, fun x hx ↦ ?_⟩
  · have hR := (mul ℝ 𝔸).flip.contDiff.comp_contDiffOn hinv
    exact ((hR.clm_comp ((mul ℝ 𝔸).contDiff.comp_contDiffOn hO)).clm_comp hA).sub
      (hR.clm_comp hdO)
  · ext v
    simp [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]

/-! ### Reduction of the covariant flow -/

/-- **Reduction to the local caloric gauge.** Let `J` be an interval of heat times containing `0`
and with interior points, and let `A` be a covariant Yang–Mills heat flow on `J × E`. With
`O = localCaloricTransformation A`, the solution of `∂_sO = O A_s`, `O(0, x) = 1`, there is a
covariant Yang–Mills heat flow `A'` on `J × E`, equal to the gauge transform `O·A` at the interior
times, with `A'_s = 0` on `J × E`. -/
theorem IsCovariantYangMillsHeatFlow.exists_localCaloric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace 𝔸]
    {A : ℝ × E → ℝ × E →L[ℝ] 𝔸} (h : IsCovariantYangMillsHeatFlow J A) (hJ : J.OrdConnected)
    (h0 : 0 ∈ J) (hint : (interior J).Nonempty) :
    ∃ A' : ℝ × E → ℝ × E →L[ℝ] 𝔸, IsCovariantYangMillsHeatFlow J A' ∧
      EqOn A' (gaugeAction ℝ (localCaloricTransformation A) A) (interior J ×ˢ univ) ∧
      ∀ z ∈ J ×ˢ univ, A' z (1, 0) = 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  have hA := h.contDiffOn
  have hO := contDiffOn_localCaloricTransformation hJ h0 hA
  have hu (z : ℝ × E) (hz : z ∈ J ×ˢ univ) : IsUnit (localCaloricTransformation A z) :=
    isUnit_localCaloricTransformation hJ h0 hA.continuousOn hz.1 z.2
  have hintE : interior (J ×ˢ (univ : Set E)) = interior J ×ˢ univ := by
    rw [interior_prod_eq, interior_univ]
  have hsub : interior J ×ˢ (univ : Set E) ⊆ J ×ˢ univ := prod_mono_left interior_subset
  have hconv : Convex ℝ J := hJ.convex
  obtain ⟨A', hA', hOA⟩ := exists_contDiffOn_eqOn_gaugeAction
    ((uniqueDiffOn_convex hconv hint).prod uniqueDiffOn_univ) hA hO hu
  rw [hintE] at hOA
  refine ⟨A', h.congr_gaugeAction (hO.mono hsub) (fun z hz ↦ hu z (hsub hz)) hA' hOA, hOA, ?_⟩
  have hzero : EqOn (fun z ↦ A' z (1, 0)) (fun _ ↦ 0) (interior J ×ˢ univ) := by
    rintro ⟨s, x⟩ hz
    have hJs : J ∈ 𝓝 s := mem_interior_iff_mem_nhds.1 hz.1
    have hOd : DifferentiableAt ℝ (localCaloricTransformation A) (s, x) :=
      (hO.contDiffAt (prod_mem_nhds hJs univ_mem)).differentiableAt (by simp)
    have hd := (hasDerivWithinAt_localCaloricTransformation hJ h0 hA.continuousOn
      (interior_subset hz.1) x).hasDerivAt hJs
    have hd' : HasDerivAt (fun r ↦ localCaloricTransformation A (r, x))
        (fderiv ℝ (localCaloricTransformation A) (s, x) (1, 0)) s :=
      HasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, x)) s hOd.hasFDerivAt
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
    simp only [hOA hz]
    exact (gaugeAction_apply_eq_zero_iff_fderiv_eq (hu _ (hsub hz)) A (1, 0)).2 (hd'.unique hd)
  refine hzero.of_subset_closure (hA'.continuousOn.clm_apply continuousOn_const)
    continuousOn_const hsub ?_
  rw [closure_prod_eq, closure_univ, hconv.closure_interior_eq_closure_of_nonempty_interior hint]
  exact prod_mono_left subset_closure

end TauCeti
