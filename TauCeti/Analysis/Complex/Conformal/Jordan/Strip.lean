/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Jordan.CrossRatio
public import TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane
public import TauCeti.Analysis.Complex.UpperHalfPlane.Log
import TauCeti.Analysis.Complex.Conformal.Strip.Automorphism
import TauCeti.Analysis.Complex.Conformal.Strip.Basic

/-!
# Conformal maps of the strip onto a Jordan domain with two marked boundary points

Let `Ω` be a bounded domain of `ℂ` whose frontier is a Jordan curve, and let `x ≠ y` be two points
of that frontier. They cut the frontier into two arcs, and `Ω` is a *bigon* with corners `x` and
`y`. This file shows that `Ω` is the image of the strip `ℝ × (0, 1) = {z | 0 < z.im < 1}` under a
holomorphic bijection `u` which extends continuously and injectively to the closed strip, carries
the two boundary lines `ℝ` and `ℝ + i` onto `frontier Ω \ {x, y}`, and tends to `x` at the negative
end and to `y` at the positive end of the strip. Two such maps whose lower boundary lines have
images that meet differ by a translation of the strip in the real direction.

These are the holomorphic strips of Lagrangian Floer theory and of Heegaard Floer homology in their
simplest local model: a strip `u : ℝ × [0, 1] → Σ` with `u(s, 0)` on one curve and `u(s, 1)` on
another, running from the corner `x` to the corner `y`, whose domain is an embedded bigon. The
results here say that such strips exist, and that two of them whose lower boundary lines run along
the same arc are related by the translation action of `ℝ`.

## Main results

* `TauCeti.exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier`: **existence**. There is a
  holomorphic bijection of the open strip onto `Ω`, continuous on the closed strip, which maps the
  closed strip bijectively onto `closure Ω \ {x, y}` and its two boundary lines onto
  `frontier Ω \ {x, y}`, and tends to `x` as `re z → -∞` and to `y` as `re z → ∞`.
* `TauCeti.eqOn_add_of_tendsto_of_bijOn_strip`: **uniqueness up to translation**. Two holomorphic
  bijections `u` and `v` of the open strip onto `Ω` with the same limits at the two ends which have
  the same boundary limit at the points `s` and `t` of the lower boundary line satisfy
  `u z = v (z + (t - s))` on the strip.
* `TauCeti.exists_eqOn_add_of_continuousOn_strip`: hence two such maps which are continuous on the
  closed strip, and whose lower boundary lines have intersecting images, differ by a translation on
  the closed strip.
* `TauCeti.exists_continuousOn_bijOn_strip_image_setOf_im_eq_zero_eq_frontier_diff`: **the boundary
  arcs**. If closed sets `A` and `B` cover `frontier Ω` and meet on it exactly at `x` and `y`, there
  is such a map carrying the lower line onto the arc `frontier Ω \ B` and the upper line onto the
  arc `frontier Ω \ A`, running from `x` to `y` or from `y` to `x`.
* `TauCeti.image_setOf_im_eq_zero_ne_of_tendsto`: two such maps running in opposite directions have
  different lower arcs, so the direction in the previous statement is decided by `Ω`, `A` and `B`.

The exponential `z ↦ exp (π z)` maps the open strip onto the upper half-plane, the closed strip onto
the closed upper half-plane with `0` removed, the union of the two boundary lines onto the real line
with `0` removed, and the two ends to `0` and `∞` (`TauCeti.bijOn_exp_pi_mul_add_strip` and its
companions). Existence follows from Carathéodory's theorem on the closed upper half-plane,
`TauCeti.exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier`, with `∞` sent to
`y`, after translating a preimage of `x` to `0`. For uniqueness, the real Möbius transformation
`w ↦ (w - 1) / w` and the logarithm give a holomorphic bijection of the upper half-plane onto the
strip (`TauCeti.bijOn_log_sub_div_sub_div_pi` and its companions) sending the real points `1`, `0`
and `-1` to the negative end, the positive end and the point `log 2 / π` of the lower boundary line.
Composed with it, two strip maps with the same limits at the ends and at that point become conformal
maps of the upper half-plane onto `Ω` with the same limits at three real points, which coincide by
the three-point normalization
`TauCeti.eqOn_upperHalfPlaneSet_of_tendsto_of_bijOn`.

The uniqueness statements here assume that the two maps meet on their lower boundary lines. For
maps which, like those of the existence statement, extend continuously to the closed strip without
taking the values `x` and `y` there, `TauCeti.exists_eqOn_add_of_bijOn_of_notMem_image` removes
that assumption: a holomorphic automorphism of the strip fixing both ends is a translation
(`TauCeti.exists_eqOn_add_of_bijOn_strip`), so it preserves each boundary line.

The first existence statement does not say which of the two arcs carries the lower boundary line.
boundary line is connected, so its image lies in one of the two arcs, and the two lines share out
the two arcs between them (`TauCeti.image_setOf_im_eq_zero_eq_diff_or`). The reflection
`z ↦ i - z` of the strip exchanges both the two lines and the two ends, which gives a strip map
with the lower line on a prescribed arc, running in one of the two directions. Since a strip map
running from `y` to `x`, composed with this reflection, is a translate of any strip map running
from `x` to `y`, two strip maps running in opposite directions have their lower lines on different
arcs. In a Heegaard diagram with the `α`-arc and the `β`-arc of a bigon as the two arcs, this is
the orientation of the bigon: the holomorphic strips with the lower line on `α` run in only one
direction.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6, Sections 1--2.
* C. Carathéodory, Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung,
  Math. Ann. 73 (1913).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. 159 (2004), 1027--1158.
-/

public section

open Bornology Complex Filter Function Set Topology UpperHalfPlane
open scoped Real

namespace TauCeti

/-! ### Existence -/

/-- **A Jordan bigon is the conformal image of a strip.** Let `Ω` be a bounded, connected open
subset of `ℂ` whose frontier is a Jordan curve, and let `x ≠ y` be points of that frontier. Then
there is a map `u`, holomorphic on the open strip `0 < z.im < 1` and continuous on the closed strip,
which maps the open strip bijectively onto `Ω`, the closed strip bijectively onto
`closure Ω \ {x, y}` and its two boundary lines bijectively onto `frontier Ω \ {x, y}`, and which
tends to `x` as `re z → -∞` and to `y` as `re z → ∞` within the closed strip. -/
theorem exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω)) {x y : ℂ}
    (hx : x ∈ frontier Ω) (hy : y ∈ frontier Ω) (hxy : x ≠ y) :
    ∃ u : ℂ → ℂ, ContinuousOn u {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1} ∧ BijOn u {z | z.im ∈ Ioo 0 1} Ω ∧
      BijOn u {z | z.im ∈ Icc 0 1} (closure Ω \ {x, y}) ∧
      BijOn u {z | z.im = 0 ∨ z.im = 1} (frontier Ω \ {x, y}) ∧
      Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x) ∧
      Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y) := by
  obtain ⟨f, hfc, hfd, hfH, hfcl, hfR, hfy⟩ :=
    exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hy
  -- a real preimage `a` of `x`
  obtain ⟨z₀, hz₀, hfz₀⟩ := hfR.surjOn ⟨hx, hxy⟩
  set a : ℝ := z₀.re
  have ha : (a : ℂ) = z₀ := Complex.ext (by simp [a]) (by simpa using hz₀.symm)
  have hfa : f a = x := ha ▸ hfz₀
  set T : ℂ → ℂ := fun z => cexp (π * z) + a
  have hdiff : Differentiable ℂ T := fun z =>
    ((differentiableAt_const _).mul differentiableAt_id).cexp.add_const _
  have hpair (S : Set ℂ) : (S \ {y}) \ {x} = S \ {x, y} := by
    rw [sdiff_sdiff, union_comm, singleton_union]
  have hcl := hfcl.sdiff_singleton (a := (a : ℂ)) (by simp)
  have hR := hfR.sdiff_singleton (a := (a : ℂ)) (by simp)
  rw [hfa, hpair] at hcl hR
  have hT₀ := bijOn_exp_pi_mul_add_closedStrip a
  refine ⟨f ∘ T, hfc.comp hdiff.continuous.continuousOn fun z hz => (hT₀.mapsTo hz).1,
    hfd.comp hdiff.differentiableOn (bijOn_exp_pi_mul_add_strip a).mapsTo,
    hfH.comp (bijOn_exp_pi_mul_add_strip a), hcl.comp hT₀,
    hR.comp (bijOn_exp_pi_mul_add_strip_boundary a), ?_, ?_⟩
  · have hT : Tendsto T (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1})
        (𝓝[{w : ℂ | 0 ≤ w.im}] (a : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_exp_pi_mul_add_comap_re_atBot a).mono_left inf_le_left,
        mem_inf_of_right (mem_principal.mpr fun z hz => (hT₀.mapsTo hz).1)⟩
    exact hfa ▸ ((hfc _ (by simp)).tendsto.comp hT)
  · have hT : Tendsto T (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1})
        (cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) :=
      tendsto_inf.mpr ⟨(tendsto_exp_pi_mul_add_comap_re_atTop a).mono_left inf_le_left,
        tendsto_principal.mpr (mem_inf_of_right (mem_principal.mpr fun z hz =>
          (hT₀.mapsTo hz).1))⟩
    exact hfy.comp hT

/-! ### Uniqueness up to translation -/

/-- Uniqueness of strip maps normalized at the point `log 2 / π` of the lower boundary line. -/
private theorem eqOn_of_tendsto_log_two_div_pi {Ω : Set ℂ} (hΩb : IsBounded Ω)
    (hΩJ : IsJordanCurve (frontier Ω)) {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1})
    (hv : DifferentiableOn ℂ v {z | z.im ∈ Ioo 0 1}) (huΩ : BijOn u {z | z.im ∈ Ioo 0 1} Ω)
    (hvΩ : BijOn v {z | z.im ∈ Ioo 0 1} Ω) {x y w : ℂ}
    (hux : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (huy : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y))
    (huw : Tendsto u (𝓝[{z | z.im ∈ Ioo 0 1}] ((Real.log 2 / π : ℝ) : ℂ)) (𝓝 w))
    (hvw : Tendsto v (𝓝[{z | z.im ∈ Ioo 0 1}] ((Real.log 2 / π : ℝ) : ℂ)) (𝓝 w)) :
    EqOn u v {z | z.im ∈ Ioo 0 1} := by
  have hL := bijOn_log_sub_div_sub_div_pi zero_lt_one
  have hLd := differentiableOn_log_sub_div_sub_div_pi zero_lt_one
  have h1 := tendsto_log_sub_div_sub_div_pi_comap_re_atBot zero_lt_one
  have h0 := tendsto_log_sub_div_sub_div_pi_comap_re_atTop zero_lt_one
  have h2 := tendsto_log_sub_div_sub_div_pi_of_notMem_Icc (r := -1) zero_lt_one (by norm_num)
  rw [show ((-1 : ℝ) - 1) / (-1 - 0) = 2 by norm_num] at h2
  have hEq : EqOn (u ∘ _) (v ∘ _) upperHalfPlaneSet :=
    eqOn_upperHalfPlaneSet_of_tendsto_of_bijOn (x₁ := 1) (x₂ := 0) (x₃ := -1) hΩb hΩJ
      (hu.comp hLd hL.mapsTo) (hv.comp hLd hL.mapsTo) (huΩ.comp hL) (hvΩ.comp hL)
      one_ne_zero (by norm_num) (by norm_num)
      (by simpa using hux.comp h1) (by simpa using huy.comp h0) (by simpa using huw.comp h2)
      (by simpa using hvx.comp h1) (by simpa using hvy.comp h0) (by simpa using hvw.comp h2)
  intro z hz
  obtain ⟨w', hw', rfl⟩ := hL.surjOn hz
  exact hEq hw'

/-- Translation by a real number preserves the open strip. -/
private theorem add_ofReal_mem_strip {z : ℂ} (c : ℝ) (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :
    z + c ∈ {z : ℂ | z.im ∈ Ioo 0 1} := by
  simpa using hz

/-- Translating a strip map by a real number `c` keeps it a holomorphic bijection onto `Ω` with the
same limits at the two ends. -/
private theorem translate_strip {Ω : Set ℂ} {u : ℂ → ℂ} (c : ℝ)
    (hu : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1}) (huΩ : BijOn u {z | z.im ∈ Ioo 0 1} Ω)
    {x y : ℂ} (hux : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (huy : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y)) :
    DifferentiableOn ℂ (fun z => u (z + c)) {z | z.im ∈ Ioo 0 1} ∧
      BijOn (fun z => u (z + c)) {z | z.im ∈ Ioo 0 1} Ω ∧
      Tendsto (fun z => u (z + c)) (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x) ∧
      Tendsto (fun z => u (z + c)) (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y) := by
  have hT : BijOn (fun z : ℂ => z + c) {z | z.im ∈ Ioo 0 1} {z | z.im ∈ Ioo 0 1} :=
    ⟨fun z hz => add_ofReal_mem_strip c hz, (add_left_injective _).injOn,
      fun z hz => ⟨z - c, by simpa using hz, by simp⟩⟩
  have hend (l : Filter ℝ) (hl : Tendsto (fun r : ℝ => r + c) l l) :
      Tendsto (fun z : ℂ => z + c) (comap re l ⊓ 𝓟 {z | z.im ∈ Ioo 0 1})
        (comap re l ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (by
        simpa [comp_def] using hl.comp (tendsto_comap.mono_left inf_le_left)),
      tendsto_principal.mpr (mem_inf_of_right (mem_principal.mpr fun z hz => hT.mapsTo hz))⟩
  exact ⟨hu.comp ((differentiable_id.add_const _).differentiableOn) hT.mapsTo, huΩ.comp hT,
    hux.comp (hend atBot (tendsto_atBot_add_const_right _ _ tendsto_id)),
    huy.comp (hend atTop (tendsto_atTop_add_const_right _ _ tendsto_id))⟩

/-- **Uniqueness of strip maps up to translation.** Let `Ω` be a bounded domain whose frontier is a
Jordan curve, and let `u` and `v` be holomorphic bijections of the open strip `0 < z.im < 1` onto
`Ω` which have the same limit `x` as `re z → -∞` and the same limit `y` as `re z → ∞`. If `u` has
the same limit along the strip at the point `s` of the lower boundary line as `v` has at the point
`t`, then `u z = v (z + (t - s))` throughout the strip. -/
theorem eqOn_add_of_tendsto_of_bijOn_strip {Ω : Set ℂ} (hΩb : IsBounded Ω)
    (hΩJ : IsJordanCurve (frontier Ω)) {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1})
    (hv : DifferentiableOn ℂ v {z | z.im ∈ Ioo 0 1}) (huΩ : BijOn u {z | z.im ∈ Ioo 0 1} Ω)
    (hvΩ : BijOn v {z | z.im ∈ Ioo 0 1} Ω) {x y : ℂ}
    (hux : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (huy : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y)) {s t : ℝ} {w : ℂ}
    (hus : Tendsto u (𝓝[{z | z.im ∈ Ioo 0 1}] (s : ℂ)) (𝓝 w))
    (hvt : Tendsto v (𝓝[{z | z.im ∈ Ioo 0 1}] (t : ℂ)) (𝓝 w)) :
    EqOn u (fun z => v (z + (t - s))) {z | z.im ∈ Ioo 0 1} := by
  set σ : ℝ := Real.log 2 / π
  -- translate both maps so that the two boundary points move to `σ`
  have hshift {f : ℂ → ℂ} (r : ℝ) (hf : Tendsto f (𝓝[{z | z.im ∈ Ioo 0 1}] (r : ℂ)) (𝓝 w)) :
      Tendsto (fun z => f (z + ((r - σ : ℝ) : ℂ))) (𝓝[{z | z.im ∈ Ioo 0 1}] (σ : ℂ)) (𝓝 w) := by
    refine hf.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
      add_ofReal_mem_strip _ hz⟩)
    have : ContinuousAt (fun z : ℂ => z + ((r - σ : ℝ) : ℂ)) (σ : ℂ) :=
      continuousAt_id.add continuousAt_const
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hu', huΩ', hux', huy'⟩ := translate_strip (s - σ) hu huΩ hux huy
  obtain ⟨hv', hvΩ', hvx', hvy'⟩ := translate_strip (t - σ) hv hvΩ hvx hvy
  have hEq := eqOn_of_tendsto_log_two_div_pi hΩb hΩJ hu' hv' huΩ' hvΩ' hux' hvx' huy' hvy'
    (hshift s hus) (hshift t hvt)
  intro z hz
  have hz' : z - ((s - σ : ℝ) : ℂ) ∈ {z : ℂ | z.im ∈ Ioo 0 1} := by simpa using hz
  have := hEq hz'
  simp only at this
  convert this using 2 <;> push_cast <;> ring

/-- **Strip maps continuous up to the boundary are unique up to translation.** Let `Ω` be a bounded
domain whose frontier is a Jordan curve, and let `u` and `v` be holomorphic bijections of the open
strip `0 < z.im < 1` onto `Ω`, continuous on the closed strip, which have the same limit `x` as
`re z → -∞` and the same limit `y` as `re z → ∞`. If the images of the lower boundary line under
`u` and `v` meet, then `u` and `v` differ by a real translation on the closed strip. -/
theorem exists_eqOn_add_of_continuousOn_strip {Ω : Set ℂ} (hΩb : IsBounded Ω)
    (hΩJ : IsJordanCurve (frontier Ω)) {u v : ℂ → ℂ}
    (huc : ContinuousOn u {z | z.im ∈ Icc 0 1}) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hu : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1})
    (hv : DifferentiableOn ℂ v {z | z.im ∈ Ioo 0 1}) (huΩ : BijOn u {z | z.im ∈ Ioo 0 1} Ω)
    (hvΩ : BijOn v {z | z.im ∈ Ioo 0 1} Ω) {x y : ℂ}
    (hux : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (hvx : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (huy : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y))
    (hvy : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y))
    (hmeet : (u '' {z | z.im = 0} ∩ v '' {z | z.im = 0}).Nonempty) :
    ∃ c : ℝ, EqOn u (fun z => v (z + c)) {z | z.im ∈ Icc 0 1} := by
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, z₂, hz₂, hz₁₂⟩ := hmeet
  have hsub : {z : ℂ | z.im ∈ Ioo 0 1} ⊆ {z : ℂ | z.im ∈ Icc 0 1} := fun z hz =>
    Ioo_subset_Icc_self hz
  have hmem {z : ℂ} (hz : z.im = 0) : z ∈ {z : ℂ | z.im ∈ Icc 0 1} := by simp [hz]
  have hlim {f : ℂ → ℂ} (hf : ContinuousOn f {z | z.im ∈ Icc 0 1}) {z : ℂ} (hz : z.im = 0) :
      Tendsto f (𝓝[{z | z.im ∈ Ioo 0 1}] (z.re : ℂ)) (𝓝 (f z)) := by
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hz])
    rw [hzr]
    exact ((hf z (hmem hz)).mono hsub).tendsto
  have hEq := eqOn_add_of_tendsto_of_bijOn_strip hΩb hΩJ hu hv huΩ hvΩ hux hvx huy hvy
    (hlim huc hz₁) (hz₁₂ ▸ hlim hvc hz₂)
  refine ⟨z₂.re - z₁.re, eqOn_add_closedStrip_of_eqOn_strip huc hvc ?_⟩
  push_cast
  exact hEq

/-! ### The two boundary arcs -/

/-- The reflection `z ↦ I - z` of the plane, which preserves every horizontal strip
`{z | z.im ∈ S}` with `S` symmetric about `1 / 2`. -/
private theorem bijOn_I_sub {S : Set ℝ} (hS : ∀ t ∈ S, 1 - t ∈ S) :
    BijOn (fun z : ℂ => I - z) {z | z.im ∈ S} {z | z.im ∈ S} :=
  ⟨fun z hz => by simpa using hS _ hz, (sub_right_injective).injOn,
    fun w hw => ⟨I - w, by simpa using hS _ hw, sub_sub_cancel _ _⟩⟩

private theorem bijOn_I_sub_strip :
    BijOn (fun z : ℂ => I - z) {z | z.im ∈ Ioo 0 1} {z | z.im ∈ Ioo 0 1} :=
  bijOn_I_sub fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

private theorem bijOn_I_sub_closedStrip :
    BijOn (fun z : ℂ => I - z) {z | z.im ∈ Icc 0 1} {z | z.im ∈ Icc 0 1} :=
  bijOn_I_sub fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The reflection `z ↦ I - z` exchanges the two ends of the strip. -/
private theorem tendsto_I_sub {S : Set ℂ} (hS : MapsTo (fun z : ℂ => I - z) S S)
    {l l' : Filter ℝ} (hl : Tendsto Neg.neg l l') :
    Tendsto (fun z : ℂ => I - z) (comap re l ⊓ 𝓟 S) (comap re l' ⊓ 𝓟 S) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (by
      simpa [comp_def] using hl.comp (tendsto_comap.mono_left inf_le_left)),
    tendsto_principal.mpr (mem_inf_of_right (mem_principal.mpr hS))⟩

/-- The reflection `z ↦ I - z` exchanges the two boundary lines of the strip. -/
private theorem image_I_sub_setOf_im_eq_zero :
    (fun z : ℂ => I - z) '' {z | z.im = 0} = {z | z.im = 1} := by
  ext w
  refine ⟨?_, fun hw => ⟨I - w, by simp_all, sub_sub_cancel _ _⟩⟩
  rintro ⟨z, hz, rfl⟩
  simp_all

/-- **The boundary lines of a strip map run along the two arcs of a bigon.** Let `A` and `B` be
closed sets covering a set `F`, meeting on it exactly at `x` and `y`, neither of which contains it,
such as the `α`- and `β`-curves along the two sides `F` of a bigon of a Heegaard diagram. If `u` is
continuous on the two boundary lines of the strip and maps them bijectively onto `F \ {x, y}`, then
`u` maps the lower line `ℝ` onto the arc `F \ B` and the upper line `ℝ + i` onto the arc `F \ A`,
or the other way round. -/
theorem image_setOf_im_eq_zero_eq_diff_or {F A B : Set ℂ} {x y : ℂ} {u : ℂ → ℂ}
    (hu : ContinuousOn u {z | z.im = 0 ∨ z.im = 1})
    (hub : BijOn u {z | z.im = 0 ∨ z.im = 1} (F \ {x, y})) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : F ⊆ A ∪ B) (hxy : F ∩ (A ∩ B) = {x, y}) (hFA : ¬F ⊆ A) (hFB : ¬F ⊆ B) :
    (u '' {z | z.im = 0} = F \ B ∧ u '' {z | z.im = 1} = F \ A) ∨
      (u '' {z | z.im = 0} = F \ A ∧ u '' {z | z.im = 1} = F \ B) := by
  -- Each line is preconnected, so its image lies in one of the two arcs.
  have hline (c : ℝ) (hc : c = 0 ∨ c = 1) :
      u '' {z | z.im = c} ⊆ F \ B ∨ u '' {z | z.im = c} ⊆ F \ A := by
    have hsub : {z : ℂ | z.im = c} ⊆ {z | z.im = 0 ∨ z.im = 1} := fun z hz => by
      rcases hc with rfl | rfl <;> simp_all
    have hconn : IsPreconnected {z : ℂ | z.im = c} := by
      simpa using (convex_hyperplane Complex.imLm.isLinear c).isPreconnected
    have himg : u '' {z | z.im = c} ⊆ F \ {x, y} := (hub.mapsTo.mono_left hsub).image_subset
    have hAB' (w : ℂ) (hw : w ∈ u '' {z | z.im = c}) : w ∉ A ∩ B := fun h =>
      (himg hw).2 (hxy ▸ ⟨(himg hw).1, h⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hconn.image u (hu.mono hsub)) A B hA hB
      (fun w hw => hAB (himg hw).1) (eq_empty_of_forall_notMem fun w hw => hAB' w hw.1 hw.2)
      with h | h
    · exact .inl fun w hw => ⟨(himg hw).1, fun hwB => hAB' w hw ⟨h hw, hwB⟩⟩
    · exact .inr fun w hw => ⟨(himg hw).1, fun hwA => hAB' w hw ⟨hwA, h hw⟩⟩
  -- The two arcs are disjoint, nonempty and, together, the image of the two lines.
  have hx : x ∈ A ∩ B := (hxy.symm ▸ mem_insert x {y} : x ∈ F ∩ (A ∩ B)).2
  have hy : y ∈ A ∩ B := (hxy.symm ▸ mem_insert_of_mem x rfl : y ∈ F ∩ (A ∩ B)).2
  have hcover (w : ℂ) (hw : w ∈ F \ B ∨ w ∈ F \ A) :
      w ∈ u '' {z | z.im = 0} ∨ w ∈ u '' {z | z.im = 1} := by
    have hwxy : w ∉ ({x, y} : Set ℂ) := by
      have hwAB : w ∉ A ∩ B := fun h => hw.elim (·.2 h.2) (·.2 h.1)
      rintro (rfl | rfl)
      exacts [hwAB hx, hwAB hy]
    obtain ⟨z, hz | hz, rfl⟩ := hub.surjOn ⟨hw.elim (·.1) (·.1), hwxy⟩
    exacts [.inl ⟨z, hz, rfl⟩, .inr ⟨z, hz, rfl⟩]
  obtain ⟨b, hbF, hbB⟩ := not_subset.mp hFB
  obtain ⟨a, haF, haA⟩ := not_subset.mp hFA
  have hdisj (w : ℂ) (hwA : w ∈ F \ A) (hwB : w ∈ F \ B) : False := by
    rcases hAB hwA.1 with h | h
    exacts [hwA.2 h, hwB.2 h]
  rcases hline 0 (.inl rfl) with h₀ | h₀ <;> rcases hline 1 (.inr rfl) with h₁ | h₁
  · obtain ⟨w, hw⟩ : (F \ A).Nonempty := ⟨a, haF, haA⟩
    rcases hcover _ (.inr hw) with hw' | hw'
    exacts [(hdisj w hw (h₀ hw')).elim, (hdisj w hw (h₁ hw')).elim]
  · refine .inl ⟨h₀.antisymm fun w hw => ?_, h₁.antisymm fun w hw => ?_⟩
    · exact (hcover _ (.inl hw)).resolve_right fun hw' => hdisj w (h₁ hw') hw
    · exact (hcover _ (.inr hw)).resolve_left fun hw' => hdisj w hw (h₀ hw')
  · refine .inr ⟨h₀.antisymm fun w hw => ?_, h₁.antisymm fun w hw => ?_⟩
    · exact (hcover _ (.inr hw)).resolve_right fun hw' => hdisj w hw (h₁ hw')
    · exact (hcover _ (.inl hw)).resolve_left fun hw' => hdisj w (h₀ hw') hw
  · obtain ⟨w, hw⟩ : (F \ B).Nonempty := ⟨b, hbF, hbB⟩
    rcases hcover _ (.inl hw) with hw' | hw'
    exacts [(hdisj w (h₀ hw') hw).elim, (hdisj w (h₁ hw') hw).elim]

/-- **A Jordan bigon is the conformal image of a strip with prescribed boundary arcs.** Let `Ω` be
a bounded domain whose frontier is a Jordan curve, and let `A` and `B` be closed sets covering
`frontier Ω`, meeting on it exactly at the two points `x ≠ y`, neither of which contains it. Then
there is a holomorphic bijection `u` of the open strip onto `Ω`, continuous on the closed strip,
which maps the closed strip bijectively onto `closure Ω \ {x, y}`, the lower line `ℝ` onto the
arc `frontier Ω \ B` and the upper line `ℝ + i` onto the arc `frontier Ω \ A`, and which runs
either from `x` at the negative end of the strip to `y` at the positive end, or from `y` to `x`.
Which of the two happens is decided by `Ω`, `A` and `B`
(`TauCeti.image_setOf_im_eq_zero_ne_of_tendsto`). -/
theorem exists_continuousOn_bijOn_strip_image_setOf_im_eq_zero_eq_frontier_diff {Ω A B : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : IsBounded Ω) (hΩJ : IsJordanCurve (frontier Ω))
    {x y : ℂ} (hne : x ≠ y) (hA : IsClosed A) (hB : IsClosed B) (hAB : frontier Ω ⊆ A ∪ B)
    (hxy : frontier Ω ∩ (A ∩ B) = {x, y}) (hFA : ¬frontier Ω ⊆ A) (hFB : ¬frontier Ω ⊆ B) :
    ∃ u : ℂ → ℂ, ContinuousOn u {z | z.im ∈ Icc 0 1} ∧
      DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1} ∧ BijOn u {z | z.im ∈ Ioo 0 1} Ω ∧
      BijOn u {z | z.im ∈ Icc 0 1} (closure Ω \ {x, y}) ∧
      u '' {z | z.im = 0} = frontier Ω \ B ∧ u '' {z | z.im = 1} = frontier Ω \ A ∧
      ((Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x) ∧
          Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y)) ∨
        (Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y) ∧
          Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x))) := by
  have hxF : x ∈ frontier Ω := (hxy.symm ▸ mem_insert x {y} : x ∈ frontier Ω ∩ (A ∩ B)).1
  have hyF : y ∈ frontier Ω := (hxy.symm ▸ mem_insert_of_mem x rfl : y ∈ frontier Ω ∩ (A ∩ B)).1
  obtain ⟨u, huc, hud, huΩ, hucl, hub, hux, huy⟩ :=
    exists_continuousOn_bijOn_strip_of_isJordanCurve_frontier hΩo hΩc hΩb hΩJ hxF hyF hne
  have hL : {z : ℂ | z.im = 0 ∨ z.im = 1} ⊆ {z | z.im ∈ Icc 0 1} := by
    rintro z (hz | hz) <;> simp [hz]
  rcases image_setOf_im_eq_zero_eq_diff_or (huc.mono hL) hub hA hB hAB hxy hFA hFB with h | h
  · exact ⟨u, huc, hud, huΩ, hucl, h.1, h.2, .inl ⟨hux, huy⟩⟩
  -- Otherwise reflect the strip by `z ↦ I - z`, which exchanges both the lines and the ends.
  have hS := bijOn_I_sub_strip
  have hC := bijOn_I_sub_closedStrip
  have hρ : Differentiable ℂ fun z : ℂ => I - z := (differentiable_const _).sub differentiable_id
  have hρ₀ : (fun z : ℂ => I - z) '' {z | z.im = 1} = {z | z.im = 0} := by
    rw [← image_I_sub_setOf_im_eq_zero, image_image]
    simp
  refine ⟨u ∘ fun z => I - z, huc.comp hρ.continuous.continuousOn hC.mapsTo,
    hud.comp hρ.differentiableOn hS.mapsTo, huΩ.comp hS, hucl.comp hC, ?_, ?_,
    .inr ⟨huy.comp (tendsto_I_sub hC.mapsTo tendsto_neg_atBot_atTop),
      hux.comp (tendsto_I_sub hC.mapsTo tendsto_neg_atTop_atBot)⟩⟩
  · rw [image_comp, image_I_sub_setOf_im_eq_zero, h.2]
  · rw [image_comp, hρ₀, h.1]

/-- **The lower arc of a strip map decides its direction.** Let `u` and `v` be holomorphic
bijections of the open strip onto a domain `Ω`, continuous on the closed strip, where `u` runs from
`x` at the negative end to `y` at the positive end, while `v` runs from `y` to `x` and maps the
closed strip bijectively onto `closure Ω \ {x, y}`. Then their lower boundary lines have different
images. So, in `TauCeti.exists_continuousOn_bijOn_strip_image_setOf_im_eq_zero_eq_frontier_diff`,
exactly one of the two directions occurs. -/
theorem image_setOf_im_eq_zero_ne_of_tendsto {Ω : Set ℂ} {u v : ℂ → ℂ}
    (huc : ContinuousOn u {z | z.im ∈ Icc 0 1}) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hu : DifferentiableOn ℂ u {z | z.im ∈ Ioo 0 1})
    (hv : DifferentiableOn ℂ v {z | z.im ∈ Ioo 0 1}) (huΩ : BijOn u {z | z.im ∈ Ioo 0 1} Ω)
    (hvΩ : BijOn v {z | z.im ∈ Ioo 0 1} Ω) {x y : ℂ} (hne : x ≠ y)
    (hvcl : BijOn v {z | z.im ∈ Icc 0 1} (closure Ω \ {x, y}))
    (hux : Tendsto u (comap re atBot ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 x))
    (huy : Tendsto u (comap re atTop ⊓ 𝓟 {z | z.im ∈ Ioo 0 1}) (𝓝 y))
    (hvy : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 y))
    (hvx : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 x)) :
    u '' {z | z.im = 0} ≠ v '' {z | z.im = 0} := by
  set C := {z : ℂ | z.im ∈ Icc 0 1}
  have hS := bijOn_I_sub_strip
  have hC : BijOn (fun z : ℂ => I - z) C C := bijOn_I_sub_closedStrip
  have hρ : Differentiable ℂ fun z : ℂ => I - z := (differentiable_const _).sub differentiable_id
  -- The reflection `w = v (I - ·)` runs from `x` to `y`, so it is a translate of `u`.
  set w := v ∘ fun z => I - z
  have hwcl : BijOn w C (closure Ω \ {x, y}) := hvcl.comp hC
  obtain ⟨c, hc⟩ := exists_eqOn_add_of_bijOn_of_notMem_image huc
    (hvc.comp hρ.continuous.continuousOn hC.mapsTo) hu (hv.comp hρ.differentiableOn hS.mapsTo)
    huΩ (hvΩ.comp hS) hne hux huy (hvx.comp (tendsto_I_sub hC.mapsTo tendsto_neg_atBot_atTop))
    (hvy.comp (tendsto_I_sub hC.mapsTo tendsto_neg_atTop_atBot))
    (fun h => (hwcl.image_eq ▸ h).2 (mem_insert _ _))
    (fun h => (hwcl.image_eq ▸ h).2 (mem_insert_of_mem _ rfl))
  have hL₀ : {z : ℂ | z.im = 0} ⊆ C := fun z (hz : z.im = 0) => by simp [C, hz]
  have hL₁ : {z : ℂ | z.im = 1} ⊆ C := fun z (hz : z.im = 1) => by simp [C, hz]
  -- So the lower line of `u` has the image of the upper line of `v`, which misses that of the
  -- lower line of `v`.
  have hT : (fun z : ℂ => z + c) '' {z | z.im = 0} = {z | z.im = 0} := by
    ext z
    refine ⟨?_, fun hz => ⟨z - c, by simpa using hz, by simp⟩⟩
    rintro ⟨z, hz, rfl⟩
    simpa using hz
  have hu₀ : u '' {z | z.im = 0} = v '' {z | z.im = 1} := by
    rw [(hc.mono hL₀).image_eq, ← image_image w (· + c), hT, image_comp,
      image_I_sub_setOf_im_eq_zero]
  intro h
  have h₁₀ : v '' {z | z.im = 1} = v '' {z | z.im = 0} := hu₀.symm.trans h
  have hmem : v 0 ∈ v '' {z | z.im = 0} ∩ v '' {z | z.im = 1} :=
    ⟨⟨0, by simp, rfl⟩, h₁₀ ▸ ⟨0, by simp, rfl⟩⟩
  rw [← hvcl.injOn.image_inter hL₀ hL₁] at hmem
  obtain ⟨z, ⟨h₀, h₁⟩, -⟩ := hmem
  simp only [mem_ofPred_eq] at h₀ h₁
  linarith

end TauCeti
