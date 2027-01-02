/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Epigraph
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Sobolev.Fractional.Domain
import TauCeti.Analysis.Sobolev.Fractional.ExtendByZero
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.OfMeasureLE
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.ContinuousMap.BoundedCompactlySupported

/-!
# Extension of fractional Sobolev functions from bounded Lipschitz domains

Let `Ω` be a bounded Lipschitz domain in the Euclidean product `ℝ × E` of dimension `d`, and let
`0 < s < 1` and `1 ≤ p < ∞`. This file proves that there is a bounded linear operator
`T : Lᵖ(Ω) → Lᵖ(ℝ × E)` with `T u = u` almost everywhere on `Ω`, which is bounded for the
fractional Sobolev norms:

`‖T u‖ₚ + [T u]_{s,p} ≤ C (‖u‖_{Lᵖ(Ω)} + [u]_{s,p,Ω})`

(`TauCeti.exists_extension_slobodeckij`), where `[u]_{s,p,Ω}` is the `p`-th root of the
Gagliardo–Slobodeckij energy `TauCeti.slobodeckijEnergy (volume.restrict Ω) s p u`. In particular
`T` maps `W^{s,p}(Ω)` (`TauCeti.fractionalSobolevSet`) into the functions of finite energy on the
whole space. The constant `C` depends on `d`, `s`, `p` and the domain, through the Lipschitz
constant of its boundary charts and a partition of unity subordinate to them.

The operator is assembled from a smooth partition of unity
`ψ₀ + ∑ i, ψ i = 1` on `closure Ω`
(`Set.IsLipschitzDomainWith.exists_contDiff_partitionOfUnity`) with `ψ₀` supported in `Ω` and
`ψ i` supported in the shortened cylinder of the `i`-th boundary chart:

* the interior piece `ψ₀ u` is extended by zero, which costs only a multiple of the `Lᵖ` norm,
  since its support has positive distance from the complement of `Ω`
  (`TauCeti.slobodeckijEnergy_le_restrict_add_of_cthickening_subset`);
* the boundary piece `ψ i u` is moved to chart coordinates by the rigid motion of the chart, is
  extended by zero to the whole region above the graph of the chart, and is extended across the
  graph by flattening and even reflection (`TauCeti.normalEpigraphExtensionLp`). Above the graph
  and inside the chart cylinder the region coincides with the image of `Ω`, and the support of
  `ψ i` keeps a positive distance from the rest of the cylinder's complement; so the extension by
  zero to the region above the graph again costs only a multiple of the `Lᵖ` norm. The shortened
  normal radius of the cylinder keeps the reflected function away from the part of `Ω` outside the
  chart, so the extension of `ψ i u` restricts to `ψ i u` on `Ω`.

Each piece `ψ u` has energy at most a multiple of `[u]ᵖ_{s,p,Ω} + ‖u‖ᵖ_{Lᵖ(Ω)}`, because bounded
Lipschitz functions are multipliers of `W^{s,p}(Ω)` (`TauCeti.exists_slobodeckijEnergy_smul_le`).
Minkowski's inequality for the seminorm (`TauCeti.slobodeckijEnergy_sum_rpow_le`) then bounds the
energy of the sum.

## Main statements

* `TauCeti.exists_extension_slobodeckij`: the extension operator on a bounded Lipschitz domain.

## References

* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. **136** (2012), 521–573, Lemmas 5.1–5.3 and Theorem 5.4.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.4, for the extension across Lipschitz graphs and the partition of unity.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Ω : Opens (WithLp 2 (ℝ × E))}

/-! ### The pieces of the extension -/

omit [Fact (1 ≤ p)] in
/-- The cutoff product `ψ u`, extended by zero from `Ω`, is almost everywhere strongly
measurable. -/
private theorem aestronglyMeasurable_indicator_smul (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ)
    (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    AEStronglyMeasurable ((Ω : Set (WithLp 2 (ℝ × E))).indicator fun y ↦ ψ y • u y) volume :=
  (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).2
    (ψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))

/-- The interior piece: multiply by `ψ` and extend by zero from `Ω` to the whole space. -/
private def interiorExtension (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) :
    Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ p (volume : Measure (WithLp 2 (ℝ × E))) :=
  (extendByZeroRestrict ℝ volume
    Ω.isOpen.measurableSet.nullMeasurableSet).toContinuousLinearMap.comp
      (BoundedContinuousFunction.mulLpL _ p ψ)

/-- The interior piece applied to `u`, unfolded. -/
private theorem interiorExtension_apply (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ)
    (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    interiorExtension ψ u = extendByZeroRestrict ℝ volume
      Ω.isOpen.measurableSet.nullMeasurableSet (BoundedContinuousFunction.mulLpL _ p ψ u) :=
  rfl

/-- The interior piece is the cutoff product extended by zero. -/
private theorem coeFn_interiorExtension (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ)
    (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    interiorExtension ψ u =ᵐ[volume]
      (Ω : Set (WithLp 2 (ℝ × E))).indicator fun y ↦ ψ y • u y := by
  rw [interiorExtension_apply]
  refine (coeFn_extendByZeroRestrict ℝ _ _).trans ?_
  exact (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).1
    (BoundedContinuousFunction.coeFn_mulLpL _ p ψ u)

variable {L : ℝ≥0} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}

/-- The boundary piece in chart coordinates: multiply by `ψ`, extend by zero from `Ω` to the whole
space, pass to the coordinates of the chart, and restrict to the region above its graph. -/
private def chartLocalization (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) :
    Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ p (volume.restrict
        (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E)))) :=
  (Lp.ofMeasureLE Measure.restrict_le_self).comp <|
    (Lp.compMeasurePreservingₗᵢ ℝ e.symm e.symm.measurePreserving).toContinuousLinearMap.comp <|
      interiorExtension ψ

/-- The boundary piece in chart coordinates applied to `u`, unfolded. -/
private theorem chartLocalization_apply
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    chartLocalization h ψ u = Lp.ofMeasureLE Measure.restrict_le_self
      (Lp.compMeasurePreserving e.symm e.symm.measurePreserving (interiorExtension ψ u)) :=
  rfl

/-- The boundary piece in chart coordinates is the cutoff product extended by zero and read in
chart coordinates. -/
private theorem coeFn_chartLocalization
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    chartLocalization h ψ u =ᵐ[volume.restrict
        (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E)))]
      fun z ↦ (Ω : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦ ψ y • u y) (e.symm z) := by
  rw [chartLocalization_apply]
  refine (Lp.coeFn_ofMeasureLE _ _).trans (ae_restrict_of_ae ?_)
  exact (Lp.coeFn_compMeasurePreserving _ _).trans
    (e.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (coeFn_interiorExtension ψ u))

/-- The boundary piece: the extension across the graph of the chart of
`TauCeti.chartLocalization`, returned to the original coordinates. -/
private def chartExtension (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) :
    Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp ℝ p (volume : Measure (WithLp 2 (ℝ × E))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ e e.measurePreserving).toContinuousLinearMap.comp <|
    (normalEpigraphExtensionLp ℝ ⟨φ, h.lipschitzWith.continuous⟩).comp (chartLocalization h ψ)

/-- The boundary piece applied to `u`, unfolded. -/
private theorem chartExtension_apply
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    chartExtension h ψ u = Lp.compMeasurePreserving e e.measurePreserving
      (normalEpigraphExtensionLp ℝ ⟨φ, h.lipschitzWith.continuous⟩ (chartLocalization h ψ u)) :=
  rfl

/-- The boundary piece is the extension across the graph, read in chart coordinates. -/
private theorem chartExtension_ae_eq_comp
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) →ᵇ ℝ) (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    chartExtension h ψ u =ᵐ[volume]
      normalEpigraphExtensionLp ℝ ⟨φ, h.lipschitzWith.continuous⟩
        (chartLocalization h ψ u) ∘ e := by
  rw [chartExtension_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- **The boundary piece extends the cutoff product.** If the support of `ψ` lies, in chart
coordinates, in the shortened cylinder `normalCylinder (a - 2 L b) b`, then on `Ω` the boundary
piece is `ψ u`. -/
private theorem chartExtension_ae_eq_restrict
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) →ᵇ ℝ} (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder (a - 2 * L * b) b)
    (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    chartExtension h ψ u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ψ x • u x := by
  set G : WithLp 2 (ℝ × E) → ℝ := (Ω : Set (WithLp 2 (ℝ × E))).indicator fun y ↦ ψ y • u y
  set D : Set (WithLp 2 (ℝ × E)) :=
    (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E)))
  have hD (z : WithLp 2 (ℝ × E)) : z ∈ D ↔ φ z.snd < z.fst := mem_normalEpigraph _ z
  have hψ0' {y : WithLp 2 (ℝ × E)} (hy : e y ∉ normalCylinder (a - 2 * L * b) b) : ψ y = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy' ↦ hy (hs hy')
  have hψ0 {y : WithLp 2 (ℝ × E)} (hy : e y ∉ normalCylinder a b) : ψ y = 0 :=
    hψ0' fun hy' ↦ hy (normalCylinder_sub_subset hy')
  have hext := e.measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (coeFn_normalEpigraphExtensionLp ℝ ⟨φ, h.lipschitzWith.continuous⟩
      (coeFn_chartLocalization h ψ u))
  filter_upwards [ae_restrict_of_ae ((chartExtension_ae_eq_comp h ψ u).trans hext),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  simp only [Function.comp_apply, ContinuousMap.coe_mk] at hx
  rw [hx]
  set z := e x
  by_cases hzD : z ∈ D
  · -- Above the graph the extension is the function itself, and the reflected point lies below.
    have hzD' : WithLp.toLp 2 (2 * φ z.snd - z.fst, z.snd) ∉ D := fun hz ↦
      ((hD z).1 hzD).not_gt ((toLp_two_mul_sub_mem_normalEpigraph_iff _ z).1 hz)
    rw [indicator_of_mem hzD, indicator_of_notMem hzD', add_zero,
      AffineIsometryEquiv.symm_apply_apply, indicator_of_mem hxΩ]
  · -- Below the graph, the point `x` of `Ω` lies outside the chart cylinder, so `ψ x = 0`; and
    -- the reflected point lies outside the shortened cylinder, so the cutoff vanishes there too.
    have hzC : z ∉ normalCylinder a b := fun hzC ↦ hzD ((hD z).2 ((h.mem_iff hzC).1 hxΩ))
    rw [indicator_of_notMem hzD, zero_add, hψ0 hzC, zero_smul]
    refine indicator_apply_eq_zero.2 fun _ ↦ indicator_apply_eq_zero.2 fun _ ↦ ?_
    rw [hψ0', zero_smul]
    -- Reflection across the graph maps the shortened cylinder into the chart cylinder.
    rw [AffineIsometryEquiv.apply_symm_apply]
    intro hw
    have := toLp_two_mul_sub_mem_normalCylinder h.apply_zero h.lipschitzWith hw
    exact hzC (by simpa using this)

/-! ### Energy bounds for the pieces -/

/-- The arithmetic of the energy bound shared by the pieces: if `X ≤ C ([u]ᵖ + ‖u‖ᵖ)` and
`Y ≤ m ‖u‖ᵖ`, then `X + 2 C' Y ≤ (C + 2 C' m) ([u]ᵖ + ‖u‖ᵖ)`. -/
private theorem add_two_mul_le_mul_add {X Y C C' m Eu I : ℝ≥0∞} (hX : X ≤ C * (Eu + I))
    (hY : Y ≤ m * I) : X + 2 * C' * Y ≤ (C + 2 * C' * m) * (Eu + I) :=
  calc X + 2 * C' * Y ≤ C * (Eu + I) + 2 * C' * (m * (Eu + I)) := by
        gcongr
        exact hY.trans (by gcongr; exact le_add_self)
    _ = _ := by ring

omit [Fact (1 ≤ p)] in
/-- **The energy bound shared by the pieces.** For `0 < s < 1`, `0 < p < ∞`, `δ > 0` and a
`K`-Lipschitz cutoff `ψ`, the energy on `Ω` of the cutoff product `G = Ω.indicator (ψ u)` plus
`2 C_δ ∫ ‖G‖ᵖ`, where `C_δ = ∫_{‖h‖ ≥ δ} ‖h‖ ^ -(d + s p) dh`, is at most
`A ([u]ᵖ_{s,p,Ω} + ‖u‖ᵖ_{Lᵖ(Ω)})`: bounded Lipschitz functions are multipliers of `W^{s,p}(Ω)`,
and of `Lᵖ(Ω)`. -/
private theorem exists_slobodeckijEnergy_indicator_smul_add_le {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hp0 : p ≠ 0) (hp : p ≠ ∞) {ψ : WithLp 2 (ℝ × E) →ᵇ ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p
          ((Ω : Set (WithLp 2 (ℝ × E))).indicator fun y ↦ ψ y • u y) +
        2 * (∫⁻ h in (ball (0 : WithLp 2 (ℝ × E)) δ)ᶜ,
          (‖h‖ₑ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal))⁻¹) *
          ∫⁻ y, ‖(Ω : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦ ψ y • u y) y‖ₑ ^ p.toReal ≤
        A * (slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u +
          ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨C, hC, hCb⟩ := exists_slobodeckijEnergy_smul_le (𝕜 := ℝ) (X := ℝ)
    (volume : Measure (WithLp 2 (ℝ × E))) p hs0 hs1 K ‖ψ‖₊
  set C' := ∫⁻ h in (ball (0 : WithLp 2 (ℝ × E)) δ)ᶜ,
    (‖h‖ₑ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal))⁻¹
  have hC' : C' ≠ ∞ :=
    (setLIntegral_compl_ball_inv_enorm_rpow_lt_top (E := WithLp 2 (ℝ × E)) (mu := volume)
      (by linarith [mul_pos hs0 hq]) hδ).ne
  refine ⟨C + 2 * C' * (‖ψ‖₊ : ℝ≥0∞) ^ p.toReal, ?_, fun u ↦ ?_⟩
  · have : (‖ψ‖₊ : ℝ≥0∞) ^ p.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.coe_ne_top
    finiteness
  refine add_two_mul_le_mul_add ?_ (ψ.lintegral_indicator_smul_rpow_le hq _ u)
  -- On `Ω` the cutoff product extended by zero is the cutoff product itself.
  rw [slobodeckijEnergy_congr_ae
    (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet)]
  exact hCb _ ψ u hψ (fun x ↦ by exact_mod_cast ψ.nnNorm_coe_le_nnNorm x)
    (Lp.aestronglyMeasurable u)

/-- **Energy of the interior piece.** For `0 < s < 1`, `p < ∞` and a Lipschitz cutoff `ψ` with
compact support in `Ω`, the interior piece has energy at most `A ([u]ᵖ_{s,p,Ω} + ‖u‖ᵖ_{Lᵖ(Ω)})`. -/
private theorem slobodeckijEnergy_interiorExtension_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : p ≠ ∞) {ψ : WithLp 2 (ℝ × E) →ᵇ ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      slobodeckijEnergy volume s p (interiorExtension ψ u) ≤
        A * (slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u +
          ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  obtain ⟨δ, hδ, hδΩ⟩ := hψc.isCompact.exists_cthickening_subset_open Ω.isOpen hψΩ
  obtain ⟨A, hA, hAb⟩ := exists_slobodeckijEnergy_indicator_smul_add_le hs0 hs1 hp0 hp hψ hδ
  refine ⟨A, hA, fun u ↦ ?_⟩
  have hGK : ∀ᵐ x ∂volume, x ∉ tsupport ψ →
      (Ω : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦ ψ y • u y) x = 0 :=
    Filter.Eventually.of_forall fun x hx ↦
      indicator_apply_eq_zero.2 fun _ ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [slobodeckijEnergy_congr_ae (coeFn_interiorExtension ψ u)]
  exact (slobodeckijEnergy_le_restrict_add_of_cthickening_subset hp0 hp le_rfl hδΩ
    (aestronglyMeasurable_indicator_smul ψ u).eNorm hGK).trans (hAb u)

/-- **A boundary piece above the graph.** If, in chart coordinates, the support of `ψ` has its
closed `δ`-thickening inside the chart cylinder, the energy above the graph of the boundary piece
is at most the energy on `Ω` of the cutoff product `G = Ω.indicator (ψ u)` plus `2 C_δ ∫ ‖G‖ᵖ`,
where `C_δ = ∫_{‖h‖ ≥ δ} ‖h‖ ^ -(d + s p) dh`: inside the chart cylinder the region above the
graph is the image of `Ω`, and the other pairs that see the boundary piece are at distance at
least `δ`. -/
private theorem slobodeckijEnergy_chartLocalization_le {s : ℝ} (hp : p ≠ ∞)
    (hr : 0 ≤ (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal)
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) →ᵇ ℝ} {δ : ℝ} (hδC : cthickening δ (e '' tsupport ψ) ⊆ normalCylinder a b)
    (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    slobodeckijEnergy (volume.restrict
        (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E)))) s p
        (chartLocalization h ψ u) ≤
      slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p
          ((Ω : Set (WithLp 2 (ℝ × E))).indicator fun y ↦ ψ y • u y) +
        2 * (∫⁻ h in (ball (0 : WithLp 2 (ℝ × E)) δ)ᶜ,
          (‖h‖ₑ ^ ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal))⁻¹) *
          ∫⁻ y, ‖(Ω : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦ ψ y • u y) y‖ₑ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  set φc : C(E, ℝ) := ⟨φ, h.lipschitzWith.continuous⟩
  set G := (Ω : Set (WithLp 2 (ℝ × E))).indicator fun y ↦ ψ y • u y
  have hG : AEStronglyMeasurable G volume := aestronglyMeasurable_indicator_smul ψ u
  have hv := coeFn_chartLocalization h ψ u
  have hK : ∀ᵐ z ∂volume.restrict (normalEpigraph φc : Set (WithLp 2 (ℝ × E))),
      z ∉ e '' tsupport ψ → G (e.symm z) = 0 :=
    Filter.Eventually.of_forall fun z hz ↦ indicator_apply_eq_zero.2 fun _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hz' ↦ hz ⟨_, hz', e.apply_symm_apply z⟩, zero_smul]
  have hsub : normalCylinder a b ∩ (normalEpigraph φc : Set (WithLp 2 (ℝ × E))) ⊆
      e.symm ⁻¹' (Ω : Set (WithLp 2 (ℝ × E))) :=
    fun z hz ↦ (h.symm_mem_iff hz.1).2 ((mem_normalEpigraph φc z).1 hz.2)
  rw [slobodeckijEnergy_congr_ae hv]
  refine (slobodeckijEnergy_le_restrict_add_of_cthickening_subset hp0 hp
    Measure.restrict_le_self hδC ((Lp.aestronglyMeasurable _).congr hv).eNorm hK).trans ?_
  rw [Measure.restrict_restrict (isOpen_normalCylinder a b).measurableSet]
  gcongr ?_ + 2 * _ * ?_
  · -- Returning to the original coordinates does not change the energy.
    refine (slobodeckijEnergy_mono_measure (Measure.restrict_mono hsub le_rfl) _ _ _).trans ?_
    have h := (e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
      ).slobodeckijEnergy_comp_le e.symm.lipschitzWith hr hG.restrict
    rwa [max_self, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
  · -- Nor does it change the `Lᵖ` mass.
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    exact e.symm.measurePreserving.lintegral_comp_emb e.symm.toHomeomorph.measurableEmbedding
      fun y ↦ ‖G y‖ₑ ^ p.toReal

/-- **Energy of a boundary piece.** For `0 < s < 1`, `p < ∞` and a Lipschitz cutoff `ψ` with
compact support in the chart cylinder, the boundary piece has energy at most
`A ([u]ᵖ_{s,p,Ω} + ‖u‖ᵖ_{Lᵖ(Ω)})`. -/
private theorem slobodeckijEnergy_chartExtension_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : p ≠ ∞) (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) →ᵇ ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ)
    (hψC : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))),
      slobodeckijEnergy volume s p (chartExtension h ψ u) ≤
        A * (slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u +
          ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal) := by
  set r := (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + s * p.toReal
  have hr : 0 ≤ r := by positivity
  -- The support of `ψ`, in chart coordinates, keeps a distance `δ` from the complement of the
  -- chart cylinder.
  obtain ⟨δ, hδ, hδC⟩ := (hψc.isCompact.image e.continuous).exists_cthickening_subset_open
    (isOpen_normalCylinder a b) (image_subset_iff.2 hψC)
  obtain ⟨A, hA, hAb⟩ := exists_slobodeckijEnergy_indicator_smul_add_le hs0 hs1
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp hψ hδ
  refine ⟨4 * ((1 + L : ℝ≥0) : ℝ≥0∞) ^ (2 * r) * A, ?_, fun u ↦ ?_⟩
  · have h1 : ((1 + L : ℝ≥0) : ℝ≥0∞) ^ (2 * r) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
    finiteness
  -- The rigid motion of the chart does not change the energy, and the extension across the graph
  -- multiplies it by at most `4 (1 + L) ^ (2 r)`.
  have h1 : slobodeckijEnergy volume s p (chartExtension h ψ u) ≤
      slobodeckijEnergy volume s p (normalEpigraphExtensionLp ℝ ⟨φ, h.lipschitzWith.continuous⟩
        (chartLocalization h ψ u)) := by
    rw [slobodeckijEnergy_congr_ae (chartExtension_ae_eq_comp h ψ u)]
    simpa using e.measurePreserving.slobodeckijEnergy_comp_le e.lipschitzWith hr
      (Lp.aestronglyMeasurable _)
  refine (h1.trans (slobodeckijEnergy_normalEpigraphExtensionLp_le ℝ h.lipschitzWith hr _)).trans ?_
  rw [mul_assoc _ A]
  gcongr
  exact (slobodeckijEnergy_chartLocalization_le hp hr h hδC u).trans (hAb u)

/-- An energy bound `[v]ᵖ ≤ A ([u]ᵖ_{s,p,Ω} + ‖u‖ᵖ_{Lᵖ(Ω)})` gives the bound
`[v] ≤ A ^ (1 / p) (‖u‖_{Lᵖ(Ω)} + [u]_{s,p,Ω})` for the seminorms. -/
private theorem slobodeckijEnergy_rpow_le_of_le {s : ℝ} (hp : p ≠ ∞) {A : ℝ≥0∞}
    {v : WithLp 2 (ℝ × E) → ℝ} {u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))}
    (h : slobodeckijEnergy volume s p v ≤
      A * (slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u +
        ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal)) :
    slobodeckijEnergy volume s p v ^ (1 / p.toReal) ≤ A ^ (1 / p.toReal) *
      (‖u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
        (1 / p.toReal)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hq1 : 1 / p.toReal ≤ 1 :=
    sub_nonneg.mp (ENNReal.one_sub_one_div_toReal_nonneg (Fact.out : 1 ≤ p))
  have hI : (∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal) ^ (1 / p.toReal) = ‖u‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable u)]
  calc slobodeckijEnergy volume s p v ^ (1 / p.toReal)
      ≤ (A * (slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u +
          ∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal)) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow h hq0
    _ ≤ A ^ (1 / p.toReal) *
          (slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
            (1 / p.toReal) + (∫⁻ x in Ω, ‖u x‖ₑ ^ p.toReal) ^ (1 / p.toReal)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ hq0 hq1
    _ = _ := by rw [hI, add_comm (_ ^ _)]

/-! ### Assembling the pieces -/

section Assembly

variable {ι : Type*} [Fintype ι]
  (P₀ : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
    Lp ℝ p (volume : Measure (WithLp 2 (ℝ × E))))
  (P : ι → Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
    Lp ℝ p (volume : Measure (WithLp 2 (ℝ × E))))

/-- The value of a sum of operators is the sum of their values, almost everywhere. -/
private theorem coeFn_add_sum_apply (u : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))) :
    ⇑((P₀ + ∑ i, P i) u) =ᵐ[volume] ⇑(P₀ u) + ∑ i, ⇑(P i u) := by
  simp only [add_apply, sum_apply]
  exact (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.rfl.add (Lp.coeFn_finsetSum _ _))

/-- **The seminorm bound for a sum of pieces.** If each of `P₀` and `P i` satisfies
`[P u]_{s,p} ≤ B (‖u‖_{Lᵖ(Ω)} + [u]_{s,p,Ω})` with `B < ∞`, then their sum `T` satisfies
`‖T u‖ₚ + [T u]_{s,p} ≤ C (‖u‖_{Lᵖ(Ω)} + [u]_{s,p,Ω})` for some `C`, by Minkowski's inequality
for the seminorm and the boundedness of `T` on `Lᵖ`. -/
private theorem exists_enorm_add_slobodeckijEnergy_rpow_le {s : ℝ} (hp : p ≠ ∞) {B₀ : ℝ≥0∞}
    {B : ι → ℝ≥0∞} (hB₀ : B₀ ≠ ∞) (hB : ∀ i, B i ≠ ∞)
    (h₀ : ∀ u, slobodeckijEnergy volume s p (P₀ u) ^ (1 / p.toReal) ≤ B₀ *
      (‖u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
        (1 / p.toReal)))
    (h : ∀ i u, slobodeckijEnergy volume s p (P i u) ^ (1 / p.toReal) ≤ B i *
      (‖u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
        (1 / p.toReal))) :
    ∃ C : ℝ≥0, ∀ u, ‖(P₀ + ∑ i, P i) u‖ₑ +
        slobodeckijEnergy volume s p ((P₀ + ∑ i, P i) u) ^ (1 / p.toReal) ≤
      C * (‖u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
        (1 / p.toReal)) := by
  have key (u) : slobodeckijEnergy volume s p ((P₀ + ∑ i, P i) u) ^ (1 / p.toReal) ≤
      (B₀ + ∑ i, B i) *
        (‖u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
          (1 / p.toReal)) := by
    rw [slobodeckijEnergy_congr_ae (coeFn_add_sum_apply P₀ P u), add_mul, Finset.sum_mul]
    refine (slobodeckijEnergy_add_rpow_le Fact.out (Lp.aestronglyMeasurable (P₀ u))
      (Finset.aestronglyMeasurable_sum _ fun i _ ↦ Lp.aestronglyMeasurable (P i u))).trans ?_
    gcongr
    · exact h₀ u
    · exact (slobodeckijEnergy_sum_rpow_le Fact.out hp _ fun i _ ↦
        Lp.aestronglyMeasurable (P i u)).trans (Finset.sum_le_sum fun i _ ↦ h i u)
  have hB' : B₀ + ∑ i, B i ≠ ∞ := ENNReal.add_ne_top.2 ⟨hB₀, ENNReal.sum_ne_top.2 fun i _ ↦ hB i⟩
  refine ⟨(‖P₀ + ∑ i, P i‖ₑ + (B₀ + ∑ i, B i)).toNNReal, fun u ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, hB'⟩), add_mul]
  exact add_le_add (((P₀ + ∑ i, P i).le_opENorm u).trans (by gcongr; exact le_self_add)) (key u)

end Assembly

/-! ### The extension operator -/

/-- **Extension of `W^{s,p}` from bounded Lipschitz domains.** Let `Ω` be a bounded Lipschitz
domain of `ℝ × E`, `0 < s < 1` and `1 ≤ p < ∞`. There is a bounded linear operator
`T : Lᵖ(Ω) → Lᵖ(ℝ × E)` such that `T u = u` almost everywhere on `Ω` and

`‖T u‖ₚ + [T u]_{s,p} ≤ C (‖u‖_{Lᵖ(Ω)} + [u]_{s,p,Ω})`

for every `u ∈ Lᵖ(Ω)` and some constant `C`, where `[·]_{s,p}` is the `p`-th root of the
Gagliardo–Slobodeckij energy on the whole space and `[·]_{s,p,Ω}` that on `Ω`. In particular `T`
maps `W^{s,p}(Ω)` (`TauCeti.fractionalSobolevSet`) to functions of finite energy on the whole
space. (For `p = ∞` the exponent `1 / p.toReal` is `0`, both seminorm terms are the junk value
`1`, and the statement only asks for a bounded extension of `L^∞(Ω)`.) -/
theorem exists_extension_slobodeckij {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ T : Lp ℝ p (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
        Lp ℝ p (volume : Measure (WithLp 2 (ℝ × E))),
      (∀ u, T u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] u) ∧
      ∃ C : ℝ≥0, ∀ u, ‖T u‖ₑ + slobodeckijEnergy volume s p (T u) ^ (1 / p.toReal) ≤
        C * (‖u‖ₑ + slobodeckijEnergy (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) s p u ^
          (1 / p.toReal)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- For `p = ∞` the exponent `1 / p.toReal` is `0`, both seminorm terms are the junk value `1`,
    -- and extension by zero is an extension operator.
    refine ⟨(extendByZeroRestrict ℝ volume
      Ω.isOpen.measurableSet.nullMeasurableSet).toContinuousLinearMap, fun u ↦ ?_, 1, fun u ↦ ?_⟩
    · exact Filter.EventuallyEq.trans (ae_restrict_of_ae (coeFn_extendByZeroRestrict ℝ _ u))
        (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet)
    · simp
  have hq0 : 0 ≤ 1 / p.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  -- A partition of unity subordinate to `Ω` and to finitely many shortened chart cylinders.
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨hψ₀, -, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
    hΩ.exists_contDiff_partitionOfUnity hb
  -- The cutoffs as bounded continuous functions, the multipliers of `Lᵖ`.
  let Ψ₀ : WithLp 2 (ℝ × E) →ᵇ ℝ := ofCompactSupport ψ₀ hψ₀.continuous hψ₀c
  let Ψ : t → WithLp 2 (ℝ × E) →ᵇ ℝ := fun i ↦
    ofCompactSupport (ψ i) (hψ i i.property).1.continuous (hψ i i.property).2.2.1
  have hΨ₀ : ⇑Ψ₀ = ψ₀ := BoundedContinuousFunction.coe_ofCompactSupport _ _ _
  have hΨ (i : t) : ⇑(Ψ i) = ψ i := BoundedContinuousFunction.coe_ofCompactSupport _ _ _
  obtain ⟨K₀, hK₀⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ₀c hψ₀ (by simp)
  choose K hK using fun i : t ↦
    ContDiff.lipschitzWith_of_hasCompactSupport (hψ i i.property).2.2.1 (hψ i i.property).1
      (by simp)
  have hc (i : t) := (hchart i i.property).2.2.1
  obtain ⟨A₀, hA₀, hA₀b⟩ := slobodeckijEnergy_interiorExtension_le hs0 hs1 hp
    (hΨ₀ ▸ hK₀) (hΨ₀ ▸ hψ₀c) (hΨ₀ ▸ hψ₀Ω)
  choose A hA hAb using fun i : t ↦ slobodeckijEnergy_chartExtension_le hs0 hs1 hp (hc i)
    (hΨ i ▸ hK i) (hΨ i ▸ (hψ i i.property).2.2.1)
    (hΨ i ▸ (hψ i i.property).2.2.2.trans (preimage_mono normalCylinder_sub_subset))
  refine ⟨interiorExtension Ψ₀ + ∑ i : t, chartExtension (hc i) (Ψ i), fun u ↦ ?_,
    exists_enorm_add_slobodeckijEnergy_rpow_le _ _ hp (ENNReal.rpow_ne_top_of_nonneg hq0 hA₀)
      (fun i ↦ ENNReal.rpow_ne_top_of_nonneg hq0 (hA i))
      (fun u ↦ slobodeckijEnergy_rpow_le_of_le hp (hA₀b u))
      (fun i u ↦ slobodeckijEnergy_rpow_le_of_le hp (hAb i u))⟩
  -- On `Ω` the pieces add up to `(ψ₀ + ∑ i, ψ i) u = u`.
  filter_upwards [ae_restrict_of_ae
      (coeFn_add_sum_apply (interiorExtension Ψ₀) (fun i : t ↦ chartExtension (hc i) (Ψ i)) u),
    ae_restrict_of_ae (coeFn_interiorExtension Ψ₀ u),
    ae_all_iff.2 fun i ↦ chartExtension_ae_eq_restrict (hc i) (hΨ i ▸ (hψ i i.property).2.2.2) u,
    ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hx
  rw [h1, Pi.add_apply, h2, indicator_of_mem hx, Finset.sum_apply]
  simp only [h3, hΨ₀, hΨ, smul_eq_mul, ← Finset.sum_mul, ← add_mul]
  rw [Finset.sum_coe_sort t fun i ↦ ψ i x, hsum x (subset_closure hx), one_mul]

end TauCeti
