/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Coefficient fields read through the `W^{1,p}` transfer far out on an end

Let `Φ` be a conformal band chart of a domain `U ⊆ ℝ × ℝ`, with chart `φ` and conformal scale
`r`, and let `ρ` be a weight on `U`. A coefficient field `M` on `U` is read on the cylinder along
`φ` through a jet coefficient of the transfer: through the jet coefficient
`TauCeti.ConformalBandChart.transferCoeff` of the `W^{1,2}` transfer, or through the `W^{1,p}` jet
coefficient `TauCeti.ConformalBandChart.areaTransferCoeff`, which is `a = (r √ρ) ^ (2 / p - 1)`
times the first. Linear gluing on `W^{1,p}`
(`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`)
compares coefficient fields read through the `W^{1,p}` jet coefficient, while the coefficient
fields of linearized operators along pre-glued maps are usually compared through the jet
coefficient of the `W^{1,2}` transfer. This file converts the second kind of comparison into the
first when the conformal factor `r √ρ` read in the chart tends to a positive constant `c` far out on
the end, as it does on the cylindrical ends of punctured spheres.

* **Pointwise.** `A ∘ (a T) - k Y = a (A ∘ T - Y) + (a - k) Y`, so
  `‖A ∘ (a T) - k Y‖ ≤ |a| ‖A ∘ T - Y‖ + |a - k| ‖Y‖`
  (`TauCeti.ConformalBandChart.norm_comp_areaTransferCoeff_sub_smul_le`).
* **Far out on the end.** For every bound `K` on `Y` and every `δ > 0` there are `η > 0` and a
  height `S` beyond which `‖A ∘ T - Y‖ ≤ η` implies `‖A ∘ (a T) - c^e Y‖ ≤ δ`, with
  `e = 2 / p - 1`
  (`TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`).
* **Limits.** If `M` read through `T` tends to a bounded `G(t)` as `s → ∞`, uniformly in `t`, then
  read through the `W^{1,p}` jet coefficient it tends to `c^e G(t)`
  (`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`).
* **Glued fields.** Fields `M'_R` on `U` glued from `M` and from a field `N` on the cylinder along
  necks of length `2R`, compared through `T`, are glued from `M` and `k N` for some `k > 0` when
  compared through the `W^{1,p}` jet coefficient; the proof takes `k = c^e`, which the statement
  does not record
  (`TauCeti.ConformalBandChart.exists_pos_smul_glued_areaTransferCoeff`). This supplies the
  hypotheses of linear gluing on `W^{1,p}`.
-/

public section

open Set Filter Topology MeasureTheory
open TauCeti.StripSobolev (stripMeasure)
open TauCeti.ConformalSobolev (areaMeasure)
open scoped ENNReal

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Reading through the `W^{1,p}` jet coefficient instead of the `W^{1,2}` one, at a point.** The
`W^{1,p}` jet coefficient of the transfer is `a = (r √ρ) ^ (2 / p - 1)` times that of the `W^{1,2}`
transfer, so an operator `A` read through it differs from `k Y` by at most `|a|` times the distance
of `A` read through the `W^{1,2}` jet coefficient from `Y`, plus `|a - k| ‖Y‖`. -/
theorem norm_comp_areaTransferCoeff_sub_smul_le (β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ)
    (A Y : V × V × V →L[ℝ] W) (k : ℝ) :
    ‖A.comp (Φ.areaTransferCoeff p ρ β ζ) - k • Y‖ ≤
      |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)| *
          ‖A.comp (Φ.transferCoeff ρ β ζ) - Y‖ +
        |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) - k| * ‖Y‖ := by
  set a := (Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)
  have hsplit : A.comp (Φ.areaTransferCoeff p ρ β ζ) - k • Y =
      a • (A.comp (Φ.transferCoeff ρ β ζ) - Y) + (a - k) • Y := by
    rw [areaTransferCoeff_def, ContinuousLinearMap.comp_smul]
    module
  rw [hsplit, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← norm_smul, ← norm_smul]
  exact norm_add_le _ _

/-- **Reading through the `W^{1,p}` jet coefficient far out on the end.** Suppose that the
conformal factor `r √ρ` read in the chart tends to `c > 0` as the height `s` of the chart tends to
`∞`. Then for every bound `K` and every `δ > 0` there are `η > 0` and a height `S` such that,
beyond `S`, an operator `A` which read through the jet coefficient of the `W^{1,2}` transfer is
within `η` of an operator `Y` of norm at most `K` is, read through the `W^{1,p}` jet coefficient,
within `δ` of `c ^ (2 / p - 1) Y`. -/
theorem exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) (comap Prod.fst atTop) (𝓝 c))
    (β : ℝ × ℝ → ℝ) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ S, ∀ ζ : ℝ × ℝ, S ≤ ζ.1 → ∀ A Y : V × V × V →L[ℝ] W, ‖Y‖ ≤ K →
      ‖A.comp (Φ.transferCoeff ρ β ζ) - Y‖ ≤ η →
        ‖A.comp (Φ.areaTransferCoeff p ρ β ζ) - c ^ (2 / p.toReal - 1) • Y‖ ≤ δ := by
  set l := c ^ (2 / p.toReal - 1)
  set K' := max K 0
  -- Far out, the factor `a = (r √ρ) ^ (2 / p - 1)` is within `ε ≤ 1` of `l`, so `|a| ≤ l + 1`.
  set ε := min 1 (δ / (2 * (K' + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have h := Metric.tendsto_nhds.1 (hlim.rpow_const (p := 2 / p.toReal - 1) (Or.inl hc.ne')) ε hε
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨S, hS⟩ := h
  have hl : 0 < l := Real.rpow_pos_of_pos hc _
  refine ⟨δ / (2 * (l + 1)), by positivity, S, fun ζ hζ A Y hY hAY ↦ ?_⟩
  have haε : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) - l| ≤ ε := by
    simpa only [Real.dist_eq] using (hS ζ.1 hζ ζ rfl).le
  have ha : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)| ≤ l + 1 := by
    have := abs_sub_abs_le_abs_sub ((Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)) l
    rw [abs_of_pos hl] at this
    linarith [min_le_left 1 (δ / (2 * (K' + 1)))]
  have hYK : ‖Y‖ ≤ K' := hY.trans (le_max_left K 0)
  refine (Φ.norm_comp_areaTransferCoeff_sub_smul_le β ζ A Y l).trans ?_
  -- `|a| η ≤ δ / 2` and `|a - l| ‖Y‖ ≤ ε K' ≤ δ / 2`.
  have h₁ : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1)| *
      ‖A.comp (Φ.transferCoeff ρ β ζ) - Y‖ ≤ δ / 2 := by
    calc _ ≤ (l + 1) * (δ / (2 * (l + 1))) :=
          mul_le_mul ha hAY (norm_nonneg _) (by positivity)
      _ = δ / 2 := by field_simp
  have h₂ : |(Φ.scale ζ * √(ρ (Φ.chart ζ))) ^ (2 / p.toReal - 1) - l| * ‖Y‖ ≤ δ / 2 := by
    calc _ ≤ δ / (2 * (K' + 1)) * K' :=
          mul_le_mul (haε.trans (min_le_right _ _)) hYK (norm_nonneg _) (by positivity)
      _ ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [le_max_right K 0]
  linarith

/-- **Limits read through the `W^{1,p}` jet coefficient.** Suppose that the conformal factor
`r √ρ` read in the chart tends to `c > 0` as the height `s` of the chart tends to `∞`. If a
coefficient field `M` on `U`, read along the chart through the jet coefficient of the `W^{1,2}`
transfer, converges to `G(t)` as `s → ∞`, uniformly for `t ∈ [0, 1]`, and `G` is bounded there,
then read through the `W^{1,p}` jet coefficient it converges to `c ^ (2 / p - 1) G(t)`. -/
theorem tendstoUniformlyOn_comp_areaTransferCoeff {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) (comap Prod.fst atTop) (𝓝 c))
    {β : ℝ × ℝ → ℝ} {M : ℝ × ℝ → V × V × V →L[ℝ] W} {G : ℝ → V × V × V →L[ℝ] W} {K : ℝ}
    (hGK : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ K)
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Φ.transferCoeff ρ β (s, t)))
      G atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Φ.areaTransferCoeff p ρ β (s, t)))
      (fun t ↦ c ^ (2 / p.toReal - 1) • G t) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff] at hMG ⊢
  intro ε hε
  obtain ⟨η, hη, S, hS⟩ :=
    Φ.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le (p := p) (V := V) (W := W)
      hc hlim β K (half_pos hε)
  filter_upwards [hMG η hη, eventually_ge_atTop S] with s hs hsS t ht
  have h := hs t ht
  rw [dist_comm, dist_eq_norm] at h ⊢
  exact (hS (s, t) hsS _ _ (hGK t ht) h.le).trans_lt (half_lt_self hε)

/-- **Glued coefficient fields, read through the `W^{1,p}` transfer.** Suppose that the conformal
factor `r √ρ` read in the chart tends to `c > 0` as the height of the chart tends to `∞`. Let `M` be
a coefficient field on `U` and `N` a bounded one on the cylinder, whose ends match when `M` is read
through the jet coefficient of the `W^{1,2}` transfer: both converge to `G(t)`. Let the coefficient
fields `M'_R` be glued from them: essentially bounded independently of `R`, and for every `δ > 0`
and every large `R` within `δ` of `M` below the height `R` of the end, and within `δ` of the
translate of `N` by `2R` beyond it, read through the same jet coefficient.

Then there is `k > 0` such that `M` and `k N` match in the same way, and the `M'_R` are glued from
them for the area measure, when fields on `U` are read through the `W^{1,p}` jet coefficient. -/
theorem exists_pos_smul_glued_areaTransferCoeff (p : ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun ζ ↦ Φ.scale ζ * √(ρ (Φ.chart ζ))) (comap Prod.fst atTop) (𝓝 c))
    {β : ℝ × ℝ → ℝ} {M N : ℝ × ℝ → V × V × V →L[ℝ] W} {BN : ℝ} (hNB : ∀ ζ, ‖N ζ‖ ≤ BN)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Φ.transferCoeff ρ β (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {M' : ℝ → ℝ × ℝ → V × V × V →L[ℝ] W} {B : ℝ}
    (hglued : ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (M' R) ∞ (volume.restrict U) ∧
      (∀ᵐ z ∂volume.restrict U, ‖M' R z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict U, (Φ.bandCoord z).1 < R → ‖M' R z - M z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' R (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ)) :
    ∃ k > (0 : ℝ), ∃ G' : ℝ → V × V × V →L[ℝ] W,
      TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
        (Φ.areaTransferCoeff p ρ β (s, t))) G' atTop (Icc 0 1) ∧
      TendstoUniformlyOn (Function.curry fun ζ ↦ k • N ζ) G' atBot (Icc 0 1) ∧
      ∀ δ > 0, ∀ᶠ R in atTop,
        MemLp (M' R) ∞ (areaMeasure U ρ) ∧
        (∀ᵐ z ∂areaMeasure U ρ, ‖M' R z‖ ≤ B) ∧
        (∀ᵐ z ∂areaMeasure U ρ, (Φ.bandCoord z).1 < R → ‖M' R z - M z‖ ≤ δ) ∧
        (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
          ‖(M' R (Φ.chart ζ)).comp (Φ.areaTransferCoeff p ρ β ζ) -
            k • N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) := by
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := U) (ρ := ρ)
  -- The limit `G` is bounded on `[0, 1]`, as a uniform limit of the bounded field `N`.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  refine ⟨c ^ (2 / p.toReal - 1), Real.rpow_pos_of_pos hc _, _,
    Φ.tendstoUniformlyOn_comp_areaTransferCoeff hc hlim hGB hMG,
    (uniformContinuous_const_smul _).comp_tendstoUniformlyOn hNG, fun δ hδ ↦ ?_⟩
  -- Far out, fields within `η` of `N` through the `W^{1,2}` jet coefficient are within `δ` of `k N`
  -- through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ := Φ.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
    (p := p) (V := V) (W := W) hc hlim β BN hδ
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hRS
  exact ⟨hM'.mono_ac_top hac, hac.ae_le hM'B,
    hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)),
    hend.mono fun ζ h hζ ↦ hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _))⟩

end ConformalBandChart

end TauCeti
