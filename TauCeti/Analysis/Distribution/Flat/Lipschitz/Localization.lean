/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Flat.Lipschitz.Pushforward
import TauCeti.Topology.MetricSpace.Lipschitz.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# Localized mass bounds for Lipschitz pushforwards

Let `T` be a normal `k`-current with compact support in an open set, and let `f` be Lipschitz near
the support, with local Lipschitz constants `ρ(x)`. Then `M(f_# T) ≤ ∫ ρ ^ k d‖T‖`
(`Distribution.mass_lipschitzPushforward_le_lintegral`). This file localizes the bound to a closed
set `B`, by cutting `T` near `B` (`Distribution.IsNormal.exists_eq_add_dsupport_subset`).

## Main results

* `Distribution.mass_lipschitzPushforward_sub_le_setLIntegral`: if `f` and `g` agree on the support
  of `T` off `B`, then `M(f_# T - g_# T) ≤ ∫_B (ρ ^ k + σ ^ k) d‖T‖`, where `ρ` and `σ` are their
  local Lipschitz constants.
* `Distribution.enorm_lipschitzPushforward_apply_le_setLIntegral`: if `f` maps the support of `T`
  off `B` outside the support of a test form `ω`, then `|f_# T (ω)| ≤ (∫_B ρ ^ k d‖T‖) sup ‖ω‖`.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.14 (Lipschitz maps).
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TestFunction
open scoped Distributions Topology NNReal ENNReal

namespace Distribution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens E} {Ω' : Opens E'} {k : ℕ} {B : Set E} {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ}
  {f g : E → E'} {ρ σ : E → ℝ≥0}

omit [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [CompleteSpace F] [FiniteDimensional ℝ E] in
/-- A bounded function has finite integral against the mass measure of a normal current. -/
private theorem lintegral_massMeasure_ne_top (hT : IsNormal T) {h : Ω → ℝ≥0∞} {L : ℝ≥0}
    (hL : ∀ x, h x ≤ L) : ∫⁻ x, h x ∂massMeasure T ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hT.mass_ne_top)
    (lintegral_massMeasure_le_mul_mass hT.isLocallyNormal.hasLocallyFiniteMass hL)

/-- The mass bound for the pushforward of a current `T₁` supported in the support of `T`, with the
local Lipschitz constants capped by a Lipschitz constant `M` near the support of `T`. -/
private theorem mass_lipschitzPushforward_le_lintegral_min
    {T₁ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ} (hs : dsupport T₁ ⊆ dsupport T)
    (hf : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V) {M : ℝ≥0}
    {U : Set E} (hU : U ∈ 𝓝ˢ (dsupport T)) (hfU : LipschitzOnWith M f U) :
    mass (lipschitzPushforward T₁ f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T₁ :=
  mass_lipschitzPushforward_le_lintegral (ρ := fun x ↦ min (ρ x) M) fun x hx _ ↦
    hfU.exists_mem_nhds_of_min_lt (mem_nhdsSet_iff_forall.1 hU x (hs hx)) (hf x (hs hx))

/-- Cutting a normal current near `B` as in `Distribution.IsNormal.exists_eq_add_dsupport_subset`,
for a bounded function `h`: the pushforward along every map which is Lipschitz near the support is
the sum of the pushforwards of the two parts. -/
private theorem exists_lipschitzPushforward_eq_add (hT : IsNormal T) (hKc : IsCompact (dsupport T))
    (hKΩ : dsupport T ⊆ Ω) (hB : IsClosed B) {h : Ω → ℝ≥0∞} {L : ℝ≥0} (hL : ∀ x, h x ≤ L)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ T₁ T₂ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ, IsNormal T₂ ∧ dsupport T₁ ⊆ dsupport T ∧
      dsupport T₂ ⊆ dsupport T \ B ∧
      ∫⁻ x, h x ∂massMeasure T₁ ≤ ∫⁻ x in (↑) ⁻¹' B, h x ∂massMeasure T + δ ∧
      ∀ (f : E → E') (M : ℝ≥0), ∀ U ∈ 𝓝ˢ (dsupport T), LipschitzOnWith M f U →
        (lipschitzPushforward T f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
          lipschitzPushforward T₁ f + lipschitzPushforward T₂ f := by
  obtain ⟨T₁, T₂, hTT, hT₁, hT₂, hs₁, hs₂, hle⟩ := hT.exists_eq_add_dsupport_subset hKc hKΩ hB
    (lintegral_massMeasure_ne_top hT hL) (ENNReal.coe_ne_zero.2 hδ.ne')
  have hs₂' := hs₂.trans sdiff_subset
  refine ⟨T₁, T₂, hT₂, hs₁, hs₂, hle, fun f M U hU hfU ↦ ?_⟩
  rw [hTT, lipschitzPushforward_add hT₁ hT₂ (hKc.of_isClosed_subset isClosed_dsupport hs₁)
    (hKc.of_isClosed_subset isClosed_dsupport hs₂') (hs₁.trans hKΩ) (hs₂'.trans hKΩ) hfU
    (nhdsSet_mono hs₁ hU) (nhdsSet_mono hs₂' hU)]

/-- **Two Lipschitz pushforwards along maps which agree off a closed set**: let `ρ` and `σ` be such
that, for every `x` in the support of `T`, every `L > ρ x` is a Lipschitz constant of `f` near `x`
and every `L > σ x` is one of `g`. If `f = g` on the support of `T` off the closed set `B`, then
`M(f_# T - g_# T) ≤ ∫_B (ρ ^ k + σ ^ k) d‖T‖`. No measurability of `ρ` and `σ` is assumed. -/
theorem mass_lipschitzPushforward_sub_le_setLIntegral
    (hf : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hg : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, σ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L g V)
    (hB : IsClosed B) (hfg : EqOn f g (dsupport T \ B)) :
    mass (lipschitzPushforward T f - lipschitzPushforward T g :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) ≤
      ∫⁻ x in (↑) ⁻¹' B, ((ρ x : ℝ≥0∞) ^ k + (σ x : ℝ≥0∞) ^ k) ∂massMeasure T := by
  -- The pushforwards are zero unless `T` is normal with compact support in `Ω`.
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK]
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  obtain ⟨M, U, hU, hfU⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩
  obtain ⟨M', U', hU', hgU'⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨σ x + 1, hg x hx _ (lt_add_one _)⟩
  let h (x : Ω) : ℝ≥0∞ := (min (ρ x) M : ℝ≥0) ^ k + (min (σ x) M' : ℝ≥0) ^ k
  have hh (x : Ω) : h x ≤ (M ^ k + M' ^ k : ℝ≥0) := by
    push_cast
    dsimp only [h]
    gcongr <;> exact min_le_right _ _
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨T₁, T₂, -, hs₁, hs₂, hle, hadd⟩ :=
    exists_lipschitzPushforward_eq_add (Ω' := Ω') (E' := E') hT hKc hKΩ hB hh hδ
  -- The two pushforwards of the part of `T` supported off `B` agree.
  have hsub : (lipschitzPushforward T f - lipschitzPushforward T g :
      𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ) =
        lipschitzPushforward T₁ f - lipschitzPushforward T₁ g := by
    rw [hadd f M U hU hfU, hadd g M' U' hU' hgU',
      lipschitzPushforward_congr (T := T₂) fun x hx ↦ hfg (hs₂ hx), add_sub_add_right_eq_sub]
  rw [hsub]
  calc mass (lipschitzPushforward T₁ f - lipschitzPushforward T₁ g :
        𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      ≤ ∫⁻ x, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T₁ +
          ∫⁻ x, (min (σ x) M' : ℝ≥0) ^ k ∂massMeasure T₁ :=
        mass_sub_le.trans (add_le_add (mass_lipschitzPushforward_le_lintegral_min hs₁ hf hU hfU)
          (mass_lipschitzPushforward_le_lintegral_min hs₁ hg hU' hgU'))
    _ ≤ ∫⁻ x, h x ∂massMeasure T₁ := le_lintegral_add _ _
    _ ≤ ∫⁻ x in (↑) ⁻¹' B, h x ∂massMeasure T + δ := hle
    _ ≤ _ := by
        refine add_le_add_left (lintegral_mono fun x ↦ ?_) _
        dsimp only [h]
        gcongr
        exacts [min_le_left _ _, min_le_left _ _]

/-- **The localized mass bound for a Lipschitz pushforward**: let `ρ` be such that, for every `x` in
the support of `T`, every `L > ρ x` is a Lipschitz constant of `f` near `x`. If `f` maps the support
of `T` off the closed set `B` outside the support of the test form `ω`, then
`|f_# T (ω)| ≤ (∫_B ρ ^ k d‖T‖) sup ‖ω‖`. -/
theorem enorm_lipschitzPushforward_apply_le_setLIntegral
    (hf : ∀ x ∈ dsupport T, ∀ L : ℝ≥0, ρ x < L → ∃ V ∈ 𝓝 x, LipschitzOnWith L f V)
    (hB : IsClosed B) {ω : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F)}
    (hω : ∀ x ∈ dsupport T \ B, f x ∉ tsupport ω) :
    ‖lipschitzPushforward T f ω‖ₑ ≤
      (∫⁻ x in (↑) ⁻¹' B, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T) *
        ‖ω.toBoundedContinuousFunction‖ₑ := by
  by_cases hTK : IsNormal T ∧ IsCompact (dsupport T) ∧ dsupport T ⊆ Ω
  swap
  · simp [lipschitzPushforward_of_not_isNormal_and_isCompact_and_subset hTK]
  obtain ⟨hT, hKc, hKΩ⟩ := hTK
  obtain ⟨M, U, hU, hfU⟩ := hKc.exists_mem_nhdsSet_lipschitzOnWith fun x hx ↦
    ⟨ρ x + 1, hf x hx _ (lt_add_one _)⟩
  -- It suffices to prove the bound with an error `δ` in the integral.
  have hlim : Tendsto (fun δ : ℝ≥0 ↦ (∫⁻ x in (↑) ⁻¹' B, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T + δ) *
      ‖ω.toBoundedContinuousFunction‖ₑ) (𝓝[>] 0)
        (𝓝 ((∫⁻ x in (↑) ⁻¹' B, (ρ x : ℝ≥0∞) ^ k ∂massMeasure T) *
          ‖ω.toBoundedContinuousFunction‖ₑ)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr eNorm_ne_top)
    refine ((continuous_const.add ENNReal.continuous_coe).tendsto' 0 _ ?_).mono_left
      nhdsWithin_le_nhds
    simp
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
  obtain ⟨T₁, T₂, hT₂, hs₁, hs₂, hle, hadd⟩ :=
    exists_lipschitzPushforward_eq_add (Ω' := Ω') (E' := E') hT hKc hKΩ hB
      (h := fun x ↦ (min (ρ x) M : ℝ≥0) ^ k) (L := M ^ k)
        (fun x ↦ by push_cast; gcongr; exact min_le_right _ _) hδ
  have hs₂' := hs₂.trans sdiff_subset
  -- The pushforward of the part of `T` supported off `B` vanishes on `ω`.
  have h₂ : lipschitzPushforward T₂ f ω = 0 := by
    refine map_eq_zero_of_disjoint_dsupport _ (disjoint_left.2 fun y hy hyT ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := dsupport_lipschitzPushforward_subset hT₂
      (hKc.of_isClosed_subset isClosed_dsupport hs₂') (hs₂'.trans hKΩ) hfU
      (nhdsSet_mono hs₂' hU) hyT
    exact hω x (hs₂ hx) hy
  rw [hadd f M U hU hfU, _root_.add_apply, h₂, add_zero]
  refine (enorm_apply_le_mass_mul _ ω).trans ?_
  gcongr
  calc mass (lipschitzPushforward T₁ f : 𝓓(Ω', E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] ℝ)
      ≤ ∫⁻ x, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T₁ :=
        mass_lipschitzPushforward_le_lintegral_min hs₁ hf hU hfU
    _ ≤ ∫⁻ x in (↑) ⁻¹' B, (min (ρ x) M : ℝ≥0) ^ k ∂massMeasure T + δ := hle
    _ ≤ _ := by
        gcongr
        exact min_le_left _ _

end Distribution
