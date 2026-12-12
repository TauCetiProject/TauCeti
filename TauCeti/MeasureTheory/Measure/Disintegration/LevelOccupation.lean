/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Level occupation measures and almost-everywhere uniqueness

A family of measures `L : β → Measure α` is a family of *level occupation measures* of a map
`g : α → β` disintegrating a measure `μ` on `α` with respect to a base measure `ν` on `β`
(`TauCeti.IsLevelOccupation g μ ν L`) when:

1. each `L a` is carried by the level set `{s | g s = a}`, i.e. `L a {s | g s ≠ a} = 0`;
2. for every measurable `A : Set α`, the map `a ↦ L a A` is measurable; and
3. for every measurable `A : Set α`, `μ A = ∫⁻ a, L a A ∂ν`.

This is the measure-theoretic formulation of level occupation measures along a coding function
(Duquesne–Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*, Proposition 1.3.3
and (1.25); Duquesne–Le Gall, *Probabilistic and fractal aspects of Lévy trees*, Theorem 4.2 and
(29)), where `α = [0, 1]`, `β = ℝ`, `μ = c • volume`, and `ν = volume`.

## Main definitions

* `TauCeti.IsLevelOccupation g μ ν L`: `L` is a family of level occupation measures of `g`
  disintegrating `μ` with respect to `ν`.

## Main results

* `TauCeti.isLevelOccupation_iff`: defining restatement of `IsLevelOccupation`.
* `TauCeti.IsLevelOccupation.measure_inter_preimage_of_mem` and
  `TauCeti.IsLevelOccupation.measure_inter_preimage_of_notMem`: restricting to `g ⁻¹' B` keeps
  `L a A` for `a ∈ B` and vanishes for `a ∉ B`.
* `TauCeti.IsLevelOccupation.setLIntegral_eq`: `∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B)`.
* `TauCeti.IsLevelOccupation.lintegral_eq` and `TauCeti.IsLevelOccupation.lintegral_comp_eq`:
  the occupation / disintegration formulas for measurable `ℝ≥0∞`-valued integrands.
* `TauCeti.IsLevelOccupation.map`: pushing forward `L` and `μ` along a measurable map `p` with
  `g = h ∘ p` yields level occupation measures of `h` (on a coded tree, `ℓ^a = p_* L^a` and
  `m = ∫ ℓ^a da`).
* `TauCeti.IsLevelOccupation.ae_eq_apply_of_ne_top` and `TauCeti.IsLevelOccupation.ae_eq_apply`:
  almost-everywhere uniqueness on a single measurable set.
* `TauCeti.IsLevelOccupation.ae_eq`: when `α` is countably generated, `μ` is σ-finite, and `g` is
  measurable, any two families of level occupation measures agree `ν`-almost everywhere (no
  σ-finiteness assumption on `ν` is needed).

## References

* T. Duquesne and J.-F. Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*,
  Astérisque 281 (2002), Proposition 1.3.3 and (1.25).
* T. Duquesne and J.-F. Le Gall, *Probabilistic and fractal aspects of Lévy trees*,
  Probab. Theory Related Fields 131 (2005), 553–603, Theorem 4.2 and (29).
-/

public section

open MeasureTheory MeasurableSpace Set
open scoped ENNReal

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- A family `L : β → Measure α` of level occupation measures of `g : α → β` disintegrating `μ`
with respect to `ν`: each `L a` is carried by `{s | g s = a}`, `a ↦ L a A` is measurable for every
measurable `A`, and `μ A = ∫⁻ a, L a A ∂ν`. -/
structure IsLevelOccupation (g : α → β) (μ : Measure α) (ν : Measure β)
    (L : β → Measure α) : Prop where
  /-- Each `L a` gives zero measure to the complement of the level set `{s | g s = a}`. -/
  measure_ne_eq_zero : ∀ a : β, L a {s | g s ≠ a} = 0
  /-- Evaluation at every measurable set is measurable in the level parameter. -/
  measurable_apply : ∀ A : Set α, MeasurableSet A → Measurable fun a ↦ L a A
  /-- Integrating `L a A` over `ν` recovers `μ A` for every measurable set `A`. -/
  measure_eq_lintegral : ∀ A : Set α, MeasurableSet A → μ A = ∫⁻ a, L a A ∂ν

/-- Defining restatement of `IsLevelOccupation`. -/
theorem isLevelOccupation_iff {g : α → β} {μ : Measure α} {ν : Measure β} {L : β → Measure α} :
    IsLevelOccupation g μ ν L ↔
      (∀ a : β, L a {s | g s ≠ a} = 0) ∧
      ∀ A : Set α, MeasurableSet A →
        Measurable (fun a ↦ L a A) ∧ μ A = ∫⁻ a, L a A ∂ν :=
  ⟨fun h ↦ ⟨h.measure_ne_eq_zero, fun A hA ↦
      ⟨h.measurable_apply A hA, h.measure_eq_lintegral A hA⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun A hA ↦ (h2 A hA).1, fun A hA ↦ (h2 A hA).2⟩⟩

namespace IsLevelOccupation

variable {g : α → β} {μ : Measure α} {ν : Measure β} {L L' : β → Measure α}

/-- Because `L a` is carried by `{s | g s = a}`, intersecting `A` with `g ⁻¹' B` leaves `L a A`
unchanged when `a ∈ B`. -/
theorem measure_inter_preimage_of_mem (hL : IsLevelOccupation g μ ν L) {a : β} {B : Set β}
    (ha : a ∈ B) (A : Set α) :
    L a (A ∩ g ⁻¹' B) = L a A := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ g ⁻¹' B) ∪ {s | g s ≠ a} := by
    intro s hs
    by_cases hgs : g s = a
    · exact Or.inl ⟨hs, by simpa [hgs] using ha⟩
    · exact Or.inr hgs
  calc L a A ≤ L a ((A ∩ g ⁻¹' B) ∪ {s | g s ≠ a}) := measure_mono hsub
    _ ≤ L a (A ∩ g ⁻¹' B) + L a {s | g s ≠ a} := measure_union_le _ _
    _ = L a (A ∩ g ⁻¹' B) := by rw [hL.measure_ne_eq_zero a, add_zero]

/-- Because `L a` is carried by `{s | g s = a}`, intersecting `A` with `g ⁻¹' B` has `L a`-measure
`0` when `a ∉ B`. -/
theorem measure_inter_preimage_of_notMem (hL : IsLevelOccupation g μ ν L) {a : β} {B : Set β}
    (ha : a ∉ B) (A : Set α) :
    L a (A ∩ g ⁻¹' B) = 0 := by
  refine le_antisymm ?_ bot_le
  have hsub : A ∩ g ⁻¹' B ⊆ {s | g s ≠ a} := fun s ⟨_, hs⟩ hgs ↦ ha (hgs ▸ hs)
  exact (measure_mono hsub).trans_eq (hL.measure_ne_eq_zero a)

/-- Integrating `L a A` over a measurable set `B` of levels gives `μ (A ∩ g ⁻¹' B)`. -/
theorem setLIntegral_eq (hL : IsLevelOccupation g μ ν L) (hg : Measurable g)
    {A : Set α} (hA : MeasurableSet A) {B : Set β} (hB : MeasurableSet B) :
    ∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B) := by
  rw [← lintegral_indicator hB, hL.measure_eq_lintegral (A ∩ g ⁻¹' B) (hA.inter (hg hB))]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : a ∈ B
  · rw [indicator_of_mem ha, hL.measure_inter_preimage_of_mem ha A]
  · rw [indicator_of_notMem ha, hL.measure_inter_preimage_of_notMem ha A]

/-- The occupation formula for measurable `ℝ≥0∞`-valued functions: integrating `f` against `μ` is
the `ν`-integral of its level integrals against `L a`. -/
theorem lintegral_eq (hL : IsLevelOccupation g μ ν L) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂μ = ∫⁻ a, ∫⁻ s, f s ∂L a ∂ν := by
  have hsf (φ : SimpleFunc α ℝ≥0∞) :
      ∫⁻ s, φ s ∂μ = ∫⁻ a, ∫⁻ s, φ s ∂L a ∂ν ∧ Measurable fun a ↦ ∫⁻ s, φ s ∂L a := by
    classical
    refine SimpleFunc.induction ?_ ?_ φ
    · intro c A hA
      have hl (m : Measure α) :
          ∫⁻ s, (SimpleFunc.const α c).piecewise A hA (SimpleFunc.const α 0) s ∂m = c * m A := by
        have hfun : (fun s ↦ (SimpleFunc.const α c).piecewise A hA (SimpleFunc.const α 0) s) =
            A.indicator (fun _ ↦ c) := by
          ext s; by_cases hs : s ∈ A <;> simp [hs]
        rw [hfun, lintegral_indicator hA, setLIntegral_const]
      simp_rw [hl]
      refine ⟨?_, (hL.measurable_apply A hA).const_mul c⟩
      rw [hL.measure_eq_lintegral A hA, lintegral_const_mul c (hL.measurable_apply A hA)]
    · intro φ₁ φ₂ _ ⟨h1, hm1⟩ ⟨h2, hm2⟩
      have hadd (m : Measure α) :
          ∫⁻ s, (φ₁ + φ₂) s ∂m = (∫⁻ s, φ₁ s ∂m) + ∫⁻ s, φ₂ s ∂m :=
        lintegral_add_left φ₁.measurable _
      simp_rw [hadd]
      exact ⟨by rw [h1, h2, lintegral_add_left hm1], hm1.add hm2⟩
  have hmono : Monotone fun n a ↦ ∫⁻ s, SimpleFunc.eapprox f n s ∂L a :=
    fun _ _ hmn a ↦ lintegral_mono fun s ↦ SimpleFunc.monotone_eapprox f hmn s
  have hmeas : ∀ n, Measurable fun a ↦ ∫⁻ s, SimpleFunc.eapprox f n s ∂L a :=
    fun n ↦ (hsf (SimpleFunc.eapprox f n)).2
  have hsup (m : Measure α) : ∫⁻ s, f s ∂m = ⨆ n, ∫⁻ s, SimpleFunc.eapprox f n s ∂m := by
    rw [lintegral_eq_iSup_eapprox_lintegral hf]
    exact iSup_congr fun n ↦ (SimpleFunc.lintegral_eq_lintegral _ m).symm
  calc ∫⁻ s, f s ∂μ
      = ⨆ n, ∫⁻ s, SimpleFunc.eapprox f n s ∂μ := hsup μ
    _ = ⨆ n, ∫⁻ a, ∫⁻ s, SimpleFunc.eapprox f n s ∂L a ∂ν :=
        iSup_congr fun n ↦ (hsf (SimpleFunc.eapprox f n)).1
    _ = ∫⁻ a, ⨆ n, ∫⁻ s, SimpleFunc.eapprox f n s ∂L a ∂ν :=
        (lintegral_iSup hmeas hmono).symm
    _ = ∫⁻ a, ∫⁻ s, f s ∂L a ∂ν := lintegral_congr fun a ↦ (hsup (L a)).symm

/-- Disintegration formula for joint measurable functions `F : β × α → ℝ≥0∞`: because each `L a`
is carried by `{s | g s = a}`, `∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν`. -/
theorem lintegral_comp_eq (hL : IsLevelOccupation g μ ν L) (hg : Measurable g)
    {F : β × α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν := by
  rw [hL.lintegral_eq (f := fun s ↦ F (g s, s)) (hF.comp (hg.prodMk measurable_id))]
  refine lintegral_congr fun a ↦ lintegral_congr_ae ?_
  have hae : ∀ᵐ s ∂L a, g s = a := by
    rw [ae_iff]
    exact hL.measure_ne_eq_zero a
  filter_upwards [hae] with s hs
  rw [hs]

/-- If `μ A ≠ ⊤` for a measurable set `A`, then `L a A < ⊤` for `ν`-almost every `a`. -/
theorem ae_lt_top (hL : IsLevelOccupation g μ ν L) {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A ≠ ⊤) :
    ∀ᵐ a ∂ν, L a A < ⊤ :=
  MeasureTheory.ae_lt_top (hL.measurable_apply A hA) (hL.measure_eq_lintegral A hA ▸ hμA)

/-- If `μ` is a finite measure, then `L a` is a finite measure for `ν`-almost every `a`. -/
theorem ae_isFiniteMeasure (hL : IsLevelOccupation g μ ν L) [IsFiniteMeasure μ] :
    ∀ᵐ a ∂ν, IsFiniteMeasure (L a) := by
  filter_upwards [hL.ae_lt_top MeasurableSet.univ (measure_ne_top μ univ)] with a ha
  exact ⟨ha⟩

/-- Pushing forward a level occupation family along a measurable map `p : α → γ` such that
`g = h ∘ p` and each level-set complement `{y | h y ≠ a}` is measurable yields a level occupation
family for `h` disintegrating `μ.map p`. -/
theorem map (hL : IsLevelOccupation g μ ν L) {p : α → γ} (hp : Measurable p)
    {h : γ → β} (hcomp : ∀ s, h (p s) = g s) (hlevel : ∀ a : β, MeasurableSet {y | h y ≠ a}) :
    IsLevelOccupation h (μ.map p) ν (fun a ↦ (L a).map p) where
  measure_ne_eq_zero a := by
    rw [Measure.map_apply hp (hlevel a)]
    simpa only [preimage_ofPred_eq, hcomp] using hL.measure_ne_eq_zero a
  measurable_apply B hB := by
    simpa only [Measure.map_apply hp hB] using hL.measurable_apply (p ⁻¹' B) (hp hB)
  measure_eq_lintegral B hB := by
    simp only [Measure.map_apply hp hB]
    exact hL.measure_eq_lintegral (p ⁻¹' B) (hp hB)

/-- Scaling a level occupation family by `c : ℝ≥0∞` scales the disintegrated measure by `c`. -/
theorem smul (hL : IsLevelOccupation g μ ν L) (c : ℝ≥0∞) :
    IsLevelOccupation g (c • μ) ν (fun a ↦ c • L a) where
  measure_ne_eq_zero a := by
    simp [hL.measure_ne_eq_zero a]
  measurable_apply A hA := by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
      (hL.measurable_apply A hA).const_mul c
  measure_eq_lintegral A hA := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hL.measure_eq_lintegral A hA, lintegral_const_mul c (hL.measurable_apply A hA)]

/-- On any measurable set `A` with `μ A ≠ ⊤`, two level occupation families of a measurable map `g`
agree `ν`-almost everywhere (with no σ-finiteness assumption on `ν`). -/
theorem ae_eq_apply_of_ne_top (hL : IsLevelOccupation g μ ν L) (hL' : IsLevelOccupation g μ ν L')
    (hg : Measurable g) {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) :
    ∀ᵐ a ∂ν, L a A = L' a A := by
  refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq
    (hL.measurable_apply A hA).aemeasurable (hL'.measurable_apply A hA).aemeasurable
    (hL.measure_eq_lintegral A hA ▸ hμA) (hL'.measure_eq_lintegral A hA ▸ hμA) ?_
  intro B hB _
  rw [hL.setLIntegral_eq hg hA hB, hL'.setLIntegral_eq hg hA hB]

/-- When `ν` is σ-finite, two level occupation families of a measurable map `g` agree `ν`-almost
everywhere on every measurable set `A`, without assuming `μ A ≠ ⊤`. -/
theorem ae_eq_apply [SigmaFinite ν] (hL : IsLevelOccupation g μ ν L)
    (hL' : IsLevelOccupation g μ ν L') (hg : Measurable g) {A : Set α} (hA : MeasurableSet A) :
    ∀ᵐ a ∂ν, L a A = L' a A := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (hL.measurable_apply A hA) (hL'.measurable_apply A hA) fun B hB _ ↦ ?_
  rw [hL.setLIntegral_eq hg hA hB, hL'.setLIntegral_eq hg hA hB]

/-- **Uniqueness at almost every level**: when `α` is countably generated, `μ` is σ-finite, and
`g` is measurable, any two families of level occupation measures of `g` disintegrating `μ` with
respect to `ν` agree `ν`-almost everywhere. No σ-finiteness assumption on `ν` is needed. -/
theorem ae_eq [CountablyGenerated α] [SigmaFinite μ] (hL : IsLevelOccupation g μ ν L)
    (hL' : IsLevelOccupation g μ ν L') (hg : Measurable g) :
    ∀ᵐ a ∂ν, L a = L' a := by
  classical
  let S := μ.toFiniteSpanningSetsIn
  let 𝒜 := generateSetAlgebra (countableGeneratingSet α ∪ range S.set)
  have h𝒜_count : 𝒜.Countable :=
    countable_generateSetAlgebra (countable_countableGeneratingSet.union (countable_range S.set))
  have h𝒜_alg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A := by
    have hle : generateFrom 𝒜 ≤ ‹MeasurableSpace α› := by
      rw [generateFrom_generateSetAlgebra_eq]
      refine generateFrom_le ?_
      rintro A (hA | ⟨n, rfl⟩)
      · exact generateFrom_countableGeneratingSet (α := α) ▸ measurableSet_generateFrom hA
      · exact S.set_mem n
    exact fun A hA ↦ hle A (measurableSet_generateFrom hA)
  let 𝒞 : Set (Set α) := image2 (· ∩ ·) 𝒜 (range S.set)
  have h𝒞_count : 𝒞.Countable := h𝒜_count.image2 (countable_range S.set) _
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro _ ⟨A₁, hA₁, _, ⟨n₁, rfl⟩, rfl⟩ _ ⟨A₂, hA₂, _, ⟨n₂, rfl⟩, rfl⟩ _
    have hS₁ : S.set n₁ ∈ 𝒜 := self_subset_generateSetAlgebra (Or.inr ⟨n₁, rfl⟩)
    refine ⟨A₁ ∩ A₂ ∩ S.set n₁, h𝒜_alg.inter_mem (h𝒜_alg.inter_mem hA₁ hA₂) hS₁,
      S.set n₂, ⟨n₂, rfl⟩, ?_⟩
    ext s; simp only [mem_inter_iff]; tauto
  have h𝒞_gen : ‹MeasurableSpace α› = generateFrom 𝒞 := by
    refine le_antisymm ?_ (generateFrom_le ?_)
    · rw [← generateFrom_countableGeneratingSet (α := α)]
      refine generateFrom_le fun A hA ↦ ?_
      have hA𝒜 : A ∈ 𝒜 := self_subset_generateSetAlgebra (Or.inl hA)
      have hEq : A = ⋃ n, A ∩ S.set n := by rw [← inter_iUnion, S.spanning, inter_univ]
      rw [hEq]
      exact MeasurableSet.iUnion fun n ↦
        measurableSet_generateFrom ⟨A, hA𝒜, S.set n, ⟨n, rfl⟩, rfl⟩
    · rintro _ ⟨A, hA, _, ⟨n, rfl⟩, rfl⟩
      exact (h𝒜_meas A hA).inter (S.set_mem n)
  have hS_mem : ∀ n, S.set n ∈ 𝒞 := fun n ↦
    ⟨univ, h𝒜_alg.univ_mem, S.set n, ⟨n, rfl⟩, univ_inter _⟩
  have hae_𝒞 : ∀ᵐ a ∂ν, ∀ C ∈ 𝒞, L a C = L' a C := by
    rw [ae_ball_iff h𝒞_count]
    rintro _ ⟨A, hA, _, ⟨n, rfl⟩, rfl⟩
    have hμC : μ (A ∩ S.set n) ≠ ⊤ :=
      ne_top_of_le_ne_top (S.finite n).ne (measure_mono inter_subset_right)
    exact hL.ae_eq_apply_of_ne_top hL' hg ((h𝒜_meas A hA).inter (S.set_mem n)) hμC
  have hae_fin : ∀ᵐ a ∂ν, ∀ n, L a (S.set n) ≠ ⊤ := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hL.ae_lt_top (S.set_mem n) (S.finite n).ne] with a ha using ha.ne
  filter_upwards [hae_𝒞, hae_fin] with a hC hfin
  exact Measure.ext_of_generateFrom_of_iUnion 𝒞 S.set h𝒞_gen h𝒞_pi S.spanning hS_mem hfin hC

end IsLevelOccupation

end TauCeti
