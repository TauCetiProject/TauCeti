/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.CrossingOrder
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The orientation near the broken ends of a family of pairs, read on the records

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them and orientation data `𝔬₀`, `𝔬₁`, and `Φ` a
Morse–Smale family of maps with `(λ, y) ↦ Φ λ y` smooth. For critical points `p` of `f₀` and `q` of
`f₁` of the same index, the parametrized intersection from `p` to `q` is one-dimensional and
oriented at each of its points, and its compactification, built from records in
`M × (ℝ × M) × M` (`TauCeti.IsAdaptedPseudoGradient.parametrizedRecord`), has the records of the
configurations broken at the source and at the target among its endpoints. This file turns the
orders of `TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.CrossingOrder` into orders
near these records, through the times at which the orbits cross the levels of the records.

* **At the source.** Near the record of a configuration `(a, y, z)` broken at the source, the
  points `w` of the parametrized intersection lie below the level `c₀` of the record, and their
  `X₀`-orbits cross it at times `σ(w) → -∞`
  (`IsParametrizedMorseSmalePair.tendsto_of_mem_morseSourceBrokenDegreeOneSet`). Near such `w` the
  function `-ε σ`, `ε` being the sign of the configuration, orders the parametrized intersection as
  any function increasing along its orientation does
  (`eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenDegreeOneSet`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`).
* **At the target.** Near the record of a configuration broken at the target, the `X₁`-orbits of
  the images `Φ w` cross the level `c₁` at times `τ(w) → ∞`
  (`IsParametrizedMorseSmalePair.tendsto_of_mem_morseTargetBrokenDegreeOneSet`), and `ε τ` orders
  the parametrized intersection near `w` as the orientation does
  (`eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenDegreeOneSet`, in the same
  namespace).

The signs of the broken configurations are `±1`
(`IsParametrizedMorseSmalePair.sourceBrokenDegreeOneSign_eq_one_or_eq_neg_one`,
`IsParametrizedMorseSmalePair.targetBrokenDegreeOneSign_eq_one_or_eq_neg_one`). The oriented count
of the endpoints, from these orders, is in
`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds`. This is the parametrized
counterpart of `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.CrossingTime`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* `tendsto_of_mem_morseSourceBrokenDegreeOneSet`, `tendsto_of_mem_morseTargetBrokenDegreeOneSet`:
  the crossing times tend to `∓∞` at the records of broken configurations.
* `eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenDegreeOneSet`,
  `eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenDegreeOneSet`: near these records, the
  signed crossing time orders the parametrized intersection as its orientation does.
* `sourceBrokenDegreeOneSign_eq_one_or_eq_neg_one`,
  `targetBrokenDegreeOneSign_eq_one_or_eq_neg_one`: the broken configurations have signs `±1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces at their broken ends)
  and §4.2 (homotopic continuations give chain homotopic maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ : ℝ → M → M}
  (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
  {c₀ c₁ : ℝ} (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)

include h h₀ hf₀ in
/-- The configurations broken at the source have signs `±1`. -/
theorem sourceBrokenDegreeOneSign_eq_one_or_eq_neg_one
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M)}
    (hx : x ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q) :
    hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q x = 1 ∨
      hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q x =
        -1 := by
  obtain ⟨hpa, hqa, hy, hz⟩ := (mem_morseSourceBrokenDegreeOneSet hX₀).1 hx
  obtain ⟨hy₁, hy₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hy
  rw [sourceBrokenDegreeOneSign_of_morseIndex_eq_add_one hpa,
    parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hqa]
  rcases trajectorySign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₀.coord_mfderiv_chart x.1) h₀ hf₀ (op := 𝔬₀.orientation p) (oq := 𝔬₀.orientation x.1)
      (hpq := hpa) ⟨hy₁, hy₂⟩ with h₁ | h₁ <;>
    rcases parametrizedPairSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart x.1)
      (𝔬₁.coord_mfderiv_chart q) h hf₀ (op := 𝔬₀.orientation x.1) (oq := 𝔬₁.orientation q)
      (hpq := hqa) hz with h₂ | h₂ <;> simp [h₁, h₂]

include h h₁ hf₀ hf₁ in
/-- The configurations broken at the target have signs `±1`. -/
theorem targetBrokenDegreeOneSign_eq_one_or_eq_neg_one
    {x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M}
    (hx : x ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q) :
    hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q x = 1 ∨
      hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q x =
        -1 := by
  obtain ⟨hpb, hbq, hz, hy⟩ := (mem_morseTargetBrokenDegreeOneSet hX₁).1 hx
  obtain ⟨hy₁, hy₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hy
  rw [targetBrokenDegreeOneSign_of_morseIndex_eq_add_one hbq,
    parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hpb]
  rcases parametrizedPairSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart x.1) h hf₀ (op := 𝔬₀.orientation p) (oq := 𝔬₁.orientation x.1)
      (hpq := hpb) hz with h₂ | h₂ <;>
    rcases trajectorySign_eq_one_or_eq_neg_one (𝔬₁.coord_mfderiv_chart x.1)
      (𝔬₁.coord_mfderiv_chart q) h₁ hf₁ (op := 𝔬₁.orientation x.1) (oq := 𝔬₁.orientation q)
      (hpq := hbq) ⟨hy₁, hy₂⟩ with h₁ | h₁ <;> simp [h₁, h₂]

include hc₀ hgap₀ in
/-- **Crossing times near a configuration broken at the source.** At the records `w` of points of
the parametrized intersection tending to the record of a configuration `(a, y, z)` broken at the
source, the point `w.2.1.2` lies below the level `c₀`, its `X₀`-orbit crosses `c₀` at a time
`σ → -∞`, and the crossing point tends to the point of the trajectory through `y` on the level
`c₀`. -/
theorem tendsto_of_mem_morseSourceBrokenDegreeOneSet
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M)}
    (hx : x ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q) :
    Tendsto (fun w : M × (ℝ × M) × M ↦ Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1.2)
        (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ (Φ x.2.2.1 x.2.2.2))) atBot ∧
      Tendsto (fun w : M × (ℝ × M) × M ↦
          hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1.2) w.2.1.2)
        (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ (Φ x.2.2.1 x.2.2.2)))
        (𝓝 (hX₀.levelPoint c₀ x.2.1)) ∧
      ∀ᶠ w in 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ (Φ x.2.2.1 x.2.2.2)),
        w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ f₀ w.2.1.2 < c₀ := by
  obtain ⟨a, y, z⟩ := x
  obtain ⟨hpa, -, hy, hz⟩ := (mem_morseSourceBrokenDegreeOneSet hX₀).1 hx
  dsimp only at hpa hy hz ⊢
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  have hpa' : (p : M) ≠ a := fun hpa' ↦ by rw [hpa'] at hpa; omega
  obtain ⟨hy₁, hy₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hy
  have hyI := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ⟨hy₁, hy₂⟩
  have hac : f₀ a < c₀ := hgap₀ a a.property (hyI.1.trans hyI.2)
  obtain ⟨ha₁, ha₁c⟩ := hX₀.mapsTo_levelPoint hpa' hac hc₀ ⟨hy₁, hy₂⟩
  obtain ⟨-, hzu, -⟩ := mem_parametrizedPairSlice.1 hz
  have hza : f₀ z.2 < c₀ := (Flow.le_of_mem_unstableSet_of_antitone hzu hcont₀.continuousAt
    (hX₀.antitone_flow z.2)).trans_lt hac
  set σ := Flow.levelCrossingTime hX₀.flow f₀ c₀
  set l := 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
    (hX₀.levelPoint c₀ y, z, hX₁.lowerLevelPoint c₁ (Φ z.1 z.2))
  have hw : Tendsto (fun w : M × (ℝ × M) × M ↦ w.2.1.2) l (𝓝 z.2) :=
    ((continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ f₀ w.2.1.2 < c₀) ∧
      hX₀.flow (σ w.2.1.2) w.2.1.2 = w.1 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₀.tendsto z.2).comp hw).eventually
      (gt_mem_nhds hza)] with w ⟨x', hx', hw⟩ hwc
    rw [← hw, parametrizedRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₀.upperLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the first component is the point of the `X₀`-orbit on the level `c₀`.
  have hy₀ : Tendsto (fun w : M × (ℝ × M) × M ↦ hX₀.flow (σ w.2.1.2) w.2.1.2) l
      (𝓝 (hX₀.levelPoint c₀ y)) :=
    ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.2.symm)
  refine ⟨tendsto_neg_atTop_iff.1 (hX₀.tendsto_atTop_of_tendsto_flow_of_mem_stableSet ha₁.2 hzu
    (by rw [ha₁c]; exact hza) hy₀ ?_), hy₀, hev.mono fun _ h ↦ h.1⟩
  simpa only [Flow.map_neg_apply_map] using hw

include hΦ hc₁ hgap₁ in
/-- **Crossing times near a configuration broken at the target.** At the records `w` of points of
the parametrized intersection tending to the record of a configuration `(b, z, y)` broken at the
target, the image `Φ w.2.1` lies above the level `c₁`, its `X₁`-orbit crosses `c₁` at a time
`τ → ∞`, and the crossing point tends to the point of the trajectory through `y` on the level
`c₁`. -/
theorem tendsto_of_mem_morseTargetBrokenDegreeOneSet
    {x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M}
    (hx : x ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q) :
    Tendsto (fun w : M × (ℝ × M) × M ↦
        Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ w.2.1.1 w.2.1.2))
        (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
          (hX₀.upperLevelPoint c₀ x.2.1.2, x.2.1, hX₁.levelPoint c₁ x.2.2)) atTop ∧
      Tendsto (fun w : M × (ℝ × M) × M ↦ hX₁.flow
          (Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ w.2.1.1 w.2.1.2)) (Φ w.2.1.1 w.2.1.2))
        (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
          (hX₀.upperLevelPoint c₀ x.2.1.2, x.2.1, hX₁.levelPoint c₁ x.2.2))
        (𝓝 (hX₁.levelPoint c₁ x.2.2)) ∧
      ∀ᶠ w in 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
          (hX₀.upperLevelPoint c₀ x.2.1.2, x.2.1, hX₁.levelPoint c₁ x.2.2),
        w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ c₁ < f₁ (Φ w.2.1.1 w.2.1.2) := by
  obtain ⟨b, z, y⟩ := x
  obtain ⟨-, hbq, hz, hy⟩ := (mem_morseTargetBrokenDegreeOneSet hX₁).1 hx
  dsimp only at hbq hz hy ⊢
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  have hbq' : (b : M) ≠ q := fun hbq' ↦ by rw [hbq'] at hbq; omega
  obtain ⟨hy₁, hy₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hy
  have hyI := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbq' ⟨hy₁, hy₂⟩
  have hcb : c₁ < f₁ b := hgap₁ b b.property (hyI.1.trans hyI.2)
  obtain ⟨ha₂, ha₂c⟩ := hX₁.mapsTo_levelPoint hbq' hc₁ hcb ⟨hy₁, hy₂⟩
  obtain ⟨-, -, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hzb : c₁ < f₁ (Φ z.1 z.2) := hcb.trans_le (Flow.le_of_mem_stableSet_of_antitone hzs
    hcont₁.continuousAt (hX₁.antitone_flow _))
  set τ := Flow.levelCrossingTime hX₁.flow f₁ c₁
  set l := 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
    (hX₀.upperLevelPoint c₀ z.2, z, hX₁.levelPoint c₁ y)
  have hw : Tendsto (fun w : M × (ℝ × M) × M ↦ Φ w.2.1.1 w.2.1.2) l (𝓝 (Φ z.1 z.2)) :=
    ((hΦ.continuous.comp (continuous_fst.comp continuous_snd)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
      c₁ < f₁ (Φ w.2.1.1 w.2.1.2)) ∧
        hX₁.flow (τ (Φ w.2.1.1 w.2.1.2)) (Φ w.2.1.1 w.2.1.2) = w.2.2 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₁.tendsto _).comp hw).eventually
      (lt_mem_nhds hzb)] with w ⟨x', hx', hw⟩ hwc
    rw [← hw, parametrizedRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₁.lowerLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the third component is the point of the `X₁`-orbit on the level `c₁`.
  have hy₀ : Tendsto (fun w : M × (ℝ × M) × M ↦
      hX₁.flow (τ (Φ w.2.1.1 w.2.1.2)) (Φ w.2.1.1 w.2.1.2)) l (𝓝 (hX₁.levelPoint c₁ y)) :=
    (((continuous_snd.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds).congr'
      (hev.mono fun _ h ↦ h.2.symm)
  exact ⟨hX₁.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hzs ha₂.1 (by rw [ha₂c]; exact hzb)
    hw hy₀, hy₀, hev.mono fun _ h ↦ h.1⟩

include hc₀ hgap₀ in
/-- The crossing time of the level `c₀` along the `X₀`-orbits is continuous along the parametrized
intersection at its points below `c₀`. -/
private theorem continuousWithinAt_levelCrossingTime_snd {w : ℝ × M}
    (hwS : w ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (hwc : f₀ w.2 < c₀) :
    ContinuousWithinAt (fun z : ℝ × M ↦ Flow.levelCrossingTime hX₀.flow f₀ c₀ z.2)
      (hX₀.parametrizedPairSlice hX₁ Φ p q) w := by
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  have hσc := hX₀.continuousOn_levelCrossingTime_unstableSet hc₀ hgap₀ w.2
    ⟨(mem_parametrizedPairSlice.1 hwS).2.1, hwc.trans hc₀⟩
  refine (ContinuousWithinAt.comp (s := {z : ℝ × M | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
    f₀ z.2 < f₀ p}) hσc continuous_snd.continuousWithinAt fun z hz ↦
      ⟨(mem_parametrizedPairSlice.1 hz.1).2.1, hz.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (((hcont₀.comp continuous_snd).tendsto w).eventually (gt_mem_nhds (hwc.trans hc₀)))]
    with z hz hzc
  exact ⟨hz, hzc⟩

include hΦ hc₁ hgap₁ in
/-- The crossing time of the level `c₁` along the `X₁`-orbits of the images under the family is
continuous along the parametrized intersection at its points with image above `c₁`. -/
private theorem continuousWithinAt_levelCrossingTime_uncurry {w : ℝ × M}
    (hwS : w ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (hwc : c₁ < f₁ (Φ w.1 w.2)) :
    ContinuousWithinAt (fun z : ℝ × M ↦ Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ z.1 z.2))
      (hX₀.parametrizedPairSlice hX₁ Φ p q) w := by
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  have hτc := hX₁.continuousOn_levelCrossingTime_stableSet hc₁ hgap₁ (Φ w.1 w.2)
    ⟨(mem_parametrizedPairSlice.1 hwS).2.2, hc₁.trans hwc⟩
  refine (ContinuousWithinAt.comp (s := {z : ℝ × M | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
    f₁ q < f₁ (Φ z.1 z.2)}) (f := uncurry Φ) hτc hΦ.continuous.continuousWithinAt
      fun z hz ↦ ⟨(mem_parametrizedPairSlice.1 hz.1).2.2, hz.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (((hcont₁.comp hΦ.continuous).tendsto w).eventually (lt_mem_nhds (hc₁.trans hwc)))]
    with z hz hzc
  exact ⟨hz, hzc⟩

include h h₀ hf₀ hΦ hind hc₀ hgap₀ in
/-- **Near a configuration broken at the source, the crossing time orders the arcs.** Let `G z` be
functions increasing along the orientation of the parametrized intersection at each of its points
`z`. At the records `w` near the record of a configuration broken at the source, of sign `ε`, the
crossing time `σ` of the level `c₀` along the `X₀`-orbits is continuous along the parametrized
intersection at `w.2.1`, and `-ε σ` orders it near `w.2.1` as `G w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenDegreeOneSet
    {G : ℝ × M → ℝ × M → ℝ}
    (hG : ∀ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q,
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
        ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.parametrizedPairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ z).toLinearMap)),
          b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ (𝔬₀.chart p)
            (𝔬₁.chart q) Φ (𝔬₀.orientation p) (𝔬₁.orientation q) (congrArg (1 + ·) hind) z hC →
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame (𝔬₀.chart p) z.2)) (b 0))
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M)}
    (hx : x ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q) :
    ∀ᶠ w in 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ (Φ x.2.2.1 x.2.2.2)),
      ContinuousWithinAt (fun z : ℝ × M ↦ Flow.levelCrossingTime hX₀.flow f₀ c₀ z.2)
          (hX₀.parametrizedPairSlice hX₁ Φ p q) w.2.1 ∧
        ∀ᶠ w' in 𝓝[hX₀.parametrizedPairSlice hX₁ Φ p q] w.2.1,
          (-(hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1.2 <
              -(hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₀.flow f₀ c₀ w'.2 ↔
            G w.2.1 w.2.1 < G w.2.1 w') ∧
          (-(hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₀.flow f₀ c₀ w'.2 <
              -(hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1.2 ↔
            G w.2.1 w' < G w.2.1 w.2.1) := by
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦ.of_le (by simp)
  obtain ⟨-, hy₀, hev⟩ := tendsto_of_mem_morseSourceBrokenDegreeOneSet (c₁ := c₁) hc₀ hgap₀ hx
  obtain ⟨a, y, z⟩ := x
  obtain ⟨hpa, hqa, hy, hz⟩ := (mem_morseSourceBrokenDegreeOneSet hX₀).1 hx
  dsimp only at hpa hqa hy hz hy₀ hev ⊢
  have hpa' : (p : M) ≠ a := fun hpa' ↦ by rw [hpa'] at hpa; omega
  obtain ⟨hy₁, hy₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hy
  have hyI := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ⟨hy₁, hy₂⟩
  obtain ⟨ha₁, ha₁c⟩ := hX₀.mapsTo_levelPoint hpa' (hgap₀ a a.property (hyI.1.trans hyI.2)) hc₀
    ⟨hy₁, hy₂⟩
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφa := 𝔬₀.coord_mfderiv_chart a
  have hφq := 𝔬₁.coord_mfderiv_chart q
  -- The sign of the limit is that of the configuration.
  have hε : (hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart a) (𝔬₀.orientation p) (𝔬₀.orientation a)
        hpa (hX₀.levelPoint c₀ y) * hX₀.parametrizedPairSign hX₁ (𝔬₀.chart a) (𝔬₁.chart q) Φ
          (𝔬₀.orientation a) (𝔬₁.orientation q) hqa z : ℝ) =
      (hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q
        (a, y, z) : ℝ) := by
    rw [sourceBrokenDegreeOneSign_of_morseIndex_eq_add_one hpa,
      parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hqa, levelPoint_def,
      trajectorySign_flow hφp hφa h₀ hf₀ ⟨hy₁, hy₂⟩, Int.cast_mul]
  have hw : Tendsto (fun w : M × (ℝ × M) × M ↦ w.2.1)
      (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (hX₀.levelPoint c₀ y, z, hX₁.lowerLevelPoint c₁ (Φ z.1 z.2))) (𝓝 z) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hord := eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedSourceBroken hφp
    hφa hφq h₀ h hf₀ hΦ₁ hpa hqa ha₁ hz (𝔬₀.orientation p) (𝔬₀.orientation a)
    (𝔬₁.orientation q) hw (hev.mono fun _ h ↦ h.1) (by rw [ha₁c]; exact hy₀)
  rw [ha₁c, hε] at hord
  filter_upwards [hord, hev] with w hwo ⟨hwS, hwc⟩
  obtain ⟨hGd, hGpos⟩ := hG w.2.1 hwS
  refine ⟨?_, ?_⟩
  · exact continuousWithinAt_levelCrossingTime_snd hc₀ hgap₀ hwS hwc
  · have hSA : hX₀.parametrizedPairSlice hX₁ Φ p q ⊆
        univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q := fun z hz ↦
      ⟨⟨mem_univ _, (mem_parametrizedPairSlice.1 hz).2.1⟩, (mem_parametrizedPairSlice.1 hz).2.2⟩
    filter_upwards [nhdsWithin_mono _ hSA (hwo (G w.2.1) hGd fun hC b hb ↦ hGpos hC b hb)]
      with w' hw'
    constructor
    · rw [hw'.1, mul_sub, sub_pos]
    · rw [hw'.2, mul_sub, sub_pos, neg_mul, neg_mul, neg_lt_neg_iff]

include h h₁ hf₀ hf₁ hΦ hind hc₁ hgap₁ in
/-- **Near a configuration broken at the target, the crossing time orders the arcs.** Let `G z` be
functions increasing along the orientation of the parametrized intersection at each of its points
`z`. At the records `w` near the record of a configuration broken at the target, of sign `ε`, the
crossing time `τ ∘ Φ` of the level `c₁` along the `X₁`-orbits is continuous along the parametrized
intersection at `w.2.1`, and `ε τ ∘ Φ` orders it near `w.2.1` as `G w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenDegreeOneSet
    {G : ℝ × M → ℝ × M → ℝ}
    (hG : ∀ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q,
      MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
        ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ z))
          (b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.parametrizedPairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ z).toLinearMap)),
          b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ (𝔬₀.chart p)
            (𝔬₁.chart q) Φ (𝔬₀.orientation p) (𝔬₁.orientation q) (congrArg (1 + ·) hind) z hC →
          0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame (𝔬₀.chart p) z.2)) (b 0))
    {x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M}
    (hx : x ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q) :
    ∀ᶠ w in 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (hX₀.upperLevelPoint c₀ x.2.1.2, x.2.1, hX₁.levelPoint c₁ x.2.2),
      ContinuousWithinAt (fun z : ℝ × M ↦ Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ z.1 z.2))
          (hX₀.parametrizedPairSlice hX₁ Φ p q) w.2.1 ∧
        ∀ᶠ w' in 𝓝[hX₀.parametrizedPairSlice hX₁ Φ p q] w.2.1,
          ((hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ w.2.1.1 w.2.1.2) <
              (hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ w'.1 w'.2) ↔
            G w.2.1 w.2.1 < G w.2.1 w') ∧
          ((hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ w'.1 w'.2) <
              (hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ)
                p q x : ℝ) * Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ w.2.1.1 w.2.1.2) ↔
            G w.2.1 w' < G w.2.1 w.2.1) := by
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦ.of_le (by simp)
  obtain ⟨-, hy₀, hev⟩ := tendsto_of_mem_morseTargetBrokenDegreeOneSet (c₀ := c₀) hΦ hc₁ hgap₁ hx
  obtain ⟨b, z, y⟩ := x
  obtain ⟨hpb, hbq, hz, hy⟩ := (mem_morseTargetBrokenDegreeOneSet hX₁).1 hx
  dsimp only at hpb hbq hz hy hy₀ hev ⊢
  have hbq' : (b : M) ≠ q := fun hbq' ↦ by rw [hbq'] at hbq; omega
  obtain ⟨hy₁, hy₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hy
  have hyI := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbq' ⟨hy₁, hy₂⟩
  obtain ⟨ha₂, ha₂c⟩ := hX₁.mapsTo_levelPoint hbq' hc₁ (hgap₁ b b.property (hyI.1.trans hyI.2))
    ⟨hy₁, hy₂⟩
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφb := 𝔬₁.coord_mfderiv_chart b
  have hφq := 𝔬₁.coord_mfderiv_chart q
  -- The sign of the limit is that of the configuration.
  have hε : (hX₀.parametrizedPairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart b) Φ (𝔬₀.orientation p)
        (𝔬₁.orientation b) hpb z * hX₁.trajectorySign (𝔬₁.chart b) (𝔬₁.chart q)
          (𝔬₁.orientation b) (𝔬₁.orientation q) hbq (hX₁.levelPoint c₁ y) : ℝ) =
      (hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q
        (b, z, y) : ℝ) := by
    rw [targetBrokenDegreeOneSign_of_morseIndex_eq_add_one hbq,
      parametrizedPairDegreeOneSign_of_morseIndex_eq_add_one hpb, levelPoint_def,
      trajectorySign_flow hφb hφq h₁ hf₁ ⟨hy₁, hy₂⟩, Int.cast_mul]
  have hw : Tendsto (fun w : M × (ℝ × M) × M ↦ w.2.1)
      (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (hX₀.upperLevelPoint c₀ z.2, z, hX₁.levelPoint c₁ y)) (𝓝 z) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hord := eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedTargetBroken hφp
    hφb hφq h₁ h hf₀ hf₁ hΦ₁ hpb hbq hz ha₂ (𝔬₀.orientation p) (𝔬₁.orientation b)
    (𝔬₁.orientation q) hw (hev.mono fun _ h ↦ h.1) (by rw [ha₂c]; exact hy₀)
  rw [ha₂c, hε] at hord
  filter_upwards [hord, hev] with w hwo ⟨hwS, hwc⟩
  obtain ⟨hGd, hGpos⟩ := hG w.2.1 hwS
  refine ⟨?_, ?_⟩
  · exact continuousWithinAt_levelCrossingTime_uncurry hΦ hc₁ hgap₁ hwS hwc
  · have hSA : hX₀.parametrizedPairSlice hX₁ Φ p q ⊆
        univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q := fun z hz ↦
      ⟨⟨mem_univ _, (mem_parametrizedPairSlice.1 hz).2.1⟩, (mem_parametrizedPairSlice.1 hz).2.2⟩
    filter_upwards [nhdsWithin_mono _ hSA (hwo (G w.2.1) hGd fun hC b hb ↦ hGpos hC b hb)]
      with w' hw'
    constructor
    · rw [hw'.1, mul_sub, sub_pos]
    · rw [hw'.2, mul_sub, sub_pos, neg_mul, neg_mul, neg_lt_neg_iff]

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
