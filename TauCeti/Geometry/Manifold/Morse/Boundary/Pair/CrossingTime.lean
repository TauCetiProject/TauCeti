/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ChainMap
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.OrientingCoordinates
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The orientation near the broken ends of a Morse–Smale pair, read through crossing times

Let `X₀` and `X₁` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a
compact manifold, forming a Morse–Smale pair, with orientation data `𝔬₀` and `𝔬₁`, and `p`, `r`
critical points with `ind p = ind r + 1`. The intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is
one-dimensional, oriented at each point by
`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`, and its compactification, built from
records in `M × M × M` (`TauCeti.IsAdaptedPseudoGradient.pairRecord`), has the records of the
configurations broken at the source and at the target as endpoints. This file turns the sign
criteria of `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Direction` into orders along `S` near
these endpoints, through the times at which the orbits cross the levels of the records.

* **At the source.** Near the record of a configuration `(a, z, y)` broken at the source, the
  middle components `w` of the records lie below the level `c₀` of the record, and their
  `X₀`-orbits cross it at times `σ(w) → -∞`
  (`IsMorseSmalePair.tendsto_of_mem_morseSourceBrokenPairSet`). At such `w`, some positive vector
  of the tangent line of `S` is one along which `ε f₀ ∘ Φ_{σ(w)}` increases, `ε` being the sign of
  the configuration. Since `f₀ ∘ Φ_{σ(w)}` exceeds its value `c₀` at `w` exactly at the points
  crossing the level later than `w` (`Flow.lt_levelCrossingTime_iff`,
  `Flow.levelCrossingTime_lt_iff`), near `w` the function `ε σ` orders `S` as any function
  increasing along the orientation does
  (`IsMorseSmalePair.eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenPairSet`).
* **At the target.** Near the record of a configuration broken at the target, the
  `X₁`-orbits cross the level `c₁` at times `τ(w) → ∞`
  (`IsMorseSmalePair.tendsto_of_mem_morseTargetBrokenPairSet`), and `ε τ` orders `S` near `w` as
  the orientation does
  (`IsMorseSmalePair.eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenPairSet`).

The positive tangent vectors come from vectors of the kernels of the comparison maps converging to
the limiting kernel, of which the orientation is computed in
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SourceBroken` and
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.TargetBroken`, through
`TauCeti.eventually_exists_basis_orientation_eq_and_pos`. The oriented count of the endpoints,
from these orders, is in `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SignedChainMap`.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.IsIncreasingAlongOrientation`: functions `g z`, one for each point `z` of the
  intersection, increasing at `z` along its orientation.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmalePair.tendsto_of_mem_morseSourceBrokenPairSet`,
  `IsMorseSmalePair.tendsto_of_mem_morseTargetBrokenPairSet`: the crossing times tend to `∓∞` at
  the records of broken configurations.
* `IsMorseSmalePair.eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenPairSet`,
  `IsMorseSmalePair.eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenPairSet`: near these
  records, the signed crossing time orders the intersection as its orientation does.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the moduli spaces at their broken ends)
  and §4.1 (continuation maps).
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
  {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}

/-! ### The orientation near the broken configurations, read through crossing times -/

namespace IsMorseSmalePair

section Ends

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
  {c₀ c₁ : ℝ} (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ r < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ < f₁ x)

/-- Functions `g z`, one for each point `z` of the one-dimensional intersection
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, are *increasing along its orientation* given by `𝔬₀` and `𝔬₁`
(`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`) when each `g z` is differentiable
at `z`, with a positive derivative there along every positively oriented vector of the
intersection. The orienting coordinates of `IsMorseSmalePair.exists_isOrientingCoordinates` are
such functions. -/
abbrev IsIncreasingAlongOrientation (g : M → M → ℝ) : Prop :=
  ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
      ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
          (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) z).toLinearMap),
        b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
          (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) z
          (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h
            hf₀ hz) →
        0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame (𝔬₀.chart p) z (b 0))

/-- **Signed orders along the intersection.** Let `z` be a point of the one-dimensional
intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` and `v` a vector of the kernel of the comparison map at
`z`, along which a function `g'` increases and `ε G` increases, `ε = ± 1`. If near `z` the
function `κ` orders the intersection as `G` does, then near `z`, `ε κ` orders it as `g'` does, on
both sides of `z`. -/
private theorem eventually_mul_lt_iff_and_of_mvfderiv_pos {p r : M} {φp : MorseChart E f₀ p}
    {φr : MorseChart E f₁ r}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφr : ∀ y ∈ φr.toChart.source,
      φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
        fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {z : M}
    (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) {G g' κ : M → ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G z) (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z)
    {v : {i // φp.weight i < 0} → ℝ}
    (hv : v ∈ LinearMap.ker (hX₀.pairComparison hX₁ φp φr z).toLinearMap) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hGv : 0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) G z (hX₀.unstableFrame φp z v))
    (hg'v : 0 < mvfderiv 𝓘(ℝ, E) g' z (hX₀.unstableFrame φp z v))
    (hκ : ∀ᶠ w in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      (κ z < κ w ↔ G z < G w) ∧ (κ w < κ z ↔ G w < G z)) :
    ∀ᶠ w in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      ((ε : ℝ) * κ z < ε * κ w ↔ g' z < g' w) ∧ ((ε : ℝ) * κ w < ε * κ z ↔ g' w < g' z) := by
  -- Derivatives of negated functions along negated vectors.
  have hneg (k : M → ℝ) (u : {i // φp.weight i < 0} → ℝ) :
      mvfderiv 𝓘(ℝ, E) (-k) z (hX₀.unstableFrame φp z u) =
        -mvfderiv 𝓘(ℝ, E) k z (hX₀.unstableFrame φp z u) := by
    rw [mvfderiv_neg, neg_apply]
  have hnegv (k : M → ℝ) :
      mvfderiv 𝓘(ℝ, E) k z (hX₀.unstableFrame φp z (-v)) =
        -mvfderiv 𝓘(ℝ, E) k z (hX₀.unstableFrame φp z v) := by
    rw [map_neg, map_neg]
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hGv ⊢
    have E₁ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG hg' hv hGv hg'v
    have E₂ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG.neg hg'.neg
      (neg_mem hv) (by rw [hneg, hnegv, neg_neg]; exact hGv)
      (by rw [hneg, hnegv, neg_neg]; exact hg'v)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.1.trans h₁, h₃.2.trans ?_⟩
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂
  · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_neg_iff] at hGv ⊢
    have E₁ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG.neg hg' hv
      (by rw [hneg]; exact hGv) hg'v
    have E₂ := eventually_lt_iff_lt_of_mvfderiv_pos hφp hφr h hf₀ hk hz hG hg'.neg
      (neg_mem hv) (by rw [hnegv]; exact hGv) (by rw [hneg, hnegv, neg_neg]; exact hg'v)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.2.trans ?_, h₃.1.trans ?_⟩
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₁
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂

include hc₀ hgap₀ in
/-- **Crossing times near a configuration broken at the source.** At the records `w` of points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` tending to the record of a configuration `(a, z, y)` broken at the
source, the middle component `w.2.1` lies below the level `c₀`, its `X₀`-orbit crosses `c₀` at a
time `σ → -∞`, and the crossing point tends to the point `a₁` of the trajectory through `z` on the
level `c₀`. -/
theorem tendsto_of_mem_morseSourceBrokenPairSet {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M}
    (hx : x ∈ hX₀.morseSourceBrokenPairSet hX₁ p r) :
    Tendsto (fun w : M × M × M ↦ Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1)
        (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2)) atBot ∧
      Tendsto (fun w : M × M × M ↦ hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1) w.2.1)
        (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2))
        (𝓝 (hX₀.levelPoint c₀ x.2.1)) ∧
      ∀ᶠ w in 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2),
        w.2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧ f₀ w.2.1 < c₀ := by
  obtain ⟨a, z, y⟩ := x
  obtain ⟨hpa, -, hz, hy⟩ := (hX₀.mem_morseSourceBrokenPairSet hX₁).1 hx
  dsimp only at hpa hz hy ⊢
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  have hpa' : (p : M) ≠ a := fun hpa' ↦ by rw [hpa'] at hpa; omega
  obtain ⟨hz₁, hz₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hz
  have hzI := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ⟨hz₁, hz₂⟩
  have hac : f₀ a < c₀ := hgap₀ a a.property (hzI.1.trans hzI.2)
  obtain ⟨ha₁, ha₁c⟩ := hX₀.mapsTo_levelPoint hpa' hac hc₀ ⟨hz₁, hz₂⟩
  have hya : f₀ y < c₀ := (Flow.le_of_mem_unstableSet_of_antitone hy.1 hcont₀.continuousAt
    (hX₀.antitone_flow y)).trans_lt hac
  set σ := Flow.levelCrossingTime hX₀.flow f₀ c₀
  set l := 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
    (hX₀.levelPoint c₀ z, y, hX₁.lowerLevelPoint c₁ y)
  have hw : Tendsto (fun w : M × M × M ↦ w.2.1) l (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧ f₀ w.2.1 < c₀) ∧
      hX₀.flow (σ w.2.1) w.2.1 = w.1 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₀.tendsto y).comp hw).eventually (gt_mem_nhds hya)]
      with w ⟨x', hx', hw⟩ hwc
    rw [← hw, pairRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₀.upperLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the first component is the point of the `X₀`-orbit on the level `c₀`.
  have hy₀ : Tendsto (fun w : M × M × M ↦ hX₀.flow (σ w.2.1) w.2.1) l (𝓝 (hX₀.levelPoint c₀ z)) :=
    ((continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.2.symm)
  refine ⟨tendsto_neg_atTop_iff.1 (hX₀.tendsto_atTop_of_tendsto_flow_of_mem_stableSet ha₁.2 hy.1
    (by rw [ha₁c]; exact hya) hy₀ ?_), hy₀, hev.mono fun _ h ↦ h.1⟩
  simpa only [Flow.map_neg_apply_map] using hw

include h h₀ hf₀ hind hc₀ hgap₀ in
/-- **The orientation near a configuration broken at the source, read through the crossing time.**
Let `x = (a, z, y)` be a configuration broken at the source. At the records `w` of points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` near its record, the orbit of `w.2.1` crosses the level `c₀` at a time
`σ`, and some positive vector of the kernel of the comparison map at `w.2.1` is one along which
`ε f₀ ∘ Φ_σ` increases, `ε` being the sign of the configuration. -/
private theorem eventually_exists_basis_of_mem_morseSourceBrokenPairSet
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M} (hx : x ∈ hX₀.morseSourceBrokenPairSet hX₁ p r) :
    ∀ᶠ w in 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2),
      ∀ hw : Surjective (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) w.2.1),
        ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) w.2.1).toLinearMap),
          b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
            (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) w.2.1 hw ∧
          0 < (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1))
              w.2.1 (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 (b 0)) := by
  obtain ⟨hσ, hy₀, hev⟩ := tendsto_of_mem_morseSourceBrokenPairSet hc₀ hgap₀ hx
  obtain ⟨a, z, y⟩ := x
  obtain ⟨hpa, har, hz, hy⟩ := (hX₀.mem_morseSourceBrokenPairSet hX₁).1 hx
  dsimp only at hpa har hz hy hσ hy₀ hev ⊢
  have hpa' : (p : M) ≠ a := fun hpa' ↦ by rw [hpa'] at hpa; omega
  obtain ⟨hz₁, hz₂, -⟩ := (hX₀.mem_morseTrajectorySlice).1 hz
  have hzI := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ⟨hz₁, hz₂⟩
  have ha₁ := (hX₀.mapsTo_levelPoint hpa' (hgap₀ a a.property (hzI.1.trans hzI.2)) hc₀
    ⟨hz₁, hz₂⟩).1
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφa := 𝔬₀.coord_mfderiv_chart a
  have hφr := 𝔬₁.coord_mfderiv_chart r
  have hw : Tendsto (fun w : M × M × M ↦ w.2.1)
      (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.levelPoint c₀ z, y, hX₁.lowerLevelPoint c₁ y)) (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hT := tendsto_neg_atBot_atTop.comp hσ
  replace hy₀ : Tendsto (fun w : M × M × M ↦
      hX₀.flow (-(-Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1)) w.2.1)
      (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.levelPoint c₀ z, y, hX₁.lowerLevelPoint c₁ y)) (𝓝 (hX₀.levelPoint c₀ z)) := by
    simpa only [neg_neg] using hy₀
  have hL := surjective_pairComparison_comp_snd_trajectoryComparison hφp hφa hφr h₀ h hf₀ hpa ha₁ hy
  -- The sign of the limit is that of the configuration.
  have hε : (hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart a) (𝔬₀.orientation p) (𝔬₀.orientation a)
        hpa (hX₀.levelPoint c₀ z) * hX₀.pairSign hX₁ (𝔬₀.chart a) (𝔬₁.chart r)
          (𝔬₀.orientation a) (𝔬₁.orientation r) har y : ℤ) =
      hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r (a, z, y) := by
    rw [sourceBrokenPairSign_of_morseIndex_eq hpa har, levelPoint_def,
      trajectorySign_flow hφp hφa h₀ hf₀ ⟨hz₁, hz₂⟩]
  have := eventually_exists_basis_orientation_eq_and_pos
    (tendsto_pairComparison_of_sourceBroken hφp hφa hφr hf₀ ha₁ hy hw
      (hev.mono fun _ h ↦ h.1) hT hy₀) hL
    (finrank_ker_pairComparison_comp_snd_trajectoryComparison hL hpa har)
    (fun w hC ↦ hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r) (𝔬₀.orientation p)
      (𝔬₁.orientation r) (hind.trans (add_comm _ _)) w.2.1 hC)
    (fun w v ↦ ((hX₀.trajectorySign (𝔬₀.chart p) (𝔬₀.chart a) (𝔬₀.orientation p)
      (𝔬₀.orientation a) hpa (hX₀.levelPoint c₀ z) : ℝ) * (hX₀.pairSign hX₁ (𝔬₀.chart a)
        (𝔬₁.chart r) (𝔬₀.orientation a) (𝔬₁.orientation r) har y : ℝ)) *
      mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-(-Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1))) w.2.1
        (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 v))
    fun b₀ v hv ↦
      eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_neg_of_sourceBroken hφp
        hφa hφr h₀ h hf₀ hpa har ha₁ hy (𝔬₀.orientation p) (𝔬₀.orientation a)
        (𝔬₁.orientation r) b₀ hw (hev.mono fun _ h ↦ h.1) hT hy₀ hv
  simpa only [← Int.cast_mul, hε, neg_neg] using this

include hc₁ hgap₁ in
/-- **Crossing times near a configuration broken at the target.** At the records `w` of points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` tending to the record of a configuration `(b, y, z)` broken at the
target, the middle component `w.2.1` lies above the level `c₁`, its `X₁`-orbit crosses `c₁` at a
time `τ → ∞`, and the crossing point tends to the point `a₂` of the trajectory through `z` on the
level `c₁`. -/
theorem tendsto_of_mem_morseTargetBrokenPairSet {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M}
    (hx : x ∈ hX₀.morseTargetBrokenPairSet hX₁ p r) :
    Tendsto (fun w : M × M × M ↦ Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1)
        (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2)) atTop ∧
      Tendsto (fun w : M × M × M ↦ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1) w.2.1)
        (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2))
        (𝓝 (hX₁.levelPoint c₁ x.2.2)) ∧
      ∀ᶠ w in 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2),
        w.2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧ c₁ < f₁ w.2.1 := by
  obtain ⟨b, y, z⟩ := x
  obtain ⟨-, hbr, hy, hz⟩ := (hX₀.mem_morseTargetBrokenPairSet hX₁).1 hx
  dsimp only at hbr hy hz ⊢
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  have hbr' : (b : M) ≠ r := fun hbr' ↦ by rw [hbr'] at hbr; omega
  obtain ⟨hz₁, hz₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hz
  have hzI := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr' ⟨hz₁, hz₂⟩
  have hcb : c₁ < f₁ b := hgap₁ b b.property (hzI.1.trans hzI.2)
  obtain ⟨ha₂, ha₂c⟩ := hX₁.mapsTo_levelPoint hbr' hc₁ hcb ⟨hz₁, hz₂⟩
  have hyb : c₁ < f₁ y := hcb.trans_le (Flow.le_of_mem_stableSet_of_antitone hy.2
    hcont₁.continuousAt (hX₁.antitone_flow y))
  set τ := Flow.levelCrossingTime hX₁.flow f₁ c₁
  set l := 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
    (hX₀.upperLevelPoint c₀ y, y, hX₁.levelPoint c₁ z)
  have hw : Tendsto (fun w : M × M × M ↦ w.2.1) l (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ w in l, (w.2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧ c₁ < f₁ w.2.1) ∧
      hX₁.flow (τ w.2.1) w.2.1 = w.2.2 := by
    filter_upwards [self_mem_nhdsWithin, ((hcont₁.tendsto y).comp hw).eventually (lt_mem_nhds hyb)]
      with w ⟨x', hx', hw⟩ hwc
    rw [← hw, pairRecord_apply] at hwc ⊢
    exact ⟨⟨hx', hwc⟩, by rw [hX₁.lowerLevelPoint_of_lt hwc, levelPoint_def]⟩
  -- Near the record, the third component is the point of the `X₁`-orbit on the level `c₁`.
  have hz₀ : Tendsto (fun w : M × M × M ↦ hX₁.flow (τ w.2.1) w.2.1) l (𝓝 (hX₁.levelPoint c₁ z)) :=
    (((continuous_snd.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds).congr'
      (hev.mono fun _ h ↦ h.2.symm)
  exact ⟨hX₁.tendsto_atTop_of_tendsto_flow_of_mem_stableSet hy.2 ha₂.1 (by rw [ha₂c]; exact hyb)
    hw hz₀, hz₀, hev.mono fun _ h ↦ h.1⟩

include h h₁ hf₀ hf₁ hind hc₁ hgap₁ in
/-- **The orientation near a configuration broken at the target, read through the crossing time.**
Let `x = (b, y, z)` be a configuration broken at the target. At the records `w` of points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` near its record, the `X₁`-orbit of `w.2.1` crosses the level `c₁` at a
time `τ`, and some positive vector of the kernel of the comparison map at `w.2.1` is one along which
`ε f₁ ∘ Ψ_τ` increases, `ε` being the sign of the configuration. -/
private theorem eventually_exists_basis_of_mem_morseTargetBrokenPairSet
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M} (hx : x ∈ hX₀.morseTargetBrokenPairSet hX₁ p r) :
    ∀ᶠ w in 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2),
      ∀ hw : Surjective (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) w.2.1),
        ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) w.2.1).toLinearMap),
          b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
            (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) w.2.1 hw ∧
          0 < (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            mvfderiv 𝓘(ℝ, E) (f₁ ∘ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1))
              w.2.1 (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 (b 0)) := by
  obtain ⟨hT, hz₀, hev⟩ := tendsto_of_mem_morseTargetBrokenPairSet (c₀ := c₀) hc₁ hgap₁ hx
  obtain ⟨b, y, z⟩ := x
  obtain ⟨hpb, hbr, hy, hz⟩ := (hX₀.mem_morseTargetBrokenPairSet hX₁).1 hx
  dsimp only at hpb hbr hy hz hT hz₀ hev ⊢
  have hbr' : (b : M) ≠ r := fun hbr' ↦ by rw [hbr'] at hbr; omega
  obtain ⟨hz₁, hz₂, -⟩ := (hX₁.mem_morseTrajectorySlice).1 hz
  have hzI := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr' ⟨hz₁, hz₂⟩
  have ha₂ := (hX₁.mapsTo_levelPoint hbr' hc₁ (hgap₁ b b.property (hzI.1.trans hzI.2))
    ⟨hz₁, hz₂⟩).1
  have hφp := 𝔬₀.coord_mfderiv_chart p
  have hφb := 𝔬₁.coord_mfderiv_chart b
  have hφr := 𝔬₁.coord_mfderiv_chart r
  have hw : Tendsto (fun w : M × M × M ↦ w.2.1)
      (𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.upperLevelPoint c₀ y, y, hX₁.levelPoint c₁ z)) (𝓝 y) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hL := surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁
    hpb hbr hy ha₂
  -- The sign of the limit is that of the configuration.
  have hε : (hX₀.pairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart b) (𝔬₀.orientation p) (𝔬₁.orientation b)
        hpb y * hX₁.trajectorySign (𝔬₁.chart b) (𝔬₁.chart r) (𝔬₁.orientation b)
          (𝔬₁.orientation r) hbr (hX₁.levelPoint c₁ z) : ℤ) =
      hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r (b, y, z) := by
    rw [targetBrokenPairSign_of_morseIndex_eq hpb hbr, levelPoint_def,
      trajectorySign_flow hφb hφr h₁ hf₁ ⟨hz₁, hz₂⟩]
  have := eventually_exists_basis_orientation_eq_and_pos
    (tendsto_pairComparison_of_targetBroken hφp hφb hφr hf₀ hf₁ hy ha₂ hw
      (hev.mono fun _ h ↦ h.1) hT hz₀) hL (finrank_ker_of_surjective hL (k := 1) (by omega))
    (fun w hC ↦ hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r) (𝔬₀.orientation p)
      (𝔬₁.orientation r) (hind.trans (add_comm _ _)) w.2.1 hC)
    (fun w v ↦ ((hX₀.pairSign hX₁ (𝔬₀.chart p) (𝔬₁.chart b) (𝔬₀.orientation p)
      (𝔬₁.orientation b) hpb y : ℝ) * (hX₁.trajectorySign (𝔬₁.chart b) (𝔬₁.chart r)
        (𝔬₁.orientation b) (𝔬₁.orientation r) hbr (hX₁.levelPoint c₁ z) : ℝ)) *
      mvfderiv 𝓘(ℝ, E) (f₁ ∘ hX₁.flow (Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1)) w.2.1
        (hX₀.unstableFrame (𝔬₀.chart p) w.2.1 v))
    fun e₀ v hv ↦
      eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_of_targetBroken hφp hφb
        hφr h₁ h hf₀ hf₁ hpb hbr hy ha₂ (𝔬₀.orientation p) (𝔬₁.orientation b)
        (𝔬₁.orientation r) e₀ hw (hev.mono fun _ h ↦ h.1) hT hz₀ hv
  simpa only [← Int.cast_mul, hε] using this

/-- **The crossing time orders the intersection near a point.** Let `g` be increasing along the
orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, `z` a point of `S`, and `σ` the time at which the
orbits of a pseudo-gradient `Y` adapted to `f` cross a level `c`. If near `z` in `S` these orbits
cross `c` with `f` strictly decreasing along them, and `ε f ∘ Ψ_{σ z}` increases along a positive
vector of the tangent line of `S` at `z`, `ε = ± 1`, then near `z` the function `ε σ` orders `S`
as `g z` does. -/
private theorem eventually_mul_levelCrossingTime_lt_iff {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation hf₀ 𝔬₀ 𝔬₁ hind g)
    {z : M} (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) {f : M → ℝ}
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY : IsAdaptedPseudoGradient f Y) {c : ℝ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1)
    (hex : ∀ᶠ y in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      StrictAnti (fun t ↦ f (hY.flow t y)) ∧ ∃ t, f (hY.flow t y) = c)
    (hb : ∃ b : Basis (Fin 1) ℝ (LinearMap.ker
        (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) z).toLinearMap),
      b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
          (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) z
          (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h
            hf₀ hz) ∧
        0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) (f ∘ hY.flow (Flow.levelCrossingTime hY.flow f c z)) z
          (hX₀.unstableFrame (𝔬₀.chart p) z (b 0))) :
    ∀ᶠ w' in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] z,
      ((ε : ℝ) * Flow.levelCrossingTime hY.flow f c z <
          ε * Flow.levelCrossingTime hY.flow f c w' ↔ g z z < g z w') ∧
        ((ε : ℝ) * Flow.levelCrossingTime hY.flow f c w' <
          ε * Flow.levelCrossingTime hY.flow f c z ↔ g z w' < g z z) := by
  obtain ⟨b, hb, hpos⟩ := hb
  obtain ⟨hgd, hgpos⟩ := hg z hz
  have hGz : (f ∘ hY.flow (Flow.levelCrossingTime hY.flow f c z)) z = c :=
    Flow.apply_flow_levelCrossingTime (hex.self_of_nhdsWithin hz).2
  refine eventually_mul_lt_iff_and_of_mvfderiv_pos (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart r) h hf₀ (hind.trans (add_comm _ _)) hz
    (hY.mdifferentiable.mdifferentiableAt.comp _
      ((hY.contMDiff_flow_apply _).mdifferentiableAt (by simp))) hgd (b 0).property hε hpos
    (hgpos b hb) ?_
  -- `f ∘ Ψ_{σ z}` exceeds its value `c` at `z` exactly at the points crossing `c` later than `z`.
  filter_upwards [hex] with w' ⟨hanti', hcross'⟩
  rw [hGz, Function.comp_apply]
  exact ⟨Flow.lt_levelCrossingTime_iff hanti' hcross', Flow.levelCrossingTime_lt_iff hanti' hcross'⟩

include h h₀ hf₀ hind hc₀ hgap₀ in
/-- **Near a configuration broken at the source, the crossing time orders the arcs.** Let
`g z` be functions increasing along the orientation of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at each of its
points `z`. At the records `w` near the record of a configuration broken at the source, of sign `ε`,
the function `ε σ`, `σ` the time at which the `X₀`-orbit crosses the level `c₀`, orders the
intersection near `w.2.1` as `g w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenPairSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation hf₀ 𝔬₀ 𝔬₁ hind g)
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M} (hx : x ∈ hX₀.morseSourceBrokenPairSet hX₁ p r) :
    ∀ᶠ w in 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2),
      ∀ᶠ w' in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] w.2.1,
        ((hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1 <
            hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x * Flow.levelCrossingTime hX₀.flow f₀ c₀ w' ↔
          g w.2.1 w.2.1 < g w.2.1 w') ∧
        ((hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ w' <
            hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x * Flow.levelCrossingTime hX₀.flow f₀ c₀ w.2.1 ↔
          g w.2.1 w' < g w.2.1 w.2.1) := by
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  filter_upwards [eventually_exists_basis_of_mem_morseSourceBrokenPairSet h h₀ hf₀ 𝔬₀ 𝔬₁ hind hc₀
    hgap₀ hx, (tendsto_of_mem_morseSourceBrokenPairSet hc₀ hgap₀ hx).2.2] with w hA ⟨hwS, hwc⟩
  refine eventually_mul_levelCrossingTime_lt_iff h hf₀ 𝔬₀ 𝔬₁ hind hg hwS hX₀
    (h.sourceBrokenPairSign_eq_one_or_eq_neg_one h₀ hf₀ hx) ?_
    (hA (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h hf₀
      hwS))
  -- Along the orbits below the level `c₀` in `W^u_{X₀}(p)`, `f₀` decreases and crosses `c₀`.
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hcont₀.tendsto w.2.1).eventually (gt_mem_nhds hwc))] with y hyS hyc
  obtain ⟨a, hpa, hya⟩ := hX₀.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hyS.1
    (ne_of_apply_ne f₀ (hyc.trans hc₀).ne)
  exact ⟨hX₀.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpa hya,
    hX₀.exists_flow_eq_of_mem_unstableSet hyS.1 hc₀ hyc⟩

include h h₁ hf₀ hf₁ hind hc₁ hgap₁ in
/-- **Near a configuration broken at the target, the crossing time orders the arcs.** Let `g z` be
functions increasing along the orientation of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at each of its points
`z`. At the records `w` near the record of a configuration broken at the target, of sign `ε`, the
function `ε τ`, `τ` the time at which the `X₁`-orbit crosses the level `c₁`, orders the
intersection near `w.2.1` as `g w.2.1` does. -/
theorem eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenPairSet {g : M → M → ℝ}
    (hg : h.IsIncreasingAlongOrientation hf₀ 𝔬₀ 𝔬₁ hind g)
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M} (hx : x ∈ hX₀.morseTargetBrokenPairSet hX₁ p r) :
    ∀ᶠ w in 𝓝[hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)]
        (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2),
      ∀ᶠ w' in 𝓝[hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r] w.2.1,
        ((hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1 <
            hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x * Flow.levelCrossingTime hX₁.flow f₁ c₁ w' ↔
          g w.2.1 w.2.1 < g w.2.1 w') ∧
        ((hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ w' <
            hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x * Flow.levelCrossingTime hX₁.flow f₁ c₁ w.2.1 ↔
          g w.2.1 w' < g w.2.1 w.2.1) := by
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  filter_upwards [eventually_exists_basis_of_mem_morseTargetBrokenPairSet h h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hind
    hc₁ hgap₁ hx, (tendsto_of_mem_morseTargetBrokenPairSet (c₀ := c₀) hc₁ hgap₁ hx).2.2]
    with w hA ⟨hwS, hwc⟩
  refine eventually_mul_levelCrossingTime_lt_iff h hf₀ 𝔬₀ 𝔬₁ hind hg hwS hX₁
    (h.targetBrokenPairSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hx) ?_
    (hA (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h hf₀
      hwS))
  -- Along the orbits above the level `c₁` in `W^s_{X₁}(r)`, `f₁` decreases and crosses `c₁`.
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hcont₁.tendsto w.2.1).eventually (lt_mem_nhds hwc))] with y hyS hyc
  obtain ⟨b, hbr, hyb⟩ := hX₁.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet hyS.2
    (ne_of_apply_ne f₁ (hc₁.trans hyc).ne')
  exact ⟨hX₁.strictAnti_flow_of_mem_unstableSet_inter_stableSet hbr hyb,
    hX₁.exists_flow_eq_of_mem_stableSet hyS.2 hc₁ hyc⟩

end Ends

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
