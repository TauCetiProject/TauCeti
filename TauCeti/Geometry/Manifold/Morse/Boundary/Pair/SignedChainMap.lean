/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.CrossingTime
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate

/-!
# The integral pair map is a chain map

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them forming a Morse–Smale pair
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`), and orientation data `𝔬₀`, `𝔬₁` orienting
their unstable manifolds. The signed pair map `Φ = TauCeti.IsAdaptedPseudoGradient.signedPairMap`
counts the rigid points of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` with signs; for the pair transported by the
transition diffeomorphism of a continuation it is the integral continuation map. By
`IsMorseSmalePair.signedMorseBoundary_comp_signedPairMap_eq_iff` it commutes with the integral
Morse boundaries exactly when, between any critical points `p` of `f₀` and `r` of `f₁`, the
configurations broken at the source and at the target have the same signed counts. This file
proves that they do
(`IsMorseSmalePair.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign`),
so the signed pair map is a chain map over every ring
(`IsMorseSmalePair.signedMorseBoundary_comp_signedPairMap`). This is the integral refinement of
`IsMorseSmalePair.signedMorseBoundary_comp_signedPairMap_zmod_two`.

For `ind p = ind r + 1`, the broken configurations are the endpoints of the compactified
one-dimensional intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, built from records in `M × M × M`
in `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ChainMap`. The orientation of `S` by `𝔬₀` and
`𝔬₁` (`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`) is given by local
coordinates (`IsMorseSmalePair.exists_isOrientingCoordinates`), and the oriented count of the
endpoints of a compact space oriented by coordinates
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`) gives
the identity, once a coordinate is found at each endpoint, compatible with those of `S`, with a
local maximum or minimum there according to the sign of the configuration.

**The coordinate at an endpoint.** Near a configuration broken at the source, through a trajectory
of `X₀` from `p` to `a` and a point `y` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, the points `w` of `S` have
`X₀`-orbits crossing the level `c₀` of the record at times `σ(w) → -∞`. By
`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.CrossingTime`, near `w` the function `ε σ`, `ε`
being the sign of the configuration, orders `S` as its orientation does. The
coordinate is then `ε exp σ`, set to `0` at the endpoint, which has a local minimum there when
`ε = 1` and a local maximum when `ε = -1`. Near a configuration broken at the target the crossing
times `τ` of the level `c₁` along the orbits of `X₁` tend to `+∞`, and the coordinate is
`-ε exp (-τ)`, with a local maximum when `ε = 1`. So the outgoing endpoints are the configurations
broken at the source of sign `-1` and at the target of sign `1`, the incoming ones the others, and
their equal numbers give the equality of the signed counts.

The endpoint coordinates are built by `TauCeti.exists_orientingCoordinate_of_tendsto_atBot` and
assembled with the coordinates of `S`, pulled back to the records, by the general constructions of
`TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmalePair`:

* `finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign`: the configurations broken
  at the target and at the source have the same signed counts.
* `signedMorseBoundary_comp_signedPairMap`: the integral pair map is a chain map, over every ring.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the signed count of the ends of the
  one-dimensional moduli spaces) and §4.1 (the continuation map over `ℤ` is a chain map).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 6 (invariance of Morse homology by continuation).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the boundary points of a compact oriented one-manifold have signs adding up to zero).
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

namespace IsMorseSmalePair

/-! ### The compactified intersection oriented by coordinates -/

section Ends

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  {p : criticalPoints 𝓘(ℝ, E) f₀} {r : criticalPoints 𝓘(ℝ, E) f₁}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
  {c₀ c₁ : ℝ} (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ r < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ r < f₁ x → c₁ < f₁ x)

variable (hX₀ hX₁) in
/-- The compactified one-dimensional intersection: the closure of the records
(`TauCeti.IsAdaptedPseudoGradient.pairRecord`) of the points of `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`. -/
private noncomputable abbrev pairRecordClosure (p r : M) (c₀ c₁ : ℝ) : Set (M × M × M) :=
  closure (hX₀.pairRecord hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r))

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The records in the compactified intersection.** In the closure of the records of the points
of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, the records whose middle component lies in `S` form an open set,
on which a record is the record of its middle component. The other records are those of broken
configurations, and near every record the other records have their middle component in `S`. -/
private theorem pairRecords_facts :
    IsOpen {w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ |
      (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r} ∧
    (∀ w : pairRecordClosure hX₀ hX₁ p r c₀ c₁,
      (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r →
        (w : M × M × M) = hX₀.pairRecord hX₁ c₀ c₁ (w : M × M × M).2.1) ∧
    (∀ w : pairRecordClosure hX₀ hX₁ p r c₀ c₁,
      (w : M × M × M) ∈ hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪
          hX₀.targetBrokenRecords hX₁ p r c₀ c₁ ↔
        (w : M × M × M).2.1 ∉ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) ∧
    ∀ q : pairRecordClosure hX₀ hX₁ p r c₀ c₁,
      ∀ᶠ w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ in 𝓝[≠] q,
        (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r := by
  set S := hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r
  set P := hX₀.pairRecord hX₁ c₀ c₁ '' S
  have hcl := h.closure_pairRecords_subset h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
  -- Records of broken configurations do not have their middle component in `S`.
  have hB : ∀ w : closure P, (w : M × M × M) ∈ hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪
      hX₀.targetBrokenRecords hX₁ p r c₀ c₁ ↔ (w : M × M × M).2.1 ∉ S := by
    intro w
    refine ⟨fun hw hwS ↦ ?_, fun hw ↦ ?_⟩
    · rcases hw with hw | hw
      · rw [hX₀.sourceBrokenRecords_eq_image hX₁ hc₀ hgap₀] at hw
        obtain ⟨x, hx, hxw⟩ := hw
        obtain ⟨hpa, -, -, hy⟩ := (hX₀.mem_morseSourceBrokenPairSet hX₁).1 hx
        exact (Flow.disjoint_unstableSet (x := (p : M)) (y := x.1)
          (fun hpa' ↦ by rw [hpa'] at hpa; omega)).notMem_of_mem_left hwS.1 (hxw ▸ hy.1)
      · rw [hX₀.targetBrokenRecords_eq_image hX₁ hc₁ hgap₁] at hw
        obtain ⟨x, hx, hxw⟩ := hw
        obtain ⟨-, hbr, hy, -⟩ := (hX₀.mem_morseTargetBrokenPairSet hX₁).1 hx
        exact (Flow.disjoint_stableSet (x := (x.1 : M)) (y := r)
          (fun hbr' ↦ by rw [hbr'] at hbr; omega)).notMem_of_mem_left (hxw ▸ hy.2) hwS.2
    · rcases hcl w.property with ⟨x, hx, hxw⟩ | hw'
      · exact absurd (by rw [← hxw, pairRecord_apply]; exact hx) hw
      · exact hw'
  have hfin : ((↑) ⁻¹' (hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪
      hX₀.targetBrokenRecords hX₁ p r c₀ c₁) : Set (closure P)).Finite :=
    (h.finite_brokenRecords h₀ h₁ hf₀ hf₁ hc₀ hgap₀ hc₁ hgap₁).preimage
      Subtype.val_injective.injOn
  refine ⟨?_, fun w hw ↦ ?_, hB, fun q ↦ ?_⟩
  · have : {w : closure P | (w : M × M × M).2.1 ∈ S} = ((↑) ⁻¹' (hX₀.sourceBrokenRecords hX₁ p r c₀
        c₁ ∪ hX₀.targetBrokenRecords hX₁ p r c₀ c₁))ᶜ := by
      ext w
      exact ((not_congr (hB w)).trans not_not).symm
    rw [this]
    exact hfin.isClosed.isOpen_compl
  · rcases hcl w.property with ⟨x, -, hxw⟩ | hw'
    · rw [← hxw]
      simp only [pairRecord_apply]
    · exact absurd hw ((hB w).1 hw')
  · -- The other endpoints are finitely many, so they avoid a neighbourhood of `q`.
    have hBq := (hfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun hq ↦ hq.2 rfl
    filter_upwards [nhdsWithin_le_nhds hBq, self_mem_nhdsWithin] with w hw hwq
    by_contra hwS
    exact hw ⟨(hB w).2 hwS, hwq⟩

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **A coordinate at a configuration broken at the source.** Let `g z` be functions increasing
along the orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at each point `z` of `S`, and pulled back
to the records near the points of `S`. The record of a configuration broken at the source, of sign
`ε`, has a coordinate `ψ`, continuous and injective near it, ordering the records near every other
nearby record `z` as `g z.2.1` does, with a local minimum there if `ε = 1` and a local maximum if
`ε = -1`. -/
private theorem exists_coordinate_of_mem_morseSourceBrokenPairSet {g : M → M → ℝ}
    (hg : ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
        ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) z).toLinearMap),
          b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
            (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) z
            (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h
              hf₀ hz) →
          0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame (𝔬₀.chart p) z (b 0)))
    {Uref : pairRecordClosure hX₀ hX₁ p r c₀ c₁ →
      Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁)}
    (hUref : ∀ z ∈ {w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ |
        (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r},
      IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ {w | (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩
        hX₁.flow.stableSet r} ∧
      ContinuousOn (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        g (z : M × M × M).2.1 (w : M × M × M).2.1) (Uref z) ∧
      InjOn (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        g (z : M × M × M).2.1 (w : M × M × M).2.1) (Uref z))
    {x : criticalPoints 𝓘(ℝ, E) f₀ × M × M} (hx : x ∈ hX₀.morseSourceBrokenPairSet hX₁ p r) :
    ∃ (hq : (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2) ∈
        pairRecordClosure hX₀ hX₁ p r c₀ c₁)
      (V : Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁))
      (ψ : pairRecordClosure hX₀ hX₁ p r c₀ c₁ → ℝ), IsOpen V ∧ ⟨_, hq⟩ ∈ V ∧ ContinuousOn ψ V ∧
      InjOn ψ V ∧
      (∀ z ∈ V, z ≠ ⟨_, hq⟩ →
        (z : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ g (z : M × M × M).2.1 (z : M × M × M).2.1 <
          g (z : M × M × M).2.1 (w : M × M × M).2.1)) ∧
      (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x = 1 → IsLocalMin ψ ⟨_, hq⟩) ∧
      (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x = -1 → IsLocalMax ψ ⟨_, hq⟩) := by
  have hRs := hX₀.sourceBrokenRecords_eq_image hX₁ (p := p) (r := r) (c₁ := c₁) hc₀ hgap₀
  obtain ⟨hq, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_sourceBrokenRecords h₀ h₁
    hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ (hRs ▸ mem_image_of_mem _ hx)
  obtain ⟨hP'o, hrec, hB, hsep⟩ := pairRecords_facts h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
  set q : closure _ := ⟨_, hq⟩
  have hval : Tendsto (↑) (𝓝[≠] q) (𝓝[hX₀.pairRecord hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)] (q : M × M × M)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtypeVal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, (hsep q).mono fun w hw ↦ (hrec w hw) ▸ mem_image_of_mem _ hw⟩
  have hπc : Continuous fun w : closure (hX₀.pairRecord hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)) ↦ (w : M × M × M).2.1 :=
    (continuous_fst.comp continuous_snd).comp continuous_subtypeVal
  have hA := tendsto_of_mem_morseSourceBrokenPairSet (c₁ := c₁) hc₀ hgap₀ hx
  have hσ := hX₀.continuousOn_levelCrossingTime_unstableSet hc₀ hgap₀
  have hε := h.sourceBrokenPairSign_eq_one_or_eq_neg_one h₀ hf₀ hx (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
  -- Near the endpoint, the crossing time is continuous and orders the records like `g`.
  have hnear : ∀ᶠ w in 𝓝 q, w ≠ q →
      (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
      ContinuousAt (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        Flow.levelCrossingTime hX₀.flow f₀ c₀ (w : M × M × M).2.1) w ∧
      ∀ᶠ w' : pairRecordClosure hX₀ hX₁ p r c₀ c₁ in 𝓝 w,
        ((hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ (w : M × M × M).2.1 <
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ (w' : M × M × M).2.1 ↔
          g (w : M × M × M).2.1 (w : M × M × M).2.1 <
            g (w : M × M × M).2.1 (w' : M × M × M).2.1) ∧
        ((hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ (w' : M × M × M).2.1 <
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x *
            Flow.levelCrossingTime hX₀.flow f₀ c₀ (w : M × M × M).2.1 ↔
          g (w : M × M × M).2.1 (w' : M × M × M).2.1 <
            g (w : M × M × M).2.1 (w : M × M × M).2.1) := by
    filter_upwards [eventually_nhdsWithin_iff.1 ((hsep q).and (((hval.eventually hA.2.2).and
      (hval.eventually (eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenPairSet h h₀ hf₀
        𝔬₀ 𝔬₁ hind hc₀ hgap₀ hg hx)))))] with w hw hwq
    obtain ⟨hwP, ⟨-, hwc⟩, hwB⟩ := hw hwq
    refine ⟨hwP, ?_,
      (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, hP'o.mem_nhds hwP⟩).eventually hwB⟩
    -- The crossing time is continuous on the points of `W^u_{X₀}(p)` below `f₀ p`.
    have hlt : f₀ (w : M × M × M).2.1 < f₀ p := hwc.trans hc₀
    refine (hσ _ ⟨hwP.1, hlt⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, ?_⟩)
    filter_upwards [hP'o.mem_nhds hwP, hπc.continuousAt.eventually
      ((hX₀.mdifferentiable.continuous.tendsto _).eventually (gt_mem_nhds hlt))] with w' h₁ h₂
    exact ⟨h₁.1, h₂⟩
  obtain ⟨V, ψ, hVo, hqV, hψc, hψi, hψ, hmin, hmax⟩ :=
    exists_orientingCoordinate_of_tendsto_atBot hP'o
    ((hB q).1 (.inl (hRs ▸ mem_image_of_mem _ hx))) hUref hN hδ e he
    (by rcases hε with h' | h' <;> simp [h']) (.inl rfl) hnear
    ((hA.1.comp hval).congr fun w ↦ (one_mul _).symm)
  exact ⟨hq, V, ψ, hVo, hqV, hψc, hψi, hψ, fun h' ↦ hmin (by simp [h']),
    fun h' ↦ hmax (by simp [h'])⟩

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **A coordinate at a configuration broken at the target.** Let `g z` be functions increasing
along the orientation of `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` at each point `z` of `S`, and pulled back
to the records near the points of `S`. The record of a configuration broken at the target, of sign
`ε`, has a coordinate `ψ`, continuous and injective near it, ordering the records near every other
nearby record `z` as `g z.2.1` does, with a local maximum there if `ε = 1` and a local minimum if
`ε = -1`. -/
private theorem exists_coordinate_of_mem_morseTargetBrokenPairSet {g : M → M → ℝ}
    (hg : ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
        ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) z).toLinearMap),
          b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
            (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) z
            (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h
              hf₀ hz) →
          0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame (𝔬₀.chart p) z (b 0)))
    {Uref : pairRecordClosure hX₀ hX₁ p r c₀ c₁ →
      Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁)}
    (hUref : ∀ z ∈ {w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ |
        (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r},
      IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ {w | (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩
        hX₁.flow.stableSet r} ∧
      ContinuousOn (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        g (z : M × M × M).2.1 (w : M × M × M).2.1) (Uref z) ∧
      InjOn (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        g (z : M × M × M).2.1 (w : M × M × M).2.1) (Uref z))
    {x : criticalPoints 𝓘(ℝ, E) f₁ × M × M} (hx : x ∈ hX₀.morseTargetBrokenPairSet hX₁ p r) :
    ∃ (hq : (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2) ∈
        pairRecordClosure hX₀ hX₁ p r c₀ c₁)
      (V : Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁))
      (ψ : pairRecordClosure hX₀ hX₁ p r c₀ c₁ → ℝ), IsOpen V ∧ ⟨_, hq⟩ ∈ V ∧ ContinuousOn ψ V ∧
      InjOn ψ V ∧
      (∀ z ∈ V, z ≠ ⟨_, hq⟩ →
        (z : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ g (z : M × M × M).2.1 (z : M × M × M).2.1 <
          g (z : M × M × M).2.1 (w : M × M × M).2.1)) ∧
      (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x = 1 → IsLocalMax ψ ⟨_, hq⟩) ∧
      (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x = -1 → IsLocalMin ψ ⟨_, hq⟩) := by
  have hRt := hX₀.targetBrokenRecords_eq_image hX₁ (p := p) (r := r) (c₀ := c₀) hc₁ hgap₁
  obtain ⟨hq, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_targetBrokenRecords h₀ h₁
    hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ (hRt ▸ mem_image_of_mem _ hx)
  obtain ⟨hP'o, hrec, hB, hsep⟩ := pairRecords_facts h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
  set q : closure _ := ⟨_, hq⟩
  have hval : Tendsto (↑) (𝓝[≠] q) (𝓝[hX₀.pairRecord hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)] (q : M × M × M)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtypeVal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, (hsep q).mono fun w hw ↦ (hrec w hw) ▸ mem_image_of_mem _ hw⟩
  have hπc : Continuous fun w : closure (hX₀.pairRecord hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r)) ↦ (w : M × M × M).2.1 :=
    (continuous_fst.comp continuous_snd).comp continuous_subtypeVal
  have hA := tendsto_of_mem_morseTargetBrokenPairSet (c₀ := c₀) hc₁ hgap₁ hx
  have hτ := hX₁.continuousOn_levelCrossingTime_stableSet hc₁ hgap₁
  have hε := h.targetBrokenPairSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hx (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
  -- Near the endpoint, the crossing time is continuous and orders the records like `g`.
  have hnear : ∀ᶠ w in 𝓝 q, w ≠ q →
      (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
      ContinuousAt (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        Flow.levelCrossingTime hX₁.flow f₁ c₁ (w : M × M × M).2.1) w ∧
      ∀ᶠ w' : pairRecordClosure hX₀ hX₁ p r c₀ c₁ in 𝓝 w,
        ((hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ (w : M × M × M).2.1 <
          hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ (w' : M × M × M).2.1 ↔
          g (w : M × M × M).2.1 (w : M × M × M).2.1 <
            g (w : M × M × M).2.1 (w' : M × M × M).2.1) ∧
        ((hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x : ℝ) *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ (w' : M × M × M).2.1 <
          hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x *
            Flow.levelCrossingTime hX₁.flow f₁ c₁ (w : M × M × M).2.1 ↔
          g (w : M × M × M).2.1 (w' : M × M × M).2.1 <
            g (w : M × M × M).2.1 (w : M × M × M).2.1) := by
    filter_upwards [eventually_nhdsWithin_iff.1 ((hsep q).and (((hval.eventually hA.2.2).and
      (hval.eventually (eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenPairSet h h₁ hf₀
        hf₁ 𝔬₀ 𝔬₁ hind hc₁ hgap₁ hg hx)))))] with w hw hwq
    obtain ⟨hwP, ⟨-, hwc⟩, hwB⟩ := hw hwq
    refine ⟨hwP, ?_,
      (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, hP'o.mem_nhds hwP⟩).eventually hwB⟩
    -- The crossing time is continuous on the points of `W^s_{X₁}(r)` above `f₁ r`.
    have hlt : f₁ r < f₁ (w : M × M × M).2.1 := hc₁.trans hwc
    refine (hτ _ ⟨hwP.2, hlt⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, ?_⟩)
    filter_upwards [hP'o.mem_nhds hwP, hπc.continuousAt.eventually
      ((hX₁.mdifferentiable.continuous.tendsto _).eventually (lt_mem_nhds hlt))] with w' h₁ h₂
    exact ⟨h₁.2, h₂⟩
  obtain ⟨V, ψ, hVo, hqV, hψc, hψi, hψ, hmin, hmax⟩ :=
    exists_orientingCoordinate_of_tendsto_atBot hP'o
    ((hB q).1 (.inr (hRt ▸ mem_image_of_mem _ hx))) hUref hN hδ e he
    (by rcases hε with h' | h' <;> simp [h']) (.inr rfl) hnear
    ((tendsto_neg_atTop_atBot.comp (hA.1.comp hval)).congr fun w ↦ (neg_one_mul _).symm)
  exact ⟨hq, V, ψ, hVo, hqV, hψc, hψi, hψ, fun h' ↦ hmax (by simp [h']),
    fun h' ↦ hmin (by simp [h'])⟩

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **Coordinates at the endpoints of the compactified intersection.** Under the hypotheses of
`exists_coordinate_of_mem_morseSourceBrokenPairSet`, every record `x` whose middle component is
not in `W^u_{X₀}(p) ∩ W^s_{X₁}(r)` has such a coordinate, with a local minimum or maximum at `x`
according to the sign of the broken configuration it records. -/
private theorem exists_coordinate_of_notMem {g : M → M → ℝ}
    (hg : ∀ z (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
        ∀ b : Basis (Fin 1) ℝ (LinearMap.ker
            (hX₀.pairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart r) z).toLinearMap),
          b.orientation = hX₀.pairIntersectionOrientation hX₁ (𝔬₀.chart p) (𝔬₁.chart r)
            (𝔬₀.orientation p) (𝔬₁.orientation r) (hind.trans (add_comm _ _)) z
            (surjective_pairComparison (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart r) h
              hf₀ hz) →
          0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX₀.unstableFrame (𝔬₀.chart p) z (b 0)))
    {Uref : pairRecordClosure hX₀ hX₁ p r c₀ c₁ →
      Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁)}
    (hUref : ∀ z ∈ {w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ |
        (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r},
      IsOpen (Uref z) ∧ z ∈ Uref z ∧ Uref z ⊆ {w | (w : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩
        hX₁.flow.stableSet r} ∧
      ContinuousOn (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        g (z : M × M × M).2.1 (w : M × M × M).2.1) (Uref z) ∧
      InjOn (fun w : pairRecordClosure hX₀ hX₁ p r c₀ c₁ ↦
        g (z : M × M × M).2.1 (w : M × M × M).2.1) (Uref z))
    (x : pairRecordClosure hX₀ hX₁ p r c₀ c₁)
    (hx : (x : M × M × M).2.1 ∉ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) :
    ∃ (V : Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁))
      (ψ : pairRecordClosure hX₀ hX₁ p r c₀ c₁ → ℝ), IsOpen V ∧ x ∈ V ∧ ContinuousOn ψ V ∧
      InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x → (z : M × M × M).2.1 ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ g (z : M × M × M).2.1 (z : M × M × M).2.1 <
          g (z : M × M × M).2.1 (w : M × M × M).2.1)) ∧
      (∀ c ∈ hX₀.morseSourceBrokenPairSet hX₁ p r,
        (x : M × M × M) = (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ c.2.2) →
        (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1 → IsLocalMin ψ x) ∧
          (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1 → IsLocalMax ψ x)) ∧
      (∀ c ∈ hX₀.morseTargetBrokenPairSet hX₁ p r,
        (x : M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.levelPoint c₁ c.2.2) →
        (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1 → IsLocalMax ψ x) ∧
          (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1 → IsLocalMin ψ x)) := by
  have hRs := hX₀.sourceBrokenRecords_eq_image hX₁ (p := p) (r := r) (c₁ := c₁) hc₀ hgap₀
  have hRt := hX₀.targetBrokenRecords_eq_image hX₁ (p := p) (r := r) (c₀ := c₀) hc₁ hgap₁
  have hdisj := hX₀.disjoint_sourceBrokenRecords_targetBrokenRecords hX₁ p r c₀ c₁
  rcases ((pairRecords_facts h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁).2.2.1 x).2 hx with hxs | hxt
  · obtain ⟨c, hc, hcx⟩ := hRs ▸ hxs
    obtain ⟨hq, V, ψ, hVo, hqV, hψc, hψi, hψ, hmin, hmax⟩ :=
      exists_coordinate_of_mem_morseSourceBrokenPairSet h h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁
        hgap₁ hg hUref hc
    obtain rfl : x = ⟨_, hq⟩ := Subtype.ext hcx.symm
    refine ⟨V, ψ, hVo, hqV, hψc, hψi, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_⟩
    · obtain rfl : c' = c := hX₀.injOn_sourceBrokenRecords hX₁ hc₀ hgap₀ hc' hc hc'x.symm
      exact ⟨hmin, hmax⟩
    · exact absurd hc'x (hdisj.ne_of_mem (hRs ▸ mem_image_of_mem _ hc)
        (hRt ▸ mem_image_of_mem _ hc'))
  · obtain ⟨c, hc, hcx⟩ := hRt ▸ hxt
    obtain ⟨hq, V, ψ, hVo, hqV, hψc, hψi, hψ, hmax, hmin⟩ :=
      exists_coordinate_of_mem_morseTargetBrokenPairSet h h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁
        hgap₁ hg hUref hc
    obtain rfl : x = ⟨_, hq⟩ := Subtype.ext hcx.symm
    refine ⟨V, ψ, hVo, hqV, hψc, hψi, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_⟩
    · exact absurd hc'x.symm (hdisj.ne_of_mem (hRs ▸ mem_image_of_mem _ hc')
        (hRt ▸ mem_image_of_mem _ hc))
    · obtain rfl : c' = c := hX₀.injOn_targetBrokenRecords hX₁ hc₁ hgap₁ hc' hc hc'x.symm
      exact ⟨hmax, hmin⟩

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The compactified intersection is oriented.** The closure of the records of the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is oriented by coordinates (`TauCeti.IsOrientingCoordinates`)
extending the orientation of the intersection given by `𝔬₀` and `𝔬₁`. At the record of a
configuration broken at the source, the coordinate has a local minimum when the sign of the
configuration is `1` and a local maximum when it is `-1`; at the record of a configuration broken
at the target, the other way round. -/
private theorem exists_isOrientingCoordinates_pairRecordClosure :
    ∃ (U : pairRecordClosure hX₀ hX₁ p r c₀ c₁ → Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁))
      (φ : pairRecordClosure hX₀ hX₁ p r c₀ c₁ → pairRecordClosure hX₀ hX₁ p r c₀ c₁ → ℝ),
      IsOrientingCoordinates U φ ∧ ∀ x : pairRecordClosure hX₀ hX₁ p r c₀ c₁,
        (x : M × M × M).2.1 ∉ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r →
      (∀ c ∈ hX₀.morseSourceBrokenPairSet hX₁ p r,
        (x : M × M × M) = (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ c.2.2) →
        (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1 → IsLocalMin (φ x) x) ∧
          (hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1 → IsLocalMax (φ x) x)) ∧
      (∀ c ∈ hX₀.morseTargetBrokenPairSet hX₁ p r,
        (x : M × M × M) = (hX₀.upperLevelPoint c₀ c.2.1, c.2.1, hX₁.levelPoint c₁ c.2.2) →
        (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1 → IsLocalMax (φ x) x) ∧
          (hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1 → IsLocalMin (φ x) x)) := by
  obtain ⟨hP'o, hrec, -, -⟩ := pairRecords_facts h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
  -- The orienting coordinates of the intersection, extended by `0` off it.
  obtain ⟨US, g, hg, hgp⟩ := exists_isOrientingCoordinates (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart r) h hf₀ (𝔬₀.orientation p) (𝔬₁.orientation r)
    (hind.trans (add_comm _ _))
  classical
  set G : M → M → ℝ := fun z ↦
    if hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r then g ⟨z, hz⟩ else fun _ ↦ 0
    with hG_def
  have hG (z : M) (hz : z ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) : G z = g ⟨z, hz⟩ := by
    rw [hG_def]
    dsimp only
    split_ifs
    rfl
  have hgG : IsOrientingCoordinates US fun x z ↦ G x z := by
    convert hg using 3 with x z
    rw [hG x x.property]
  -- Read on the records, and completed by the coordinates at the endpoints.
  obtain ⟨Uref, hUref, hcoh⟩ := exists_pullback_orientingCoordinates
    (Y := pairRecordClosure hX₀ hX₁ p r c₀ c₁) (π := fun w ↦ (w : M × M × M).2.1) hgG
    (fun x z hz ↦ by rw [hG x x.property]; exact (hgp x z hz).1.continuousAt)
    ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal) hP'o
    fun w hw w' hw' hww' ↦ Subtype.ext ((hrec w hw).trans
      (by rw [show (w : M × M × M).2.1 = (w' : M × M × M).2.1 from hww']
          exact (hrec w' hw').symm))
  refine exists_isOrientingCoordinates_of_forall_notMem hUref hcoh _
    fun x hx ↦ exists_coordinate_of_notMem h h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁ hgap₁
      (fun z hz ↦ ?_) hUref x hx
  rw [hG z hz]
  exact ⟨(hgp ⟨z, hz⟩ ⟨z, hz⟩ (hg.mem _)).1.mdifferentiableAt (by simp),
    (hgp ⟨z, hz⟩ ⟨z, hz⟩ (hg.mem _)).2⟩

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **Local models of the compactified intersection.** The closure of the records of the points of
`W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is compact; its points recording broken configurations have half-open
charts sending `0` to them, the others have neighbourhoods homeomorphic to open sets of `ℝ`, and
the records of broken configurations are those of `morseSourceBrokenPairSet` and
`morseTargetBrokenPairSet`. -/
private theorem pairRecordClosure_localModels :
    CompactSpace (pairRecordClosure hX₀ hX₁ p r c₀ c₁) ∧
    (∀ x ∈ ((↑) ⁻¹' (hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪
        hX₀.targetBrokenRecords hX₁ p r c₀ c₁) : Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁)),
      ∃ N ∈ 𝓝 x, ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
        (e ⟨0, left_mem_Ico.2 hε⟩ : pairRecordClosure hX₀ hX₁ p r c₀ c₁) = x) ∧
    (∀ x ∉ ((↑) ⁻¹' (hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪
        hX₀.targetBrokenRecords hX₁ p r c₀ c₁) : Set (pairRecordClosure hX₀ hX₁ p r c₀ c₁)),
      ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N)) ∧
    ((↑) : pairRecordClosure hX₀ hX₁ p r c₀ c₁ → M × M × M) '' ((↑) ⁻¹'
        (hX₀.sourceBrokenRecords hX₁ p r c₀ c₁ ∪ hX₀.targetBrokenRecords hX₁ p r c₀ c₁)) =
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ × M × M ↦
          (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ x.2.2)) ''
        hX₀.morseSourceBrokenPairSet hX₁ p r ∪
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ × M × M ↦
          (hX₀.upperLevelPoint c₀ x.2.1, x.2.1, hX₁.levelPoint c₁ x.2.2)) ''
        hX₀.morseTargetBrokenPairSet hX₁ p r := by
  have hs := fun w (hw : w ∈ hX₀.sourceBrokenRecords hX₁ p r c₀ c₁) ↦
    h.exists_homeomorph_Ico_of_mem_sourceBrokenRecords h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ hw
  have ht := fun w (hw : w ∈ hX₀.targetBrokenRecords hX₁ p r c₀ c₁) ↦
    h.exists_homeomorph_Ico_of_mem_targetBrokenRecords h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ hw
  refine ⟨isCompact_iff_compactSpace.1 isClosed_closure.isCompact, ?_, fun q hq ↦ ?_, ?_⟩
  · rintro ⟨q, hq⟩ (hqs | hqs)
    · obtain ⟨_, N, hN, δ, hδ, e, he⟩ := hs q hqs
      exact ⟨N, hN, δ, hδ, e, he⟩
    · obtain ⟨_, N, hN, δ, hδ, e, he⟩ := ht q hqs
      exact ⟨N, hN, δ, hδ, e, he⟩
  · exact h.exists_nhds_homeomorph_of_mem_pairRecords h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
      q.property ((h.closure_pairRecords_subset h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
        q.property).resolve_right hq)
  · rw [Subtype.image_preimage_coe, inter_eq_right.2 (union_subset (fun w hw ↦ (hs w hw).1)
      fun w hw ↦ (ht w hw).1), hX₀.sourceBrokenRecords_eq_image hX₁ hc₀ hgap₀,
      hX₀.targetBrokenRecords_eq_image hX₁ hc₁ hgap₁]

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The oriented count of the broken configurations.** The configurations broken at the source of
sign `-1` and those broken at the target of sign `1`, where the orientation of the compactified
intersection points out, are as many as those broken at the source of sign `1` and at the target of
sign `-1`, where it points in. -/
private theorem ncard_add_ncard_eq_ncard_add_ncard :
    {c ∈ hX₀.morseSourceBrokenPairSet hX₁ p r |
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1}.ncard +
        {c ∈ hX₀.morseTargetBrokenPairSet hX₁ p r |
          hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1}.ncard =
      {c ∈ hX₀.morseSourceBrokenPairSet hX₁ p r |
          hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1}.ncard +
        {c ∈ hX₀.morseTargetBrokenPairSet hX₁ p r |
          hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1}.ncard := by
  obtain ⟨-, -, hB, -⟩ := pairRecords_facts h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨_, hBm, hXm, hBimg⟩ :=
    pairRecordClosure_localModels h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨U, φ, hφ, hQ⟩ :=
    exists_isOrientingCoordinates_pairRecordClosure h h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁ hgap₁
  have hexact := fun x hx ↦
    hφ.isLocalMax_iff_not_isLocalMin_of_forall_exists_homeomorph_Ico (Module.finrank_self ℝ) hBm
      hXm (x := x) hx
  have hεs := fun x (hx : x ∈ hX₀.morseSourceBrokenPairSet hX₁ p r) ↦
    h.sourceBrokenPairSign_eq_one_or_eq_neg_one h₀ hf₀ hx (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
  have hεt := fun x (hx : x ∈ hX₀.morseTargetBrokenPairSet hX₁ p r) ↦
    h.targetBrokenPairSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hx (𝔬₀ := 𝔬₀) (𝔬₁ := 𝔬₁)
  have hsep := @ncard_sep_eq_add _ _ _ _ _ Subtype.val_injective _ _ _ _ _
    (h.finite_morseSourceBrokenPairSet h₀ h₁ hf₀ hf₁ p r)
    (h.finite_morseTargetBrokenPairSet h₀ h₁ hf₀ hf₁ p r)
    (hX₀.injOn_sourceBrokenRecords hX₁ hc₀ hgap₀) (hX₀.injOn_targetBrokenRecords hX₁ hc₁ hgap₁)
    (hX₀.sourceBrokenRecords_eq_image hX₁ hc₀ hgap₀ ▸ hX₀.targetBrokenRecords_eq_image hX₁ hc₁ hgap₁
      ▸ hX₀.disjoint_sourceBrokenRecords_targetBrokenRecords hX₁ p r c₀ c₁) hBimg
  have hmax := hsep (P := fun x ↦ IsLocalMax (φ x) x)
    (Ps := fun c ↦ hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1)
    (Pt := fun c ↦ hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1)
    (fun y hy c hc hyc ↦ by
      obtain ⟨hmin, hmax⟩ := (hQ y ((hB y).1 hy)).1 c hc hyc
      rcases hεs c hc with h' | h'
      · exact iff_of_false ((hexact y hy).not.2 (not_not.2 (hmin h'))) (by rw [h']; norm_num)
      · exact iff_of_true (hmax h') h')
    (fun y hy c hc hyc ↦ by
      obtain ⟨hmax, hmin⟩ := (hQ y ((hB y).1 hy)).2 c hc hyc
      rcases hεt c hc with h' | h'
      · exact iff_of_true (hmax h') h'
      · exact iff_of_false ((hexact y hy).not.2 (not_not.2 (hmin h'))) (by rw [h']; norm_num))
  have hmin := hsep (P := fun x ↦ IsLocalMin (φ x) x)
    (Ps := fun c ↦ hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = 1)
    (Pt := fun c ↦ hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r c = -1)
    (fun y hy c hc hyc ↦ by
      obtain ⟨hmin, hmax⟩ := (hQ y ((hB y).1 hy)).1 c hc hyc
      rcases hεs c hc with h' | h'
      · exact iff_of_true (hmin h') h'
      · exact iff_of_false ((hexact y hy).1 (hmax h')) (by rw [h']; norm_num))
    (fun y hy c hc hyc ↦ by
      obtain ⟨hmax, hmin⟩ := (hQ y ((hB y).1 hy)).2 c hc hyc
      rcases hεt c hc with h' | h'
      · exact iff_of_false ((hexact y hy).1 (hmax h')) (by rw [h']; norm_num)
      · exact iff_of_true (hmin h') h')
  rw [← hmax, ← hmin]
  exact ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico
    (Module.finrank_self ℝ) hBm hXm hφ

end Ends

/-! ### The signed counts of broken configurations agree -/

variable (h : IsMorseSmalePair hX₀ hX₁) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
include h h₀ h₁ hf₀ hf₁

/-- **Broken configurations of a Morse–Smale pair cancel with signs.** Let `(X₀, X₁)` be a
Morse–Smale pair of Morse–Smale pseudo-gradients adapted to Morse functions on a compact
boundaryless manifold, with orientation data `𝔬₀` and `𝔬₁`. Between any critical point `p` of `f₀`
and any critical point `r` of `f₁`, the signs of the configurations broken at the target and of
those broken at the source have the same sum. When `ind p = ind r + 1` these configurations are the
endpoints of the compactified one-dimensional intersection `W^u_{X₀}(p) ∩ W^s_{X₁}(r)`, oriented
by `𝔬₀` and `𝔬₁`; the sign of a configuration says whether the orientation points into the
intersection or out of it there, and the two kinds of endpoints are equally many. -/
theorem finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign
    (p : criticalPoints 𝓘(ℝ, E) f₀) (r : criticalPoints 𝓘(ℝ, E) f₁) :
    ∑ᶠ x ∈ hX₀.morseTargetBrokenPairSet hX₁ p r, hX₀.targetBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x =
      ∑ᶠ x ∈ hX₀.morseSourceBrokenPairSet hX₁ p r, hX₀.sourceBrokenPairSign hX₁ 𝔬₀ 𝔬₁ p r x := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1
  swap
  · -- Without an index drop by one, no configuration breaks.
    have hs : hX₀.morseSourceBrokenPairSet hX₁ p r = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨h₁, h₂, -⟩ := (hX₀.mem_morseSourceBrokenPairSet hX₁).1 hx
      omega
    have ht : hX₀.morseTargetBrokenPairSet hX₁ p r = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨h₁, h₂, -⟩ := (hX₀.mem_morseTargetBrokenPairSet hX₁).1 hx
      omega
    simp [hs, ht]
  -- Record the points of the intersection on levels `c₀` below `p` and `c₁` above `r`, and count
  -- the endpoints of the compactified intersection with their orientation.
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ r)
  have hcount := ncard_add_ncard_eq_ncard_add_ncard h h₀ h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁ hgap₁
  rw [finsum_mem_eq_ncard_sub_ncard (h.finite_morseTargetBrokenPairSet h₀ h₁ hf₀ hf₁ p r)
      fun x hx ↦ h.targetBrokenPairSign_eq_one_or_eq_neg_one h₁ hf₀ hf₁ hx,
    finsum_mem_eq_ncard_sub_ncard (h.finite_morseSourceBrokenPairSet h₀ h₁ hf₀ hf₁ p r)
      fun x hx ↦ h.sourceBrokenPairSign_eq_one_or_eq_neg_one h₀ hf₀ hx]
  omega

/-- **The integral pair map is a chain map.** For a Morse–Smale pair `(X₀, X₁)` of Morse–Smale
pseudo-gradients adapted to Morse functions on a compact boundaryless manifold, and any orientation
data, the signed pair map with coefficients in any ring `R` commutes with the integral Morse
boundaries: `∂₁ ∘ Φ = Φ ∘ ∂₀`. -/
theorem signedMorseBoundary_comp_signedPairMap {R : Type*} [Ring R] :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R =
      hX₀.signedPairMap hX₁ 𝔬₀ 𝔬₁ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R :=
  (h.signedMorseBoundary_comp_signedPairMap_eq_iff h₀ h₁ hf₀ hf₁).2 fun p r ↦
    congrArg _ (h.finsum_mem_targetBrokenPairSign_eq_finsum_mem_sourceBrokenPairSign h₀ h₁ hf₀ hf₁
      𝔬₀ 𝔬₁ p r)

end IsMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
