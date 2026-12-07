/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.CrossingTime
public import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.EdgeSign
import TauCeti.Data.Set.Card
import TauCeti.Geometry.Manifold.Boundary.EndpointCoordinate
import TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.OrientingCoordinates

/-!
# The oriented ends of the one-dimensional parametrized intersections

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them and orientation data `𝔬₀`, `𝔬₁` orienting their
unstable manifolds, and `Φ : ℝ → M → M` a smooth Morse–Smale family of maps with smooth inverses
and transverse edges, as for the transition maps of a family of continuations. For critical points
`p` of `f₀` and `q` of `f₁` of the same index, the parametrized intersection `P` from `p` to `q`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) is one-dimensional, and its
compactification (`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair`) has four kinds of
endpoints: the configurations broken at the source and at the target, and the points over the
edges `λ = 0` and `λ = 1`. The integral digon homotopy `K` counts the rigid parametrized
intersections with signs, and by
`IsParametrizedMorseSmalePair.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff` the identity
`∂₁ ∘ K + K ∘ ∂₀ = G` comes down to the signed counts of the broken configurations. This file
computes them: their sum is the signed count of the points over the edge `λ = 0` minus that over
the edge `λ = 1`
(`IsParametrizedMorseSmalePair.finsum_mem_brokenDegreeOneSign_eq_parametrizedEdgeCoeff_sub`), so
`K` satisfies `∂₁ ∘ K + K ∘ ∂₀ = E₀ - E₁` for the signed edge maps `E₀` and `E₁`
(`signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub`, in the same
namespace).

The edge points are signed by the restriction of the comparison map to the unstable directions
(`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeSign`), and their signed counts
(`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeCoeff`) are the coefficients of `E₀` and `E₁`
(`TauCeti.IsAdaptedPseudoGradient.parametrizedEdgeMap`). Comparing `E₀` and `E₁` with the integral
continuation maps along `Φ 0` and `Φ 1` (`TauCeti.IsAdaptedPseudoGradient.signedContinuationMap`)
is not done here.

**The count.** The compactification is oriented by local coordinates extending the orientation of
`P` (`IsParametrizedMorseSmalePair.exists_isOrientingCoordinates`), pulled back to the records, and
at each endpoint the coordinate has a local maximum or minimum according to its sign:

* at a configuration broken at the source, of sign `ε`, the crossing times `σ` of the level of the
  record along the `X₀`-orbits tend to `-∞`, and `-ε σ` orders `P` like the orientation
  (`eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedSourceBroken`): the coordinate
  `-ε exp σ` has a local maximum when `ε = 1`;
* at a configuration broken at the target, of sign `ε`, the crossing times `τ` along the
  `X₁`-orbits tend to `+∞`, and `ε τ` orders `P` like the orientation
  (`eventually_lt_iff_mul_levelCrossingTime_sub_pos_of_parametrizedTargetBroken`): the coordinate
  `-ε exp (-τ)` has a local maximum when `ε = 1`;
* at a point over an edge, of sign `ε`, the orientation orders `P` like `ε λ`
  (`IsParametrizedMorseSmalePair.eventually_lt_iff_mul_fst_lt`): the coordinate of the point has a
  local minimum over `λ = 0` and a local maximum over `λ = 1` when `ε = 1`, and the other way round
  when `ε = -1`.

The local maxima and minima of a compact space oriented by coordinates are equally many
(`TauCeti.ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico`), which
is the identity.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* `finsum_mem_brokenDegreeOneSign_eq_parametrizedEdgeCoeff_sub`: the signed counts of the broken
  configurations add up to the difference of the signed counts of the edge points.
* `signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub`: the integral digon
  homotopy satisfies `∂₁ ∘ K + K ∘ ∂₀ = E₀ - E₁`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the signed count of the ends of the
  one-dimensional moduli spaces) and §4.2 (homotopic continuations give chain homotopic maps).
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

/-! ### The compactified parametrized intersection oriented by coordinates -/

namespace IsParametrizedMorseSmalePair

section Ends

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ Ψ : ℝ → M → M}
  (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
  (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
  (hΦΨ : ∀ s w, Φ s (Ψ s w) = w) (hedge : HasTransverseEdges hX₀ hX₁ Φ)
  (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
  {p : criticalPoints 𝓘(ℝ, E) f₀} {q : criticalPoints 𝓘(ℝ, E) f₁}
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
  {c₀ c₁ : ℝ} (hc₀ : c₀ < f₀ p)
  (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)

variable (hX₀ hX₁ Φ) in
/-- The compactified one-dimensional parametrized intersection: the closure of the records
(`TauCeti.IsAdaptedPseudoGradient.parametrizedRecord`) of its points. -/
private noncomputable abbrev parametrizedRecordClosure (p q : M) (c₀ c₁ : ℝ) :
    Set (M × (ℝ × M) × M) :=
  closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q)

variable (hX₀ hX₁ Φ) in
/-- The records which are not ends: those of the points `(λ, y)` of the parametrized intersection
with `0 < λ < 1`. -/
private abbrev interiorRecords (p q : M) (c₀ c₁ : ℝ) :
    Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁) :=
  {w | (w : M × (ℝ × M) × M).2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧
    (w : M × (ℝ × M) × M).2.1.1 ∈ Ioo 0 1}

variable (hX₀ hX₁ Φ) in
/-- Functions `G z` on `ℝ × M` increasing along the orientation of the parametrized intersection
from `p` to `q` at each of its points `z`. -/
private abbrev IsIncreasingAlong (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (hk : 1 + manifoldMorseIndex 𝓘(ℝ, E) f₀ p = 1 + manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
    (G : ℝ × M → ℝ × M → ℝ) : Prop :=
  ∀ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q,
    MDifferentiableAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) (G z) z ∧
      ∀ (hC : Surjective (hX₀.parametrizedPairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ z))
        (b : Basis (Fin 1) ℝ (LinearMap.ker
          (hX₀.parametrizedPairComparison hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ z).toLinearMap)),
        b.orientation = hX₀.parametrizedPairIntersectionOrientation hX₁ (𝔬₀.chart p)
          (𝔬₁.chart q) Φ (𝔬₀.orientation p) (𝔬₁.orientation q) hk z hC →
        0 < (mvfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) (G z) z).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (hX₀.unstableFrame (𝔬₀.chart p) z.2)) (b 0)

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The local models of the compactified parametrized intersection.** It is compact; the records
of the ends have half-open charts sending `0` to them, the other points have neighbourhoods
homeomorphic to open subsets of `ℝ`, and the ends are finitely many. A point which is not an end is
the record of a point `(λ, y)` of the parametrized intersection with `0 < λ < 1`, and near every
point, the other points are not ends. -/
private theorem parametrizedRecordClosure_localModels :
    CompactSpace (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁) ∧
    (∀ x ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      ∃ N ∈ 𝓝 x, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
        (e ⟨0, left_mem_Ico.2 hδ⟩ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁) = x) ∧
    (∀ x ∉ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N)) ∧
    hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ ⊆ parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ∧
    ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)).Finite ∧
    (∀ x ∉ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      x ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
        (x : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (x : M × (ℝ × M) × M).2.1) ∧
    ∀ y : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁,
      ∀ᶠ w in 𝓝[≠] y, w ∉ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)) := by
  have hΦc : Continuous (uncurry Φ) := hΦ.continuous
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦ.of_le (by simp)
  set S := hX₀.parametrizedPairSlice hX₁ Φ p q
  set ρ := hX₀.parametrizedRecord hX₁ Φ c₀ c₁ with hρ
  set B := hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ with hB
  have hends (w : M × (ℝ × M) × M) (hw : w ∈ B) :=
    h.exists_homeomorph_Ico_of_mem_ends h₀ h₁ hf₀ hf₁ hΦc hind hc₀ hgap₀ hc₁ hgap₁ hΦ hΨ hΨΦ hΦΨ
      p.property q.property hedge hw
  have hBc (x : closure (ρ '' S)) (hx : x ∈ (↑) ⁻¹' B) :
      ∃ N ∈ 𝓝 x, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
        (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (ρ '' S)) = x := by
    obtain ⟨_, N, hN, δ, hδ, e, he⟩ := hends x hx
    exact ⟨N, hN, δ, hδ, e, he⟩
  -- The points which are not ends are records of points with `0 < λ < 1`.
  have hint (x : closure (ρ '' S)) (hx : x ∉ (↑) ⁻¹' B) :
      x ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
        (x : M × (ℝ × M) × M) = ρ (x : M × (ℝ × M) × M).2.1 := by
    obtain ⟨w, hw⟩ := x
    simp only [hB, parametrizedEndRecords_def, mem_preimage, mem_union, not_or] at hx
    obtain ⟨z, hz, rfl⟩ :=
      (h.closure_parametrizedRecords_subset h₀ h₁ hf₀ hf₁ hΦc hind hc₀ hgap₀ hc₁ hgap₁
        hw).resolve_right fun hw' ↦ hw'.elim hx.1.1 hx.1.2
    obtain ⟨⟨h0, h1⟩, -, -⟩ := mem_parametrizedPairSlice.1 hz
    have hρz : (ρ z).2.1 = z := by rw [hρ, parametrizedRecord_apply]
    refine ⟨?_, by rw [hρz]⟩
    rw [mem_ofPred_eq, hρz]
    exact ⟨hz, lt_of_le_of_ne h0 fun h0' ↦ hx.2.1 ⟨z, ⟨hz, h0'.symm⟩, rfl⟩,
      lt_of_le_of_ne h1 fun h1' ↦ hx.2.2 ⟨z, ⟨hz, h1'⟩, rfl⟩⟩
  have hX (x : closure (ρ '' S)) (hx : x ∉ (↑) ⁻¹' B) :
      ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
    obtain ⟨w, hw⟩ := x
    obtain ⟨⟨hz, hz₁⟩, hxρ⟩ := hint ⟨w, hw⟩ hx
    dsimp only at hz hz₁ hxρ
    have hw' : ρ w.2.1 ∈ closure (ρ '' S) := hxρ ▸ hw
    have := h.exists_nhds_homeomorph_of_fst_mem_Ioo h₀ h₁ hf₀ hf₁ hΦc hind hc₀ hgap₀ hc₁ hgap₁
      hΦ₁ p.property q.property hz hz₁ hw'
    have heq : (⟨ρ w.2.1, hw'⟩ : closure (ρ '' S)) = ⟨w, hw⟩ := Subtype.ext hxρ.symm
    rwa [heq] at this
  have hcpt : CompactSpace (closure (ρ '' S)) :=
    isCompact_iff_compactSpace.1 (hX₀.isCompact_closure_image_parametrizedRecord hX₁ Φ)
  have hfin := finite_of_forall_exists_homeomorph_Ico (F := ℝ) (Module.finrank_self ℝ) hBc hX
  refine ⟨hcpt, hBc, hX, fun w hw ↦ (hends w hw).1, hfin, hint, fun y ↦ ?_⟩
  -- The other ends are finitely many, so they avoid a neighbourhood of `y`.
  have hBy := (hfin.sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds fun hy ↦ hy.2 rfl
  filter_upwards [nhdsWithin_le_nhds hBy, self_mem_nhdsWithin] with w hw hwy hwB
  exact hw ⟨hwB, hwy⟩

include h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The records of points of the parametrized intersection in the compactification.** The
records whose middle component lies in the parametrized intersection form an open set, on which a
record is the record of its middle component, and the other records are those of broken
configurations. -/
private theorem parametrizedRecords_facts :
    IsOpen {w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ |
      (w : M × (ℝ × M) × M).2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q} ∧
    (∀ w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁,
      (w : M × (ℝ × M) × M).2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q →
        (w : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (w : M × (ℝ × M) × M).2.1) ∧
    ∀ w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁,
      (w : M × (ℝ × M) × M) ∈ hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
          hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁ ↔
        (w : M × (ℝ × M) × M).2.1 ∉ hX₀.parametrizedPairSlice hX₁ Φ p q := by
  have hΦc : Continuous (uncurry Φ) := hΦ.continuous
  set S := hX₀.parametrizedPairSlice hX₁ Φ p q
  set ρ := hX₀.parametrizedRecord hX₁ Φ c₀ c₁ with hρ
  have hcl := h.closure_parametrizedRecords_subset h₀ h₁ hf₀ hf₁ hΦc hind (p := (p : M))
    (q := (q : M)) hc₀ hgap₀ hc₁ hgap₁
  -- Records of broken configurations do not have their middle component in `S`.
  have hB : ∀ w : closure (ρ '' S), (w : M × (ℝ × M) × M) ∈
      hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
        hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁ ↔ (w : M × (ℝ × M) × M).2.1 ∉ S := by
    intro w
    refine ⟨fun hw hwS ↦ ?_, fun hw ↦ ?_⟩
    · rcases hw with hw | hw
      · obtain ⟨a, hpa, -, -, -, hz, -⟩ := (mem_parametrizedSourceBrokenRecords_iff hX₀ hX₁ Φ).1 hw
        exact (Flow.disjoint_unstableSet (x := (p : M)) (y := a)
          (by rintro rfl; omega)).notMem_of_mem_left
            (mem_parametrizedPairSlice.1 hwS).2.1 (mem_parametrizedPairSlice.1 hz).2.1
      · obtain ⟨b, -, hbq, hz, -⟩ := (mem_parametrizedTargetBrokenRecords_iff hX₀ hX₁ Φ).1 hw
        exact (Flow.disjoint_stableSet (x := (q : M)) (y := b)
          (by rintro rfl; omega)).notMem_of_mem_left
            (mem_parametrizedPairSlice.1 hwS).2.2 (mem_parametrizedPairSlice.1 hz).2.2
    · rcases hcl w.property with ⟨x, hx, hxw⟩ | hw'
      · exact absurd (by rw [← hxw, parametrizedRecord_apply]; exact hx) hw
      · exact hw'
  have hfin : ((↑) ⁻¹' (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
      hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) : Set (closure (ρ '' S))).Finite :=
    (h.finite_parametrizedBrokenRecords h₀ h₁ hf₀ hf₁ hΦc hc₀ hgap₀ hc₁ hgap₁
      (hΦ.mdifferentiable (by simp)) p.property q.property).preimage Subtype.val_injective.injOn
  refine ⟨?_, fun w hw ↦ ?_, hB⟩
  · have : {w : closure (ρ '' S) | (w : M × (ℝ × M) × M).2.1 ∈ S} =
        ((↑) ⁻¹' (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
          hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁))ᶜ := by
      ext w
      exact ((not_congr (hB w)).trans not_not).symm
    rw [this]
    exact hfin.isClosed.isOpen_compl
  · rcases hcl w.property with ⟨x, -, hxw⟩ | hw'
    · rw [← hxw]
      simp only [hρ, parametrizedRecord_apply]
    · exact absurd hw ((hB w).1 hw')

variable (hX₀ hX₁ Φ) in
/-- Coordinates of the compactified parametrized intersection near the records of points with
`0 < λ < 1`, read through functions `G z` of the middle components: for each such record `z`, the
function `w ↦ G z.2.1 w.2.1` is continuous and injective on an open neighbourhood `Uref z` of `z`
made of such records. -/
private abbrev IsRecordCoordinates (p q : M) (c₀ c₁ : ℝ) (G : ℝ × M → ℝ × M → ℝ)
    (Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)) : Prop :=
  ∀ z ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁, IsOpen (Uref z) ∧ z ∈ Uref z ∧
    Uref z ⊆ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
    ContinuousOn (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1) (Uref z) ∧
    InjOn (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1) (Uref z)

include h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- The records of points `(λ, y)` with `0 < λ < 1` form an open set. -/
private theorem isOpen_interiorRecords : IsOpen (interiorRecords hX₀ hX₁ Φ p q c₀ c₁) :=
  (parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁).1.inter
    (isOpen_Ioo.preimage (by fun_prop))

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **A coordinate at a broken end of the compactified parametrized intersection.** Let `G z` be
functions whose pullbacks are coordinates of the records near the records of points with
`0 < λ < 1`, and `x` the record of a broken configuration. Let `κ` be a function on `ℝ × M` with
`s κ → -∞` along the middle components of the records tending to `x`, for a sign `s`, and such that,
for a sign `ε`, near the middle component `w.2.1` of every record `w` close to `x`, `κ` is
continuous along the parametrized intersection and `ε κ` orders it as `G w.2.1` does. Then `x` has
a coordinate `ψ`, continuous and injective near it, ordering the records near every other nearby
record `z` as `G z.2.1` does, with a local minimum at `x` if `ε s = 1` and a local maximum if
`ε s = -1`. -/
private theorem exists_coordinate_of_tendsto_atBot {G : ℝ × M → ℝ × M → ℝ}
    {Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)}
    (hUref : IsRecordCoordinates hX₀ hX₁ Φ p q c₀ c₁ G Uref)
    {x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁}
    (hxS : (x : M × (ℝ × M) × M).2.1 ∉ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (hxB : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) {κ : ℝ × M → ℝ}
    {ε s : ℝ} (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1)
    (hlim : Tendsto (fun w : M × (ℝ × M) × M ↦ s * κ w.2.1)
      (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (x : M × (ℝ × M) × M)) atBot)
    (hκ : ∀ᶠ w in 𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (x : M × (ℝ × M) × M),
      ContinuousWithinAt κ (hX₀.parametrizedPairSlice hX₁ Φ p q) w.2.1 ∧
      ∀ᶠ w' in 𝓝[hX₀.parametrizedPairSlice hX₁ Φ p q] w.2.1,
        (ε * κ w.2.1 < ε * κ w' ↔ G w.2.1 w.2.1 < G w.2.1 w') ∧
          (ε * κ w' < ε * κ w.2.1 ↔ G w.2.1 w' < G w.2.1 w.2.1)) :
    ∃ (V : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁))
      (ψ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x → z ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (z : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1)) ∧
      (ε * s = 1 → IsLocalMin ψ x) ∧ (ε * s = -1 → IsLocalMax ψ x) := by
  obtain ⟨-, hBx, -, -, -, hint, hsep⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨N, hN, δ, hδ, e, he⟩ := hBx x hxB
  obtain ⟨hSo, hrec, -⟩ := parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
  -- Near `x`, the other points are records of points with `0 < λ < 1`.
  have hnear₀ : ∀ᶠ w in 𝓝[≠] x, w ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ :=
    (hsep x).mono fun w hw ↦ (hint w hw).1
  have hval : Tendsto (↑) (𝓝[≠] x)
      (𝓝[hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q]
        (x : M × (ℝ × M) × M)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtypeVal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, hnear₀.mono fun w hw ↦ (hrec w hw.1) ▸ mem_image_of_mem _ hw.1⟩
  have hπc : Continuous fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      (w : M × (ℝ × M) × M).2.1 :=
    (continuous_fst.comp continuous_snd).comp continuous_subtypeVal
  -- So near `x`, `κ` is continuous on the records and orders them like `G`.
  have hnear : ∀ᶠ w in 𝓝 x, w ≠ x → w ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
      ContinuousAt (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
        κ (w : M × (ℝ × M) × M).2.1) w ∧
      ∀ᶠ w' : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ in 𝓝 w,
        (ε * κ (w : M × (ℝ × M) × M).2.1 < ε * κ (w' : M × (ℝ × M) × M).2.1 ↔
          G (w : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1 <
            G (w : M × (ℝ × M) × M).2.1 (w' : M × (ℝ × M) × M).2.1) ∧
        (ε * κ (w' : M × (ℝ × M) × M).2.1 < ε * κ (w : M × (ℝ × M) × M).2.1 ↔
          G (w : M × (ℝ × M) × M).2.1 (w' : M × (ℝ × M) × M).2.1 <
            G (w : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1) := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hnear₀.and (hval.eventually hκ))] with w hw hwx
    obtain ⟨hwP, hwc, hwB⟩ := hw hwx
    have hπ := tendsto_nhdsWithin_iff.2 ⟨hπc.continuousAt, hSo.mem_nhds hwP.1⟩
    exact ⟨hwP, hwc.tendsto.comp hπ, hπ.eventually hwB⟩
  exact exists_orientingCoordinate_of_tendsto_atBot
    (isOpen_interiorRecords h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁) (fun hx ↦ hxS hx.1)
    (fun z hz ↦ have ⟨hUo, hUm, _, hUc, hUi⟩ := hUref z hz; ⟨hUo, hUm, hUc, hUi⟩) hN hδ e he hε hs
    hnear (hlim.comp hval)

variable (hX₀ hX₁ Φ p q c₀ c₁) in
/-- The function `w ↦ G z w.2.1` on the compactified parametrized intersection. -/
private abbrev edgeCoordinate (G : ℝ × M → ℝ × M → ℝ) (z : ℝ × M) :
    parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ :=
  fun w ↦ G z (w : M × (ℝ × M) × M).2.1

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The coordinate at an edge end.** Let `G z` be functions increasing along the orientation of
the parametrized intersection at each of its points `z`, and `x` the record of a point `z` over an
edge, of sign `ε` at fixed parameter. Then `w ↦ G z w.2.1` has a local minimum at `x` when `z` lies
over `λ = 0` and `ε = 1`, or over `λ = 1` and `ε = -1`, and a local maximum in the other two
cases: near `z` it orders the parametrized intersection like `ε λ`, and the nearby records lie over
`0 < λ < 1`. -/
private theorem isLocalMin_isLocalMax_of_edge {G : ℝ × M → ℝ × M → ℝ}
    (hG : IsIncreasingAlong hX₀ hX₁ Φ 𝔬₀ 𝔬₁ p q (congrArg (1 + ·) hind) G)
    {x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁} {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q)
    (hx : (x : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z) (he : z.1 = 0 ∨ z.1 = 1) :
    (z.1 = 0 →
      (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
          (𝔬₁.orientation q) hind z = 1 → IsLocalMin (edgeCoordinate hX₀ hX₁ Φ p q c₀ c₁ G z) x) ∧
        (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
          (𝔬₁.orientation q) hind z = -1 → IsLocalMax (edgeCoordinate hX₀ hX₁ Φ p q c₀ c₁ G z) x)) ∧
    (z.1 = 1 →
      (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
          (𝔬₁.orientation q) hind z = 1 → IsLocalMax (edgeCoordinate hX₀ hX₁ Φ p q c₀ c₁ G z) x) ∧
        (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
          (𝔬₁.orientation q) hind z = -1 →
            IsLocalMin (edgeCoordinate hX₀ hX₁ Φ p q c₀ c₁ G z) x)) := by
  obtain ⟨-, -, -, -, -, hint, hsep⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨hSo, -, -⟩ := parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦ.of_le (by simp)
  have hπx : (x : M × (ℝ × M) × M).2.1 = z := by rw [hx, parametrizedRecord_apply]
  set ε := hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
    (𝔬₁.orientation q) hind z
  -- Near `z`, `G z` orders the parametrized intersection like `ε λ`.
  have hL := bijective_parametrizedPairComparison_comp_inr (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) hedge hf₀ hind hz he
  obtain ⟨hGd, hGpos⟩ := hG z hz
  have hord : ∀ᶠ w in 𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q] z,
      (G z z < G z w ↔ (ε : ℝ) * z.1 < ε * w.1) := by
    have := eventually_lt_iff_mul_fst_lt (𝔬₀.coord_mfderiv_chart p) (𝔬₁.coord_mfderiv_chart q) h
      hf₀ hΦ₁ (𝔬₀.orientation p) (𝔬₁.orientation q) hind hz hL hGd fun b hb ↦ hGpos _ b hb
    rwa [← parametrizedEdgeSign_def] at this
  have hπ : Tendsto (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      (w : M × (ℝ × M) × M).2.1) (𝓝 x)
      (𝓝[univ ×ˢ hX₀.flow.unstableSet p ∩ uncurry Φ ⁻¹' hX₁.flow.stableSet q] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hπx ▸ ((continuous_fst.comp continuous_snd).comp
      continuous_subtypeVal).continuousAt, ?_⟩
    filter_upwards [hSo.mem_nhds (show (x : M × (ℝ × M) × M).2.1 ∈ _ from hπx ▸ hz)] with w hw
    exact ⟨⟨mem_univ _, (mem_parametrizedPairSlice.1 hw).2.1⟩, (mem_parametrizedPairSlice.1 hw).2.2⟩
  -- The other records near `x` lie over `0 < λ < 1`.
  have hnear : ∀ᶠ w in 𝓝 x, w = x ∨ w ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hsep x)] with w hw
    by_cases hwx : w = x
    exacts [.inl hwx, .inr (hint w (hw hwx)).1]
  have hev := (hπ.eventually hord).and hnear
  refine ⟨fun h0 ↦ ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩, fun h1 ↦ ⟨fun hε ↦ ?_, fun hε ↦ ?_⟩⟩ <;>
    filter_upwards [hev] with w ⟨hw, hwn⟩ <;> rcases hwn with rfl | ⟨-, hw₀, hw₁⟩ <;>
    try exact le_rfl
  · dsimp only [edgeCoordinate]
    rw [hπx]
    exact (hw.2 (by rw [hε, h0]; push_cast; linarith)).le
  · dsimp only [edgeCoordinate]
    rw [hπx]
    exact not_lt.1 fun hlt ↦ by have := hw.1 hlt; rw [hε, h0] at this; push_cast at this; linarith
  · dsimp only [edgeCoordinate]
    rw [hπx]
    exact not_lt.1 fun hlt ↦ by have := hw.1 hlt; rw [hε, h1] at this; push_cast at this; linarith
  · dsimp only [edgeCoordinate]
    rw [hπx]
    exact (hw.2 (by rw [hε, h1]; push_cast; linarith)).le

variable (hX₀ hX₁ Φ) in
/-- Coordinates of the compactified parametrized intersection near the records of all points of the
parametrized intersection, read through functions `G z` of the middle components: for each such
record `z`, the function `w ↦ G z.2.1 w.2.1` is continuous and injective on an open neighbourhood
`Uref z` of `z`, and any two of them order the records alike near a common point. -/
private abbrev IsPulledBackCoordinates (p q : M) (c₀ c₁ : ℝ) (G : ℝ × M → ℝ × M → ℝ)
    (Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)) : Prop :=
  (∀ z ∈ (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      (w : M × (ℝ × M) × M).2.1) ⁻¹' hX₀.parametrizedPairSlice hX₁ Φ p q,
    IsOpen (Uref z) ∧ z ∈ Uref z ∧
    ContinuousOn (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1) (Uref z) ∧
    InjOn (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1) (Uref z)) ∧
  ∀ x ∈ (fun w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ ↦
      (w : M × (ℝ × M) × M).2.1) ⁻¹' hX₀.parametrizedPairSlice hX₁ Φ p q, ∀ z ∈ Uref x,
    ∀ᶠ w : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ in 𝓝 z,
      (G (x : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (x : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1 ↔
        G (z : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1)

variable (hX₀ hX₁ Φ c₀ c₁) in
/-- The extremum conditions on a coordinate `ψ` at an end `x` of the compactified parametrized
intersection: at the record of a configuration broken at the source or at the target, `ψ` has a
local maximum when its sign is `1` and a local minimum when it is `-1`; at the record of a point
over the edge `λ = 0` it has a local minimum when its sign at fixed parameter is `1` and a local
maximum when it is `-1`, and at the record of a point over the edge `λ = 1`, the other way
round. -/
private abbrev IsEndExtremum (x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)
    (ψ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ) : Prop :=
  (∀ c ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q,
    (x : M × (ℝ × M) × M) =
      (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ (Φ c.2.2.1 c.2.2.2)) →
    (hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
      1 → IsLocalMax ψ x) ∧
    (hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
      -1 → IsLocalMin ψ x)) ∧
  (∀ c ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q,
    (x : M × (ℝ × M) × M) = (hX₀.upperLevelPoint c₀ c.2.1.2, c.2.1, hX₁.levelPoint c₁ c.2.2) →
    (hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
      1 → IsLocalMax ψ x) ∧
    (hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
      -1 → IsLocalMin ψ x)) ∧
  (∀ y ∈ hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q,
    (x : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (0, y) →
    (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
      (𝔬₁.orientation q) hind (0, y) = 1 → IsLocalMin ψ x) ∧
    (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
      (𝔬₁.orientation q) hind (0, y) = -1 → IsLocalMax ψ x)) ∧
  (∀ y ∈ hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q,
    (x : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (1, y) →
    (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
      (𝔬₁.orientation q) hind (1, y) = 1 → IsLocalMax ψ x) ∧
    (hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
      (𝔬₁.orientation q) hind (1, y) = -1 → IsLocalMin ψ x))

/-- The records of the points over the edges are not records of broken configurations. -/
private theorem parametrizedRecord_notMem_brokenRecords {l : ℝ} (hl : l = 0 ∨ l = 1) {y : M}
    (hy : y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) :
    hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (l, y) ∉
      hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
        hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁ :=
  (hX₀.disjoint_parametrizedRecords_brokenRecords hX₁ Φ).notMem_of_mem_left
    (mem_image_of_mem _ (mem_parametrizedPairSlice.2
      ⟨by rcases hl with rfl | rfl <;> simp, hy.1, hy.2⟩))

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The coordinate at a configuration broken at the source.** The crossing times `σ` of the level
`c₀` along the orbits of `X₀` tend to `-∞` there, and `-ε σ` orders the records like `G`, `ε` being
the sign of the configuration: the coordinate `-ε exp σ` has a local maximum when `ε = 1` and a
local minimum when `ε = -1`. -/
private theorem exists_coordinate_of_mem_parametrizedSourceBrokenRecords
    {G : ℝ × M → ℝ × M → ℝ}
    (hG : IsIncreasingAlong hX₀ hX₁ Φ 𝔬₀ 𝔬₁ p q (congrArg (1 + ·) hind) G)
    {Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)}
    (hU : IsRecordCoordinates hX₀ hX₁ Φ p q c₀ c₁ G Uref)
    {x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁}
    (hxB : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁)
    (hxs : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁) :
    ∃ (V : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁))
      (ψ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x → z ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (z : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1)) ∧
      IsEndExtremum hX₀ hX₁ Φ 𝔬₀ 𝔬₁ hind c₀ c₁ x ψ := by
  obtain ⟨-, -, hBr⟩ := parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
  have hRs := hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ (q := q) (c₁ := c₁) hc₀ hgap₀
  obtain ⟨c, hc, hcx⟩ := hRs.subset hxs
  have hA := tendsto_of_mem_morseSourceBrokenDegreeOneSet (c₁ := c₁) hc₀ hgap₀ hc
  have hB := eventually_eventually_mul_lt_iff_of_mem_morseSourceBrokenDegreeOneSet h h₀ hf₀ hΦ
    𝔬₀ 𝔬₁ hind hc₀ hgap₀ (c₁ := c₁) hG hc
  dsimp only at hcx
  rw [hcx] at hA hB
  have hε := sourceBrokenDegreeOneSign_eq_one_or_eq_neg_one h h₀ hf₀ 𝔬₀ 𝔬₁ hc
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ := exists_coordinate_of_tendsto_atBot h h₀
    h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ hU ((hBr x).1 (.inl hxs)) hxB
    (κ := fun z ↦ Flow.levelCrossingTime hX₀.flow f₀ c₀ z.2)
    (by rcases hε with h' | h' <;> simp [h']) (.inl rfl) (hA.1.congr fun w ↦ (one_mul _).symm) hB
  refine ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_,
    fun y hy hyx ↦ ?_, fun y hy hyx ↦ ?_⟩
  · obtain rfl : c' = c := hX₀.injOn_parametrizedSourceBrokenRecords hX₁ Φ hc₀ hgap₀ hc' hc
      (hc'x.symm.trans hcx.symm)
    exact ⟨fun h' ↦ hmax (by simp [h']), fun h' ↦ hmin (by simp [h'])⟩
  · exact absurd hc'x ((hX₀.disjoint_parametrizedSourceBrokenRecords_parametrizedTargetBrokenRecords
      hX₁ Φ).ne_of_mem hxs ((hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁
        hgap₁).symm.subset (mem_image_of_mem _ hc')))
  · exact (parametrizedRecord_notMem_brokenRecords (.inl rfl) hy (hyx ▸ Or.inl hxs)).elim
  · exact (parametrizedRecord_notMem_brokenRecords (.inr rfl) hy (hyx ▸ Or.inl hxs)).elim

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The coordinate at a configuration broken at the target.** The crossing times `τ` of the
level `c₁` along the orbits of `X₁` tend to `∞` there, and `ε τ` orders the records like `G`, `ε`
being the sign of the configuration: the coordinate `-ε exp (-τ)` has a local maximum when `ε = 1`
and a local minimum when `ε = -1`. -/
private theorem exists_coordinate_of_mem_parametrizedTargetBrokenRecords
    {G : ℝ × M → ℝ × M → ℝ}
    (hG : IsIncreasingAlong hX₀ hX₁ Φ 𝔬₀ 𝔬₁ p q (congrArg (1 + ·) hind) G)
    {Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)}
    (hU : IsRecordCoordinates hX₀ hX₁ Φ p q c₀ c₁ G Uref)
    {x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁}
    (hxB : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁)
    (hxt : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) :
    ∃ (V : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁))
      (ψ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x → z ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (z : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1)) ∧
      IsEndExtremum hX₀ hX₁ Φ 𝔬₀ 𝔬₁ hind c₀ c₁ x ψ := by
  obtain ⟨-, -, hBr⟩ := parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
  have hRt := hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ (p := p) (c₀ := c₀) hc₁ hgap₁
  obtain ⟨c, hc, hcx⟩ := hRt.subset hxt
  have hA := tendsto_of_mem_morseTargetBrokenDegreeOneSet (c₀ := c₀) hΦ hc₁ hgap₁ hc
  have hB := eventually_eventually_mul_lt_iff_of_mem_morseTargetBrokenDegreeOneSet h h₁ hf₀ hf₁
    hΦ 𝔬₀ 𝔬₁ hind hc₁ hgap₁ (c₀ := c₀) hG hc
  dsimp only at hcx
  rw [hcx] at hA hB
  have hε := targetBrokenDegreeOneSign_eq_one_or_eq_neg_one h h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hc
  obtain ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, hmin, hmax⟩ := exists_coordinate_of_tendsto_atBot h h₀
    h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ hU ((hBr x).1 (.inr hxt)) hxB
    (κ := fun z ↦ Flow.levelCrossingTime hX₁.flow f₁ c₁ (Φ z.1 z.2))
    (by rcases hε with h' | h' <;> simp [h']) (.inr rfl)
    ((tendsto_neg_atTop_atBot.comp hA.1).congr fun w ↦ (neg_one_mul _).symm) hB
  refine ⟨V, ψ, hVo, hxV, hψc, hψi, hψ, fun c' hc' hc'x ↦ ?_, fun c' hc' hc'x ↦ ?_,
    fun y hy hyx ↦ ?_, fun y hy hyx ↦ ?_⟩
  · have hst := hX₀.disjoint_parametrizedSourceBrokenRecords_parametrizedTargetBrokenRecords hX₁ Φ
      (p := p) (q := q) (c₀ := c₀) (c₁ := c₁)
    exact absurd hc'x.symm (hst.ne_of_mem ((hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ
      hc₀ hgap₀).symm.subset (mem_image_of_mem _ hc')) hxt)
  · obtain rfl : c' = c := hX₀.injOn_parametrizedTargetBrokenRecords hX₁ Φ hc₁ hgap₁ hc' hc
      (hc'x.symm.trans hcx.symm)
    exact ⟨fun h' ↦ hmax (by simp [h']), fun h' ↦ hmin (by simp [h'])⟩
  · exact (parametrizedRecord_notMem_brokenRecords (.inl rfl) hy (hyx ▸ Or.inr hxt)).elim
  · exact (parametrizedRecord_notMem_brokenRecords (.inr rfl) hy (hyx ▸ Or.inr hxt)).elim

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The coordinate at a point over an edge.** It is the coordinate `w ↦ G z w.2.1` pulled back
from the parametrized intersection, restricted to a neighbourhood containing no other end; it has
the extremum required by `isLocalMin_isLocalMax_of_edge`. -/
private theorem exists_coordinate_of_edge {G : ℝ × M → ℝ × M → ℝ}
    (hG : IsIncreasingAlong hX₀ hX₁ Φ 𝔬₀ 𝔬₁ p q (congrArg (1 + ·) hind) G)
    {Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)}
    (hUref : IsPulledBackCoordinates hX₀ hX₁ Φ p q c₀ c₁ G Uref)
    {x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁} {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (he : z.1 = 0 ∨ z.1 = 1)
    (hzx : hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z = x) :
    ∃ (V : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁))
      (ψ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x → z ∈ interiorRecords hX₀ hX₁ Φ p q c₀ c₁ ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (z : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1)) ∧
      IsEndExtremum hX₀ hX₁ Φ 𝔬₀ 𝔬₁ hind c₀ c₁ x ψ := by
  obtain ⟨-, -, -, -, hfin, hint, -⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  have hρ2 (z : ℝ × M) : (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z).2.1 = z := by
    rw [parametrizedRecord_apply]
  have hπx : (x : M × (ℝ × M) × M).2.1 = z := by rw [← hzx, hρ2]
  have hxU : (x : M × (ℝ × M) × M).2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q := hπx ▸ hz
  have hρS : hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z ∉
      hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
        hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁ :=
    (hX₀.disjoint_parametrizedRecords_brokenRecords hX₁ Φ).notMem_of_mem_left
      (mem_image_of_mem _ hz)
  obtain ⟨hUo, hUm, hUc, hUi⟩ := hUref.1 x hxU
  have hext := isLocalMin_isLocalMax_of_edge h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge 𝔬₀ 𝔬₁ hind hc₀
    hgap₀ hc₁ hgap₁ hG hz hzx.symm he
  refine ⟨Uref x ∩ ((((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) \ {x} :
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)))ᶜ,
    fun w ↦ G (x : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1,
    hUo.inter (hfin.sdiff (t := {x})).isClosed.isOpen_compl, ⟨hUm, fun h' ↦ h'.2 rfl⟩,
    hUc.mono inter_subset_left, hUi.mono inter_subset_left,
    fun w hw hwx ↦ ⟨(hint w fun hwB ↦ hw.2 ⟨hwB, hwx⟩).1, hUref.2 x hxU w hw.1⟩,
    fun c hc hcx ↦ ?_, fun c hc hcx ↦ ?_, fun y _ hyx ↦ ?_, fun y _ hyx ↦ ?_⟩
  · refine (hρS ?_).elim
    rw [hzx, hcx]
    exact .inl ((hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ hc₀ hgap₀).symm.subset
      (mem_image_of_mem _ hc))
  · refine (hρS ?_).elim
    rw [hzx, hcx]
    exact .inr ((hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁ hgap₁).symm.subset
      (mem_image_of_mem _ hc))
  · obtain rfl : z = (0, y) := by rw [← hρ2 z, hzx, hyx, hρ2]
    rw [hπx]
    exact hext.1 rfl
  · obtain rfl : z = (1, y) := by rw [← hρ2 z, hzx, hyx, hρ2]
    rw [hπx]
    exact hext.2 rfl

include h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **Coordinates of the records.** The orienting coordinates of the parametrized intersection
(`IsParametrizedMorseSmalePair.exists_isOrientingCoordinates`), extended by `0` off it, are
functions `G z` increasing along the orientation at each point `z` of the parametrized
intersection, and their pullbacks are coordinates of the records near the records of its points. -/
private theorem exists_recordCoordinates :
    ∃ (G : ℝ × M → ℝ × M → ℝ) (Uref : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      IsIncreasingAlong hX₀ hX₁ Φ 𝔬₀ 𝔬₁ p q (congrArg (1 + ·) hind) G ∧
        IsPulledBackCoordinates hX₀ hX₁ Φ p q c₀ c₁ G Uref := by
  obtain ⟨hSo, hrec, -⟩ := parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁
    hgap₁
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦ.of_le (by simp)
  set S := hX₀.parametrizedPairSlice hX₁ Φ p q
  obtain ⟨US, g, hg, hgp⟩ := exists_isOrientingCoordinates (𝔬₀.coord_mfderiv_chart p)
    (𝔬₁.coord_mfderiv_chart q) h hf₀ hΦ₁ (𝔬₀.orientation p) (𝔬₁.orientation q)
    (congrArg (1 + ·) hind)
  classical
  set G : ℝ × M → ℝ × M → ℝ := fun z ↦ if hz : z ∈ S then g ⟨z, hz⟩ else fun _ ↦ 0 with hG_def
  have hG (z : ℝ × M) (hz : z ∈ S) : G z = g ⟨z, hz⟩ := by
    rw [hG_def]
    dsimp only
    split_ifs
    rfl
  have hgG : IsOrientingCoordinates US fun x z ↦ G x z := by
    convert hg using 3 with x z
    rw [hG x x.property]
  obtain ⟨Uref, hUref, hcoh⟩ := exists_pullback_orientingCoordinates
    (Y := parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁) (π := fun w ↦ (w : M × (ℝ × M) × M).2.1)
    hgG (fun x z hz ↦ by rw [hG x x.property]; exact (hgp x z hz).1.continuousAt)
    ((continuous_fst.comp continuous_snd).comp continuous_subtypeVal) hSo
    fun w hw w' hw' hww' ↦ by
      -- `hww'` equates the middle components of `w` and `w'`, applied as functions.
      have hmid : (w : M × (ℝ × M) × M).2.1 = (w' : M × (ℝ × M) × M).2.1 := hww'
      exact Subtype.ext ((hrec w hw).trans (by rw [hmid]; exact (hrec w' hw').symm))
  refine ⟨G, Uref, fun z hz ↦ ?_, fun z hz ↦ ?_, hcoh⟩
  · obtain ⟨hgd, hgpos⟩ := hgp ⟨z, hz⟩ ⟨z, hz⟩ (hg.mem _)
    rw [hG z hz]
    exact ⟨hgd.mdifferentiableAt one_ne_zero, fun hC b hb ↦ hgpos b hb⟩
  · obtain ⟨hUo, hUm, -, hUc, hUi⟩ := hUref z hz
    exact ⟨hUo, hUm, hUc, hUi⟩

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The compactified parametrized intersection is oriented.** The closure of the records of the
points of the parametrized intersection is oriented by coordinates
(`TauCeti.IsOrientingCoordinates`) extending the orientation of the parametrized intersection given
by `𝔬₀` and `𝔬₁`, whose coordinates at the ends have the extrema of `IsEndExtremum`. -/
private theorem exists_isOrientingCoordinates_parametrizedRecordClosure :
    ∃ (U : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁))
      (φ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ →
        parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ),
      IsOrientingCoordinates U φ ∧ ∀ x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁,
        (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ →
          IsEndExtremum hX₀ hX₁ Φ 𝔬₀ 𝔬₁ hind c₀ c₁ x (φ x) := by
  obtain ⟨-, -, -, -, -, hint, -⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨-, -, hBr⟩ := parametrizedRecords_facts h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨G, Uref, hG, hUref⟩ := exists_recordCoordinates h h₀ h₁ hf₀ hf₁ hΦ 𝔬₀ 𝔬₁ hind hc₀
    hgap₀ hc₁ hgap₁
  set I := interiorRecords hX₀ hX₁ Φ p q c₀ c₁
  have hIo := isOpen_interiorRecords h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
  have hU : IsRecordCoordinates hX₀ hX₁ Φ p q c₀ c₁ G fun z ↦ Uref z ∩ I := fun z hz ↦ by
    obtain ⟨hUo, hUm, hUc, hUi⟩ := hUref.1 z hz.1
    exact ⟨hUo.inter hIo, ⟨hUm, hz⟩, inter_subset_right, hUc.mono inter_subset_left,
      hUi.mono inter_subset_left⟩
  -- The ends are not records of points with `0 < λ < 1`.
  have hendI (x : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)
      (hx : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) : x ∉ I := by
    rintro ⟨hxS, hx₀, hx₁⟩
    rw [parametrizedEndRecords_def] at hx
    rcases hx with hx | ⟨z, ⟨-, hz⟩, hzx⟩ | ⟨z, ⟨-, hz⟩, hzx⟩
    · exact (hBr x).1 hx hxS
    · rw [← hzx, parametrizedRecord_apply, hz] at hx₀
      exact lt_irrefl _ hx₀
    · rw [← hzx, parametrizedRecord_apply, hz] at hx₁
      exact lt_irrefl _ hx₁
  refine (exists_isOrientingCoordinates_of_forall_notMem (P' := I)
    (ref := fun z w ↦ G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1) hU
    (fun x hx z hz ↦ hUref.2 x hx.1 z hz.1) (fun x ψ ↦ (x : M × (ℝ × M) × M) ∈
      hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ → IsEndExtremum hX₀ hX₁ Φ 𝔬₀ 𝔬₁ hind c₀ c₁ x ψ)
    fun x hxI ↦ ?_).imp fun U ↦ Exists.imp fun φ hφ ↦ ⟨hφ.1, fun x hx ↦ hφ.2 x (hendI x hx) hx⟩
  -- Every point which is not a record of a point with `0 < λ < 1` is an end.
  have hxB : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ := by
    by_contra hxB
    exact hxI (hint x hxB).1
  have hxB' := hxB
  rw [parametrizedEndRecords_def] at hxB'
  obtain ⟨V, ψ, h₁, h₂, h₃, h₄, h₅, h₆⟩ :
      ∃ (V : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁))
      (ψ : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → ℝ), IsOpen V ∧ x ∈ V ∧
      ContinuousOn ψ V ∧ InjOn ψ V ∧
      (∀ z ∈ V, z ≠ x → z ∈ I ∧
        ∀ᶠ w in 𝓝 z, (ψ z < ψ w ↔ G (z : M × (ℝ × M) × M).2.1 (z : M × (ℝ × M) × M).2.1 <
          G (z : M × (ℝ × M) × M).2.1 (w : M × (ℝ × M) × M).2.1)) ∧
      IsEndExtremum hX₀ hX₁ Φ 𝔬₀ 𝔬₁ hind c₀ c₁ x ψ := by
    rcases hxB' with (hxs | hxt) | (⟨z, ⟨hz, hz₀⟩, hzx⟩ | ⟨z, ⟨hz, hz₁⟩, hzx⟩)
    · exact exists_coordinate_of_mem_parametrizedSourceBrokenRecords h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ
        hΦΨ hedge 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁ hgap₁ hG hU hxB hxs
    · exact exists_coordinate_of_mem_parametrizedTargetBrokenRecords h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ
        hΦΨ hedge 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁ hgap₁ hG hU hxB hxt
    · exact exists_coordinate_of_edge h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge 𝔬₀ 𝔬₁ hind hc₀ hgap₀
        hc₁ hgap₁ hG hUref hz (.inl hz₀) hzx
    · exact exists_coordinate_of_edge h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge 𝔬₀ 𝔬₁ hind hc₀ hgap₀
        hc₁ hgap₁ hG hUref hz (.inr hz₁) hzx
  exact ⟨V, ψ, h₁, h₂, h₃, h₄, h₅, fun _ ↦ h₆⟩

/-- The records of the points of an edge `λ = l` are the records of the pairs `(l, y)` with
`y ∈ W^u_{X₀}(p) ∩ (Φ l)⁻¹ (W^s_{X₁}(q))`. -/
private theorem image_parametrizedRecord_edge {l : ℝ} (hl : l = 0 ∨ l = 1) :
    hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = l} =
      (fun y ↦ hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (l, y)) ''
        (hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) := by
  ext w
  constructor
  · rintro ⟨⟨l', y⟩, ⟨hz, hzl⟩, rfl⟩
    dsimp only at hzl
    subst hzl
    obtain ⟨-, hy₁, hy₂⟩ := mem_parametrizedPairSlice.1 hz
    exact ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(l, y), ⟨mem_parametrizedPairSlice.2 ⟨by rcases hl with rfl | rfl <;> simp, hy.1, hy.2⟩,
      rfl⟩, rfl⟩

/-- Distinct pairs have distinct records. -/
private theorem injective_parametrizedRecord :
    Injective (hX₀.parametrizedRecord hX₁ Φ c₀ c₁) := fun z z' hzz' ↦ by
  simpa [parametrizedRecord_apply] using congrArg (fun w : M × (ℝ × M) × M ↦ w.2.1) hzz'

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- The configurations broken at the source and at the target, and the points over the two edges,
are finitely many: their records are ends of the compactified parametrized intersection. -/
private theorem finite_ends :
    (morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q).Finite ∧
      (morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q).Finite ∧
      (hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q).Finite ∧
      (hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q).Finite := by
  obtain ⟨-, -, -, hBsub, hfin, -, -⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  have hfinE : (hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁).Finite := by
    have := hfin.image ((↑) : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → M × (ℝ × M) × M)
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hBsub] at this
  rw [parametrizedEndRecords_def, hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ hc₀ hgap₀,
    hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁ hgap₁,
    image_parametrizedRecord_edge (.inl rfl), image_parametrizedRecord_edge (.inr rfl)] at hfinE
  refine ⟨Finite.of_finite_image (hfinE.subset (subset_union_left.trans subset_union_left))
      (hX₀.injOn_parametrizedSourceBrokenRecords hX₁ Φ hc₀ hgap₀),
    Finite.of_finite_image (hfinE.subset (subset_union_right.trans subset_union_left))
      (hX₀.injOn_parametrizedTargetBrokenRecords hX₁ Φ hc₁ hgap₁),
    Finite.of_finite_image (hfinE.subset (subset_union_left.trans subset_union_right)) ?_,
    Finite.of_finite_image (hfinE.subset (subset_union_right.trans subset_union_right)) ?_⟩ <;>
  exact fun y _ y' _ hyy' ↦ congrArg Prod.snd (injective_parametrizedRecord hyy')

/-- At an end `y` of a compact space modelled on the half-line and oriented by coordinates `φ`,
if one of two conditions `A` and `A'` holds, with `A` forcing a local maximum of `φ y` at `y` and
`A'` a local minimum, then `φ y` has a local maximum exactly when `A` holds and a local minimum
exactly when `A'` holds. -/
private theorem isLocalMax_iff_and_isLocalMin_iff {X : Type*} [TopologicalSpace X] {B : Set X}
    (hB : ∀ x ∈ B, ∃ N ∈ 𝓝 x, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : X) = x)
    (hX : ∀ x ∉ B, ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N)) {U : X → Set X}
    {φ : X → X → ℝ} (hφ : IsOrientingCoordinates U φ) {y : X} (hy : y ∈ B) {A A' : Prop}
    (hAA : A ∨ A') (hA : A → IsLocalMax (φ y) y) (hA' : A' → IsLocalMin (φ y) y) :
    (IsLocalMax (φ y) y ↔ A) ∧ (IsLocalMin (φ y) y ↔ A') := by
  have hex := hφ.isLocalMax_iff_not_isLocalMin_of_forall_exists_homeomorph_Ico
    (Module.finrank_self ℝ) hB hX hy
  exact ⟨⟨fun hmax ↦ hAA.resolve_right fun h' ↦ hex.1 hmax (hA' h'), hA⟩,
    ⟨fun hmin ↦ hAA.resolve_left fun h' ↦ hex.1 (hA h') hmin, hA'⟩⟩

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **Counting the ends by kind.** For a predicate `P` on the compactified parametrized
intersection agreeing at the record of each configuration broken at the source, broken at the
target, or point over the edge `λ = 0` or `λ = 1`, with predicates `Ps`, `Pt`, `P₀` and `P₁` of
the configurations and points, the ends satisfying `P` are as many as the configurations and
points satisfying these predicates. -/
private theorem ncard_sep_ends {P : parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁ → Prop}
    {Ps : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M) → Prop}
    {Pt : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M → Prop} {P₀ P₁ : M → Prop}
    (hPs : ∀ y ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      ∀ c ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q,
        (y : M × (ℝ × M) × M) =
          (hX₀.levelPoint c₀ c.2.1, c.2.2, hX₁.lowerLevelPoint c₁ (Φ c.2.2.1 c.2.2.2)) →
        (P y ↔ Ps c))
    (hPt : ∀ y ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      ∀ c ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q,
        (y : M × (ℝ × M) × M) =
          (hX₀.upperLevelPoint c₀ c.2.1.2, c.2.1, hX₁.levelPoint c₁ c.2.2) →
        (P y ↔ Pt c))
    (hP₀ : ∀ y ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      ∀ y' ∈ hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q,
        (y : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (0, y') → (P y ↔ P₀ y'))
    (hP₁ : ∀ y ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)),
      ∀ y' ∈ hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q,
        (y : M × (ℝ × M) × M) = hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (1, y') → (P y ↔ P₁ y')) :
    {x ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
        Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)) | P x}.ncard =
      {c ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q |
          Ps c}.ncard +
        {c ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q |
          Pt c}.ncard +
        ({y ∈ hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q | P₀ y}.ncard +
          {y ∈ hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q | P₁ y}.ncard) := by
  obtain ⟨-, -, -, hBsub, hfin, -, -⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨hfs, hft, hf0, hf1⟩ := finite_ends h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀
    hc₁ hgap₁
  -- The ends split into the broken ones and the edge points.
  set Bb : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁) :=
    (↑) ⁻¹' (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
      hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁)
  set Be : Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁) :=
    (↑) ⁻¹' (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = 0} ∪
      hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = 1})
  have hB : ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)) = Bb ∪ Be := by
    rw [parametrizedEndRecords_def, preimage_union]
  have hdisj : Disjoint Bb Be := Disjoint.preimage _
    ((hX₀.disjoint_parametrizedRecords_brokenRecords hX₁ Φ).symm.mono_right
      (union_subset (image_mono fun _ hz ↦ hz.1) (image_mono fun _ hz ↦ hz.1)))
  have hBbB : Bb ⊆ (↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ := hB ▸ subset_union_left
  have hBeB : Be ⊆ (↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ := hB ▸ subset_union_right
  rw [hB] at hfin ⊢
  rw [show {x ∈ Bb ∪ Be | P x} = {x ∈ Bb | P x} ∪ {x ∈ Be | P x} from
      Set.ext fun _ ↦ or_and_right,
    ncard_union_eq (hdisj.mono (sep_subset _ _) (sep_subset _ _))
      ((hfin.subset subset_union_left).subset (sep_subset _ _))
      ((hfin.subset subset_union_right).subset (sep_subset _ _))]
  -- Count each kind through its records.
  have hinj (l : ℝ) : InjOn (fun y ↦ hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (l, y))
      (hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) :=
    fun y _ y' _ hyy' ↦ congrArg Prod.snd (injective_parametrizedRecord hyy')
  congr 1
  · refine ncard_sep_eq_add Subtype.val_injective hfs hft
      (hX₀.injOn_parametrizedSourceBrokenRecords hX₁ Φ hc₀ hgap₀)
      (hX₀.injOn_parametrizedTargetBrokenRecords hX₁ Φ hc₁ hgap₁) ?_ ?_
      (fun y hy ↦ hPs y (hBbB hy)) (fun y hy ↦ hPt y (hBbB hy))
    · rw [← hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ hc₀ hgap₀,
        ← hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁ hgap₁]
      exact hX₀.disjoint_parametrizedSourceBrokenRecords_parametrizedTargetBrokenRecords hX₁ Φ
    · rw [Subtype.image_preimage_coe, inter_eq_right.2 fun w hw ↦ hBsub
        (by rw [parametrizedEndRecords_def]; exact .inl hw),
        hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ hc₀ hgap₀,
        hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁ hgap₁]
  · refine ncard_sep_eq_add Subtype.val_injective hf0 hf1 (hinj 0) (hinj 1) ?_ ?_
      (fun y hy ↦ hP₀ y (hBeB hy)) (fun y hy ↦ hP₁ y (hBeB hy))
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, -, rfl⟩ ⟨y', -, hyy'⟩
      exact zero_ne_one (congrArg Prod.fst (injective_parametrizedRecord hyy')).symm
    · rw [Subtype.image_preimage_coe, inter_eq_right.2 fun w hw ↦ hBsub
        (by rw [parametrizedEndRecords_def]; exact .inr hw),
        image_parametrizedRecord_edge (.inl rfl), image_parametrizedRecord_edge (.inr rfl)]

include h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The oriented count of the ends.** The ends where the orientation of the compactified
parametrized intersection points out (the configurations broken at the source or at the target of
sign `1`, the points over `λ = 0` of sign `-1` and over `λ = 1` of sign `1`) are as many as those
where it points in. -/
private theorem ncard_add_ncard_eq_ncard_add_ncard :
    {c ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q |
          hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
            1}.ncard +
        {c ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q |
          hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
            1}.ncard +
        {y ∈ hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q |
          hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
            (𝔬₁.orientation q) hind (0, y) = -1}.ncard +
        {y ∈ hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q |
          hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
            (𝔬₁.orientation q) hind (1, y) = 1}.ncard =
      {c ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q |
          hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
            -1}.ncard +
        {c ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q |
          hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q c =
            -1}.ncard +
        {y ∈ hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q |
          hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
            (𝔬₁.orientation q) hind (0, y) = 1}.ncard +
        {y ∈ hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q |
          hX₀.parametrizedEdgeSign hX₁ (𝔬₀.chart p) (𝔬₁.chart q) Φ (𝔬₀.orientation p)
            (𝔬₁.orientation q) hind (1, y) = -1}.ncard := by
  obtain ⟨hcpt, hBm, hXm, -, -, -, -⟩ := parametrizedRecordClosure_localModels h h₀ h₁ hf₀ hf₁
    hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨U, φ, hφ, hQ⟩ := exists_isOrientingCoordinates_parametrizedRecordClosure h h₀ h₁ hf₀
    hf₁ hΦ hΨ hΨΦ hΦΨ hedge 𝔬₀ 𝔬₁ hind hc₀ hgap₀ hc₁ hgap₁
  have hkey : ∀ y ∈ ((↑) ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ :
      Set (parametrizedRecordClosure hX₀ hX₁ Φ p q c₀ c₁)), ∀ {A A' : Prop}, A ∨ A' →
        (A → IsLocalMax (φ y) y) → (A' → IsLocalMin (φ y) y) →
          (IsLocalMax (φ y) y ↔ A) ∧ (IsLocalMin (φ y) y ↔ A') :=
    fun y hy ↦ isLocalMax_iff_and_isLocalMin_iff hBm hXm hφ hy
  have hεs := fun (c : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M))
      (hc : c ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q) ↦
    sourceBrokenDegreeOneSign_eq_one_or_eq_neg_one h h₀ hf₀ 𝔬₀ 𝔬₁ hc
  have hεt := fun (c : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M)
      (hc : c ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q) ↦
    targetBrokenDegreeOneSign_eq_one_or_eq_neg_one h h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hc
  have hεe := fun (l : ℝ) (hl : l = 0 ∨ l = 1) (y : M)
      (hy : y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) ↦
    parametrizedEdgeSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart q) hedge hf₀ hind (op := 𝔬₀.orientation p) (oq := 𝔬₁.orientation q)
      ((mem_parametrizedPairSlice (z := (l, y))).2
        ⟨by rcases hl with rfl | rfl <;> simp, hy.1, hy.2⟩) hl
  -- Count the local maxima and the local minima of the coordinates at the ends, by kind.
  have hmax := ncard_sep_ends h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
    (P := fun x ↦ IsLocalMax (φ x) x)
    (fun y hy c hc hyc ↦ (hkey y hy (hεs c hc) ((hQ y hy).1 c hc hyc).1
      ((hQ y hy).1 c hc hyc).2).1)
    (fun y hy c hc hyc ↦ (hkey y hy (hεt c hc) ((hQ y hy).2.1 c hc hyc).1
      ((hQ y hy).2.1 c hc hyc).2).1)
    (fun y hy c hc hyc ↦ (hkey y hy (hεe 0 (.inl rfl) c hc).symm ((hQ y hy).2.2.1 c hc hyc).2
      ((hQ y hy).2.2.1 c hc hyc).1).1)
    (fun y hy c hc hyc ↦ (hkey y hy (hεe 1 (.inr rfl) c hc) ((hQ y hy).2.2.2 c hc hyc).1
      ((hQ y hy).2.2.2 c hc hyc).2).1)
  have hmin := ncard_sep_ends h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀ hc₁ hgap₁
    (P := fun x ↦ IsLocalMin (φ x) x)
    (fun y hy c hc hyc ↦ (hkey y hy (hεs c hc) ((hQ y hy).1 c hc hyc).1
      ((hQ y hy).1 c hc hyc).2).2)
    (fun y hy c hc hyc ↦ (hkey y hy (hεt c hc) ((hQ y hy).2.1 c hc hyc).1
      ((hQ y hy).2.1 c hc hyc).2).2)
    (fun y hy c hc hyc ↦ (hkey y hy (hεe 0 (.inl rfl) c hc).symm ((hQ y hy).2.2.1 c hc hyc).2
      ((hQ y hy).2.2.1 c hc hyc).1).2)
    (fun y hy c hc hyc ↦ (hkey y hy (hεe 1 (.inr rfl) c hc) ((hQ y hy).2.2.2 c hc hyc).1
      ((hQ y hy).2.2.2 c hc hyc).2).2)
  have := hcpt
  have hcount := ncard_setOf_isLocalMax_eq_ncard_setOf_isLocalMin_of_forall_exists_homeomorph_Ico
    (Module.finrank_self ℝ) hBm hXm hφ
  omega

end Ends

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ Ψ : ℝ → M → M}

/-- **The ends of the one-dimensional parametrized intersections cancel with signs.** Let
`(X₀, X₁)` be Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
boundaryless manifold, with orientation data `𝔬₀` and `𝔬₁`, and `Φ` a Morse–Smale family with
`(λ, y) ↦ Φ λ y` smooth, whose maps `Φ λ` have inverses `Ψ λ` with `(λ, w) ↦ Ψ λ w` smooth, and
whose pairs on the edges `λ = 0` and `λ = 1` are transverse. Between any critical point `p` of `f₀`
and any critical point `q` of `f₁`, the signs of the configurations broken at the target and at the
source, which the integral digon homotopy counts, add up to the signed count of the points of
`W^u_{X₀}(p) ∩ (Φ 0)⁻¹ (W^s_{X₁}(q))` minus that of the points of
`W^u_{X₀}(p) ∩ (Φ 1)⁻¹ (W^s_{X₁}(q))`. When `ind p = ind q` these are the endpoints of the
compactified one-dimensional parametrized intersection from `p` to `q`, oriented by `𝔬₀` and `𝔬₁`,
and the outgoing endpoints are as many as the incoming ones. -/
theorem finsum_mem_brokenDegreeOneSign_eq_parametrizedEdgeCoeff_sub
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
    (hΦΨ : ∀ s w, Φ s (Ψ s w) = w) (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁) :
    ∑ᶠ x ∈ morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q,
        hX₁.targetBrokenDegreeOneSign 𝔬₁ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q x +
      ∑ᶠ x ∈ morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q,
        hX₀.sourceBrokenDegreeOneSign 𝔬₀ (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) p q x =
      hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ 0 p q -
        hX₀.parametrizedEdgeCoeff hX₁ 𝔬₀ 𝔬₁ Φ 1 p q := by
  by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q
  swap
  · -- Between critical points of different indices nothing breaks, and the edge counts vanish.
    have hs : morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨h₁, h₂, -⟩ := (mem_morseSourceBrokenDegreeOneSet hX₀).1 hx
        omega
    have ht : morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨h₁, h₂, -⟩ := (mem_morseTargetBrokenDegreeOneSet hX₁).1 hx
        omega
    simp [hs, ht, hind]
  -- Record the points of the parametrized intersection on levels `c₀` below `p` and `c₁` above
  -- `q`, and count the ends of the compactified parametrized intersection with their orientation.
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ q)
  have hcount := ncard_add_ncard_eq_ncard_add_ncard h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge 𝔬₀ 𝔬₁
    hind hc₀ hgap₀ hc₁ hgap₁
  obtain ⟨hfs, hft, hf0, hf1⟩ := finite_ends h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ hedge hind hc₀ hgap₀
    hc₁ hgap₁
  have hεe (l : ℝ) (hl : l = 0 ∨ l = 1) (y : M)
      (hy : y ∈ hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) :=
    parametrizedEdgeSign_eq_one_or_eq_neg_one (𝔬₀.coord_mfderiv_chart p)
      (𝔬₁.coord_mfderiv_chart q) hedge hf₀ hind (op := 𝔬₀.orientation p)
      (oq := 𝔬₁.orientation q)
      ((mem_parametrizedPairSlice (z := (l, y))).2
        ⟨by rcases hl with rfl | rfl <;> simp, hy.1, hy.2⟩) hl
  rw [parametrizedEdgeCoeff_of_morseIndex_eq hind, parametrizedEdgeCoeff_of_morseIndex_eq hind,
    finsum_mem_eq_ncard_sub_ncard hft
      fun x hx ↦ targetBrokenDegreeOneSign_eq_one_or_eq_neg_one h h₁ hf₀ hf₁ 𝔬₀ 𝔬₁ hx,
    finsum_mem_eq_ncard_sub_ncard hfs
      fun x hx ↦ sourceBrokenDegreeOneSign_eq_one_or_eq_neg_one h h₀ hf₀ 𝔬₀ 𝔬₁ hx,
    finsum_mem_eq_ncard_sub_ncard hf0 (hεe 0 (.inl rfl)),
    finsum_mem_eq_ncard_sub_ncard hf1 (hεe 1 (.inr rfl))]
  omega

/-- **The boundary identity of the integral digon homotopy.** Under the hypotheses of
`IsParametrizedMorseSmalePair.finsum_mem_brokenDegreeOneSign_eq_parametrizedEdgeCoeff_sub`, the
signed degree-one map `K` of the rigid parametrized intersections, with coefficients in any ring
`R`, satisfies `∂₁ ∘ K + K ∘ ∂₀ = E₀ - E₁`, where `E₀` and `E₁` are the signed edge maps of the
edges `λ = 0` and `λ = 1`. -/
theorem signedMorseBoundary_comp_signedDegreeOneMap_add_eq_parametrizedEdgeMap_sub
    (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
    (hΦΨ : ∀ s w, Φ s (Ψ s w) = w) (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (𝔬₀ : MorseOrientation f₀ X₀) (𝔬₁ : MorseOrientation f₁ X₁) (R : Type*) [Ring R] :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
        (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R +
        signedDegreeOneMap (hX₀.parametrizedPairSlice hX₁ Φ)
          (hX₀.parametrizedPairDegreeOneSign hX₁ 𝔬₀ 𝔬₁ Φ) hf₁ R ∘ₗ
          hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ 0 hf₁ R - hX₀.parametrizedEdgeMap hX₁ 𝔬₀ 𝔬₁ Φ 1 hf₁ R :=
  (h.signedMorseBoundary_comp_signedDegreeOneMap_add_eq_iff hf₁ h₀ hf₀ h₁ hΦ.continuous
    fun _ _ _ z _ ↦ hΦ.mdifferentiable (by simp) z).2 fun p q ↦ by
      rw [LinearMap.sub_apply, Finsupp.sub_apply, parametrizedEdgeMap_single_apply,
        parametrizedEdgeMap_single_apply, one_mul, one_mul, ← Int.cast_add, ← Int.cast_sub,
        finsum_mem_brokenDegreeOneSign_eq_parametrizedEdgeCoeff_sub h h₀ h₁ hf₀ hf₁ hΦ hΨ hΨΦ hΦΨ
          hedge 𝔬₀ 𝔬₁ p q]

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
