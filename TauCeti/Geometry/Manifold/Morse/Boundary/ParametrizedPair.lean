/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.ParametrizedPair
public import TauCeti.Geometry.Manifold.Morse.Boundary.DegreeOneHomotopy
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Closure

/-!
# The ends of the one-dimensional parametrized intersections come in pairs

Let `f₀` and `f₁` be Morse functions on a compact boundaryless manifold `M`, with Morse–Smale
pseudo-gradients `X₀` and `X₁` adapted to them, and let `Φ : ℝ → M → M` be a family of maps,
with `(λ, y) ↦ Φ λ y` smooth, forming a Morse–Smale family
(`TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`). Suppose that each `Φ λ` has an
inverse `Ψ λ`, with `(λ, w) ↦ Ψ λ w` smooth, and that the pairs at the edges `λ = 0` and `λ = 1`
are transverse (`TauCeti.IsAdaptedPseudoGradient.HasTransverseEdges`): at every point `(λ, y)` of
a parametrized intersection with `λ = 0` or `λ = 1`, the derivative of `y ↦ Φ λ y` carries
`T_y W^u_{X₀}(a)` onto a subspace which, with the tangent space of `W^s_{X₁}(b)`, spans the tangent
space of `M`. For the transition maps of a family of continuations, the parametrized intersections
(`TauCeti.IsAdaptedPseudoGradient.parametrizedPairSlice`) are the spaces of digon trajectories
(`TauCeti.IsContinuationFamily.eventually_bijOn_morseDigonSlice`).

Between critical points `p` of `f₀` and `q` of `f₁` of the same index, the parametrized
intersection `S` from `p` to `q`, of the pairs `(λ, y)` with `λ ∈ [0, 1]`, `y ∈ W^u_{X₀}(p)` and
`Φ λ y ∈ W^s_{X₁}(q)`, is one-dimensional. This file proves that its four kinds of ends

* the configurations broken at the source: a trajectory of `X₀` from `p` to a critical point `a`
  with `ind p = ind a + 1`, followed by a point of the rigid parametrized intersection from `a` to
  `q`,
* the configurations broken at the target: a point of the rigid parametrized intersection from `p`
  to a critical point `b` with `ind b = ind q + 1`, followed by a trajectory of `X₁` from `b` to
  `q`,
* the points of `W^u_{X₀}(p) ∩ (Φ 0)⁻¹ (W^s_{X₁}(q))`, on the edge `λ = 0`, and
* the points of `W^u_{X₀}(p) ∩ (Φ 1)⁻¹ (W^s_{X₁}(q))`, on the edge `λ = 1`,

are evenly many in total (`IsParametrizedMorseSmalePair.even_ncard_ends_parametrizedPairSlice`).
For the transition maps of a family of continuations this is the evenness of the four kinds of ends
of the spaces of digon trajectories, which is exactly the digon identity `∂₁ ∘ K + K ∘ ∂₀ = F⁰ + F¹`
by the criterion
`IsContinuationFamily.eventually_morseBoundary_comp_morseDegreeOneMap_morseDigonSlice_add_eq_iff`.

The proof compactifies `S` as `Boundary/Pair/ChainMap.lean` compactifies the one-dimensional
intersections of a single pair. Choose a level `c₀` below `f₀ p` and above every critical value of
`f₀` below `f₀ p`, and a level `c₁` above `f₁ q` and below every critical value of `f₁` above
`f₁ q`. A point `z = (λ, y)` of `S` is recorded in `M × (ℝ × M) × M` by the triple of

* the point of the `X₀`-orbit of `y` on the level `max (f₀ y) c₀`,
* the pair `z` itself, and
* the point of the `X₁`-orbit of `Φ λ y` on the level `min (f₁ (Φ λ y)) c₁`.

The limits of records break at most once
(`IsParametrizedMorseSmalePair.closure_parametrizedPairSlice_subset`), at the source or at the
target, and finitely many broken records are added. The rigid points of the broken configurations
lie off the edges, since the edge pairs are transverse
(`IsAdaptedPseudoGradient.fst_mem_Ioo_of_manifoldMorseIndex_eq_add_one`), so the half-open gluing
charts of `TauCeti.Geometry.Manifold.Morse.Gluing.ParametrizedPair` apply there, while the edge
points of `S` have the half-open charts of `IsAdaptedPseudoGradient.exists_homeomorph_Ico_of_edge`.
Both transfer to the triple records (`TauCeti.exists_homeomorph_Ico_closure_of_homeomorph_Ico`).
The records of the points of `S` with `0 < λ < 1` form an open subset of the compactification and a
copy of a one-manifold
(`IsParametrizedMorseSmalePair.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold`). So the
compactification is a compact space locally modelled on the half-line whose endpoints are the four
kinds of ends, and they are evenly many (`TauCeti.even_ncard_of_forall_exists_homeomorph_Ico`).
They are also finitely many and collared in the compactification
(`IsParametrizedMorseSmalePair.finite_parametrizedEndRecords`,
`IsParametrizedMorseSmalePair.isCollared_parametrizedEndRecords`), which is how the
one-dimensional parametrized spaces of broken continuation trajectories get their collars
(`TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Collar`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `parametrizedRecord`: the record of a point of a parametrized intersection.
* `parametrizedSourceBrokenRecords`, `parametrizedTargetBrokenRecords`, `parametrizedEndRecords`:
  the records of the configurations broken at the source and at the target, and of all the ends.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsParametrizedMorseSmalePair`:

* `closure_parametrizedRecords_subset`: the limits of records are records of points or of broken
  configurations.
* `exists_nhds_homeomorph_of_fst_mem_Ioo`, `exists_homeomorph_Ico_of_mem_ends`: the local models
  of the compactified parametrized intersection, off the ends and at the ends.
* `exists_parametrizedRecord_eq_of_notMem_parametrizedEndRecords`,
  `parametrizedEndRecords_subset_closure`: the points of the compactification are the records of
  the points with `0 < λ < 1` and the records of the ends.
* `exists_nhds_homeomorph_of_notMem_parametrizedEndRecords`,
  `exists_homeomorph_Ico_of_mem_preimage_parametrizedEndRecords`: the same local models, as points
  of the compactification.
* `finite_parametrizedEndRecords`, `isCollared_parametrizedEndRecords`: the records of the ends
  are finitely many and collared in the compactified parametrized intersection.
* `even_ncard_ends_parametrizedPairSlice`:
  between critical points of equal index, the configurations broken at the source and at the
  target and the edge points are evenly many in total.

The oriented count of the ends, refining this parity, is
`TauCeti.Geometry.Manifold.Morse.Boundary.ParametrizedPair.SignedEnds`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (homotopic continuations give chain homotopic maps, by
  counting the ends of the one-dimensional moduli spaces of the family).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness and gluing of trajectories) and Chapter 6 (invariance of Morse homology
  by continuation).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-! ### The compactified parametrized intersection -/

section Records

variable (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
  (Φ : ℝ → M → M)

/-- The record of a point `z = (λ, y)` of a parametrized intersection: the point of the
`X₀`-orbit of `y` on the level `max (f₀ y) c₀`, the pair `z`, and the point of the `X₁`-orbit of
`Φ λ y` on the level `min (f₁ (Φ λ y)) c₁`. -/
noncomputable def parametrizedRecord (c₀ c₁ : ℝ) (z : ℝ × M) : M × (ℝ × M) × M :=
  (hX₀.upperLevelPoint c₀ z.2, z, hX₁.lowerLevelPoint c₁ (Φ z.1 z.2))

/-- The components of the record of a point of a parametrized intersection. -/
@[simp]
theorem parametrizedRecord_apply (c₀ c₁ : ℝ) (z : ℝ × M) :
    hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z =
      (hX₀.upperLevelPoint c₀ z.2, z, hX₁.lowerLevelPoint c₁ (Φ z.1 z.2)) :=
  (rfl)

/-- Distinct points of a parametrized intersection have distinct records. -/
theorem injective_parametrizedRecord (c₀ c₁ : ℝ) :
    Injective (hX₀.parametrizedRecord hX₁ Φ c₀ c₁) := fun z z' hzz' ↦ by
  simpa [parametrizedRecord_apply] using congrArg (fun w : M × (ℝ × M) × M ↦ w.2.1) hzz'

/-- The records of the configurations broken at the source: a point of a trajectory of `X₀` from
`p` to a critical point `a` on the level `c₀`, a point `z = (λ, y)` of the parametrized
intersection from `a` to `q`, and the point of the `X₁`-orbit of `Φ λ y` on the level
`min (f₁ (Φ λ y)) c₁`. -/
def parametrizedSourceBrokenRecords (p q : M) (c₀ c₁ : ℝ) : Set (M × (ℝ × M) × M) :=
  {w | ∃ a, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
    w.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧ f₀ w.1 = c₀ ∧
    w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ a q ∧
    w.2.2 = hX₁.lowerLevelPoint c₁ (Φ w.2.1.1 w.2.1.2)}

/-- The records of the configurations broken at the target: the point of the `X₀`-orbit of `y` on
the level `max (f₀ y) c₀`, a point `z = (λ, y)` of the parametrized intersection from `p` to a
critical point `b`, and a point of a trajectory of `X₁` from `b` to `q` on the level `c₁`. -/
def parametrizedTargetBrokenRecords (p q : M) (c₀ c₁ : ℝ) : Set (M × (ℝ × M) × M) :=
  {w | ∃ b, manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
    w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p b ∧ w.1 = hX₀.upperLevelPoint c₀ w.2.1.2 ∧
    w.2.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q ∧ f₁ w.2.2 = c₁}

/-- The records of the ends: of the configurations broken at the source or at the target, and of
the points of the parametrized intersection on the edges `λ = 0` and `λ = 1`. -/
noncomputable def parametrizedEndRecords (p q : M) (c₀ c₁ : ℝ) : Set (M × (ℝ × M) × M) :=
  (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
    hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) ∪
      (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
          {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = 0} ∪
        hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
          {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = 1})

variable {p q : M} {c₀ c₁ : ℝ}

/-- Membership in the records of the configurations broken at the source, unfolded. -/
theorem mem_parametrizedSourceBrokenRecords_iff {w : M × (ℝ × M) × M} :
    w ∈ hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ↔
      ∃ a, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
        w.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧ f₀ w.1 = c₀ ∧
        w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ a q ∧
        w.2.2 = hX₁.lowerLevelPoint c₁ (Φ w.2.1.1 w.2.1.2) :=
  Iff.rfl

/-- Membership in the records of the configurations broken at the target, unfolded. -/
theorem mem_parametrizedTargetBrokenRecords_iff {w : M × (ℝ × M) × M} :
    w ∈ hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁ ↔
      ∃ b, manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ q + 1 ∧
        w.2.1 ∈ hX₀.parametrizedPairSlice hX₁ Φ p b ∧ w.1 = hX₀.upperLevelPoint c₀ w.2.1.2 ∧
        w.2.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet q ∧ f₁ w.2.2 = c₁ :=
  Iff.rfl

/-- The records of the ends are those of the broken configurations and of the edge points. -/
theorem parametrizedEndRecords_def :
    hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ =
      (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
        hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) ∪
          (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
              {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = 0} ∪
            hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
              {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = 1}) :=
  (rfl)

/-- No configuration breaks both at the source and at the target. -/
theorem disjoint_parametrizedSourceBrokenRecords_parametrizedTargetBrokenRecords :
    Disjoint (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁)
      (hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) := by
  refine disjoint_left.2 ?_
  rintro w ⟨a, hpa, -, -, -, hz, -⟩ ⟨b, -, -, hz', -⟩
  exact (Flow.disjoint_unstableSet (x := p) (y := a) (by rintro rfl; omega)).notMem_of_mem_left
    (mem_parametrizedPairSlice.1 hz').2.1 (mem_parametrizedPairSlice.1 hz).2.1

/-- No record of a point of the parametrized intersection is a record of a broken
configuration. -/
theorem disjoint_parametrizedRecords_brokenRecords :
    Disjoint (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q)
      (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
        hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ (⟨a, hpa, -, -, -, hz', -⟩ | ⟨b, -, hbq, hz', -⟩)
  · exact (Flow.disjoint_unstableSet (x := p) (y := a) (by rintro rfl; omega)).notMem_of_mem_left
      (mem_parametrizedPairSlice.1 hz).2.1 (mem_parametrizedPairSlice.1 hz').2.1
  · exact (Flow.disjoint_stableSet (x := q) (y := b) (by rintro rfl; omega)).notMem_of_mem_left
      (mem_parametrizedPairSlice.1 hz).2.2 (mem_parametrizedPairSlice.1 hz').2.2

/-- The records of the configurations broken at the source are the images of the configurations
of `morseSourceBrokenDegreeOneSet`, moving the point of the trajectory from `p` to the level
`c₀`. -/
theorem parametrizedSourceBrokenRecords_eq_image (hc₀ : c₀ < f₀ p)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀) :
    hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ =
      (fun x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M) ↦
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ (Φ x.2.2.1 x.2.2.2))) ''
        morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q := by
  have h := hX₀.bijOn_levelPoint_morseTrajectorySlice_source
    (fun a ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (fun a z ↦ z ∈ hX₀.parametrizedPairSlice hX₁ Φ a q) hc₀ hgap₀
  ext w
  constructor
  · rintro ⟨a, hpa, hQ, hu, huc, hy, hw⟩
    obtain ⟨x, hx, hxw⟩ : (w.1, w.2.1) ∈ _ '' _ := h.surjOn ⟨a, hpa, hQ, hu, huc, hy⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxw
    refine ⟨x, (mem_morseSourceBrokenDegreeOneSet hX₀).2 hx, Prod.ext h₁ (Prod.ext h₂ ?_)⟩
    exact (congrArg (fun z : ℝ × M ↦ hX₁.lowerLevelPoint c₁ (Φ z.1 z.2)) h₂).trans hw.symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, hpa, hQ, hu, huc, hy⟩ :=
      h.mapsTo ((mem_morseSourceBrokenDegreeOneSet hX₀).1 hx)
    exact ⟨a, hpa, hQ, hu, huc, hy, rfl⟩

/-- Distinct configurations broken at the source have distinct records. -/
theorem injOn_parametrizedSourceBrokenRecords (hc₀ : c₀ < f₀ p)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀) :
    InjOn (fun x : criticalPoints 𝓘(ℝ, E) f₀ × M × (ℝ × M) ↦
        (hX₀.levelPoint c₀ x.2.1, x.2.2, hX₁.lowerLevelPoint c₁ (Φ x.2.2.1 x.2.2.2)))
      (morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q) :=
  fun _ hx _ hx' heq ↦ (hX₀.bijOn_levelPoint_morseTrajectorySlice_source
    (fun a ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ q = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (fun a z ↦ z ∈ hX₀.parametrizedPairSlice hX₁ Φ a q) hc₀ hgap₀).injOn
      ((mem_morseSourceBrokenDegreeOneSet hX₀).1 hx) ((mem_morseSourceBrokenDegreeOneSet hX₀).1 hx')
      (congrArg (fun w : M × (ℝ × M) × M ↦ (w.1, w.2.1)) heq)

/-- The records of the configurations broken at the target are the images of the configurations
of `morseTargetBrokenDegreeOneSet`, moving the point of the trajectory to `q` to the level `c₁`. -/
theorem parametrizedTargetBrokenRecords_eq_image (hc₁ : f₁ q < c₁)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x) :
    hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁ =
      (fun x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M ↦
        (hX₀.upperLevelPoint c₀ x.2.1.2, x.2.1, hX₁.levelPoint c₁ x.2.2)) ''
        morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q := by
  have h := hX₁.bijOn_levelPoint_morseTrajectorySlice_target
    (fun b ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (fun b z ↦ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p b) hc₁ hgap₁
  ext w
  constructor
  · rintro ⟨b, hQ, hbq, hy, hw, hu, huc⟩
    obtain ⟨x, hx, hxw⟩ : (w.2.1, w.2.2) ∈ _ '' _ := h.surjOn ⟨b, hQ, hbq, hy, hu, huc⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hxw
    refine ⟨x, (mem_morseTargetBrokenDegreeOneSet hX₁).2 hx, Prod.ext ?_ (Prod.ext h₁ h₂)⟩
    exact (congrArg (fun z : ℝ × M ↦ hX₀.upperLevelPoint c₀ z.2) h₁).trans hw.symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, hQ, hbq, hy, hu, huc⟩ :=
      h.mapsTo ((mem_morseTargetBrokenDegreeOneSet hX₁).1 hx)
    exact ⟨b, hQ, hbq, hy, rfl, hu, huc⟩

/-- Distinct configurations broken at the target have distinct records. -/
theorem injOn_parametrizedTargetBrokenRecords (hc₁ : f₁ q < c₁)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x) :
    InjOn (fun x : criticalPoints 𝓘(ℝ, E) f₁ × (ℝ × M) × M ↦
        (hX₀.upperLevelPoint c₀ x.2.1.2, x.2.1, hX₁.levelPoint c₁ x.2.2))
      (morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q) :=
  fun _ hx _ hx' heq ↦ (hX₁.bijOn_levelPoint_morseTrajectorySlice_target
    (fun b ↦ manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p + 1)
    (fun b z ↦ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p b) hc₁ hgap₁).injOn
      ((mem_morseTargetBrokenDegreeOneSet hX₁).1 hx) ((mem_morseTargetBrokenDegreeOneSet hX₁).1 hx')
      (congrArg (fun w : M × (ℝ × M) × M ↦ (w.2.1, w.2.2)) heq)

/-- The records of the points of an edge `λ = l`, `l ∈ [0, 1]`, are as many as the points of
`W^u_{X₀}(p) ∩ (Φ l)⁻¹ (W^s_{X₁}(q))`. -/
private theorem ncard_image_parametrizedRecord_edge {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = l}).ncard =
      (hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q).ncard := by
  have hedge : {z | z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ z.1 = l} =
      Prod.mk l '' (hX₀.flow.unstableSet p ∩ Φ l ⁻¹' hX₁.flow.stableSet q) := by
    ext ⟨l', y⟩
    simp only [mem_ofPred_eq, mem_parametrizedPairSlice, mem_image, mem_inter_iff, mem_preimage,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hy, hΦy⟩, rfl⟩
      exact ⟨y, ⟨hy, hΦy⟩, rfl, rfl⟩
    · rintro ⟨y, ⟨hy, hΦy⟩, rfl, rfl⟩
      exact ⟨⟨hl, hy, hΦy⟩, rfl⟩
  rw [hedge, ncard_image_of_injective _ fun z z' h ↦ congrArg (fun w ↦ w.2.1) h,
    ncard_image_of_injective _ (Prod.mk_right_injective l)]

/-- The closure of the records of a parametrized intersection is compact: the records lie in the
compact set of triples whose parameter is in `[0, 1]`. -/
theorem isCompact_closure_image_parametrizedRecord :
    IsCompact (closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
      hX₀.parametrizedPairSlice hX₁ Φ p q)) := by
  have hK : IsCompact (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ univ : Set (M × (ℝ × M) × M)) :=
    isCompact_univ.prod ((isCompact_Icc.prod isCompact_univ).prod isCompact_univ)
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨mem_univ _, ⟨(mem_parametrizedPairSlice.1 hz).1, mem_univ _⟩, mem_univ _⟩

variable (p q c₀ c₁) in
/-- The closure of the records of a parametrized intersection is a compact space. -/
private theorem compactSpace_closure_image_parametrizedRecord :
    CompactSpace (closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
      hX₀.parametrizedPairSlice hX₁ Φ p q)) :=
  isCompact_iff_compactSpace.1 (hX₀.isCompact_closure_image_parametrizedRecord hX₁ Φ)

/-- **Counting the ends through their records.** When finitely many, the records of the
configurations broken at the source and at the target and of the points on the two edges are as
many as the configurations broken at the source, those broken at the target, and the points of
`W^u_{X₀}(p) ∩ (Φ 0)⁻¹ (W^s_{X₁}(q))` and of `W^u_{X₀}(p) ∩ (Φ 1)⁻¹ (W^s_{X₁}(q))`. -/
private theorem ncard_ends_eq (hc₀ : c₀ < f₀ p)
    (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀) (hc₁ : f₁ q < c₁)
    (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)
    (hfin : (hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁).Finite) :
    (hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁).ncard =
      (morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q).ncard +
        (morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q).ncard +
        (hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q).ncard +
        (hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q).ncard := by
  rw [parametrizedEndRecords] at hfin ⊢
  rw [ncard_union_eq ?_ (hfin.subset subset_union_left) (hfin.subset subset_union_right),
    ncard_union_eq (hX₀.disjoint_parametrizedSourceBrokenRecords_parametrizedTargetBrokenRecords
      hX₁ Φ) (hfin.subset (subset_union_left.trans subset_union_left))
      (hfin.subset (subset_union_right.trans subset_union_left)),
    ncard_union_eq ?_ (hfin.subset (subset_union_left.trans subset_union_right))
      (hfin.subset (subset_union_right.trans subset_union_right)),
    hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ hc₀ hgap₀,
    (hX₀.injOn_parametrizedSourceBrokenRecords hX₁ Φ hc₀ hgap₀).ncard_image,
    hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁ hgap₁,
    (hX₀.injOn_parametrizedTargetBrokenRecords hX₁ Φ hc₁ hgap₁).ncard_image,
    hX₀.ncard_image_parametrizedRecord_edge hX₁ Φ (left_mem_Icc.2 zero_le_one),
    hX₀.ncard_image_parametrizedRecord_edge hX₁ Φ (right_mem_Icc.2 zero_le_one)]
  · ring
  · -- The parameter tells the two edges apart.
    refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨-, hz₀⟩, rfl⟩ ⟨z', ⟨-, hz₁⟩, hzz⟩
    obtain rfl : z' = z := congrArg (fun w : M × (ℝ × M) × M ↦ w.2.1) hzz
    exact zero_ne_one (hz₀.symm.trans hz₁)
  · -- The edge records are records of points of the parametrized intersection.
    exact (hX₀.disjoint_parametrizedRecords_brokenRecords hX₁ Φ).symm.mono_right
      (union_subset (image_mono fun _ hz ↦ hz.1) (image_mono fun _ hz ↦ hz.1))

end Records

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ Ψ : ℝ → M → M} {p q : M} {c₀ c₁ : ℝ}

/-- The records of the points of a parametrized intersection depend continuously on the point. -/
private theorem continuousOn_parametrizedRecord (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hΦ : Continuous (uncurry Φ)) (hc₀ : c₀ < f₀ p) (hc₁ : f₁ q < c₁) :
    ContinuousOn (hX₀.parametrizedRecord hX₁ Φ c₀ c₁) (hX₀.parametrizedPairSlice hX₁ Φ p q) :=
  ((hX₀.continuousOn_upperLevelPoint hc₀).comp continuous_snd.continuousOn fun _ hz ↦
    (mem_parametrizedPairSlice.1 hz).2.1).prodMk
      (continuousOn_id.prodMk ((hX₁.continuousOn_lowerLevelPoint hf₁ hc₁).comp
        hΦ.continuousOn fun _ hz ↦ (mem_parametrizedPairSlice.1 hz).2.2))

variable (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ) (h₀ : hX₀.IsMorseSmale)
  (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
  (hΦ : Continuous (uncurry Φ))
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q)
  (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ q < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₁, f₁ q < f₁ x → c₁ < f₁ x)

include h h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁

/-- **The limits of records of a one-dimensional parametrized intersection** are records of its
points or of configurations broken at the source or at the target. -/
theorem closure_parametrizedRecords_subset :
    closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q) ⊆
      hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q ∪
        (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
          hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  intro w hw
  obtain ⟨v, hvP, hvw⟩ := mem_closure_iff_seq_limit.1 hw
  choose x hxS hxv using hvP
  have hxS' (n : ℕ) := mem_parametrizedPairSlice.1 (hxS n)
  obtain rfl : (fun n ↦ hX₀.parametrizedRecord hX₁ Φ c₀ c₁ (x n)) = v := funext hxv
  set z := w.2.1
  have hx : Tendsto x atTop (𝓝 z) := ((continuous_fst.comp continuous_snd).tendsto w).comp hvw
  have hy : Tendsto (fun n ↦ (x n).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hx
  have hΦx : Tendsto (fun n ↦ Φ (x n).1 (x n).2) atTop (𝓝 (Φ z.1 z.2)) := (hΦ.tendsto z).comp hx
  have h₁w : Tendsto (fun n ↦ hX₀.upperLevelPoint c₀ (x n).2) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hvw
  have h₃w : Tendsto (fun n ↦ hX₁.lowerLevelPoint c₁ (Φ (x n).1 (x n).2)) atTop (𝓝 w.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto w).comp hvw
  -- Where the limit lies on `W^u_{X₀}(p)`, resp. its image on `W^s_{X₁}(q)`, the outer records
  -- are the limits.
  have hup (hz : z.2 ∈ hX₀.flow.unstableSet p) : w.1 = hX₀.upperLevelPoint c₀ z.2 :=
    tendsto_nhds_unique h₁w ((hX₀.continuousOn_upperLevelPoint hc₀ z.2 hz).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hy, .of_forall fun n ↦ (hxS' n).2.1⟩))
  have hlow (hz : Φ z.1 z.2 ∈ hX₁.flow.stableSet q) :
      w.2.2 = hX₁.lowerLevelPoint c₁ (Φ z.1 z.2) :=
    tendsto_nhds_unique h₃w ((hX₁.continuousOn_lowerLevelPoint hf₁ hc₁ _ hz).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hΦx, .of_forall fun n ↦ (hxS' n).2.2⟩))
  rcases h.closure_parametrizedPairSlice_subset h₀ h₁ hf₀ hf₁ hΦ hind
    (mem_closure_of_tendsto hx (.of_forall hxS)) with (hz | hz) | hz
  · obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
    exact Or.inl ⟨z, hz, Prod.ext (hup hzu).symm (Prod.ext rfl (hlow hzs).symm)⟩
  · -- Breaking at the source, at a critical point `a` below the level `c₀`.
    obtain ⟨a, ⟨haq, y, hy'⟩, hza⟩ := mem_iUnion₂.1 hz
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hza
    obtain ⟨-, hac⟩ := hX₀.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap₀ (by omega) hy'
    obtain ⟨hw₁, hw₁c⟩ := h₀.mem_of_tendsto_upperLevelPoint_of_mem_unstableSet hf₀
      (by omega) hzu hac hc₀ (fun n ↦ (hxS' n).2.1) hy h₁w
    exact Or.inr (Or.inl ⟨a, by omega, by omega, hw₁, hw₁c, hza, hlow hzs⟩)
  · -- Breaking at the target, at a critical point `b` above the level `c₁`.
    obtain ⟨b, ⟨hbp, y, hy'⟩, hzb⟩ := mem_iUnion₂.1 hz
    obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hzb
    obtain ⟨-, hcb⟩ := hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₁ (by omega) hy'
    obtain ⟨hw₃, hw₃c⟩ := h₁.mem_of_tendsto_lowerLevelPoint_of_mem_stableSet hf₁
      (by omega) hzs hc₁ hcb (fun n ↦ (hxS' n).2.2) hΦx h₃w
    exact Or.inr (Or.inr ⟨b, by omega, by omega, hzb, hup hzu, hw₃, hw₃c⟩)

omit hind in
/-- There are finitely many records of broken configurations. -/
theorem finite_parametrizedBrokenRecords
    (hΦd : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ))
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁) :
    (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
      hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁).Finite := by
  rw [hX₀.parametrizedSourceBrokenRecords_eq_image hX₁ Φ hc₀ hgap₀,
    hX₀.parametrizedTargetBrokenRecords_eq_image hX₁ Φ hc₁ hgap₁]
  have hfin {a b : M}
      (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ≤ manifoldMorseIndex 𝓘(ℝ, E) f₁ b) :=
    h.finite_parametrizedPairSlice h₀ h₁ hf₀ hf₁ hΦ (fun z _ ↦ hΦd z) hab
  exact ((finite_morseSourceBrokenDegreeOneSet h₀ hf₀ ⟨p, hp⟩ ⟨q, hq⟩ fun _ ha ↦
    hfin ha.ge).image _).union
      ((finite_morseTargetBrokenDegreeOneSet h₁ hf₁ ⟨p, hp⟩ ⟨q, hq⟩ fun _ hb ↦ hfin hb.ge).image _)

/-- The compactified space adds finitely many records to those of the points of the parametrized
intersection. -/
private theorem finite_closure_diff_parametrizedRecords
    (hΦd : MDifferentiable (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ))
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁) :
    (closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q) \
      hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q).Finite :=
  (h.finite_parametrizedBrokenRecords h₀ h₁ hf₀ hf₁ hΦ hc₀ hgap₀ hc₁ hgap₁ hΦd hp hq).subset
    fun _ hw ↦ (h.closure_parametrizedRecords_subset h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
      hw.1).resolve_left hw.2

/-- **The compactified parametrized intersection is one-dimensional off the edges.** The record
of a point `(λ, y)` of the parametrized intersection with `0 < λ < 1` has a neighbourhood in the
closure of the records homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_of_fst_mem_Ioo
    (hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (hz₁ : z.1 ∈ Ioo 0 1)
    (hw : hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z ∈
      closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q)) :
    ∃ N ∈ 𝓝 (⟨_, hw⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        hX₀.parametrizedPairSlice hX₁ Φ p q)),
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  -- The points with `0 < λ < 1` form a manifold modelled on a line `L`.
  obtain ⟨L, hL, C, -, -⟩ :=
    h.exists_parametrizedPairSlice_fst_mem_Ioo_isManifold hf₀ hΦ₁ ⟨z, hz, hz₁⟩
  let _ := C
  -- Their records are the records in the closure with `0 < λ < 1` which are not broken, an open
  -- subset of the closure.
  have hopen : IsOpen ((↑) ⁻¹' (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
      {z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q | z.1 ∈ Ioo 0 1}) : Set (closure
        (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q))) := by
    have heq : ((↑) ⁻¹' (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        {z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q | z.1 ∈ Ioo 0 1}) : Set (closure
          (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q))) =
        (↑) ⁻¹' ((fun w : M × (ℝ × M) × M ↦ w.2.1.1) ⁻¹' Ioo 0 1 ∩
          (hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁ ∪
            hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁)ᶜ) := by
      ext ⟨w, hw⟩
      simp only [mem_preimage, mem_inter_iff, mem_compl_iff]
      constructor
      · rintro ⟨x, ⟨hxS, hx₁⟩, rfl⟩
        exact ⟨hx₁, (hX₀.disjoint_parametrizedRecords_brokenRecords hX₁ Φ).notMem_of_mem_left
          (mem_image_of_mem _ hxS)⟩
      · rintro ⟨hw₁, hwB⟩
        obtain ⟨x, hxS, rfl⟩ :=
          (h.closure_parametrizedRecords_subset h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
            hw).resolve_right hwB
        exact ⟨x, ⟨hxS, hw₁⟩, rfl⟩
    rw [heq]
    exact ((isOpen_Ioo.preimage (by fun_prop)).inter
      (h.finite_parametrizedBrokenRecords h₀ h₁ hf₀ hf₁ hΦ hc₀ hgap₀ hc₁ hgap₁
        (hΦ₁.mdifferentiable one_ne_zero) hp hq).isClosed.isOpen_compl).preimage
      continuous_subtypeVal
  exact exists_nhds_homeomorph_of_leftInvOn (F := L) (by omega)
    ((continuousOn_parametrizedRecord hf₁ hΦ hc₀ hc₁).mono (sep_subset _ _))
    (continuous_fst.comp continuous_snd).continuousOn (fun _ _ ↦ rfl)
    ((image_mono (sep_subset _ _)).trans subset_closure) hopen hw ⟨z, ⟨hz, hz₁⟩, rfl⟩

/-- **The edge points are endpoints.** The record of a point of the parametrized intersection on
an edge `λ = 0` or `λ = 1`, at which the pair is transverse, has a neighbourhood in the closure of
the records homeomorphic to a half-open interval `[0, δ)`, by a homeomorphism sending `0` to it. -/
private theorem exists_homeomorph_Ico_of_edge_parametrizedRecord
    (hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁) {z : ℝ × M}
    (hz : z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q) (hedge : z.1 = 0 ∨ z.1 = 1)
    (hslice : (((⊥ : Submodule ℝ ℝ).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.unstableSet p) z.2))).map
          (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (uncurry Φ) z).toLinearMap : Submodule ℝ E) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₁.flow.stableSet q) (Φ z.1 z.2)) = ⊤) :
    ∃ hb : hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z ∈
        closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q),
      ∃ N ∈ 𝓝 (⟨_, hb⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
          hX₀.parametrizedPairSlice hX₁ Φ p q)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
            hX₀.parametrizedPairSlice hX₁ Φ p q)) = ⟨_, hb⟩ := by
  obtain ⟨N, δ, hδ, e, he, hNsub, hN⟩ :=
    hX₀.exists_homeomorph_Ico_of_edge hf₀ hΦ₁ hind hz hedge hslice
  -- The edge chart records a point by itself; the outer components of the records are continuous
  -- functions of it.
  refine exists_homeomorph_Ico_closure_of_homeomorph_Ico (fun w ↦ w.2.1)
    (hX₀.parametrizedRecord hX₁ Φ c₀ c₁) (by fun_prop)
    (continuousOn_parametrizedRecord hf₁ hΦ hc₀ hc₁) (fun _ _ ↦ rfl) rfl
    (eventually_nhdsWithin_of_forall fun v hv ↦ mem_image_of_mem _ hv.1) ?_ hδ e he hNsub hN
  filter_upwards [nhdsWithin_closure_le_nhdsWithin_insert (h.finite_closure_diff_parametrizedRecords
    h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ (hΦ₁.mdifferentiable one_ne_zero) hp hq) _
      self_mem_nhdsWithin] with w hw
  rcases hw with rfl | ⟨v, hv, rfl⟩
  exacts [⟨hz, rfl⟩, ⟨hv, rfl⟩]

/-- **A configuration broken at the source is an endpoint.** When the edge pairs are transverse,
the record of a configuration broken at the source lies in the closure of the records, and has a
neighbourhood there homeomorphic to a half-open interval `[0, δ)`, by a homeomorphism sending `0`
to it. -/
private theorem exists_homeomorph_Ico_of_mem_parametrizedSourceBrokenRecords
    (hΦs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁)
    (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    {w : M × (ℝ × M) × M} (hw : w ∈ hX₀.parametrizedSourceBrokenRecords hX₁ Φ p q c₀ c₁) :
    ∃ hb : w ∈ closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q),
      ∃ N ∈ 𝓝 (⟨w, hb⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
          hX₀.parametrizedPairSlice hX₁ Φ p q)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
            hX₀.parametrizedPairSlice hX₁ Φ p q)) = ⟨w, hb⟩ := by
  have hcont₀ : Continuous f₀ := hX₀.mdifferentiable.continuous
  -- Near `w`, the compactified space adds no broken record other than `w`.
  have hnear := nhdsWithin_closure_le_nhdsWithin_insert (h.finite_closure_diff_parametrizedRecords
    h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ (hΦs.mdifferentiable (by simp)) hp hq) w
      self_mem_nhdsWithin
  obtain ⟨a₁, z, w₃⟩ := w
  obtain ⟨a, hpa, hqa, ha₁, ha₁c, hz, hw₃⟩ := hw
  dsimp only at ha₁ ha₁c hz hw₃
  subst hw₃
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hpa' : p ≠ a := by rintro rfl; omega
  have hyc : f₀ z.2 < c₀ := (Flow.le_of_mem_unstableSet_of_antitone hzu
    hcont₀.continuousAt (hX₀.antitone_flow z.2)).trans_lt
      (ha₁c ▸ (hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ha₁).1)
  obtain ⟨N, δ, hδ, e, he, hNsub, hN⟩ := h.exists_homeomorph_Ico_of_source h₀ hf₀ hΦs hpa hqa ha₁
    hz (hX₀.fst_mem_Ioo_of_manifoldMorseIndex_eq_add_one hf₀ hqa hz
      (hedge.map_sup_span_mtangentConeAt_eq_top hz))
  -- The gluing chart records a point by its `X₀`-orbit on the level `c₀`; the third component of
  -- the records is a continuous function of the second.
  have hlow : ContinuousOn (fun v : M × (ℝ × M) ↦ hX₁.lowerLevelPoint c₁ (Φ v.2.1 v.2.2))
      (insert (a₁, z) {v | v.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ f₀ v.1 = f₀ a₁ ∧
        ∃ t, hX₀.flow t v.1 = v.2.2}) :=
    (hX₁.continuousOn_lowerLevelPoint hf₁ hc₁).comp (hΦ.comp continuous_snd).continuousOn
      fun v hv ↦ by
        rcases hv with rfl | hv
        exacts [hzs, (mem_parametrizedPairSlice.1 hv.1).2.2]
  refine exists_homeomorph_Ico_closure_of_homeomorph_Ico (fun Q ↦ (Q.1, Q.2.1))
    (fun v ↦ (v.1, v.2, hX₁.lowerLevelPoint c₁ (Φ v.2.1 v.2.2))) (by fun_prop)
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk hlow)) (fun _ _ ↦ rfl) rfl ?_ ?_ hδ e he
    hNsub hN
  · -- Near `(a₁, z)`, the points of the chart lie below the level `c₀`, so they are records.
    have hev : ∀ᶠ v in 𝓝 (a₁, z), f₀ v.2.2 < c₀ :=
      ((hcont₀.comp (continuous_snd.comp continuous_snd)).tendsto (a₁, z)).eventually
        (gt_mem_nhds hyc)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with v hv hvR
    obtain ⟨hvS, hv₁, t, ht⟩ := hvR.1.resolve_left hvR.2
    exact ⟨v.2, hvS, by rw [parametrizedRecord_apply, hX₀.upperLevelPoint_eq_of_flow_eq
      (mem_parametrizedPairSlice.1 hvS).2.1 hc₀ hv (hv₁.trans ha₁c) ht]⟩
  · -- Near the broken record, the records lie below the level `c₀` and come from the chart.
    have hev : ∀ᶠ Q in 𝓝 (a₁, z, hX₁.lowerLevelPoint c₁ (Φ z.1 z.2)), f₀ Q.2.1.2 < c₀ :=
      (((hcont₀.comp continuous_snd).comp (continuous_fst.comp continuous_snd)).tendsto
        _).eventually (gt_mem_nhds hyc)
    filter_upwards [hnear, nhdsWithin_le_nhds hev] with Q hQ hQc
    rcases hQ with rfl | ⟨x, hxS, rfl⟩
    · exact ⟨mem_insert _ _, rfl⟩
    · rw [parametrizedRecord_apply] at hQc ⊢
      exact ⟨Or.inr ⟨hxS, (hX₀.apply_upperLevelPoint_of_mem_unstableSet
        (mem_parametrizedPairSlice.1 hxS).2.1 hc₀ hQc).trans ha₁c.symm,
          hX₀.exists_flow_upperLevelPoint_eq c₀ x.2⟩, rfl⟩

/-- **A configuration broken at the target is an endpoint.** When the edge pairs are transverse
and the family has a smooth inverse family, the record of a configuration broken at the target lies
in the closure of the records, and has a neighbourhood there homeomorphic to a half-open interval
`[0, δ)`, by a homeomorphism sending `0` to it. -/
private theorem exists_homeomorph_Ico_of_mem_parametrizedTargetBrokenRecords
    (hΦs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
    (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁)
    (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    {w : M × (ℝ × M) × M} (hw : w ∈ hX₀.parametrizedTargetBrokenRecords hX₁ Φ p q c₀ c₁) :
    ∃ hb : w ∈ closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q),
      ∃ N ∈ 𝓝 (⟨w, hb⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
          hX₀.parametrizedPairSlice hX₁ Φ p q)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
            hX₀.parametrizedPairSlice hX₁ Φ p q)) = ⟨w, hb⟩ := by
  have hcont₁ : Continuous f₁ := hX₁.mdifferentiable.continuous
  -- Near `w`, the compactified space adds no broken record other than `w`.
  have hnear := nhdsWithin_closure_le_nhdsWithin_insert (h.finite_closure_diff_parametrizedRecords
    h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ (hΦs.mdifferentiable (by simp)) hp hq) w
      self_mem_nhdsWithin
  obtain ⟨w₁, z, a₂⟩ := w
  obtain ⟨b, hpb, hbq, hz, hw₁, ha₂, ha₂c⟩ := hw
  dsimp only at hz hw₁ ha₂ ha₂c
  subst hw₁
  obtain ⟨-, hzu, hzs⟩ := mem_parametrizedPairSlice.1 hz
  have hbq' : b ≠ q := by rintro rfl; omega
  have hyc : c₁ < f₁ (Φ z.1 z.2) :=
    (ha₂c ▸ (hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbq' ha₂).2).trans_le
      (Flow.le_of_mem_stableSet_of_antitone hzs hcont₁.continuousAt (hX₁.antitone_flow _))
  obtain ⟨N, δ, hδ, e, he, hNsub, hN⟩ := h.exists_homeomorph_Ico_of_target h₁ hf₀ hf₁
    (hΦs.mdifferentiable (by simp)) hΨ hΨΦ hΦΨ hbq hpb ha₂ hz
    (hX₀.fst_mem_Ioo_of_manifoldMorseIndex_eq_add_one hf₀ hpb hz
      (hedge.map_sup_span_mtangentConeAt_eq_top hz))
  -- The gluing chart records a point by the `X₁`-orbit of its image on the level `c₁`; the first
  -- component of the records is a continuous function of the second.
  have hup : ContinuousOn (fun v : M × (ℝ × M) ↦ hX₀.upperLevelPoint c₀ v.2.2)
      (insert (a₂, z) {v | v.2 ∈ hX₀.parametrizedPairSlice hX₁ Φ p q ∧ f₁ v.1 = f₁ a₂ ∧
        ∃ t, hX₁.flow t v.1 = Φ v.2.1 v.2.2}) :=
    (hX₀.continuousOn_upperLevelPoint hc₀).comp (continuous_snd.comp continuous_snd).continuousOn
      fun v hv ↦ by
        rcases hv with rfl | hv
        exacts [hzu, (mem_parametrizedPairSlice.1 hv.1).2.1]
  refine exists_homeomorph_Ico_closure_of_homeomorph_Ico (fun Q ↦ (Q.2.2, Q.2.1))
    (fun v ↦ (hX₀.upperLevelPoint c₀ v.2.2, v.2, v.1)) (by fun_prop)
    (hup.prodMk (continuousOn_snd.prodMk continuousOn_fst)) (fun _ _ ↦ rfl) rfl ?_ ?_ hδ e he
    hNsub hN
  · -- Near `(a₂, z)`, the images of the points of the chart lie above the level `c₁`, so they are
    -- records.
    have hev : ∀ᶠ v in 𝓝 (a₂, z), c₁ < f₁ (Φ v.2.1 v.2.2) :=
      ((hcont₁.comp (hΦ.comp continuous_snd)).tendsto (a₂, z)).eventually (lt_mem_nhds hyc)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with v hv hvR
    obtain ⟨hvS, hv₁, t, ht⟩ := hvR.1.resolve_left hvR.2
    exact ⟨v.2, hvS, by rw [parametrizedRecord_apply, hX₁.lowerLevelPoint_eq_of_flow_eq
      (mem_parametrizedPairSlice.1 hvS).2.2 hc₁ hv (hv₁.trans ha₂c) ht]⟩
  · -- Near the broken record, the images of the records lie above the level `c₁` and come from
    -- the chart.
    have hev : ∀ᶠ Q in 𝓝 (hX₀.upperLevelPoint c₀ z.2, z, a₂), c₁ < f₁ (Φ Q.2.1.1 Q.2.1.2) :=
      ((hcont₁.comp (hΦ.comp (continuous_fst.comp continuous_snd))).tendsto _).eventually
        (lt_mem_nhds hyc)
    filter_upwards [hnear, nhdsWithin_le_nhds hev] with Q hQ hQc
    rcases hQ with rfl | ⟨x, hxS, rfl⟩
    · exact ⟨mem_insert _ _, rfl⟩
    · rw [parametrizedRecord_apply] at hQc ⊢
      exact ⟨Or.inr ⟨hxS, (hX₁.apply_lowerLevelPoint_of_mem_stableSet
        (mem_parametrizedPairSlice.1 hxS).2.2 hc₁ hQc).trans ha₂c.symm,
          hX₁.exists_flow_lowerLevelPoint_eq c₁ (Φ x.1 x.2)⟩, rfl⟩

/-- **The ends are endpoints.** When the edge pairs are transverse and the family has a smooth
inverse family, the records of the configurations broken at the source or at the target and of the
points on the edges `λ = 0` and `λ = 1` lie in the closure of the records, and have neighbourhoods
there homeomorphic to half-open intervals `[0, δ)`, by homeomorphisms sending `0` to them. -/
theorem exists_homeomorph_Ico_of_mem_ends
    (hΦs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
    (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁)
    (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    {w : M × (ℝ × M) × M} (hw : w ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) :
    ∃ hb : w ∈ closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q),
      ∃ N ∈ 𝓝 (⟨w, hb⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
          hX₀.parametrizedPairSlice hX₁ Φ p q)),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
            hX₀.parametrizedPairSlice hX₁ Φ p q)) = ⟨w, hb⟩ := by
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦs.of_le (by simp)
  rcases hw with (hw | hw) | (⟨z, ⟨hz, hz₁⟩, rfl⟩ | ⟨z, ⟨hz, hz₁⟩, rfl⟩)
  · exact h.exists_homeomorph_Ico_of_mem_parametrizedSourceBrokenRecords h₀ h₁ hf₀ hf₁ hΦ hind
      hc₀ hgap₀ hc₁ hgap₁ hΦs hp hq hedge hw
  · exact h.exists_homeomorph_Ico_of_mem_parametrizedTargetBrokenRecords h₀ h₁ hf₀ hf₁ hΦ hind
      hc₀ hgap₀ hc₁ hgap₁ hΦs hΨ hΨΦ hΦΨ hp hq hedge hw
  · exact h.exists_homeomorph_Ico_of_edge_parametrizedRecord h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀
      hc₁ hgap₁ hΦ₁ hp hq hz (Or.inl hz₁) (hedge.map_sup_span_mtangentConeAt_eq_top hz (Or.inl hz₁))
  · exact h.exists_homeomorph_Ico_of_edge_parametrizedRecord h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀
      hc₁ hgap₁ hΦ₁ hp hq hz (Or.inr hz₁) (hedge.map_sup_span_mtangentConeAt_eq_top hz (Or.inr hz₁))

/-- **The interior of the compactified parametrized intersection.** A point of the closure of the
records which is not the record of an end is the record of a point `(λ, y)` of the parametrized
intersection with `0 < λ < 1`. -/
theorem exists_parametrizedRecord_eq_of_notMem_parametrizedEndRecords {w : M × (ℝ × M) × M}
    (hw : w ∈ closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q))
    (hx : w ∉ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) :
    ∃ z ∈ hX₀.parametrizedPairSlice hX₁ Φ p q, z.1 ∈ Ioo 0 1 ∧
      hX₀.parametrizedRecord hX₁ Φ c₀ c₁ z = w := by
  simp only [parametrizedEndRecords, mem_union, not_or] at hx
  obtain ⟨z, hz, rfl⟩ :=
    (h.closure_parametrizedRecords_subset h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁
      hw).resolve_right fun hw' ↦ hw'.elim hx.1.1 hx.1.2
  obtain ⟨⟨h0, h1⟩, -, -⟩ := mem_parametrizedPairSlice.1 hz
  exact ⟨z, hz, ⟨lt_of_le_of_ne h0 fun h0' ↦ hx.2.1 ⟨z, ⟨hz, h0'.symm⟩, rfl⟩,
    lt_of_le_of_ne h1 fun h1' ↦ hx.2.2 ⟨z, ⟨hz, h1'⟩, rfl⟩⟩, rfl⟩

/-- **The local models off the ends.** The points of the closure of the records that are not
records of ends are records of points `(λ, y)` with `0 < λ < 1`, so they have neighbourhoods
homeomorphic to open subsets of `ℝ`. -/
theorem exists_nhds_homeomorph_of_notMem_parametrizedEndRecords
    (hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ))
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁)
    (x : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q))
    (hx : (x : M × (ℝ × M) × M) ∉ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) :
    ∃ N ∈ 𝓝 x, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  obtain ⟨w, hw⟩ := x
  obtain ⟨z, hz, hz₁, rfl⟩ :=
    h.exists_parametrizedRecord_eq_of_notMem_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦ hind hc₀
      hgap₀ hc₁ hgap₁ hw hx
  exact h.exists_nhds_homeomorph_of_fst_mem_Ioo h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ hΦ₁
    hp hq hz hz₁ hw

variable (hΦs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
  (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
  (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
  (hp : p ∈ criticalPoints 𝓘(ℝ, E) f₀) (hq : q ∈ criticalPoints 𝓘(ℝ, E) f₁)
  (hedge : HasTransverseEdges hX₀ hX₁ Φ)

include hΦs hΨ hΨΦ hΦΨ hp hq hedge

/-- When the edge pairs are transverse and the family has a smooth inverse family, the records of
the ends lie in the closure of the records. -/
theorem parametrizedEndRecords_subset_closure :
    hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁ ⊆
      closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q) :=
  fun _ hw ↦ (h.exists_homeomorph_Ico_of_mem_ends h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ hΦs
    hΨ hΨΦ hΦΨ hp hq hedge hw).1

/-- **The local models at the ends.** When the edge pairs are transverse and the family has a
smooth inverse family, the records of the ends, as points of the closure of the records, have
half-open charts sending `0` to them. -/
theorem exists_homeomorph_Ico_of_mem_preimage_parametrizedEndRecords
    (x : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q))
    (hx : (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) :
    ∃ N ∈ 𝓝 x, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        hX₀.parametrizedPairSlice hX₁ Φ p q)) = x := by
  obtain ⟨_, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_ends h₀ h₁ hf₀ hf₁ hΦ hind hc₀
    hgap₀ hc₁ hgap₁ hΦs hΨ hΨΦ hΦΨ hp hq hedge hx
  exact ⟨N, hN, δ, hδ, e, he⟩

/-- **The ends of a one-dimensional parametrized intersection are finitely many.** When the edge
pairs are transverse and the family has a smooth inverse family, the records of the configurations
broken at the source or at the target and of the points on the edges `λ = 0` and `λ = 1` form a
finite set: they are the endpoints of the compact closure of the records, which is locally modelled
on the half-line (`TauCeti.finite_of_forall_exists_homeomorph_Ico`). -/
theorem finite_parametrizedEndRecords :
    (hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁).Finite := by
  have := compactSpace_closure_image_parametrizedRecord hX₀ hX₁ Φ p q c₀ c₁
  have := (finite_of_forall_exists_homeomorph_Ico (F := ℝ)
    (B := Subtype.val ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) (Module.finrank_self ℝ)
    (h.exists_homeomorph_Ico_of_mem_preimage_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦ hind hc₀
      hgap₀ hc₁ hgap₁ hΦs hΨ hΨΦ hΦΨ hp hq hedge)
    (h.exists_nhds_homeomorph_of_notMem_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀
      hc₁ hgap₁ (hΦs.of_le (by simp)) hp hq)).image ((↑) : closure
        (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q) →
          M × (ℝ × M) × M)
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 (h.parametrizedEndRecords_subset_closure h₀
    h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀ hc₁ hgap₁ hΦs hΨ hΨΦ hΦΨ hp hq hedge)] at this

/-- **The ends of a one-dimensional parametrized intersection are collared.** When the edge pairs
are transverse and the family has a smooth inverse family, the records of the ends, those of the
configurations broken at the source or at the target and of the points on the edges `λ = 0` and
`λ = 1`, have a collar in the closure of the records: an open embedding of their set times `[0, 1)`
into the closure which is the inclusion at depth `0`. The closure is a compact space modelled on
the half-line whose boundary is that set (`TauCeti.isCollared_of_forall_exists_homeomorph_Ico`). -/
theorem isCollared_parametrizedEndRecords :
    IsCollared (Subtype.val : {x : closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ ''
        hX₀.parametrizedPairSlice hX₁ Φ p q) |
          (x : M × (ℝ × M) × M) ∈ hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁} →
      closure (hX₀.parametrizedRecord hX₁ Φ c₀ c₁ '' hX₀.parametrizedPairSlice hX₁ Φ p q)) := by
  have := compactSpace_closure_image_parametrizedRecord hX₀ hX₁ Φ p q c₀ c₁
  exact isCollared_of_forall_exists_homeomorph_Ico (F := ℝ) (Module.finrank_self ℝ)
    (h.exists_homeomorph_Ico_of_mem_preimage_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦ hind hc₀
      hgap₀ hc₁ hgap₁ hΦs hΨ hΨΦ hΦΨ hp hq hedge)
    (h.exists_nhds_homeomorph_of_notMem_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦ hind hc₀ hgap₀
      hc₁ hgap₁ (hΦs.of_le (by simp)) hp hq)

end IsParametrizedMorseSmalePair

namespace IsParametrizedMorseSmalePair

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {Φ Ψ : ℝ → M → M}

/-- **The ends of a one-dimensional parametrized intersection come in pairs.** Let `(X₀, X₁)` be
Morse–Smale pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact boundaryless
manifold, and `Φ` a Morse–Smale family with `(λ, y) ↦ Φ λ y` smooth, whose maps `Φ λ` have inverses
`Ψ λ` with `(λ, w) ↦ Ψ λ w` smooth. Suppose that the pairs on the edges `λ = 0` and `λ = 1` are
transverse: at every point `(λ, y)` of a parametrized intersection from `a` to `b` with `λ = 0` or
`λ = 1`, the derivative of `y ↦ Φ λ y` carries `T_y W^u_{X₀}(a)` onto a subspace which, with the
tangent space of `W^s_{X₁}(b)`, spans the tangent space of `M`. Then between critical points `p`
of `f₀` and `q` of `f₁` of the same index, the configurations broken at the source, those broken at
the target, and the points of `W^u_{X₀}(p) ∩ (Φ 0)⁻¹ (W^s_{X₁}(q))` and of
`W^u_{X₀}(p) ∩ (Φ 1)⁻¹ (W^s_{X₁}(q))` are evenly many in total: they are the endpoints of the
compactified one-dimensional parametrized intersection from `p` to `q`. -/
theorem even_ncard_ends_parametrizedPairSlice (h : IsParametrizedMorseSmalePair hX₀ hX₁ Φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Φ))
    (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (uncurry Ψ)) (hΨΦ : ∀ s y, Ψ s (Φ s y) = y)
    (hΦΨ : ∀ s w, Φ s (Ψ s w) = w)
    (hedge : HasTransverseEdges hX₀ hX₁ Φ)
    (p : criticalPoints 𝓘(ℝ, E) f₀) (q : criticalPoints 𝓘(ℝ, E) f₁)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ q) :
    Even ((morseSourceBrokenDegreeOneSet f₁ (hX₀.parametrizedPairSlice hX₁ Φ) hX₀ p q).ncard +
      (morseTargetBrokenDegreeOneSet f₀ (hX₀.parametrizedPairSlice hX₁ Φ) hX₁ p q).ncard +
      (hX₀.flow.unstableSet p ∩ Φ 0 ⁻¹' hX₁.flow.stableSet q).ncard +
      (hX₀.flow.unstableSet p ∩ Φ 1 ⁻¹' hX₁.flow.stableSet q).ncard) := by
  have hΦc : Continuous (uncurry Φ) := hΦ.continuous
  have hΦ₁ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1 (uncurry Φ) := hΦ.of_le (by simp)
  -- Record the points of the parametrized intersection on levels `c₀` below `p` and `c₁` above
  -- `q`.
  obtain ⟨c₀, hc₀, hgap₀⟩ := hf₀.exists_lt_forall_lt (f₀ p)
  obtain ⟨c₁, hc₁, hgap₁⟩ := hf₁.exists_gt_forall_gt (f₁ q)
  -- The closure of the records is a compact space locally modelled on the half-line, whose
  -- endpoints are the ends: the broken records and the records on the edges.
  have := compactSpace_closure_image_parametrizedRecord hX₀ hX₁ Φ p q c₀ c₁
  have hE := even_ncard_of_forall_exists_homeomorph_Ico (F := ℝ)
    (B := Subtype.val ⁻¹' hX₀.parametrizedEndRecords hX₁ Φ p q c₀ c₁) (Module.finrank_self ℝ)
    (h.exists_homeomorph_Ico_of_mem_preimage_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦc hind hc₀
      hgap₀ hc₁ hgap₁ hΦ hΨ hΨΦ hΦΨ p.property q.property hedge)
    (h.exists_nhds_homeomorph_of_notMem_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦc hind hc₀ hgap₀
      hc₁ hgap₁ hΦ₁ p.property q.property)
  -- Count the ends through their records.
  rwa [ncard_preimage_of_injective_subset_range Subtype.val_injective (by
      rw [Subtype.range_coe]
      exact h.parametrizedEndRecords_subset_closure h₀ h₁ hf₀ hf₁ hΦc hind hc₀ hgap₀ hc₁ hgap₁ hΦ
        hΨ hΨΦ hΦΨ p.property q.property hedge),
    hX₀.ncard_ends_eq hX₁ Φ hc₀ hgap₀ hc₁ hgap₁ (h.finite_parametrizedEndRecords h₀ h₁ hf₀ hf₁ hΦc
      hind hc₀ hgap₀ hc₁ hgap₁ hΦ hΨ hΨΦ hΦΨ p.property q.property hedge)] at hE

end IsParametrizedMorseSmalePair

end IsAdaptedPseudoGradient

end TauCeti
