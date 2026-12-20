/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.Gluing.Map
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.Morse.Prod
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Rigid
import TauCeti.Geometry.Manifold.Morse.Stable.Pair.Prod

/-!
# The compactified one-dimensional intersections along a Morse–Smale map

Let `f₀` be a Morse function on a compact boundaryless manifold `M`, `f₁` one on `M'`, `X₀` and
`X₁` Morse–Smale pseudo-gradients adapted to them, and `φ : M → M'` a smooth map which is
Morse–Smale for `(X₀, X₁)` (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). When
`ind p = ind r + 1`, the intersection `S = W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` of the continuation
trajectories along `φ` is one-dimensional. This file compactifies it by the configurations broken
once, and shows that these form a finite collared boundary. For the identity of `M`, these give
the results of `TauCeti.Geometry.Manifold.Morse.Boundary.Pair.ChainMap`.

The compactification is built inside `M × M × M'`. Choose a level `c₀` below `f₀ p` and above
every critical value of `f₀` below `f₀ p`, and a level `c₁` above `f₁ r` and below every critical
value of `f₁` above `f₁ r`. A point `x` of `S` is recorded by the triple of

* the point of its `X₀`-orbit on the level `max (f₀ x) c₀`,
* the point `x` itself, and
* the point of the `X₁`-orbit of `φ x` on the level `min (f₁ (φ x)) c₁`

(`TauCeti.IsAdaptedPseudoGradient.mapRecord`). Both outer points depend continuously on `x`, so
the records of the points of `S` form a copy of `S`, hence a one-manifold. A limit of points of `S`
breaks at most once (`IsMorseSmaleMap.closure_unstableSet_inter_preimage_stableSet_subset`): at
the source, along a trajectory of `X₀` from `p` to a critical point `a`, whose point on the level
`c₀` is the limit of the first components; or at the target, along a trajectory of `X₁` from a
critical point `b` to `r`, whose point on the level `c₁` is the limit of the third components.
There are finitely many such configurations, built from rigid trajectories and rigid
intersections along `φ`.

Near a broken configuration, the half-open gluing charts along `φ`
(`IsMorseSmaleMap.exists_homeomorph_Ico_of_source`,
`IsMorseSmaleMap.exists_homeomorph_Ico_of_target`) record a point `x` of `S` by the point of the
orbit of `(x, φ x)` under the product field `(X₀, -X₁)` on a fixed level of `f₀ ∘ fst - f₁ ∘ snd`.
Near the broken configuration the two records determine each other. The outer components of the
triple are level points of points of the product orbit, continuous along a trajectory crossing
the level (`TauCeti.IsAdaptedPseudoGradient.tendsto_levelPoint`). Conversely, by compactness, the
limits of the points of the product orbits along records tending to the broken one lie on the
broken configuration, since these orbits break at the corner `(a, r)` (or `(p, b)`) of the product
(`IsMorseSmale.mem_of_tendsto_upperLevelPoint_of_mem_unstableSet` for `(X₀, -X₁)`). The charts
thus transfer to the closure of the records, whose boundary is therefore collared
(`TauCeti.isCollared_of_forall_exists_homeomorph_Ico`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `mapRecord`: the record of a point of the intersection along `φ`.
* `sourceBrokenMapRecords`, `targetBrokenMapRecords`: the records of the configurations broken at
  the source and at the target.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`:

* `closure_unstableSet_inter_preimage_stableSet_subset`: the limits of points of a
  one-dimensional intersection along `φ` break at most once.
* `closure_mapRecords_subset`: the limits of records are records of points of the intersection
  or of broken configurations.
* `finite_brokenMapRecords`: there are finitely many records of broken configurations.
* `exists_nhds_homeomorph_of_mem_mapRecords`,
  `exists_homeomorph_Ico_of_mem_sourceBrokenMapRecords`,
  `exists_homeomorph_Ico_of_mem_targetBrokenMapRecords`: the local models of the compactified
  intersection, with the records of broken configurations as its endpoints.
* `isCollared_closure_diff_mapRecords`: the records of broken configurations are a collared
  boundary of the compactified intersection.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the spaces of
  continuation trajectories along a map and the direct maps).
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
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']

namespace IsAdaptedPseudoGradient

/-! ### Records of the points of an intersection along a map -/

section Records

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (φ : M → M')
  (hX₁ : IsAdaptedPseudoGradient f₁ X₁)

/-- The record of a point `x` of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`: the point of its `X₀`-orbit on
the level `max (f₀ x) c₀`, the point itself, and the point of the `X₁`-orbit of `φ x` on the level
`min (f₁ (φ x)) c₁`. -/
noncomputable def mapRecord (c₀ c₁ : ℝ) (x : M) : M × M × M' :=
  (hX₀.upperLevelPoint c₀ x, x, hX₁.lowerLevelPoint c₁ (φ x))

/-- The record of a point is the triple of its upper level point, itself and the lower level point
of its image. -/
@[simp]
theorem mapRecord_apply (c₀ c₁ : ℝ) (x : M) :
    hX₀.mapRecord φ hX₁ c₀ c₁ x =
      (hX₀.upperLevelPoint c₀ x, x, hX₁.lowerLevelPoint c₁ (φ x)) :=
  (rfl)

/-- The records of the configurations along `φ` broken at the source, for a critical point `a` with
`ind p = ind a + 1 = ind r + 1`: a point of a trajectory of `X₀` from `p` to `a` on the level `c₀`,
a point `y` of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(r)`, and the point of the `X₁`-orbit of `φ y` on the
level `min (f₁ (φ y)) c₁`. -/
def sourceBrokenMapRecords (p : M) (r : M') (c₀ c₁ : ℝ) : Set (M × M × M') :=
  {w | ∃ a, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
    manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E') f₁ r ∧
    w.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧ f₀ w.1 = c₀ ∧
    w.2.1 ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
    w.2.2 = hX₁.lowerLevelPoint c₁ (φ w.2.1)}

/-- The records of the configurations along `φ` broken at the target, for a critical point `b` with
`ind p = ind b = ind r + 1`: the point of the `X₀`-orbit of a point `y` of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(b)` on the level `max (f₀ y) c₀`, the point `y`, and a point of a
trajectory of `X₁` from `b` to `r` on the level `c₁`. -/
def targetBrokenMapRecords (p : M) (r : M') (c₀ c₁ : ℝ) : Set (M × M × M') :=
  {w | ∃ b, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ b ∧
    manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 ∧
    w.2.1 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b ∧
    w.1 = hX₀.upperLevelPoint c₀ w.2.1 ∧
    w.2.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r ∧ f₁ w.2.2 = c₁}

/-- No record is both the record of a configuration along `φ` broken at the source and that of one
broken at the target. -/
theorem disjoint_sourceBrokenMapRecords_targetBrokenMapRecords (p : M) (r : M') (c₀ c₁ : ℝ) :
    Disjoint (hX₀.sourceBrokenMapRecords φ hX₁ p r c₀ c₁)
      (hX₀.targetBrokenMapRecords φ hX₁ p r c₀ c₁) := by
  refine disjoint_left.2 ?_
  rintro w ⟨a, hpa, -, -, -, hy, -⟩ ⟨b, -, -, hy', -⟩
  exact (Flow.disjoint_unstableSet (x := p) (y := a) (by rintro rfl; omega)).notMem_of_mem_left
    hy'.1 hy.1

variable {p : M} {r : M'} {c₀ c₁ : ℝ}

/-- Membership in the records of the configurations along `φ` broken at the source, unfolded. -/
theorem mem_sourceBrokenMapRecords_iff {w : M × M × M'} :
    w ∈ hX₀.sourceBrokenMapRecords φ hX₁ p r c₀ c₁ ↔
      ∃ a, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E') f₁ r ∧
        w.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧ f₀ w.1 = c₀ ∧
        w.2.1 ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        w.2.2 = hX₁.lowerLevelPoint c₁ (φ w.2.1) :=
  Iff.rfl

/-- Membership in the records of the configurations along `φ` broken at the target, unfolded. -/
theorem mem_targetBrokenMapRecords_iff {w : M × M × M'} :
    w ∈ hX₀.targetBrokenMapRecords φ hX₁ p r c₀ c₁ ↔
      ∃ b, manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ b ∧
        manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 ∧
        w.2.1 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b ∧
        w.1 = hX₀.upperLevelPoint c₀ w.2.1 ∧
        w.2.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r ∧ f₁ w.2.2 = c₁ :=
  Iff.rfl

/-- No record of a point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` is the record of a broken
configuration. -/
theorem disjoint_mapRecords_brokenMapRecords :
    Disjoint (hX₀.mapRecord φ hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))
      (hX₀.sourceBrokenMapRecords φ hX₁ p r c₀ c₁ ∪
        hX₀.targetBrokenMapRecords φ hX₁ p r c₀ c₁) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ (⟨a, hpa, -, -, -, hya, -⟩ | ⟨b, -, hbr, hyb, -⟩)
  · exact (Flow.disjoint_unstableSet (x := p) (y := a) (by rintro rfl; omega)).notMem_of_mem_left
      hy.1 hya.1
  · exact (Flow.disjoint_stableSet (x := r) (y := b) (by rintro rfl; omega)).notMem_of_mem_left
      hy.2 hyb.2

end Records

/-! ### Level points along an orbit -/

namespace IsMorseSmaleMap

variable {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x} {hX₀ : IsAdaptedPseudoGradient f₀ X₀}
  {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {φ : M → M'} {p : M} {r : M'} {c₀ c₁ : ℝ}

/-- **The ends of one-dimensional intersections along a Morse–Smale map are once broken.** Let `φ`
be a continuous Morse–Smale map for Morse–Smale pseudo-gradients `X₀` and `X₁` adapted to Morse
functions, and `ind p = ind r + 1`. Besides `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` itself, its closure
meets only

* the intersections `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(r)` for the points `a` with `ind a = ind r`
  reached by a trajectory of `X₀` from `p`, and
* the intersections `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(b)` for the points `b` with `ind b = ind p` from
  which a trajectory of `X₁` runs to `r`. -/
theorem closure_unstableSet_inter_preimage_stableSet_subset (h : IsMorseSmaleMap hX₀ hX₁ φ)
    (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E') f₁) (hφ : Continuous φ)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1) :
    closure (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) ⊆
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) ∪
        (⋃ a ∈ {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E') f₁ r ∧
            (hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a).Nonempty},
          hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r) ∪
        (⋃ b ∈ {b | manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₀ p ∧
            (hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r).Nonempty},
          hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b) := by
  intro y hy
  -- The backward orbit of `y` for `X₀` and the forward orbit of `φ y` for `X₁` converge to
  -- critical points `a` and `b`, with `ind b ≤ ind a` since `φ` is Morse–Smale.
  obtain ⟨a, -, hya⟩ := hX₀.exists_tendsto_atBot y
  obtain ⟨b, -, hyb⟩ := hX₁.exists_tendsto_atTop (φ y)
  have hya : y ∈ hX₀.flow.unstableSet a := Flow.mem_unstableSet.2 hya
  have hyb : φ y ∈ hX₁.flow.stableSet b := Flow.mem_stableSet.2 hyb
  have hba := h.manifoldMorseIndex_le hf₀ ⟨y, hya, hyb⟩
  have hyU : y ∈ closure (hX₀.flow.unstableSet p) := closure_mono inter_subset_left hy
  have hyS : φ y ∈ closure (hX₁.flow.stableSet r) :=
    hφ.closure_preimage_subset _ (closure_mono inter_subset_right hy)
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, exists_prop]
  -- At most one end breaks, since the index can only drop at the source and rise at the target,
  -- and the indices of `p` and `r` differ by one.
  by_cases hap : a = p
  · subst hap
    by_cases hbr : b = r
    · subst hbr
      exact Or.inl (Or.inl ⟨hya, hyb⟩)
    have hlt := h₁.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₁ hbr
      ⟨φ y, hyS, hyb⟩
    refine Or.inr ⟨b, ⟨by omega, ?_⟩, hya, hyb⟩
    exact h₁.nonempty_unstableSet_inter_stableSet_of_mem_closure_stableSet_inter_stableSet hf₁ hbr
      (by omega) ⟨φ y, hyS, hyb⟩
  · have hlt := h₀.manifoldMorseIndex_lt_of_mem_closure_unstableSet_inter_unstableSet hf₀ hap
      ⟨y, hyU, hya⟩
    by_cases hbr : b = r
    · subst hbr
      refine Or.inl (Or.inr ⟨a, ⟨by omega, ?_⟩, hya, hyb⟩)
      exact h₀.nonempty_unstableSet_inter_stableSet_of_mem_closure_unstableSet_inter_unstableSet
        hf₀ hap (by omega) ⟨y, hyU, hya⟩
    have := h₁.manifoldMorseIndex_lt_of_mem_closure_stableSet_inter_stableSet hf₁ hbr
      ⟨φ y, hyS, hyb⟩
    omega

/-! ### The compactified intersection -/

variable (h : IsMorseSmaleMap hX₀ hX₁ φ) (h₀ : hX₀.IsMorseSmale) (h₁ : hX₁.IsMorseSmale)
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
  (hind : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
  (hc₀ : c₀ < f₀ p) (hgap₀ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f₀, f₀ x < f₀ p → f₀ x < c₀)
  (hc₁ : f₁ r < c₁) (hgap₁ : ∀ x ∈ criticalPoints 𝓘(ℝ, E') f₁, f₁ r < f₁ x → c₁ < f₁ x)

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The limits of records of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`**, for `ind p = ind r + 1`, are
records of its points or of configurations broken at the source or at the target. -/
theorem closure_mapRecords_subset (hφ : Continuous φ) :
    closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) ⊆
      hX₀.mapRecord φ hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) ∪
        (hX₀.sourceBrokenMapRecords φ hX₁ p r c₀ c₁ ∪
          hX₀.targetBrokenMapRecords φ hX₁ p r c₀ c₁) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  have := Manifold.metrizableSpace 𝓘(ℝ, E') M'
  set S := hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r
  intro q hq
  obtain ⟨v, hvP, hvq⟩ := mem_closure_iff_seq_limit.1 hq
  choose x hxS hxv using hvP
  obtain rfl : (fun n ↦ hX₀.mapRecord φ hX₁ c₀ c₁ (x n)) = v := funext hxv
  set y := q.2.1
  have hx : Tendsto x atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto q).comp hvq
  have hφx : Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (φ y)) := (hφ.tendsto y).comp hx
  have h₁q : Tendsto (fun n ↦ hX₀.upperLevelPoint c₀ (x n)) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hvq
  have h₃q : Tendsto (fun n ↦ hX₁.lowerLevelPoint c₁ (φ (x n))) atTop (𝓝 q.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto q).comp hvq
  -- Where the limit lies on `W^u_{X₀}(p)`, resp. `φ⁻¹ W^s_{X₁}(r)`, its records are the limits.
  have hup (hy : y ∈ hX₀.flow.unstableSet p) : q.1 = hX₀.upperLevelPoint c₀ y :=
    tendsto_nhds_unique h₁q ((hX₀.continuousOn_upperLevelPoint hc₀ y hy).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx, .of_forall fun n ↦ (hxS n).1⟩))
  have hlow (hy : φ y ∈ hX₁.flow.stableSet r) : q.2.2 = hX₁.lowerLevelPoint c₁ (φ y) :=
    tendsto_nhds_unique h₃q ((hX₁.continuousOn_lowerLevelPoint hf₁ hc₁ (φ y) hy).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hφx, .of_forall fun n ↦ (hxS n).2⟩))
  rcases h.closure_unstableSet_inter_preimage_stableSet_subset h₀ h₁ hf₀ hf₁ hφ hind
    (mem_closure_of_tendsto hx (.of_forall hxS)) with (hy | hy) | hy
  · exact Or.inl ⟨y, hy, Prod.ext (hup hy.1).symm (Prod.ext rfl (hlow hy.2).symm)⟩
  · -- Breaking at the source, at a critical point `a` below the level `c₀`.
    obtain ⟨a, ⟨har, z, hz⟩, hya⟩ := mem_iUnion₂.1 hy
    obtain ⟨-, hac⟩ := hX₀.ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one hgap₀ (by omega) hz
    obtain ⟨hq₁, hq₁c⟩ := h₀.mem_of_tendsto_upperLevelPoint_of_mem_unstableSet hf₀
      (by omega) hya.1 hac hc₀ (fun n ↦ (hxS n).1) hx h₁q
    exact Or.inr (Or.inl ⟨a, by omega, har, hq₁, hq₁c, hya, hlow hya.2⟩)
  · -- Breaking at the target, at a critical point `b` above the level `c₁`.
    obtain ⟨b, ⟨hbp, z, hz⟩, hyb⟩ := mem_iUnion₂.1 hy
    obtain ⟨-, hcb⟩ := hX₁.ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one hgap₁ (by omega) hz
    obtain ⟨hq₃, hq₃c⟩ := h₁.mem_of_tendsto_lowerLevelPoint_of_mem_stableSet hf₁
      (by omega) hyb.2 hc₁ hcb (fun n ↦ (hxS n).2) hφx h₃q
    exact Or.inr (Or.inr ⟨b, by omega, by omega, hyb, hup hyb.1, hq₃, hq₃c⟩)

include h h₀ h₁ hf₀ hf₁ in
/-- There are finitely many records of configurations along a Morse–Smale map `φ` of class `C¹`
broken once, at the source or at the target. -/
theorem finite_brokenMapRecords (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) :
    (hX₀.sourceBrokenMapRecords φ hX₁ p r c₀ c₁ ∪
      hX₀.targetBrokenMapRecords φ hX₁ p r c₀ c₁).Finite := by
  -- The rigid intersections along `φ` are finite.
  have hrig {a : M} {b : M'} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ a = 0)
      (hb : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ b = 0)
      (hab : manifoldMorseIndex 𝓘(ℝ, E) f₀ a ≤ manifoldMorseIndex 𝓘(ℝ, E') f₁ b) :
      (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b).Finite :=
    finite_unstableSet_inter_preimage_stableSet (φ := ⟨φ, hφ.continuous⟩) h h₀ h₁ hf₀ hf₁ hφ
      (p := ⟨a, mem_criticalPoints_iff_mfderiv_eq_zero.2 ha⟩)
      (r := ⟨b, mem_criticalPoints_iff_mfderiv_eq_zero.2 hb⟩) hab
  refine Finite.union ?_ ?_
  · -- A record broken at the source is made of a point of one of finitely many trajectories of
    -- `X₀` on the level `c₀` and a point of a rigid intersection.
    refine ((hf₀.finite_criticalPoints.subset (inter_subset_left (t :=
      {a | manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E') f₁ r ∧
        (hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r).Nonempty}))).biUnion
      fun a ha ↦ ((h₀.finite_unstableSet_inter_stableSet_inter_level hf₀ ha.2.1 c₀).prod
        (hrig (mem_criticalPoints_iff_mfderiv_eq_zero.1 ha.1)
          (hX₁.mfderiv_eq_zero_of_mem_stableSet ha.2.2.2.some_mem.2) ha.2.2.1.le)).image
        fun v : M × M ↦ (v.1, v.2, hX₁.lowerLevelPoint c₁ (φ v.2))).subset ?_
    rintro w ⟨a, hpa, har, hw₁, hw₁c, hy, hw₃⟩
    refine mem_iUnion₂.2 ⟨a, ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2
      (hX₀.mfderiv_eq_zero_of_mem_stableSet hw₁.2), hpa, har, w.2.1, hy⟩,
      (w.1, w.2.1), ⟨⟨hw₁, hw₁c⟩, hy⟩, Prod.ext rfl (Prod.ext rfl hw₃.symm)⟩
  · -- A record broken at the target is made of a point of a rigid intersection and a point of one
    -- of finitely many trajectories of `X₁` on the level `c₁`.
    refine ((hf₁.finite_criticalPoints.subset (inter_subset_left (t :=
      {b | manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E') f₁ b ∧
        manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1 ∧
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b).Nonempty}))).biUnion
      fun b hb ↦ ((hrig (hX₀.mfderiv_eq_zero_of_mem_unstableSet hb.2.2.2.some_mem.1)
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hb.1) hb.2.1.le).prod
        (h₁.finite_unstableSet_inter_stableSet_inter_level hf₁ hb.2.2.1 c₁)).image
        fun v : M × M' ↦ (hX₀.upperLevelPoint c₀ v.1, v.1, v.2)).subset ?_
    rintro w ⟨b, hpb, hbr, hy, hw₁, hw₃, hw₃c⟩
    refine mem_iUnion₂.2 ⟨b, ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2
      (hX₁.mfderiv_eq_zero_of_mem_unstableSet hw₃.1), hpb, hbr, w.2.1, hy⟩,
      (w.2.1, w.2.2), ⟨hy, hw₃, hw₃c⟩, Prod.ext hw₁.symm rfl⟩

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- The compactified intersection adds finitely many records to those of its points. -/
private theorem finite_closure_diff_mapRecords (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ) :
    (closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) \
      hX₀.mapRecord φ hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)).Finite :=
  (h.finite_brokenMapRecords h₀ h₁ hf₀ hf₁ hφ).subset fun _ hw ↦
    (h.closure_mapRecords_subset h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ hφ.continuous
      hw.1).resolve_left hw.2

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The compactified intersection is one-dimensional at unbroken records.** For a Morse–Smale
map `φ` of class `C¹`, every record of a point of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` has a
neighbourhood in the closure of the records homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_of_mem_mapRecords (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ)
    {q : M × M × M'} (hq : q ∈ closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)))
    (hqP : q ∈ hX₀.mapRecord φ hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) :
    ∃ N ∈ 𝓝 (⟨q, hq⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))),
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  obtain ⟨x₀, hx₀, rfl⟩ := hqP
  -- The records of the points of `S`, read back by their second component, form a copy of the
  -- manifold `S`, modelled on a line `L`.
  obtain ⟨L, hL, C, -, -⟩ :=
    h.exists_unstableSet_inter_preimage_stableSet_isManifold hf₀ hφ ⟨x₀, hx₀⟩
  let _ := C
  exact exists_nhds_homeomorph_of_leftInvOn (F := L) (by omega)
    (((hX₀.continuousOn_upperLevelPoint hc₀).mono inter_subset_left).prodMk
      (continuousOn_id.prodMk ((hX₁.continuousOn_lowerLevelPoint hf₁ hc₁).comp
        hφ.continuous.continuousOn fun _ hx ↦ hx.2)))
    (continuous_fst.comp continuous_snd).continuousOn (fun _ _ ↦ rfl) subset_closure
    (isLocallyClosed_iff_isOpen_coborder.2 (h.finite_closure_diff_mapRecords h₀ h₁ hf₀ hf₁ hind
      hc₀ hgap₀ hc₁ hgap₁ hφ).isClosed.isOpen_compl).isOpen_preimage_val_closure
    hq (mem_image_of_mem _ hx₀)

/-! ### Half-open charts at the broken configurations -/

section HalfOpen

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

include h₀ h₁ hf₀ hf₁ in
/-- **Breaking of the orbits in the product.** Let points `x n` of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` converge to a point `y` of `W^u_{X₀}(a) ∩ φ⁻¹ W^s_{X₁}(b)`, with
`ind p + ind b = ind a + ind r + 1`. If the points of the orbits of `(x n, φ (x n))` under the
product field `(X₀, -X₁)` on a level `c` of `f₀ ∘ fst - f₁ ∘ snd` between those of `(a, b)` and
`(p, r)` converge to `w`, then `w.1` lies on a trajectory of `X₀` from `p` to `a`, `w.2` on one of
`X₁` from `b` to `r`, and `w` on the level `c`. -/
private theorem mem_of_tendsto_upperLevelPoint_prod_neg {a y : M} {b : M'}
    (hidx : manifoldMorseIndex 𝓘(ℝ, E) f₀ p + manifoldMorseIndex 𝓘(ℝ, E') f₁ b =
      manifoldMorseIndex 𝓘(ℝ, E) f₀ a + manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet b) {c : ℝ}
    (hac : f₀ a - f₁ b < c) (hcp : c < f₀ p - f₁ r) {x : ℕ → M}
    (hx : ∀ n, x n ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)
    (hlim : Tendsto (fun n ↦ (x n, φ (x n))) atTop (𝓝 (y, φ y))) {w : M × M'}
    (hw : Tendsto (fun n ↦ (hX₀.prod (hX₁.neg hf₁)).upperLevelPoint c (x n, φ (x n))) atTop
      (𝓝 w)) :
    (w.1 ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a ∧
      w.2 ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) ∧ f₀ w.1 - f₁ w.2 = c := by
  -- The Morse index of `f₀ ∘ fst - f₁ ∘ snd` at a pair of critical points `d` is
  -- `ind d.1 + (dim M' - ind d.2)`.
  have hind (d : M × M') (hd₀ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f₀ d.1 = 0)
      (hd₁ : mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ d.2 = 0) :
      manifoldMorseIndex 𝓘(ℝ, E × E') (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd) d +
          manifoldMorseIndex 𝓘(ℝ, E') f₁ d.2 =
        manifoldMorseIndex 𝓘(ℝ, E) f₀ d.1 + Module.finrank ℝ E' := by
    have hd₁' : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ) 2 (-f₁) d.2 :=
      (hX₁.contMDiffAt_of_mfderiv_eq_zero hd₁).neg.of_le (by simp)
    rw [manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
      ((hX₀.contMDiffAt_of_mfderiv_eq_zero hd₀).of_le (by simp)) hd₁', add_assoc,
      (hf₁.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
        hd₁).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank]
  have hpr := hind (p, r) (hX₀.mfderiv_eq_zero_of_mem_unstableSet (hx 0).1)
    (hX₁.mfderiv_eq_zero_of_mem_stableSet (hx 0).2)
  have hab := hind (a, b) (hX₀.mfderiv_eq_zero_of_mem_unstableSet hy.1)
    (hX₁.mfderiv_eq_zero_of_mem_stableSet hy.2)
  obtain ⟨hmem, hwc⟩ := (h₀.prod (h₁.neg hf₁)).mem_of_tendsto_upperLevelPoint_of_mem_unstableSet
    (hf₀.comp_fst_add_comp_snd_chartedSpaceProd hf₁.neg) (p := (p, r)) (a := (a, b))
    (by dsimp only at hpr hab; omega) (by rw [hX₀.unstableSet_prod_neg hX₁ hf₁]; exact hy)
    (by rwa [comp_fst_add_comp_snd_neg_apply]) (by rwa [comp_fst_add_comp_snd_neg_apply])
    (fun n ↦ by rw [hX₀.unstableSet_prod_neg hX₁ hf₁]; exact hx n) hlim hw
  rw [hX₀.unstableSet_prod_neg hX₁ hf₁, hX₀.stableSet_prod_neg hX₁ hf₁] at hmem
  rw [comp_fst_add_comp_snd_neg_apply] at hwc
  exact ⟨⟨⟨hmem.1.1, hmem.2.1⟩, ⟨hmem.2.2, hmem.1.2⟩⟩, hwc⟩

include hf₁ in
/-- **Points on a level of the product orbits, along records.** The points on the level `c` of the
orbits of `(x, φ x)` under `(X₀, -X₁)` tend to `z` as the records of the points `x` of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` tend to `b`, as soon as they do so along every sequence along
which they converge. -/
private theorem tendsto_upperLevelPoint_prod_neg_of_forall_seq {c : ℝ} {z : M × M'}
    {b : M × M × M'}
    (H : ∀ x : ℕ → M, (∀ n, x n ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) →
      Tendsto (fun n ↦ hX₀.mapRecord φ hX₁ c₀ c₁ (x n)) atTop (𝓝 b) → ∀ w : M × M',
      Tendsto (fun n ↦ (hX₀.prod (hX₁.neg hf₁)).upperLevelPoint c (x n, φ (x n))) atTop (𝓝 w) →
        w = z) :
    Tendsto (fun q : M × M × M' ↦ (hX₀.prod (hX₁.neg hf₁)).upperLevelPoint c (q.2.1, φ q.2.1))
      (𝓝[hX₀.mapRecord φ hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)] b)
      (𝓝 z) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  have := Manifold.metrizableSpace 𝓘(ℝ, E') M'
  -- By compactness, it suffices that `z` is the only cluster point.
  refine tendsto_nhds_of_unique_mapClusterPt fun w hw ↦ ?_
  obtain ⟨ψ, hψw, hψ⟩ := hw.exists_seq_tendsto
  obtain ⟨hψb, hψP⟩ := tendsto_nhdsWithin_iff.1 hψ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hψP
  choose x hxS hxψ using fun n ↦ hn₀ (n + n₀) (Nat.le_add_left _ _)
  refine H x hxS ?_ w ?_
  · rw [funext hxψ]
    exact hψb.comp (tendsto_add_atTop_nat n₀)
  · refine (hψw.comp (tendsto_add_atTop_nat n₀)).congr fun n ↦ ?_
    simp only [Function.comp_apply, ← hxψ, mapRecord_apply]

include hf₁ hc₀ hc₁ in
/-- **From the gluing charts in the product to the records.** In the half-open charts
`exists_homeomorph_Ico_of_source` and `exists_homeomorph_Ico_of_target`, a point `x` of
`S = W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` is recorded with the point of the orbit of `(x, φ x)` under
`(X₀, -X₁)` on the level `c = f₀ z.1 - f₁ z.2`, and the broken configuration by `(z, y)`. If the
records `mapRecord` tend to `(b₁, y, b₃)` along the chart, and conversely, then the chart at
`(z, y)` gives one at `(b₁, y, b₃)` in the closure of the records. -/
private theorem exists_homeomorph_Ico_closure_mapRecords_of_chart (hφ : Continuous φ)
    (hcl : (closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) \
      hX₀.mapRecord φ hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)).Finite)
    {z : M × M'} {y b₁ : M} {b₃ : M'} (hzp : f₀ z.1 - f₁ z.2 < f₀ p - f₁ r)
    (hyz : f₀ y - f₁ (φ y) < f₀ z.1 - f₁ z.2)
    (hyS : y ∉ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)
    (hbP : (b₁, y, b₃) ∉ hX₀.mapRecord φ hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))
    (hκ : Tendsto (fun v : (M × M') × M ↦ hX₀.mapRecord φ hX₁ c₀ c₁ v.2)
      (𝓝[{v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2}] (z, y)) (𝓝 (b₁, y, b₃)))
    (hρ : ∀ x : ℕ → M, (∀ n, x n ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r) →
      Tendsto (fun n ↦ hX₀.mapRecord φ hX₁ c₀ c₁ (x n)) atTop (𝓝 (b₁, y, b₃)) → ∀ w : M × M',
      Tendsto (fun n ↦ (hX₀.prod (hX₁.neg hf₁)).upperLevelPoint (f₀ z.1 - f₁ z.2)
        (x n, φ (x n))) atTop (𝓝 w) → w = z)
    {N : Set ((M × M') × M)} {δ : ℝ} (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N)
    (he : (e ⟨0, left_mem_Ico.2 hδ⟩ : (M × M') × M) = (z, y))
    (hNR : N ⊆ insert (z, y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
        f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2})
    (hN : N ∈ 𝓝[insert (z, y) {v | v.2 ∈ hX₀.flow.unstableSet p ∩
        φ ⁻¹' hX₁.flow.stableSet r ∧ f₀ v.1.1 - f₁ v.1.2 = f₀ z.1 - f₁ z.2 ∧
        ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2}] (z, y)) :
    ∃ hb : (b₁, y, b₃) ∈ closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)),
      ∃ N' ∈ 𝓝 (⟨(b₁, y, b₃), hb⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
          (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))),
        ∃ (δ' : ℝ) (hδ' : 0 < δ') (e' : Ico (0 : ℝ) δ' ≃ₜ N'),
          (e' ⟨0, left_mem_Ico.2 hδ'⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
            (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))) = ⟨(b₁, y, b₃), hb⟩ := by
  set S := hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r
  set PX := hX₀.prod (hX₁.neg hf₁)
  have hcp : f₀ z.1 - f₁ z.2 < (f₀ ∘ Prod.fst + (-f₁) ∘ Prod.snd : M × M' → ℝ) (p, r) := by
    rwa [comp_fst_add_comp_snd_neg_apply]
  have hS (x : M) (hx : x ∈ S) : (x, φ x) ∈ PX.flow.unstableSet (p, r) := by
    rw [hX₀.unstableSet_prod_neg hX₁ hf₁]
    exact hx
  have hgap : Continuous fun x : M ↦ f₀ x - f₁ (φ x) :=
    hX₀.mdifferentiable.continuous.sub (hX₁.mdifferentiable.continuous.comp hφ)
  have hrec : ContinuousOn (hX₀.mapRecord φ hX₁ c₀ c₁) S :=
    ((hX₀.continuousOn_upperLevelPoint hc₀).mono inter_subset_left).prodMk
      (continuousOn_id.prodMk ((hX₁.continuousOn_lowerLevelPoint hf₁ hc₁).comp
        hφ.continuousOn fun _ hx ↦ hx.2))
  have hq₂ : Continuous fun q : M × M × M' ↦ q.2.1 := continuous_fst.comp continuous_snd
  -- A point of `S` is recorded in the chart by the point of the orbit of `(x, φ x)` on the level
  -- of `z`, which is a continuous function of its record.
  refine exists_homeomorph_Ico_closure_of_tendsto (fun v ↦ hX₀.mapRecord φ hX₁ c₀ c₁ v.2)
    (fun q ↦ (PX.upperLevelPoint (f₀ z.1 - f₁ z.2) (q.2.1, φ q.2.1), q.2.1))
    ((isOpen_lt (hgap.comp continuous_snd) continuous_const).mem_nhds hyz) ?_ hbP ?_ ?_ hκ ?_
    ((tendsto_upperLevelPoint_prod_neg_of_forall_seq hf₁ hρ).prodMk_nhds
      ((hq₂.tendsto _).mono_left nhdsWithin_le_nhds)) ?_ ?_ hcl hδ e he hNR hN
  · exact fun hv ↦ hyS hv.1
  · exact hrec.comp continuous_snd.continuousOn fun v hv ↦ hv.1
  · exact fun v hv ↦ mem_image_of_mem _ hv.1
  · rintro q ⟨x, hx, rfl⟩
    exact (((PX.continuousOn_upperLevelPoint hcp).comp
      (hq₂.prodMk (hφ.comp hq₂)).continuousOn fun q hq ↦ by
        obtain ⟨x, hx, rfl⟩ := hq
        exact hS x hx).prodMk hq₂.continuousOn) _ (mem_image_of_mem _ hx)
  · -- Below the level of `z`, reading back the chart record of a record gives it back.
    rintro v ⟨⟨hvS, hvc, t, ht₀, ht₁⟩, hv⟩
    refine Prod.ext (PX.upperLevelPoint_eq_of_flow_eq (hS _ hvS) hcp
      (by rwa [comp_fst_add_comp_snd_neg_apply]) (by rwa [comp_fst_add_comp_snd_neg_apply])
      (t := t) ?_) rfl
    rw [hX₀.flow_prod_neg_apply hX₁ hf₁]
    exact Prod.ext ht₀ ht₁
  · -- Near `(b₁, y, b₃)`, the records of the points of `S` lie below the level of `z`, so they are
    -- the records of points of the chart.
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hgap.comp hq₂).continuousAt.eventually (gt_mem_nhds hyz))] with q hq hqc
    obtain ⟨x, hx, rfl⟩ := hq
    refine ⟨⟨hx, ?_, hX₀.exists_flow_upperLevelPoint_prod_neg_eq hX₁ hf₁ _ (x, φ x)⟩, rfl⟩
    rw [← comp_fst_add_comp_snd_neg_apply (f := f₀) (g := f₁)]
    exact PX.apply_upperLevelPoint_of_mem_unstableSet (hS x hx) hcp
      (by rwa [comp_fst_add_comp_snd_neg_apply])

/-- **Upper level points near a configuration broken at the source.** Let `a₁` be a point on the
level `c₀` of a trajectory of `X₀` from `p` to `a`, and `y` a point of `W^u_{X₀}(a)`. If points
`u i` tend to `a₁` and points `x i` of `W^u_{X₀}(p)` on their orbits tend to `y`, then the upper
level points of the `x i` on `c₀` tend to `a₁`. -/
private theorem tendsto_upperLevelPoint_of_flow_eq {a a₁ y : M} (hpa : p ≠ a)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a) (ha₁c : f₀ a₁ = c₀)
    (hy : y ∈ hX₀.flow.unstableSet a) {ι : Type*} {l : Filter ι} {u x : ι → M}
    (hu : Tendsto u l (𝓝 a₁)) (hx : Tendsto x l (𝓝 y))
    (hux : ∀ᶠ i in l, x i ∈ hX₀.flow.unstableSet p ∧ ∃ t, hX₀.flow t (u i) = x i) :
    Tendsto (fun i ↦ hX₀.upperLevelPoint c₀ (x i)) l (𝓝 a₁) := by
  classical
  have hIa := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa ha₁
  have hac : f₀ a < c₀ := ha₁c ▸ hIa.1
  have hcp : c₀ < f₀ p := ha₁c ▸ hIa.2
  have hya : f₀ y < c₀ := (Flow.le_of_mem_unstableSet_of_antitone hy
    hX₀.mdifferentiable.continuous.continuousAt (hX₀.antitone_flow y)).trans_lt hac
  -- The orbits of the `x i` pass through the `u i`, which tend to the point `a₁` on the level.
  refine hX₀.tendsto_upperLevelPoint_of_tendsto_flow ha₁ hac hcp hcp (Flow.map_zero_apply _ _)
    ha₁c (hux.mono fun i hi ↦ hi.1)
    (s := fun i ↦ if hi : ∃ t, hX₀.flow t (u i) = x i then -hi.choose else 0)
    (hu.congr' (hux.mono fun i hi ↦ ?_))
    (hx.eventually ((hX₀.mdifferentiable.continuous.tendsto y).eventually (gt_mem_nhds hya)))
  dsimp only
  rw [dite_eq_left hi.2]
  exact (hX₀.flow.map_neg_apply_map _ _).symm.trans
    (congrArg (hX₀.flow (-hi.2.choose)) hi.2.choose_spec)

include hf₁ in
/-- **Lower level points near a configuration broken at the target.** Let `a₂` be a point on the
level `c₁` of a trajectory of `X₁` from `b` to `r`, and `y` a point of `W^s_{X₁}(b)`. If points
`u i` tend to `a₂` and points `x i` of `W^s_{X₁}(r)` on their orbits tend to `y`, then the lower
level points of the `x i` on `c₁` tend to `a₂`. -/
private theorem tendsto_lowerLevelPoint_of_flow_eq {b a₂ y : M'} (hbr : b ≠ r)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) (ha₂c : f₁ a₂ = c₁)
    (hy : y ∈ hX₁.flow.stableSet b) {ι : Type*} {l : Filter ι} {u x : ι → M'}
    (hu : Tendsto u l (𝓝 a₂)) (hx : Tendsto x l (𝓝 y))
    (hux : ∀ᶠ i in l, x i ∈ hX₁.flow.stableSet r ∧ ∃ t, hX₁.flow t (u i) = x i) :
    Tendsto (fun i ↦ hX₁.lowerLevelPoint c₁ (x i)) l (𝓝 a₂) := by
  classical
  have hIb := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr ha₂
  have hrc : f₁ r < c₁ := ha₂c ▸ hIb.1
  have hcb : c₁ < f₁ b := ha₂c ▸ hIb.2
  have hyb : c₁ < f₁ y := hcb.trans_le (Flow.le_of_mem_stableSet_of_antitone hy
    hX₁.mdifferentiable.continuous.continuousAt (hX₁.antitone_flow y))
  -- Reversing `X₁`, these are the upper level points for `-X₁` on the level `-c₁`, along orbits
  -- of `-X₁` from the `x i` through the `u i`.
  have ha₂' : a₂ ∈ (hX₁.neg hf₁).flow.unstableSet r ∩ (hX₁.neg hf₁).flow.stableSet b := by
    rw [← hX₁.stableSet_eq_unstableSet_neg hf₁, ← hX₁.unstableSet_eq_stableSet_neg hf₁]
    exact ⟨ha₂.2, ha₂.1⟩
  have hc : (-f₁) a₂ = -c₁ := by rw [Pi.neg_apply, ha₂c]
  refine ((hX₁.neg hf₁).tendsto_upperLevelPoint_of_tendsto_flow ha₂' (neg_lt_neg hcb)
    (neg_lt_neg hrc) (neg_lt_neg hrc) (Flow.map_zero_apply _ _) hc
    (hux.mono fun i hi ↦ hX₁.stableSet_eq_unstableSet_neg hf₁ r ▸ hi.1)
    (s := fun i ↦ if hi : ∃ t, hX₁.flow t (u i) = x i then hi.choose else 0)
    (hu.congr' (hux.mono fun i hi ↦ ?_)) ((hx.eventually ((hX₁.mdifferentiable.continuous.tendsto
      y).eventually (lt_mem_nhds hyb))).mono fun i hi ↦ neg_lt_neg hi)).congr'
    (hux.mono fun i hi ↦ (hX₁.lowerLevelPoint_eq_upperLevelPoint_neg hf₁ hi.1 hrc).symm)
  dsimp only
  rw [hX₁.neg_flow hf₁, Flow.reverse_apply, dite_eq_left hi.2]
  exact (hX₁.flow.map_neg_apply_map _ _).symm.trans
    (congrArg (hX₁.flow (-hi.2.choose)) hi.2.choose_spec)

include hf₁ hc₁ in
/-- **The records tend to a configuration broken at the source.** As the points of the half-open
chart at the source tend to the configuration `((a₁, r), y)`, their records tend to its record:
the first components are the level points on `c₀ = f₀ a₁` of points of the chart near `a₁`. -/
private theorem tendsto_mapRecord_of_source (hφ : Continuous φ) {a a₁ y : M} (hpa : p ≠ a)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a) (ha₁c : f₀ a₁ = c₀)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r) {T : Set ((M × M') × M)}
    (hT : ∀ v ∈ T, v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
      ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2) :
    Tendsto (fun v : (M × M') × M ↦ hX₀.mapRecord φ hX₁ c₀ c₁ v.2) (𝓝[T] ((a₁, r), y))
      (𝓝 (a₁, y, hX₁.lowerLevelPoint c₁ (φ y))) := by
  have hy₂ := (continuous_snd.tendsto ((a₁, r), y)).mono_left (nhdsWithin_le_nhds (s := T))
  exact (tendsto_upperLevelPoint_of_flow_eq hpa ha₁ ha₁c hy.1
    (((continuous_fst.comp continuous_fst).tendsto _).mono_left nhdsWithin_le_nhds) hy₂
    (eventually_nhdsWithin_of_forall fun v hv ↦
      ⟨(hT v hv).1.1, _, (hT v hv).2.choose_spec.1⟩)).prodMk_nhds (hy₂.prodMk_nhds
    ((hX₁.continuousOn_lowerLevelPoint hf₁ hc₁ (φ y) hy.2).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hφ.tendsto y).comp hy₂,
        eventually_nhdsWithin_of_forall fun v hv ↦ (hT v hv).1.2⟩)))

include h₀ h₁ hf₀ hf₁ in
/-- **Records tending to a configuration broken at the source.** Along points `x n` of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` whose records tend to the record of the configuration
`((a₁, r), y)` broken at the source, the orbits of `(x n, φ (x n))` under `(X₀, -X₁)` break at
`(a, r)`, and their points on the level of `(a₁, r)` can only tend to `(a₁, r)`: the level points
on `c₀ = f₀ a₁` of their first components follow the first components of the records. -/
private theorem eq_of_tendsto_upperLevelPoint_prod_neg_of_source (hφ : Continuous φ)
    {a a₁ y : M} (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (ha₁ : a₁ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a) (ha₁c : f₀ a₁ = c₀)
    (hy : y ∈ hX₀.flow.unstableSet a ∩ φ ⁻¹' hX₁.flow.stableSet r) {x : ℕ → M}
    (hxS : ∀ n, x n ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)
    (hxb : Tendsto (fun n ↦ hX₀.mapRecord φ hX₁ c₀ c₁ (x n)) atTop
      (𝓝 (a₁, y, hX₁.lowerLevelPoint c₁ (φ y)))) {w : M × M'}
    (hw : Tendsto (fun n ↦ (hX₀.prod (hX₁.neg hf₁)).upperLevelPoint (f₀ a₁ - f₁ r)
      (x n, φ (x n))) atTop (𝓝 w)) : w = (a₁, r) := by
  have hpa' : p ≠ a := by rintro rfl; omega
  have hIa := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ha₁
  have hx : Tendsto x atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto _).comp hxb
  obtain ⟨⟨hw₁, hw₂⟩, hwc⟩ := mem_of_tendsto_upperLevelPoint_prod_neg h₀ h₁ hf₀ hf₁ (a := a)
    (b := r) (by omega) hy (by linarith [hIa.1]) (by linarith [hIa.2]) hxS
    (hx.prodMk_nhds ((hφ.tendsto y).comp hx)) hw
  -- The orbits break at the critical point `r` of the second factor.
  obtain hw₂r : w.2 = r := hX₁.eq_of_mem_unstableSet_inter_stableSet hw₂
  have hw₁c : f₀ w.1 = c₀ := by
    rw [hw₂r] at hwc
    linarith
  -- On the first factor, the level points of the limit and of the records agree.
  have hW (n : ℕ) := hX₀.exists_flow_upperLevelPoint_prod_neg_eq hX₁ hf₁ (f₀ a₁ - f₁ r)
    (x n, φ (x n))
  have hlp := tendsto_upperLevelPoint_of_flow_eq hpa' hw₁ hw₁c hy.1
    ((continuous_fst.tendsto w).comp hw) hx
    (.of_forall fun n ↦ ⟨(hxS n).1, _, (hW n).choose_spec.1⟩)
  exact Prod.ext (tendsto_nhds_unique hlp ((continuous_fst.tendsto _).comp hxb)) hw₂r

include hf₁ hc₀ in
/-- **The records tend to a configuration broken at the target.** As the points of the half-open
chart at the target tend to the configuration `((p, a₂), y)`, their records tend to its record:
the third components are the level points on `c₁ = f₁ a₂` of points of the chart near `a₂`. -/
private theorem tendsto_mapRecord_of_target (hφ : Continuous φ) {y : M} {b a₂ : M'} (hbr : b ≠ r)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) (ha₂c : f₁ a₂ = c₁)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b) {T : Set ((M × M') × M)}
    (hT : ∀ v ∈ T, v.2 ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r ∧
      ∃ t, hX₀.flow t v.1.1 = v.2 ∧ hX₁.flow (-t) v.1.2 = φ v.2) :
    Tendsto (fun v : (M × M') × M ↦ hX₀.mapRecord φ hX₁ c₀ c₁ v.2) (𝓝[T] ((p, a₂), y))
      (𝓝 (hX₀.upperLevelPoint c₀ y, y, a₂)) := by
  have hy₂ := (continuous_snd.tendsto ((p, a₂), y)).mono_left (nhdsWithin_le_nhds (s := T))
  exact ((hX₀.continuousOn_upperLevelPoint hc₀ y hy.1).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hy₂, eventually_nhdsWithin_of_forall fun v hv ↦ (hT v hv).1.1⟩)).prodMk_nhds
    (hy₂.prodMk_nhds (tendsto_lowerLevelPoint_of_flow_eq hf₁ hbr ha₂ ha₂c hy.2
      (((continuous_snd.comp continuous_fst).tendsto _).mono_left nhdsWithin_le_nhds)
      ((hφ.tendsto y).comp hy₂) (eventually_nhdsWithin_of_forall fun v hv ↦
        ⟨(hT v hv).1.2, _, (hT v hv).2.choose_spec.2⟩)))

include h₀ h₁ hf₀ hf₁ in
/-- **Records tending to a configuration broken at the target.** Along points `x n` of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` whose records tend to the record of the configuration
`((p, a₂), y)` broken at the target, the orbits of `(x n, φ (x n))` under `(X₀, -X₁)` break at
`(p, b)`, and their points on the level of `(p, a₂)` can only tend to `(p, a₂)`: the level points
on `c₁ = f₁ a₂` of their second components follow the third components of the records. -/
private theorem eq_of_tendsto_upperLevelPoint_prod_neg_of_target (hφ : Continuous φ) {y : M}
    {b a₂ : M'}
    (hbr : manifoldMorseIndex 𝓘(ℝ, E') f₁ b = manifoldMorseIndex 𝓘(ℝ, E') f₁ r + 1)
    (ha₂ : a₂ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) (ha₂c : f₁ a₂ = c₁)
    (hy : y ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet b) {x : ℕ → M}
    (hxS : ∀ n, x n ∈ hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)
    (hxb : Tendsto (fun n ↦ hX₀.mapRecord φ hX₁ c₀ c₁ (x n)) atTop
      (𝓝 (hX₀.upperLevelPoint c₀ y, y, a₂))) {w : M × M'}
    (hw : Tendsto (fun n ↦ (hX₀.prod (hX₁.neg hf₁)).upperLevelPoint (f₀ p - f₁ a₂)
      (x n, φ (x n))) atTop (𝓝 w)) : w = (p, a₂) := by
  have hbr' : b ≠ r := by rintro rfl; omega
  have hIb := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr' ha₂
  have hx : Tendsto x atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto _).comp hxb
  have hφx := (hφ.tendsto y).comp hx
  obtain ⟨⟨hw₁, hw₂⟩, hwc⟩ := mem_of_tendsto_upperLevelPoint_prod_neg h₀ h₁ hf₀ hf₁ (a := p)
    (b := b) (by omega) hy (by linarith [hIb.2]) (by linarith [hIb.1]) hxS (hx.prodMk_nhds hφx)
    hw
  -- The orbits break at the critical point `p` of the first factor.
  obtain hw₁p : w.1 = p := hX₀.eq_of_mem_unstableSet_inter_stableSet hw₁
  have hw₂c : f₁ w.2 = c₁ := by
    rw [hw₁p] at hwc
    linarith
  -- On the second factor, the level points of the limit and of the records agree.
  have hW (n : ℕ) := hX₀.exists_flow_upperLevelPoint_prod_neg_eq hX₁ hf₁ (f₀ p - f₁ a₂)
    (x n, φ (x n))
  have hlp := tendsto_lowerLevelPoint_of_flow_eq hf₁ hbr' hw₂ hw₂c hy.2
    ((continuous_snd.tendsto w).comp hw) hφx
    (.of_forall fun n ↦ ⟨(hxS n).2, _, (hW n).choose_spec.2⟩)
  exact Prod.ext hw₁p (tendsto_nhds_unique hlp
    (((continuous_snd.comp continuous_snd).tendsto _).comp hxb))

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **A configuration broken at the source is an endpoint.** For a smooth Morse–Smale map `φ`, the
record of a configuration broken at the source lies in the closure of the records of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, and has a neighbourhood there homeomorphic to a half-open
interval `[0, δ)`, by a homeomorphism sending `0` to it. -/
theorem exists_homeomorph_Ico_of_mem_sourceBrokenMapRecords
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {w : M × M × M'}
    (hw : w ∈ hX₀.sourceBrokenMapRecords φ hX₁ p r c₀ c₁) :
    ∃ hb : w ∈ closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)),
      ∃ N ∈ 𝓝 (⟨w, hb⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
          (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
            (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))) = ⟨w, hb⟩ := by
  have hbroken := hw
  obtain ⟨a₁, y, w₃⟩ := w
  obtain ⟨a, hpa, har, ha₁, ha₁c, hy, hw₃⟩ := hw
  dsimp only at ha₁ ha₁c hy hw₃
  subst hw₃
  have hpa' : p ≠ a := by rintro rfl; omega
  have hIa := hX₀.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa' ha₁
  have hya : f₀ y ≤ f₀ a := Flow.le_of_mem_unstableSet_of_antitone hy.1
    hX₀.mdifferentiable.continuous.continuousAt (hX₀.antitone_flow y)
  have hyr : f₁ r ≤ f₁ (φ y) := Flow.le_of_mem_stableSet_of_antitone hy.2
    hX₁.mdifferentiable.continuous.continuousAt (hX₁.antitone_flow (φ y))
  -- Transfer the half-open chart at the source, read in the product, to the records.
  obtain ⟨N, δ, hδ, e, he, hNR, hN⟩ :=
    h.exists_homeomorph_Ico_of_source h₀ h₁ hf₀ hf₁ hφ hpa har ha₁ hy
  exact exists_homeomorph_Ico_closure_mapRecords_of_chart hf₁ hc₀ hc₁ hφ.continuous
    (h.finite_closure_diff_mapRecords h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
      (hφ.of_le (by simp))) (z := (a₁, r)) (by dsimp only; linarith [hIa.2])
    (by dsimp only; linarith [hIa.1])
    (fun hyS ↦ (Flow.disjoint_unstableSet hpa').notMem_of_mem_left hyS.1 hy.1)
    ((hX₀.disjoint_mapRecords_brokenMapRecords φ hX₁).notMem_of_mem_right (Or.inl hbroken))
    (tendsto_mapRecord_of_source hf₁ hc₁ hφ.continuous hpa' ha₁ ha₁c hy fun _ hv ↦ ⟨hv.1, hv.2.2⟩)
    (fun _ hxS hxb _ hw ↦ eq_of_tendsto_upperLevelPoint_prod_neg_of_source h₀ h₁ hf₀ hf₁
      hφ.continuous hpa ha₁ ha₁c hy hxS hxb hw) hδ e he hNR hN

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **A configuration broken at the target is an endpoint.** For a smooth Morse–Smale map `φ`, the
record of a configuration broken at the target lies in the closure of the records of
`W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)`, and has a neighbourhood there homeomorphic to a half-open
interval `[0, δ)`, by a homeomorphism sending `0` to it. -/
theorem exists_homeomorph_Ico_of_mem_targetBrokenMapRecords
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) {w : M × M × M'}
    (hw : w ∈ hX₀.targetBrokenMapRecords φ hX₁ p r c₀ c₁) :
    ∃ hb : w ∈ closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)),
      ∃ N ∈ 𝓝 (⟨w, hb⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
          (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))),
        ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
          (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
            (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))) = ⟨w, hb⟩ := by
  have hbroken := hw
  obtain ⟨w₁, y, a₂⟩ := w
  obtain ⟨b, hpb, hbr, hy, hw₁, ha₂, ha₂c⟩ := hw
  dsimp only at hy hw₁ ha₂ ha₂c
  subst hw₁
  have hbr' : b ≠ r := by rintro rfl; omega
  have hIb := hX₁.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr' ha₂
  have hyp : f₀ y ≤ f₀ p := Flow.le_of_mem_unstableSet_of_antitone hy.1
    hX₀.mdifferentiable.continuous.continuousAt (hX₀.antitone_flow y)
  have hyb : f₁ b ≤ f₁ (φ y) := Flow.le_of_mem_stableSet_of_antitone hy.2
    hX₁.mdifferentiable.continuous.continuousAt (hX₁.antitone_flow (φ y))
  -- Transfer the half-open chart at the target, read in the product, to the records.
  obtain ⟨N, δ, hδ, e, he, hNR, hN⟩ :=
    h.exists_homeomorph_Ico_of_target h₀ h₁ hf₀ hf₁ hφ hbr hpb ha₂ hy
  exact exists_homeomorph_Ico_closure_mapRecords_of_chart hf₁ hc₀ hc₁ hφ.continuous
    (h.finite_closure_diff_mapRecords h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁
      (hφ.of_le (by simp))) (z := (p, a₂)) (by dsimp only; linarith [hIb.1])
    (by dsimp only; linarith [hIb.2])
    (fun hyS ↦ (Flow.disjoint_stableSet hbr').notMem_of_mem_left hy.2 hyS.2)
    ((hX₀.disjoint_mapRecords_brokenMapRecords φ hX₁).notMem_of_mem_right (Or.inr hbroken))
    (tendsto_mapRecord_of_target hf₁ hc₀ hφ.continuous hbr' ha₂ ha₂c hy fun _ hv ↦ ⟨hv.1, hv.2.2⟩)
    (fun _ hxS hxb _ hw ↦ eq_of_tendsto_upperLevelPoint_prod_neg_of_target h₀ h₁ hf₀ hf₁
      hφ.continuous hbr ha₂ ha₂c hy hxS hxb hw) hδ e he hNR hN

end HalfOpen

include h h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ in
/-- **The boundary of the compactified one-dimensional intersection along a map is collared.**
For a smooth Morse–Smale map `φ` for Morse–Smale pseudo-gradients adapted to Morse functions, with
`ind p = ind r + 1` and levels `c₀` just below `f₀ p` and `c₁` just above `f₁ r`, the points of the
closure of the records of `W^u_{X₀}(p) ∩ φ⁻¹ W^s_{X₁}(r)` that are not such records, the records
of the broken configurations, have a collar: an open embedding of their set times `[0, 1)` into
the closure which is the inclusion at depth `0`. The closure is a compact space modelled on the
half-line whose boundary is that set (`TauCeti.isCollared_of_forall_exists_homeomorph_Ico`). -/
theorem isCollared_closure_diff_mapRecords (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ) :
    IsCollared (Subtype.val : {x : closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)) | (x : M × M × M') ∉
          hX₀.mapRecord φ hX₁ c₀ c₁ '' (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r)} →
      closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
        (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))) := by
  have : CompactSpace (closure (hX₀.mapRecord φ hX₁ c₀ c₁ ''
      (hX₀.flow.unstableSet p ∩ φ ⁻¹' hX₁.flow.stableSet r))) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  refine isCollared_of_forall_exists_homeomorph_Ico (F := ℝ) (Module.finrank_self ℝ)
    (fun x hx ↦ ?_) fun x hx ↦ h.exists_nhds_homeomorph_of_mem_mapRecords h₀ h₁ hf₀ hf₁ hind hc₀
      hgap₀ hc₁ hgap₁ (hφ.of_le (by simp)) x.property (not_not.1 hx)
  rcases (h.closure_mapRecords_subset h₀ h₁ hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ hφ.continuous
    x.property).resolve_left hx with hs | ht
  · obtain ⟨_, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_sourceBrokenMapRecords h₀ h₁
      hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ hφ hs
    exact ⟨N, hN, δ, hδ, e, he⟩
  · obtain ⟨_, N, hN, δ, hδ, e, he⟩ := h.exists_homeomorph_Ico_of_mem_targetBrokenMapRecords h₀ h₁
      hf₀ hf₁ hind hc₀ hgap₀ hc₁ hgap₁ hφ ht
    exact ⟨N, hN, δ, hδ, e, he⟩

end IsMorseSmaleMap

end IsAdaptedPseudoGradient

end TauCeti
