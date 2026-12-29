/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPairing
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Classification

/-!
# The `Spinᶜ` structure `𝔰_z(x)` of a Heegaard generator

Let `f` be a Morse function on a closed three-manifold `Y`, with an adapted pseudo-gradient `X`, and
let `c` be a level which separates the critical points of index at most one, below it, from those of
index at least two, above it. Assume that `f` has exactly one critical point of index zero and one
of index three (`TauCeti.IsHeegaardLevel`). The level surface `Σ = f⁻¹(c)` is then a Heegaard
surface. It carries the attaching circles `α_p = W^s(p) ∩ Σ`, for the critical points `p` of index
one, and `β_q = W^u(q) ∩ Σ`, for the critical points `q` of index two.

An intersection point of the two tori in the symmetric power of `Σ` is a set `x` of points of `Σ`,
each on an `α`-circle and on a `β`-circle, with exactly one point on each of the circles
(`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator`). The trajectories through the points of `x`
join the critical points of index two to those of index one. The trajectory through a basepoint
`z ∈ Σ`, lying on none of the circles (`TauCeti.IsAdaptedPseudoGradient.IsHeegaardBasepoint`), joins
the maximum to the minimum. So these trajectories together pair all critical points of `f`, with
indices of opposite parity
(`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.isCriticalPairing`). The gradient of `f` can
be modified near them to a nowhere vanishing vector field, whose class for Turaev's homology
relation (`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.vectorFieldClass`) is the `Spinᶜ`
structure `𝔰_z(x)` of Ozsváth and Szabó
(`TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.spinCIsoClass`).

## Main definitions

* `TauCeti.IsHeegaardLevel`: a level of a Morse function on a three-manifold which cuts it into
  two handlebodies, each with one ball.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator`: the intersection points of the two tori.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardBasepoint`: the points of the level surface off the
  attaching circles.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.vectorFieldClass`,
  `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.spinCIsoClass`: the class of vector fields
  and the class of `Spinᶜ` structures `𝔰_z(x)`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.isCriticalPairing`: the trajectories through
  the points of `x` and through `z` pair the critical points of `f`.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.vectorFieldClass_eq`: the class of vector
  fields can be computed with any balls which contain these trajectories.
* `TauCeti.IsAdaptedPseudoGradient.IsHeegaardGenerator.spinCIsoClass_eq_iff`: two generators have
  the same `Spinᶜ` structure exactly when their vector fields are homologous.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
-/

public section

noncomputable section

open Bundle Metric Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Level

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- **A Heegaard level** of a function `f` on a three-manifold: the critical points of index at most
one lie below the level `c` and those of index at least two above it, and there is exactly one
critical point of index zero and one of index three. For a Morse function on a closed three-manifold
the level surface is then a Heegaard surface, cutting the manifold into a ball with one-handles
attached and the dual of such a handlebody. -/
structure IsHeegaardLevel (f : M → ℝ) (c : ℝ) : Prop where
  /-- The critical points of index at most one lie below the level. -/
  lt_of_index_le_one : ∀ p ∈ criticalPoints I f, manifoldMorseIndex I f p ≤ 1 → f p < c
  /-- The critical points of index at least two lie above the level. -/
  lt_of_two_le_index : ∀ p ∈ criticalPoints I f, 2 ≤ manifoldMorseIndex I f p → c < f p
  /-- There is exactly one critical point of index zero. -/
  existsUnique_index_eq_zero : ∃! p, p ∈ criticalPoints I f ∧ manifoldMorseIndex I f p = 0
  /-- There is exactly one critical point of index three. -/
  existsUnique_index_eq_three : ∃! p, p ∈ criticalPoints I f ∧ manifoldMorseIndex I f p = 3

end Level

namespace IsAdaptedPseudoGradient

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X)
  {c : ℝ} {x : Set M} {y z : M}

/-- **Heegaard generators.** A set `x` of points of the level surface `f⁻¹(c)` is a Heegaard
generator if each of its points lies on an attaching circle `W^s(p) ∩ f⁻¹(c)` of a critical point
`p` of index one and on an attaching circle `W^u(q) ∩ f⁻¹(c)` of a critical point `q` of index two,
and each of these circles contains exactly one point of `x`. -/
structure IsHeegaardGenerator (c : ℝ) (x : Set M) : Prop where
  /-- The points lie on the level surface. -/
  apply_eq : ∀ y ∈ x, f y = c
  /-- Each point lies on the circle of a critical point of index one. -/
  exists_mem_stableSet : ∀ y ∈ x, ∃ p ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f p = 1 ∧ y ∈ hX.flow.stableSet p
  /-- Each point lies on the circle of a critical point of index two. -/
  exists_mem_unstableSet : ∀ y ∈ x, ∃ q ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f q = 2 ∧ y ∈ hX.flow.unstableSet q
  /-- The circle of each critical point of index one contains exactly one point. -/
  existsUnique_mem_stableSet : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f p = 1 → ∃! y, y ∈ x ∧ y ∈ hX.flow.stableSet p
  /-- The circle of each critical point of index two contains exactly one point. -/
  existsUnique_mem_unstableSet : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f q = 2 → ∃! y, y ∈ x ∧ y ∈ hX.flow.unstableSet q

/-- **Heegaard basepoints**: the points of the level surface `f⁻¹(c)` which lie on no attaching
circle, that is, neither on the stable manifold of a critical point of index one nor on the unstable
manifold of a critical point of index two. -/
structure IsHeegaardBasepoint (c : ℝ) (z : M) : Prop where
  /-- The basepoint lies on the level surface. -/
  apply_eq : f z = c
  /-- The basepoint lies on no circle of a critical point of index one. -/
  notMem_stableSet : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f p = 1 → z ∉ hX.flow.stableSet p
  /-- The basepoint lies on no circle of a critical point of index two. -/
  notMem_unstableSet : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f,
    manifoldMorseIndex 𝓘(ℝ, E) f q = 2 → z ∉ hX.flow.unstableSet q

variable {hX}

/-- If there are no critical points of index one or two, as for the height function of the
three-sphere, then the empty set is a Heegaard generator, and conversely. -/
theorem isHeegaardGenerator_empty_iff : hX.IsHeegaardGenerator c ∅ ↔
    ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ 1 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f p ≠ 2 := by
  refine ⟨fun h p hp ↦ ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩, fun h ↦ ⟨by simp, by simp, by simp,
    fun p hp h₁ ↦ absurd h₁ (h p hp).1, fun p hp h₂ ↦ absurd h₂ (h p hp).2⟩⟩
  · obtain ⟨y, hy, -⟩ := h.existsUnique_mem_stableSet p hp h₁
    exact hy.1
  · obtain ⟨y, hy, -⟩ := h.existsUnique_mem_unstableSet p hp h₂
    exact hy.1

namespace IsHeegaardGenerator

/-- The trajectory of a point of a Heegaard generator runs from a critical point of index two. -/
theorem index_eq_two (hx : hX.IsHeegaardGenerator c x) (hy : y ∈ x) {q : M}
    (hq : y ∈ hX.flow.unstableSet q) : manifoldMorseIndex 𝓘(ℝ, E) f q = 2 := by
  obtain ⟨q', -, hi, hq'⟩ := hx.exists_mem_unstableSet y hy
  rwa [tendsto_nhds_unique (Flow.mem_unstableSet.1 hq) (Flow.mem_unstableSet.1 hq')]

/-- The trajectory of a point of a Heegaard generator runs to a critical point of index one. -/
theorem index_eq_one (hx : hX.IsHeegaardGenerator c x) (hy : y ∈ x) {p : M}
    (hp : y ∈ hX.flow.stableSet p) : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 := by
  obtain ⟨p', -, hi, hp'⟩ := hx.exists_mem_stableSet y hy
  rwa [Flow.eq_of_mem_stableSet_of_mem_stableSet hp hp']

end IsHeegaardGenerator

namespace IsHeegaardBasepoint

/-- The trajectory of a basepoint runs to the critical point of index zero. -/
theorem index_eq_zero (hz : hX.IsHeegaardBasepoint c z) (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) {p : M}
    (hp : z ∈ hX.flow.stableSet p) : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 := by
  have hpc := hX.mem_criticalPoints_of_mem_stableSet hp
  have h₁ : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ 1 := fun h ↦ hz.notMem_stableSet p hpc h hp
  have h₂ : ¬ 2 ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := fun h ↦
    (hX.apply_le_of_mem_stableSet hp).not_gt (hz.apply_eq ▸ hc.lt_of_two_le_index p hpc h)
  omega

/-- The trajectory of a basepoint runs from the critical point of index three. -/
theorem index_eq_three (hz : hX.IsHeegaardBasepoint c z) (hc : IsHeegaardLevel 𝓘(ℝ, E) f c)
    (hd : finrank ℝ E = 3) {q : M} (hq : z ∈ hX.flow.unstableSet q) :
    manifoldMorseIndex 𝓘(ℝ, E) f q = 3 := by
  have hqc := hX.mem_criticalPoints_of_mem_unstableSet hq
  have h₁ : manifoldMorseIndex 𝓘(ℝ, E) f q ≠ 2 := fun h ↦ hz.notMem_unstableSet q hqc h hq
  have h₂ : ¬ manifoldMorseIndex 𝓘(ℝ, E) f q ≤ 1 := fun h ↦
    (hX.apply_le_of_mem_unstableSet hq).not_gt (hz.apply_eq ▸ hc.lt_of_index_le_one q hqc h)
  have h₃ : manifoldMorseIndex 𝓘(ℝ, E) f q ≤ 3 := hd ▸ manifoldMorseIndex_le_finrank
  omega

end IsHeegaardBasepoint

namespace IsHeegaardGenerator

/-- **The trajectories of a Heegaard generator and a basepoint pair the critical points.** The
trajectories through the points of a Heegaard generator `x` join the critical points of index two to
those of index one, and the trajectory through the basepoint `z` joins the critical point of index
three to that of index zero. -/
theorem isCriticalPairing (hx : hX.IsHeegaardGenerator c x) (hz : hX.IsHeegaardBasepoint c z)
    (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) (hd : finrank ℝ E = 3) :
    hX.IsCriticalPairing ((↑) : ↥(insert z x) → M) := by
  constructor
  · rintro ⟨y, rfl | hy⟩ q p hq hp
    · rw [hz.index_eq_three hc hd hq, hz.index_eq_zero hc hp]
      decide
    · rw [hx.index_eq_two hy hq, hx.index_eq_one hy hp]
      decide
  · intro p hp
    have hp₃ : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ 3 := hd ▸ manifoldMorseIndex_le_finrank
    -- Only the trajectory of the basepoint has ends of index `0` or `3`.
    have hzx {i : ℕ} (hi : manifoldMorseIndex 𝓘(ℝ, E) f p = i) (hi' : i ≠ 1 ∧ i ≠ 2)
        (hzp : z ∈ hX.flow.unstableSet p ∨ z ∈ hX.flow.stableSet p) :
        ∃! y : ↥(insert z x), (y : M) ∈ hX.flow.unstableSet p ∨ (y : M) ∈ hX.flow.stableSet p := by
      refine ⟨⟨z, mem_insert _ _⟩, hzp, ?_⟩
      rintro ⟨y, rfl | hy⟩ hyp
      · rfl
      · rcases hyp with h | h
        · exact absurd (hi.symm.trans (hx.index_eq_two hy h)) hi'.2
        · exact absurd (hi.symm.trans (hx.index_eq_one hy h)) hi'.1
    obtain hi | hi | hi | hi : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 ∨
        manifoldMorseIndex 𝓘(ℝ, E) f p = 1 ∨ manifoldMorseIndex 𝓘(ℝ, E) f p = 2 ∨
        manifoldMorseIndex 𝓘(ℝ, E) f p = 3 := by omega
    · obtain ⟨p', -, hzp'⟩ := hX.exists_mem_stableSet z
      have := hc.existsUnique_index_eq_zero.unique ⟨hp, hi⟩
        ⟨hX.mem_criticalPoints_of_mem_stableSet hzp', hz.index_eq_zero hc hzp'⟩
      exact hzx hi (by decide) (.inr (this ▸ hzp'))
    · obtain ⟨y, ⟨hy, hyp⟩, huniq⟩ := hx.existsUnique_mem_stableSet p hp hi
      refine ⟨⟨y, mem_insert_of_mem _ hy⟩, .inr hyp, ?_⟩
      rintro ⟨y', rfl | hy'⟩ (h | h)
      · exact absurd (hi.symm.trans (hz.index_eq_three hc hd h)) (by decide)
      · exact absurd h (hz.notMem_stableSet p hp hi)
      · exact absurd (hi.symm.trans (hx.index_eq_two hy' h)) (by decide)
      · exact Subtype.ext (huniq y' ⟨hy', h⟩)
    · obtain ⟨y, ⟨hy, hyp⟩, huniq⟩ := hx.existsUnique_mem_unstableSet p hp hi
      refine ⟨⟨y, mem_insert_of_mem _ hy⟩, .inl hyp, ?_⟩
      rintro ⟨y', rfl | hy'⟩ (h | h)
      · exact absurd h (hz.notMem_unstableSet p hp hi)
      · exact absurd (hi.symm.trans (hz.index_eq_zero hc h)) (by decide)
      · exact Subtype.ext (huniq y' ⟨hy', h⟩)
      · exact absurd (hi.symm.trans (hx.index_eq_one hy' h)) (by decide)
    · obtain ⟨p', -, hzp'⟩ := hX.exists_mem_unstableSet z
      have := hc.existsUnique_index_eq_three.unique ⟨hp, hi⟩
        ⟨hX.mem_criticalPoints_of_mem_unstableSet hzp', hz.index_eq_three hc hd hzp'⟩
      exact hzx hi (by decide) (.inl (this ▸ hzp'))

end IsHeegaardGenerator

end Trajectories

section SpinC

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {c : ℝ} {x x' : Set M} {z z' : M}

-- The metric is continuous, as the `Spinᶜ` structure of a vector field requires.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

namespace IsHeegaardGenerator

/-- **The class of vector fields of a Heegaard generator.** Let `c` be a Heegaard level of a Morse
function `f` on a closed Riemannian three-manifold, `x` a Heegaard generator and `z` a basepoint.
This is the class, for Turaev's homology relation, of the nowhere vanishing vector fields obtained
from the gradient of `f` by a modification near the trajectories through the points of `x` and
through `z`. -/
def vectorFieldClass (hx : hX.IsHeegaardGenerator c x) (hz : hX.IsHeegaardBasepoint c z)
    (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) :
    VectorFieldClass E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  (hx.isCriticalPairing hz hc hd).vectorFieldClass hf hd

/-- The class of vector fields of `x` and `z` is that of the critical pairing given by the
trajectories through the points of `x` and through `z`. -/
theorem vectorFieldClass_def (hx : hX.IsHeegaardGenerator c x) (hz : hX.IsHeegaardBasepoint c z)
    (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) :
    hx.vectorFieldClass hz hc hf hd = (hx.isCriticalPairing hz hc hd).vectorFieldClass hf hd :=
  (rfl)

/-- **The class of a generator can be computed with any balls.** For all finite systems of
cancelling balls which contain the trajectories through the points of `x` and through `z`, the
nowhere vanishing vector fields which agree with the gradient outside the balls represent the class
of `x` and `z`. -/
theorem vectorFieldClass_eq (hx : hX.IsHeegaardGenerator c x) (hz : hX.IsHeegaardBasepoint c z)
    (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3)
    {κ : Type*} [Finite κ] (B : CancellingBalls 𝓘(ℝ, E) f 3 κ)
    (hBz : closure (hX.flow.orbit z) ⊆ B.support)
    (hBx : ∀ y ∈ x, closure (hX.flow.orbit y) ⊆ B.support) :
    hx.vectorFieldClass hz hc hf hd = B.vectorFieldClass hf := by
  refine (hx.isCriticalPairing hz hc hd).vectorFieldClass_eq hf hd B ?_
  rintro ⟨y, rfl | hy⟩
  · exact hBz
  · exact hBx y hy

/-- **The `Spinᶜ` structure `𝔰_z(x)` of a Heegaard generator** (Ozsváth–Szabó): the isomorphism
class of the `Spinᶜ` structure on an oriented closed Riemannian three-manifold given by the class of
vector fields of the generator `x` and the basepoint `z`. -/
def spinCIsoClass (s : VectorBundleOrientation E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) (Fin 3))
    (o : Orientation ℝ ℝ³ (Fin 3)) (hx : hX.IsHeegaardGenerator c x)
    (hz : hX.IsHeegaardBasepoint c z) (hc : IsHeegaardLevel 𝓘(ℝ, E) f c)
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) :
    SpinCStructure.IsoClass E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) 3 :=
  (hx.vectorFieldClass hz hc hf hd).toSpinCIsoClass s o hd

variable (s : VectorBundleOrientation E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))

/-- The `Spinᶜ` structure `𝔰_z(x)` is that of the class of vector fields of `x` and `z`. -/
theorem spinCIsoClass_def (hx : hX.IsHeegaardGenerator c x) (hz : hX.IsHeegaardBasepoint c z)
    (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) :
    hx.spinCIsoClass s o hz hc hf hd = (hx.vectorFieldClass hz hc hf hd).toSpinCIsoClass s o hd :=
  (rfl)

/-- The `Spinᶜ` structure `𝔰_z(x)` induces the given orientation of the manifold. -/
@[simp]
theorem fiberOrientation_spinCIsoClass (hx : hX.IsHeegaardGenerator c x)
    (hz : hX.IsHeegaardBasepoint c z) (hc : IsHeegaardLevel 𝓘(ℝ, E) f c)
    (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) (y : M) :
    (hx.spinCIsoClass s o hz hc hf hd).fiberOrientation
      SpinCStructure.det_toSpecialOrthogonal_pos o y = s y := by
  rw [spinCIsoClass_def, VectorFieldClass.fiberOrientation_toSpinCIsoClass]

/-- **Generators with the same `Spinᶜ` structure.** The `Spinᶜ` structures `𝔰_z(x)` and `𝔰_z'(x')`
are isomorphic exactly when the vector fields of `x`, `z` and of `x'`, `z'` are homologous in
Turaev's sense. -/
theorem spinCIsoClass_eq_iff (hx : hX.IsHeegaardGenerator c x) (hz : hX.IsHeegaardBasepoint c z)
    (hx' : hX.IsHeegaardGenerator c x') (hz' : hX.IsHeegaardBasepoint c z')
    (hc : IsHeegaardLevel 𝓘(ℝ, E) f c) (hf : IsMorse 𝓘(ℝ, E) f) (hd : finrank ℝ E = 3) :
    hx.spinCIsoClass s o hz hc hf hd = hx'.spinCIsoClass s o hz' hc hf hd ↔
      hx.vectorFieldClass hz hc hf hd = hx'.vectorFieldClass hz' hc hf hd := by
  rw [spinCIsoClass_def, spinCIsoClass_def]
  exact (VectorFieldClass.toSpinCIsoClass_injective
    (E := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E) s o hd hd).eq_iff

end IsHeegaardGenerator

end SpinC

end IsAdaptedPseudoGradient

end TauCeti
