/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Embedding
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# One-dimensional stable and unstable manifolds consist of two trajectories

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, and `X` a
pseudo-gradient field adapted to `f`. At a critical point `x` of index `1`, the unstable manifold
`W^u(x)` is an embedded line through `x`. Its two half-lines are single trajectories of the flow, so
`W^u(x)` is `x` together with two disjoint orbits. Likewise, at a critical point of index `n - 1`,
the stable manifold `W^s(x)` is `x` together with two disjoint orbits.

This is the geometric input for the Morse complex in its lowest and highest degrees. When `X` also
satisfies the Morse–Smale condition, each of the two orbits ends at, respectively starts from, a
critical point of index `0`, respectively `n`. So the boundary of an index-one critical point
counts the two ends of its unstable manifold, and every critical point of index `n - 1` is reached
by exactly two trajectories from the critical points of index `n`. The decompositions themselves
hold for every adapted pseudo-gradient.

The proof reads the stable manifold through its parametrization by the stable subspace `L` of a
Morse chart (`TauCeti.IsAdaptedPseudoGradient.exists_stableParam`), which carries the scaling
`v ↦ e^{-s} v` of `L` to the time-`s` map of the flow. When `L` is a line spanned by `v`, the
points `c • v` with `c > 0` form the orbit of the image of `v`, and those with `c < 0` the orbit of
the image of `-v`. The unstable side is the stable side for `-X`, adapted to `-f`.

At a critical point `x` of index `1`, the unstable frame of a Morse chart sends a fixed nonzero
vector `v` of its line of coordinates of negative weight to a nonzero multiple of the velocity at
every point `y ≠ x` of `W^u(x)`. The sign of the derivative of `f` along this vector, the *side* of
`y`, is locally constant along `W^u(x)` and tells the two trajectories apart.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_stableSet_eq_insert_union_orbit`: at a critical point of
  index `n - 1`, the stable manifold is the critical point together with two disjoint orbits.
* `TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_eq_insert_union_orbit`: at a critical point
  of index `1`, the unstable manifold is the critical point together with two disjoint orbits.
* `TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_eq_insert_orbit_union_orbit`: at a critical
  point of index `1`, one of these two orbits can be taken to be the orbit of any given point of the
  unstable manifold other than the critical point.
* `TauCeti.IsAdaptedPseudoGradient.unstableSet_inter_stableSet_eq_orbit`: at a critical point of
  index `n - 1`, the trajectories from `p` form a single orbit when one of the two trajectories
  into the critical point comes from `p` and the other does not.
* `TauCeti.IsAdaptedPseudoGradient.eventually_unstableSet_eq_insert_union_orbit`: at a critical
  point of index `1` at which `X` is linear in a Morse chart, the two orbits are those of the
  points `y_c` and `y_{-c}` of the chart with coordinates `c` and `-c` in the direction of negative
  weight, for every small `c ≠ 0`.
* `TauCeti.IsAdaptedPseudoGradient.exists_smul_eq_and_unstableFrame_eq`: at a point of the line
  `W^u(x)` of a critical point `x` of index `1` where `X` does not vanish, the unstable frame sends
  a nonzero vector to the velocity, and every nonzero vector of the line of coordinates of negative
  weight is a nonzero multiple of it.
* `TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one`: at
  every point of `W^u(x)` other than `x`, `f` changes along the unstable frame of a nonzero vector;
  the sign of this derivative is the side of the point.
* `TauCeti.IsAdaptedPseudoGradient.eventually_sign_mvfderiv_unstableFrame_eq`: the side is locally
  constant along `W^u(x)`.
* `TauCeti.IsAdaptedPseudoGradient.mem_orbit_of_sign_mvfderiv_unstableFrame_eq`: points of `W^u(x)`
  on the same side lie on one trajectory.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1 (stable and unstable manifolds) and Chapter 4 (the Morse complex).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {x : M}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **A one-dimensional stable manifold consists of two trajectories.** If the critical point `x`
has Morse index `n - 1`, its stable manifold `W^s(x)` is `x` together with the orbits of two points
`y₁` and `y₂` different from `x`, and these two orbits are disjoint. -/
theorem exists_stableSet_eq_insert_union_orbit
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x + 1 = finrank ℝ E) :
    ∃ y₁ y₂ : M, y₁ ≠ x ∧ y₂ ≠ x ∧ Disjoint (hX.flow.orbit y₁) (hX.flow.orbit y₂) ∧
      hX.flow.stableSet x = insert x (hX.flow.orbit y₁ ∪ hX.flow.orbit y₂) := by
  obtain ⟨φ, δ, hemb, hrange, h0, -, hsmul⟩ := hX.exists_stableParam hx
  set ι := hX.stableParam φ δ
  have hinj : Injective ι := hemb.isEmbedding.injective
  -- The stable subspace of the chart is a line, spanned by some `v ≠ 0`.
  have hdim : finrank ℝ φ.stableSubspace = 1 := by
    have := φ.finrank_stableSubspace_add_manifoldMorseIndex
    omega
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hdim
  -- Scaling by `c > 0` moves along the orbit, by the time `-log c`.
  have horbit (w : φ.stableSubspace) {c : ℝ} (hc : 0 < c) :
      ι (c • w) = hX.flow (-Real.log c) (ι w) := by
    rw [← hsmul, neg_neg, Real.exp_log hc]
  refine ⟨ι v, ι (-v), fun h ↦ hv (hinj (h.trans h0.symm)),
    fun h ↦ hv (neg_eq_zero.1 (hinj (h.trans h0.symm))), ?_, ?_⟩
  · -- A common point would give `e^{-t} • (-v) = e^{-s} • v` with positive scalars.
    refine Set.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
    obtain ⟨s, rfl⟩ := (hX.flow.mem_orbit_iff).1 hz₁
    obtain ⟨t, ht⟩ := (hX.flow.mem_orbit_iff).1 hz₂
    rw [← hsmul, ← hsmul] at ht
    have heq := hinj ht
    rw [smul_neg] at heq
    have hzero : (Real.exp (-s) + Real.exp (-t)) • v = 0 := by
      rw [add_smul, ← heq, neg_add_cancel]
    exact hv ((smul_eq_zero.1 hzero).resolve_left (by positivity))
  · ext z
    rw [← hrange]
    simp only [mem_range, mem_insert_iff, mem_union, Flow.mem_orbit_iff]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨c, rfl⟩ := hspan w
      rcases lt_trichotomy c 0 with hc | rfl | hc
      · exact Or.inr (Or.inr ⟨_, (horbit (-v) (neg_pos.2 hc)).symm.trans (by rw [neg_smul_neg])⟩)
      · exact Or.inl (by rw [zero_smul, h0])
      · exact Or.inr (Or.inl ⟨_, (horbit v hc).symm⟩)
    · rintro (rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨0, h0⟩
      · exact ⟨_, hsmul v t⟩
      · exact ⟨_, hsmul (-v) t⟩

/-- **A one-dimensional unstable manifold consists of two trajectories.** If the critical point `x`
has Morse index `1`, its unstable manifold `W^u(x)` is `x` together with the orbits of two points
`y₁` and `y₂` different from `x`, and these two orbits are disjoint. -/
theorem exists_unstableSet_eq_insert_union_orbit (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) :
    ∃ y₁ y₂ : M, y₁ ≠ x ∧ y₂ ≠ x ∧ Disjoint (hX.flow.orbit y₁) (hX.flow.orbit y₂) ∧
      hX.flow.unstableSet x = insert x (hX.flow.orbit y₁ ∪ hX.flow.orbit y₂) := by
  -- The unstable manifold of `X` is the stable manifold of `-X`, at a point of index `n - 1`.
  have hsum := (hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx
    ).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  obtain ⟨y₁, y₂, h₁, h₂, hdisj, hW⟩ := (hX.neg hf).exists_stableSet_eq_insert_union_orbit
    (mfderiv_neg_eq_zero_iff.2 hx) (by omega)
  rw [← hX.unstableSet_eq_stableSet_neg hf, hX.neg_flow hf, Flow.orbit_reverse,
    Flow.orbit_reverse] at hW
  rw [hX.neg_flow hf, Flow.orbit_reverse, Flow.orbit_reverse] at hdisj
  exact ⟨y₁, y₂, h₁, h₂, hdisj, hW⟩

/-- **The trajectory through a given point of a one-dimensional unstable manifold.** If the critical
point `x` has Morse index `1`, every point `p ≠ x` of `W^u(x)` lies on one of its two trajectories:
`W^u(x)` is `x` together with the orbit of `p` and the orbit of a point `q ≠ x` off the orbit of
`p`. -/
theorem exists_unstableSet_eq_insert_orbit_union_orbit (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (hind : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) {p : M}
    (hp : p ∈ hX.flow.unstableSet x) (hpx : p ≠ x) :
    ∃ q, q ≠ x ∧ p ∉ hX.flow.orbit q ∧
      hX.flow.unstableSet x = insert x (hX.flow.orbit p ∪ hX.flow.orbit q) := by
  obtain ⟨y₁, y₂, h₁, h₂, hdisj, hW⟩ := hX.exists_unstableSet_eq_insert_union_orbit hf hx hind
  rw [hW] at hp
  rcases hp.resolve_left hpx with hp₁ | hp₂
  · exact ⟨y₂, h₂, hdisj.notMem_of_mem_left hp₁, by rw [hW, (hX.flow.orbit_eq_iff).2 hp₁]⟩
  · exact ⟨y₁, h₁, hdisj.notMem_of_mem_right hp₂,
      by rw [hW, (hX.flow.orbit_eq_iff).2 hp₂, union_comm]⟩

/-- **A single trajectory into a critical point of index `n - 1`.** Let `x` be a critical point of
index `n - 1`, so that `W^s(x) - {x}` consists of two trajectories. If a point `y` of `W^s(x)`
lies in the unstable manifold of `p` and a point `z ≠ x` of `W^s(x)` does not, then the
trajectories from `p` to `x` form the single orbit of `y`: membership in `W^u(p)` is constant along
each of the two trajectories, and `z` lies on the other one. When `y = x`, the point `p` is `x`
and both sides are `{x}`. -/
theorem unstableSet_inter_stableSet_eq_orbit (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x + 1 = finrank ℝ E) {p y z : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet x) (hz : z ∈ hX.flow.stableSet x)
    (hzx : z ≠ x) (hzp : z ∉ hX.flow.unstableSet p) :
    hX.flow.unstableSet p ∩ hX.flow.stableSet x = hX.flow.orbit y := by
  obtain ⟨y₁, y₂, -, -, -, hW⟩ := hX.exists_stableSet_eq_insert_union_orbit hx hind
  have horbit {a b : M} (ha : a ∈ hX.flow.orbit b) :
      a ∈ hX.flow.unstableSet p ↔ b ∈ hX.flow.unstableSet p := by
    obtain ⟨s, rfl⟩ := ha
    exact Flow.apply_mem_unstableSet_iff _ s
  have hside {a : M} (ha : a ∈ hX.flow.stableSet x) (hax : a ≠ x) :
      a ∈ hX.flow.orbit y₁ ∨ a ∈ hX.flow.orbit y₂ := by
    rw [hW] at ha
    exact (mem_insert_iff.1 ha).resolve_left hax
  -- Not both trajectories come from `p`, since the one through `z` does not.
  have hboth (h₁ : y₁ ∈ hX.flow.unstableSet p) (h₂ : y₂ ∈ hX.flow.unstableSet p) : False := by
    rcases hside hz hzx with h | h
    · exact hzp ((horbit h).2 h₁)
    · exact hzp ((horbit h).2 h₂)
  refine Subset.antisymm (fun w hw ↦ ?_) fun w ⟨s, hs⟩ ↦
    hs ▸ Flow.isInvariant_unstableSet_inter_stableSet _ p x s hy
  -- If `y = x`, then `p = x` and `w ∈ W^u(x) ∩ W^s(x)` is `x`.
  rcases eq_or_ne y x with rfl | hyx
  · obtain rfl := hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero hx hy.1
    rw [hX.eq_of_mem_unstableSet_inter_stableSet hw]
    exact Flow.mem_orbit_self _ _
  -- Otherwise `x ∉ W^u(p)`, since `y ∈ W^u(x) ∩ W^s(x)` would be `x`.
  have hwx : w ≠ x := by
    rintro rfl
    obtain rfl := hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero hx hw.1
    exact hyx (hX.eq_of_mem_unstableSet_inter_stableSet hy)
  obtain ⟨b, hwb, hyb⟩ : ∃ b, w ∈ hX.flow.orbit b ∧ y ∈ hX.flow.orbit b := by
    rcases hside hw.2 hwx with hw' | hw' <;> rcases hside hy.2 hyx with hy' | hy'
    · exact ⟨y₁, hw', hy'⟩
    · exact (hboth ((horbit hw').1 hw.1) ((horbit hy').1 hy.1)).elim
    · exact (hboth ((horbit hy').1 hy.1) ((horbit hw').1 hw.1)).elim
    · exact ⟨y₂, hw', hy'⟩
  rwa [(Flow.orbit_eq_iff _).2 hyb]

section UnstableAxis

variable {hX} {φ : MorseChart E f x} (hφ : ∀ y ∈ φ.toChart.source,
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
include hφ

/-- On the unstable axis, the points with opposite coordinates `c` and `-c ≠ 0` lie on different
orbits: the unstable frame of `c` is the velocity at the first point and its opposite at the
second, while the flow carries the frame and the velocity at the first point to positive multiples
of those at the second. -/
private theorem notMem_orbit_toChart_symm_negativeExtend_neg (hf : IsMorse 𝓘(ℝ, E) f)
    {c : {i // φ.weight i < 0} → ℝ} (hc : c ≠ 0)
    (h₁ : φ.negativeExtend c ∈ φ.toChart.target ∧
      φ.toChart.symm (φ.negativeExtend c) ∈ hX.flow.unstableSet x ∧
      hX.unstableFrame φ (φ.toChart.symm (φ.negativeExtend c)) c =
        X (φ.toChart.symm (φ.negativeExtend c)))
    (h₂ : φ.negativeExtend (-c) ∈ φ.toChart.target ∧
      φ.toChart.symm (φ.negativeExtend (-c)) ∈ hX.flow.unstableSet x ∧
      hX.unstableFrame φ (φ.toChart.symm (φ.negativeExtend (-c))) (-c) =
        X (φ.toChart.symm (φ.negativeExtend (-c)))) :
    φ.toChart.symm (φ.negativeExtend (-c)) ∉
      hX.flow.orbit (φ.toChart.symm (φ.negativeExtend c)) := by
  set y₁ := φ.toChart.symm (φ.negativeExtend c)
  set y₂ := φ.toChart.symm (φ.negativeExtend (-c))
  intro h
  obtain ⟨t, ht⟩ := (hX.flow.mem_orbit_iff).1 h
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes hφ hf h₁.2.1).exists
  -- The frame at `y₂` on `c` is `e^{-t}` times the velocity, and also minus the velocity.
  have hflow := unstableFrame_flow hφ hT t c
  rw [h₁.2.2, hX.mfderiv_flow_apply_self, ht] at hflow
  have hneg : hX.unstableFrame φ y₂ c = -X y₂ := by
    rw [← h₂.2.2, map_neg, neg_neg]
  rw [hneg, eq_comm, ← sub_eq_zero, sub_neg_eq_add] at hflow
  have hsum : (Real.exp (-t) + 1) • X y₂ = 0 := by rwa [add_smul, one_smul]
  have hX0 : X y₂ = 0 := (smul_eq_zero.1 hsum).resolve_left (by positivity)
  -- So `y₂` is a rest point on the unstable manifold of `x`, hence `x` itself, which is not on
  -- the axis away from `0`.
  have hcrit := hX.eq_zero_iff.1 hX0
  exact φ.toChart_symm_negativeExtend_ne (neg_ne_zero.2 hc) h₂.1
    (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero hcrit h₂.2.1)

/-- **The two trajectories leaving a critical point of index one.** Let `X` be linear in the Morse
chart `φ` at a critical point `x` of index `1`. For every small `c ≠ 0` in the space of coordinates
of negative weight, which is a line, the points `y_c` and `y_{-c}` of the chart with coordinates
`c` and `-c` in the direction of negative weight and `0` elsewhere lie on different orbits, and the
unstable manifold of `x` is `x` together with these two orbits. -/
theorem eventually_unstableSet_eq_insert_union_orbit (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 1) :
    ∀ᶠ c in 𝓝[≠] (0 : {i // φ.weight i < 0} → ℝ),
      φ.toChart.symm (φ.negativeExtend (-c)) ∉
          hX.flow.orbit (φ.toChart.symm (φ.negativeExtend c)) ∧
        hX.flow.unstableSet x = insert x (hX.flow.orbit (φ.toChart.symm (φ.negativeExtend c)) ∪
          hX.flow.orbit (φ.toChart.symm (φ.negativeExtend (-c)))) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_mem_unstableSet_and_unstableFrame_eq_and_neg (hX := hX) hφ),
    self_mem_nhdsWithin] with c ⟨h₁, h₂⟩ hc
  set y₁ := φ.toChart.symm (φ.negativeExtend c)
  set y₂ := φ.toChart.symm (φ.negativeExtend (-c))
  have hc : c ≠ 0 := mem_compl_singleton_iff.1 hc
  have hsep := notMem_orbit_toChart_symm_negativeExtend_neg hφ hf hc h₁ h₂
  refine ⟨hsep, ?_⟩
  obtain ⟨u₁, u₂, -, -, -, hW⟩ := hX.exists_unstableSet_eq_insert_union_orbit hf
    (hX.mfderiv_eq_zero_of_mem_unstableSet h₁.2.1) hx
  have hy₁ : y₁ ≠ x := φ.toChart_symm_negativeExtend_ne hc h₁.1
  have hy₂ : y₂ ≠ x := φ.toChart_symm_negativeExtend_ne (neg_ne_zero.2 hc) h₂.1
  have hmem₁ := h₁.2.1
  have hmem₂ := h₂.2.1
  rw [hW] at hmem₁ hmem₂
  -- Neither point is `x`, and they lie on different orbits, so each of `u₁` and `u₂` shares its
  -- orbit with exactly one of them.
  rcases hmem₁ with h | h | h
  · exact absurd h hy₁
  · rcases hmem₂ with h' | h' | h'
    · exact absurd h' hy₂
    · exact (hsep (by rw [hX.flow.orbit_eq_iff.2 h]; exact h')).elim
    · rw [hW, hX.flow.orbit_eq_iff.2 h, hX.flow.orbit_eq_iff.2 h']
  · rcases hmem₂ with h' | h' | h'
    · exact absurd h' hy₂
    · rw [hW, hX.flow.orbit_eq_iff.2 h, hX.flow.orbit_eq_iff.2 h', union_comm]
    · exact (hsep (by rw [hX.flow.orbit_eq_iff.2 h]; exact h')).elim

end UnstableAxis

/-! ### The side of a point of a one-dimensional unstable manifold -/

section Side

variable {hX} {φ : MorseChart E f x}
  (hφ : ∀ y ∈ φ.toChart.source,
    φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  (hf : IsMorse 𝓘(ℝ, E) f) (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 1)
include hφ hf hx

/-- **The frame direction of a point of a one-dimensional unstable manifold.** At a point `y` of
`W^u(x)` where `X` does not vanish, the unstable frame sends the nonzero vector
`a = e^T ν(φ (Φ_{-T} y))`, read at a linear backward time `T`, to the velocity `X y`, and every
nonzero vector `v` of the line of coordinates of negative weight is `κ a` for some `κ ≠ 0`. -/
theorem exists_smul_eq_and_unstableFrame_eq {y : M} (hy : y ∈ hX.flow.unstableSet x)
    (hXy : X y ≠ 0) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0) :
    ∃ T ∈ hX.linearBackwardTimes φ y, ∃ κ : ℝ, κ ≠ 0 ∧
      κ • (Real.exp T • φ.negativeCoord (φ.toChart (hX.flow (-T) y))) = v ∧
      hX.unstableFrame φ y (Real.exp T • φ.negativeCoord (φ.toChart (hX.flow (-T) y))) = X y := by
  obtain ⟨T, hT⟩ := (hX.eventually_mem_linearBackwardTimes hφ hf hy).exists
  have ha := unstableFrame_exp_smul_negativeCoord hφ hf hy hT
  have ha0 : Real.exp T • φ.negativeCoord (φ.toChart (hX.flow (-T) y)) ≠ 0 := fun h₀ ↦
    hXy (by rw [← ha, h₀, map_zero])
  obtain ⟨κ, hκ⟩ := exists_smul_eq_of_finrank_eq_one (φ.finrank_negativeWeight_fun.trans hx) ha0 v
  exact ⟨T, hT, κ, fun h₀ ↦ hv (by rw [← hκ, h₀, zero_smul]), hκ, ha⟩

/-- **Different trajectories leave a critical point of index `1` in opposite directions.** If
`y₁` and `y₂` are points of `W^u(x)` on different orbits, away from the critical points, the
unstable frames at `y₁` and `y₂` send to their velocities two vectors `a₁ ≠ 0` and `a₂ = κ a₁`
with `κ < 0`. -/
private theorem exists_unstableFrame_eq_of_morseIndex_eq_one {y₁ y₂ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet x) (hy₂ : y₂ ∈ hX.flow.unstableSet x) (hX₁ : X y₁ ≠ 0)
    (hX₂ : X y₂ ≠ 0) (hne : y₂ ∉ hX.flow.orbit y₁) :
    ∃ a₁ a₂ : {i // φ.weight i < 0} → ℝ, ∃ κ : ℝ, κ < 0 ∧ a₁ ≠ 0 ∧ κ • a₁ = a₂ ∧
      hX.unstableFrame φ y₁ a₁ = X y₁ ∧ hX.unstableFrame φ y₂ a₂ = X y₂ := by
  -- Write a nonzero vector `v` of the line as `κ₁ a₁` and as `κ₂ a₂`, so `a₂ = (κ₁ / κ₂) a₁`.
  have : Nontrivial ({i // φ.weight i < 0} → ℝ) :=
    Module.nontrivial_of_finrank_eq_succ (φ.finrank_negativeWeight_fun.trans hx)
  obtain ⟨v, hv⟩ := exists_ne (0 : {i // φ.weight i < 0} → ℝ)
  obtain ⟨T₁, hT₁, κ₁, hκ₁, hv₁, ha₁⟩ := exists_smul_eq_and_unstableFrame_eq hφ hf hx hy₁ hX₁ hv
  obtain ⟨T₂, hT₂, κ₂, hκ₂, hv₂, ha₂⟩ := exists_smul_eq_and_unstableFrame_eq hφ hf hx hy₂ hX₂ hv
  have hκ : Real.exp T₂ • φ.negativeCoord (φ.toChart (hX.flow (-T₂) y₂)) =
      (κ₁ / κ₂) • (Real.exp T₁ • φ.negativeCoord (φ.toChart (hX.flow (-T₁) y₁))) := by
    rw [div_eq_inv_mul, ← smul_smul, hv₁, ← hv₂, smul_smul, inv_mul_cancel₀ hκ₂, one_smul]
  refine ⟨_, _, κ₁ / κ₂, ?_, fun h₀ ↦ hv (by rw [← hv₁, h₀, smul_zero]), hκ.symm, ha₁, ha₂⟩
  -- A positive ratio would put `y₂` on the orbit of `y₁`.
  refine (div_ne_zero hκ₁ hκ₂).lt_or_gt.resolve_right fun hpos ↦ hne ?_
  exact hX.flow.mem_orbit_iff.2
    ⟨_, flow_log_eq_of_exp_smul_negativeCoord_eq hφ hf hy₁ hy₂ hT₁ hT₂ hpos hκ⟩

/-- **The frame sees `f` change at every point of a one-dimensional unstable manifold** other than
`x`: the derivative of `f` along the frame of a nonzero vector `v` does not vanish there. -/
theorem mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one {y : M}
    (hy : y ∈ hX.flow.unstableSet x) (hyx : y ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0) :
    mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y v) ≠ 0 := by
  have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0 := fun h₀ ↦
    hyx (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy)
  obtain ⟨T, -, κ, hκ, hv', ha⟩ :=
    exists_smul_eq_and_unstableFrame_eq hφ hf hx hy (hX.ne_zero_of_mfderiv_ne_zero hd) hv
  rw [← hv', map_smul, ha, map_smul, smul_eq_mul]
  exact mul_ne_zero hκ (hX.mvfderiv_apply_lt_zero y hd).ne

/-- **Points on the same side of `x` lie on one trajectory.** On a one-dimensional unstable
manifold, if `f` changes with the same sign along the frame of a nonzero vector `v` at two points
`y₁, y₂ ≠ x`, then `y₂` lies on the orbit of `y₁`: on different orbits the frame would send `v` to
multiples of the two velocities of opposite signs. -/
theorem mem_orbit_of_sign_mvfderiv_unstableFrame_eq {y₁ y₂ : M}
    (hy₁ : y₁ ∈ hX.flow.unstableSet x) (hy₂ : y₂ ∈ hX.flow.unstableSet x) (hy₁x : y₁ ≠ x)
    (hy₂x : y₂ ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0)
    (hs : SignType.sign (mvfderiv 𝓘(ℝ, E) f y₁ (hX.unstableFrame φ y₁ v)) =
      SignType.sign (mvfderiv 𝓘(ℝ, E) f y₂ (hX.unstableFrame φ y₂ v))) :
    y₂ ∈ hX.flow.orbit y₁ := by
  have hd₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y₁ ≠ 0 := fun h₀ ↦
    hy₁x (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy₁)
  have hd₂ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y₂ ≠ 0 := fun h₀ ↦
    hy₂x (hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero h₀ hy₂)
  by_contra hne
  -- On different orbits the frame sends `a₁` and `κ a₁`, with `κ < 0`, to the two velocities.
  obtain ⟨a₁, a₂, κ, hκ0, ha₁0, hκ, ha₁, ha₂⟩ := exists_unstableFrame_eq_of_morseIndex_eq_one hφ hf
    hx hy₁ hy₂ (hX.ne_zero_of_mfderiv_ne_zero hd₁) (hX.ne_zero_of_mfderiv_ne_zero hd₂) hne
  obtain ⟨μ, rfl⟩ := exists_smul_eq_of_finrank_eq_one (φ.finrank_negativeWeight_fun.trans hx)
    ha₁0 v
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact hv (zero_smul _ _)
  have e₁ : mvfderiv 𝓘(ℝ, E) f y₁ (hX.unstableFrame φ y₁ (μ • a₁)) =
      μ * mvfderiv 𝓘(ℝ, E) f y₁ (X y₁) := by
    rw [map_smul, ha₁, map_smul, smul_eq_mul]
  have e₂ : mvfderiv 𝓘(ℝ, E) f y₂ (hX.unstableFrame φ y₂ (μ • a₁)) =
      μ / κ * mvfderiv 𝓘(ℝ, E) f y₂ (X y₂) := by
    rw [show μ • a₁ = (μ / κ) • a₂ by rw [← hκ, smul_smul, div_mul_cancel₀ _ hκ0.ne], map_smul,
      ha₂, map_smul, smul_eq_mul]
  -- Along the velocities `f` decreases, so the two derivatives have opposite signs.
  have hdf₁ := hX.mvfderiv_apply_lt_zero y₁ hd₁
  have hdf₂ := hX.mvfderiv_apply_lt_zero y₂ hd₂
  rw [e₁, e₂] at hs
  rcases hμ.lt_or_gt with h | h
  · rw [(sign_eq_one_iff).2 (mul_pos_of_neg_of_neg h hdf₁), (sign_eq_neg_one_iff).2
      (mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg h hκ0) hdf₂)] at hs
    exact absurd hs (by decide)
  · rw [(sign_eq_neg_one_iff).2 (mul_neg_of_pos_of_neg h hdf₁), (sign_eq_one_iff).2
      (mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg h hκ0) hdf₂)] at hs
    exact absurd hs (by decide)

/-- **The side is locally constant along the unstable manifold.** Near a point `y₀ ≠ x` of a
one-dimensional unstable manifold, the derivative of `f` along the frame of a nonzero vector keeps
its sign on `W^u(x)`. -/
theorem eventually_sign_mvfderiv_unstableFrame_eq {y₀ : M} (hy₀ : y₀ ∈ hX.flow.unstableSet x)
    (hy₀x : y₀ ≠ x) {v : {i // φ.weight i < 0} → ℝ} (hv : v ≠ 0) :
    ∀ᶠ y in 𝓝[hX.flow.unstableSet x] y₀,
      SignType.sign (mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y v)) =
        SignType.sign (mvfderiv 𝓘(ℝ, E) f y₀ (hX.unstableFrame φ y₀ v)) := by
  have hcont : ContinuousWithinAt (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y v))
      (hX.flow.unstableSet x) y₀ :=
    ((hX.continuousWithinAt_mvfderiv_comp_unstableFrame hφ hf
      (hf.contMDiff.contMDiffAt.of_le (by norm_cast)) hy₀).clm_apply continuousWithinAt_const)
  rcases (mvfderiv_unstableFrame_ne_zero_of_manifoldMorseIndex_eq_one hφ hf hx hy₀ hy₀x hv
    ).lt_or_gt with hneg | hpos
  · filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with y hy
    rw [(sign_eq_neg_one_iff).2 hy, (sign_eq_neg_one_iff).2 hneg]
  · filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy
    rw [(sign_eq_one_iff).2 hy, (sign_eq_one_iff).2 hpos]

end Side

end IsAdaptedPseudoGradient

end TauCeti
