/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold
import TauCeti.Geometry.Manifold.Morse.Stable.OneDimensional

/-!
# The Morse boundary on a one-dimensional manifold

Let `f` be a Morse function on a compact connected boundaryless manifold `M` of dimension `1`, and
`X` a pseudo-gradient adapted to `f`. Every critical point has index `0` or `1`, so `X` is
Morse–Smale (`TauCeti.IsAdaptedPseudoGradient.isMorseSmale_of_finrank_eq_one`), and the Morse
boundary only sends critical points of index `1` to combinations of critical points of index `0`.
The unstable manifold of a critical point `p` of index `1` is `p` together with two trajectories,
each ending at a critical point of index `0`. This file shows that the two ends are different as
soon as `f` has a third critical point.

Indeed, suppose that both trajectories leaving `p` end at the same critical point `q`. In dimension
one the stable manifold of `q` is also `q` together with two trajectories, which must be these two,
so `W^u(p) ∪ W^s(q)` consists of `p`, `q` and the two trajectories between them. This set is open,
since `W^u(p)` and `W^s(q)` are open in dimension one. Its complement is the union of the open
unstable manifolds of the other critical points of index `1` and the open stable manifolds of the
other critical points of index `0`, so it is closed. On a connected manifold it is everything, and
`p` and `q` are the only critical points
(`TauCeti.IsAdaptedPseudoGradient.eq_or_eq_of_mem_unstableSet_inter_stableSet`).

Consequently, when `f` has a critical point other than `p` and the ends of its trajectories, there
is exactly one trajectory from `p` to each of two distinct critical points `q₀` and `q₁` of index
`0`, and none to any other critical point. So the mod-two Morse boundary of `p` is `q₀ + q₁`, and
the integral Morse boundary of `p` has coefficients `±1` at `q₀` and `q₁`, opposite once weighted by
the augmentation signs, and `0` elsewhere. On the circle with two maxima and two minima this
determines the Morse differential up to the orientations of the unstable manifolds.

**Morse cohomology in degree zero.** Let `η` be a linear form of degree zero on the Morse chains
with coefficients in a commutative ring `R`, with `η ∘ ∂ = 0`. At the two ends `q₀ ≠ q₁` of a
critical point `p` of index `1` the boundary of `p` is `c₀ q₀ + c₁ q₁` with `c₀, c₁ = ±1` and
`ε(q₀) c₀ + ε(q₁) c₁ = 0`, where `ε` is the augmentation sign; so `η(∂p) = 0` forces
`ε(q₀) η(q₀) = ε(q₁) η(q₁)`. The values `ε(q) η(q)` are then the same at every critical point of
index `0`, by connectedness. For a value `κ`, the points flowing to a critical point `q` of index
`0` with `ε(q) η(q) = κ`, together with the unstable manifolds of the critical points of index `1`
whose trajectories end there, form an open set, and so do those defined by the other values. In
dimension one the stable manifolds of the critical points of index `0` and the unstable manifolds
of those of index `1` cover `M`, so these two open sets cover `M`, and they are disjoint. On a
connected manifold the second one is empty. Hence `η` is a multiple of the augmentation
(`TauCeti.IsAdaptedPseudoGradient.eq_smul_signedMorseAugmentation_of_finrank_eq_one`): the Morse
cohomology of degree zero is spanned by the augmentation, for every Morse function, every adapted
pseudo-gradient and all orientation data.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `isMorseSmale_of_finrank_eq_one`: on a one-dimensional manifold every adapted pseudo-gradient is
  Morse–Smale.
* `exists_flow_eq_of_mfderiv_ne_zero_of_finrank_eq_one`: every point where `df` does not vanish
  lies on a trajectory from a critical point of index `1` to one of index `0`.
* `eq_or_eq_of_mem_unstableSet_inter_stableSet`: if two different trajectories leaving a critical
  point `p` of index `1` both end at `q`, then `p` and `q` are the only critical points.
* `exists_ne_morseTrajectorySlice_eq_singleton_of_finrank_eq_one`: otherwise there is exactly one
  trajectory from `p` to each of two distinct critical points of index `0`, and none to any other
  point.
* `IsMorseSmale.exists_ne_morseBoundary_single_of_finrank_eq_one`: the mod-two Morse boundary of
  `p` is the sum of these two critical points.
* `exists_ne_signedMorseBoundaryCoeff_of_finrank_eq_one`: the integral Morse boundary of `p` has
  coefficients `±1` at these two critical points, cancelling under the augmentation, and `0`
  elsewhere.
* `eq_smul_signedMorseAugmentation_of_finrank_eq_one`: a linear form of degree zero vanishing on
  boundaries is a multiple of the augmentation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (the Morse complex of the circle in the continuation
  examples).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex, and its computation for the circle).
-/

public section

open Function Module Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **Pseudo-gradients on a one-dimensional manifold are Morse–Smale.** On a manifold of dimension
`1` every critical point has index `0` or `1`, so the Morse–Smale condition holds for every
adapted pseudo-gradient. -/
theorem isMorseSmale_of_finrank_eq_one (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1) :
    hX.IsMorseSmale :=
  IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank hf fun x _ ↦
    manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one hE f x

/-- **Trajectories through the regular points.** In dimension `1`, every point where `df` does not
vanish lies on a trajectory from a critical point of index `1` to a critical point of index `0`,
through a point of its middle-level slice. -/
theorem exists_flow_eq_of_mfderiv_ne_zero_of_finrank_eq_one (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) {x : M} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) :
    ∃ (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1})
      (q : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}),
      ∃ y ∈ hX.morseTrajectorySlice p.val.val q.val.val, ∃ s, hX.flow s y = x := by
  obtain ⟨a, ha, hta⟩ := hX.exists_tendsto_atBot x
  obtain ⟨b, hb, htb⟩ := hX.exists_tendsto_atTop x
  have hxu : x ∈ hX.flow.unstableSet a := Flow.mem_unstableSet.2 hta
  have hxs : x ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 htb
  have hb0 : manifoldMorseIndex 𝓘(ℝ, E) f b = 0 := by
    by_contra h
    exact hx (hX.eq_of_mem_stableSet_of_finrank_eq_one hE hb h hxs ▸ hb)
  have ha1 : manifoldMorseIndex 𝓘(ℝ, E) f a = 1 := by
    rcases manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one (I := 𝓘(ℝ, E)) (M := M) hE
      f a with h | h
    · rw [hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf ha h,
        mem_singleton_iff] at hxu
      exact absurd (hxu ▸ ha) hx
    · rw [h, hE]
  obtain ⟨s, hs, -⟩ := hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet
    (ne_of_manifoldMorseIndex_eq_add_one (by rw [ha1, hb0])) ⟨hxu, hxs⟩
  refine ⟨⟨⟨a, mem_criticalPoints_iff_mfderiv_eq_zero.2 ha⟩, ha1⟩,
    ⟨⟨b, mem_criticalPoints_iff_mfderiv_eq_zero.2 hb⟩, hb0⟩, hX.flow s x,
    hX.mem_morseTrajectorySlice.2 ⟨(Flow.apply_mem_unstableSet_iff _ s).2 hxu,
      (Flow.apply_mem_stableSet_iff _ s).2 hxs, hs⟩, -s, ?_⟩
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- The **other basins** of a pair of critical points `p` and `q`: the union of the unstable
manifolds of the critical points of index `1` other than `p` and the stable manifolds of the
critical points of index `0` other than `q`. -/
private noncomputable def otherBasins (p q : M) : Set M :=
  (⋃ a ∈ {a | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 ∧ manifoldMorseIndex 𝓘(ℝ, E) f a = 1 ∧ a ≠ p},
    hX.flow.unstableSet a) ∪
  ⋃ b ∈ {b | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 ∧ manifoldMorseIndex 𝓘(ℝ, E) f b = 0 ∧ b ≠ q},
    hX.flow.stableSet b

/-- In dimension one, the other basins are open. -/
private theorem isOpen_otherBasins (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1) (p q : M) :
    IsOpen (hX.otherBasins p q) := by
  refine (isOpen_biUnion ?_).union (isOpen_biUnion ?_)
  · rintro a ⟨ha, ha1, -⟩
    exact hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf ha (ha1.trans hE.symm)
  · rintro b ⟨hb, hb0, -⟩
    exact hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero hb hb0

/-- In dimension one, every point lies on `W^u(p)`, on `W^s(q)` or in the other basins: it lies on
a trajectory from a critical point `a` to a critical point `b`, and no trajectory runs from a
critical point of index `0` to a different one of index `1`. -/
private theorem mem_or_mem_otherBasins (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1)
    (p q z : M) :
    z ∈ hX.flow.unstableSet p ∪ hX.flow.stableSet q ∨ z ∈ hX.otherBasins p q := by
  obtain ⟨a, ha, hza⟩ := hX.exists_tendsto_atBot z
  obtain ⟨b, hb, hzb⟩ := hX.exists_tendsto_atTop z
  have hz : z ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b :=
    ⟨Flow.mem_unstableSet.2 hza, Flow.mem_stableSet.2 hzb⟩
  have hale : manifoldMorseIndex 𝓘(ℝ, E) f a ≤ 1 := hE ▸ manifoldMorseIndex_le_finrank
  have hble : manifoldMorseIndex 𝓘(ℝ, E) f b ≤ 1 := hE ▸ manifoldMorseIndex_le_finrank
  by_cases hap : a = p
  · exact Or.inl (Or.inl (hap ▸ hz.1))
  by_cases hbq : b = q
  · exact Or.inl (Or.inr (hbq ▸ hz.2))
  by_cases ha1 : manifoldMorseIndex 𝓘(ℝ, E) f a = 1
  · exact Or.inr (Or.inl (mem_biUnion ⟨ha, ha1, hap⟩ hz.1))
  by_cases hb0 : manifoldMorseIndex 𝓘(ℝ, E) f b = 0
  · exact Or.inr (Or.inr (mem_biUnion ⟨hb, hb0, hbq⟩ hz.2))
  -- Otherwise `a` has index `0` and `b` index `1`, which no trajectory joins.
  have hab : a ≠ b := fun h ↦ by rw [h] at ha1; exact ha1 (by omega)
  have := hX.manifoldMorseIndex_lt_of_mem_unstableSet_inter_stableSet hf hab hz
    ((hX.isMorseSmale_of_finrank_eq_one hf hE).span_mtangentConeAt_sup_eq_top hz)
  omega

/-- If `W^u(p) - {p}` and `W^s(q) - {q}` are the same set `O` of points, for critical points `p`
of index `1` and `q` of index `0`, then `W^u(p) ∪ W^s(q)` does not meet the other basins: a point
of the unstable manifold of another critical point of index `1` cannot lie on `O`, nor be `q`, and
likewise on the stable side. -/
private theorem disjoint_otherBasins {p q : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0)
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0)
    (hqi : manifoldMorseIndex 𝓘(ℝ, E) f q = 0) {O : Set M}
    (hWu : hX.flow.unstableSet p = insert p O) (hWs : hX.flow.stableSet q = insert q O) :
    Disjoint (hX.flow.unstableSet p ∪ hX.flow.stableSet q) (hX.otherBasins p q) := by
  refine Set.disjoint_left.2 fun z hzS hzT ↦ ?_
  rcases hzT with hzT | hzT
  · obtain ⟨a, ⟨-, ha1, hap⟩, hza⟩ := mem_iUnion₂.1 hzT
    have hzu : z ∉ hX.flow.unstableSet p := Set.disjoint_left.1 (Flow.disjoint_unstableSet hap) hza
    -- So `z ∈ W^s(q) - W^u(p)`, which is `q`, on no unstable manifold of index `1`.
    have hzq : z = q := by
      have hzs : z ∈ insert q O := hWs ▸ hzS.resolve_left hzu
      exact hzs.resolve_right fun h ↦ hzu (hWu ▸ mem_insert_of_mem _ h)
    subst hzq
    rw [← Flow.eq_of_mem_unstableSet (hX.flow_apply_of_mfderiv_eq_zero hq) hza, hqi] at ha1
    exact zero_ne_one ha1
  · obtain ⟨b, ⟨-, hb0, hbq⟩, hzb⟩ := mem_iUnion₂.1 hzT
    have hzs : z ∉ hX.flow.stableSet q := Set.disjoint_left.1 (Flow.disjoint_stableSet hbq) hzb
    -- So `z ∈ W^u(p) - W^s(q)`, which is `p`, on no stable manifold of index `0`.
    have hzp : z = p := by
      have hzu : z ∈ insert p O := hWu ▸ hzS.resolve_right hzs
      exact hzu.resolve_right fun h ↦ hzs (hWs ▸ mem_insert_of_mem _ h)
    subst hzp
    rw [← Flow.eq_of_mem_stableSet (hX.flow_apply_of_mfderiv_eq_zero hp) hzb, hpi] at hb0
    exact one_ne_zero hb0

/-- If a set `W` is a point `x` together with two orbits, and two points of `W` other than `x` lie
on different orbits, then `W` is `x` together with their orbits. -/
private theorem eq_insert_orbit_union_orbit {W : Set M} {x y₁ y₂ : M}
    (hW : ∃ u₁ u₂, W = insert x (hX.flow.orbit u₁ ∪ hX.flow.orbit u₂)) (hy₁ : y₁ ∈ W \ {x})
    (hy₂ : y₂ ∈ W \ {x}) (hne : y₂ ∉ hX.flow.orbit y₁) :
    W = insert x (hX.flow.orbit y₁ ∪ hX.flow.orbit y₂) := by
  obtain ⟨u₁, u₂, rfl⟩ := hW
  rw [hX.flow.orbit_union_orbit_eq ((mem_insert_iff.1 hy₁.1).resolve_left hy₁.2)
    ((mem_insert_iff.1 hy₂.1).resolve_left hy₂.2) hne]

variable [ConnectedSpace M]

/-- **A pair of trajectories with common ends fills a connected one-dimensional manifold.** Let `p`
be a critical point of index `1` and `q` one of index `0` on a compact connected manifold of
dimension `1`. If two points `y₁` and `y₂` on different orbits both lie on trajectories from `p`
to `q`, then `p` and `q` are the only critical points of `f`. -/
theorem eq_or_eq_of_mem_unstableSet_inter_stableSet (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) {p q y₁ y₂ : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0)
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0)
    (hqi : manifoldMorseIndex 𝓘(ℝ, E) f q = 0)
    (hy₁ : y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hy₂ : y₂ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hne : y₂ ∉ hX.flow.orbit y₁)
    {c : M} (hc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0) : c = p ∨ c = q := by
  have hpq : p ≠ q := fun h ↦ by rw [h, hqi] at hpi; exact zero_ne_one hpi
  -- The points of `W^u(p) ∩ W^s(q)` are neither `p` nor `q`.
  have hmem {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
      y ∈ hX.flow.unstableSet p \ {p} ∧ y ∈ hX.flow.stableSet q \ {q} :=
    ⟨⟨hy.1, fun he ↦ hpq (Flow.eq_of_mem_stableSet (hX.flow_apply_of_mfderiv_eq_zero hp)
        (by rw [← mem_singleton_iff.1 he]; exact hy.2))⟩,
      ⟨hy.2, fun he ↦ hpq (Flow.eq_of_mem_unstableSet (hX.flow_apply_of_mfderiv_eq_zero hq)
        (by rw [← mem_singleton_iff.1 he]; exact hy.1)).symm⟩⟩
  -- So `W^u(p)` and `W^s(q)` are `p` and `q` together with the orbits of `y₁` and `y₂`.
  have hWu : hX.flow.unstableSet p = insert p (hX.flow.orbit y₁ ∪ hX.flow.orbit y₂) := by
    obtain ⟨u₁, u₂, -, -, -, hW⟩ := hX.exists_unstableSet_eq_insert_union_orbit hf hp hpi
    exact hX.eq_insert_orbit_union_orbit ⟨u₁, u₂, hW⟩ (hmem hy₁).1 (hmem hy₂).1 hne
  have hWs : hX.flow.stableSet q = insert q (hX.flow.orbit y₁ ∪ hX.flow.orbit y₂) := by
    obtain ⟨u₁, u₂, -, -, -, hW⟩ := hX.exists_stableSet_eq_insert_union_orbit hq (by omega)
    exact hX.eq_insert_orbit_union_orbit ⟨u₁, u₂, hW⟩ (hmem hy₁).2 (hmem hy₂).2 hne
  -- So `S = W^u(p) ∪ W^s(q)` is open, and its complement is the open union of the other basins.
  set S := hX.flow.unstableSet p ∪ hX.flow.stableSet q
  have hST : Sᶜ = hX.otherBasins p q :=
    Set.Subset.antisymm (fun z hz ↦ (hX.mem_or_mem_otherBasins hf hE p q z).resolve_left hz)
      (hX.disjoint_otherBasins hp hpi hq hqi hWu hWs).subset_compl_left
  have hclopen : IsClopen S :=
    ⟨isOpen_compl_iff.1 (hST ▸ hX.isOpen_otherBasins hf hE p q),
      (hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf hp (hpi.trans hE.symm)).union
        (hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero hq hqi)⟩
  -- On a connected manifold the nonempty clopen set `S` is everything.
  have huniv : S = univ := (isClopen_iff.1 hclopen).resolve_left
    (Nonempty.ne_empty ⟨p, Or.inl (Flow.self_mem_unstableSet_iff.2
      (hX.flow_apply_of_mfderiv_eq_zero hp))⟩)
  rcases (huniv ▸ mem_univ c : c ∈ S) with hcS | hcS
  · exact Or.inl (Flow.eq_of_mem_unstableSet (hX.flow_apply_of_mfderiv_eq_zero hc) hcS)
  · exact Or.inr (Flow.eq_of_mem_stableSet (hX.flow_apply_of_mfderiv_eq_zero hc) hcS)

omit [ConnectedSpace M] in
/-- **The trajectories leaving a maximum with two different ends.** Let `p` be a point of index `1`
whose trajectory slices are `W(p, q) = w '' {i | b i = q}` for all `q ≠ p`, where `b 0 ≠ b 1` are
points of index `0`. Then there is exactly one trajectory from `p` to each `b i`, and none from `p`
to any other point but `p` itself. -/
private theorem morseTrajectorySlice_eq_singleton_and_eq_empty {p : M}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) {w b : Fin 2 → M}
    (hb : ∀ i, manifoldMorseIndex 𝓘(ℝ, E) f (b i) = 0) (hb01 : b 0 ≠ b 1)
    (hslice : ∀ q : M, p ≠ q → hX.morseTrajectorySlice p q = w '' {i | b i = q}) :
    (∀ i, hX.morseTrajectorySlice p (b i) = {w i}) ∧
      ∀ q : M, q ≠ p → q ≠ b 0 → q ≠ b 1 → hX.morseTrajectorySlice p q = ∅ := by
  have hbp (i : Fin 2) : p ≠ b i := fun he ↦ by
    have := hb i
    rw [← he, hpi] at this
    exact one_ne_zero this
  refine ⟨fun i ↦ ?_, fun q hqp hq₀ hq₁ ↦ ?_⟩
  · rw [hslice _ (hbp i)]
    fin_cases i
    · simp [show {j : Fin 2 | b j = b 0} = {0} from
        Set.ext fun j ↦ by fin_cases j <;> simp [hb01.symm]]
    · simp [show {j : Fin 2 | b j = b 1} = {1} from
        Set.ext fun j ↦ by fin_cases j <;> simp [hb01]]
  rw [hslice q hqp.symm]
  refine Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun j hj ↦ ?_)
  fin_cases j
  · exact hq₀ hj.symm
  · exact hq₁ hj.symm

/-- **The two trajectories leaving a maximum end at two different minima.** Let `p` be a critical
point of index `1` on a compact connected manifold of dimension `1`, and suppose that `f` has a
critical point `c` other than `p` whose index is not `0`. Then there are two distinct critical
points `q₀` and `q₁` of index `0` such that there is exactly one trajectory from `p` to each of
them, and none from `p` to any other point but `p` itself. -/
theorem exists_ne_morseTrajectorySlice_eq_singleton_of_finrank_eq_one (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) {p c : criticalPoints 𝓘(ℝ, E) f}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hcp : c ≠ p)
    (hci : manifoldMorseIndex 𝓘(ℝ, E) f c ≠ 0) :
    ∃ q₀ q₁ : criticalPoints 𝓘(ℝ, E) f, q₀ ≠ q₁ ∧ manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f q₁ = 0 ∧
      (∃ y₀, hX.morseTrajectorySlice p q₀ = {y₀}) ∧ (∃ y₁, hX.morseTrajectorySlice p q₁ = {y₁}) ∧
      ∀ q : M, q ≠ p → q ≠ q₀ → q ≠ q₁ → hX.morseTrajectorySlice p q = ∅ := by
  have hp := mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property
  have h := hX.isMorseSmale_of_finrank_eq_one hf hE
  obtain ⟨w, b, hb, hwmem, hw1, -, hslice⟩ :=
    h.exists_morseTrajectorySlice_eq_image_of_morseIndex_eq_one hf hp hpi
  -- The two ends differ: otherwise `p` and `b 0` would be the only critical points.
  have hb01 : b 0 ≠ b 1 := by
    intro he
    rcases hX.eq_or_eq_of_mem_unstableSet_inter_stableSet hf hE hp hpi (hb 0).1 (hb 0).2
      (hwmem 0) (he ▸ hwmem 1) hw1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 c.property)
      with h' | h'
    · exact hcp (Subtype.ext h')
    · exact hci (h' ▸ (hb 0).2)
  obtain ⟨hslice_eq, hempty⟩ :=
    hX.morseTrajectorySlice_eq_singleton_and_eq_empty hpi (fun i ↦ (hb i).2) hb01 hslice
  exact ⟨⟨b 0, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hb 0).1⟩,
    ⟨b 1, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hb 1).1⟩,
    fun he ↦ hb01 (congrArg Subtype.val he), (hb 0).2, (hb 1).2, ⟨w 0, hslice_eq 0⟩,
    ⟨w 1, hslice_eq 1⟩, hempty⟩

namespace IsMorseSmale

variable {hX} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
include h hf

/-- **The mod-two Morse boundary of a maximum on a one-dimensional manifold.** Let `p` be a
critical point of index `1` on a compact connected manifold of dimension `1`, and suppose that `f`
has a critical point `c` other than `p` whose index is not `0`. Then the mod-two Morse boundary of
`p` is the sum of two distinct critical points of index `0`. -/
theorem exists_ne_morseBoundary_single_of_finrank_eq_one (hE : finrank ℝ E = 1)
    {p c : criticalPoints 𝓘(ℝ, E) f} (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hcp : c ≠ p)
    (hci : manifoldMorseIndex 𝓘(ℝ, E) f c ≠ 0) :
    ∃ q₀ q₁ : criticalPoints 𝓘(ℝ, E) f, q₀ ≠ q₁ ∧ manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f q₁ = 0 ∧
      h.morseBoundary hf (Finsupp.single p 1) = Finsupp.single q₀ 1 + Finsupp.single q₁ 1 := by
  classical
  obtain ⟨q₀, q₁, hQ, hq₀, hq₁, ⟨y₀, hy₀⟩, ⟨y₁, hy₁⟩, hempty⟩ :=
    hX.exists_ne_morseTrajectorySlice_eq_singleton_of_finrank_eq_one hf hE hpi hcp hci
  have hind (q : criticalPoints 𝓘(ℝ, E) f) (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0) :
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 := by omega
  refine ⟨q₀, q₁, hQ, hq₀, hq₁, ?_⟩
  ext q
  rw [morseBoundary_single_apply, one_mul, add_apply]
  by_cases h₀ : q = q₀
  · rw [h₀, h.morseBoundaryCoeff_eq_ncard hf (hind _ hq₀), hy₀]
    simp [hQ]
  by_cases h₁ : q = q₁
  · rw [h₁, h.morseBoundaryCoeff_eq_ncard hf (hind _ hq₁), hy₁]
    simp [hQ.symm]
  rw [Finsupp.single_eq_of_ne h₀, Finsupp.single_eq_of_ne h₁, add_zero]
  by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0
  · have hqp : (q : M) ≠ p := fun he ↦ by rw [Subtype.ext he, hpi] at hq; exact one_ne_zero hq
    rw [h.morseBoundaryCoeff_eq_ncard hf (hind q hq),
      hempty q hqp (fun he ↦ h₀ (Subtype.ext he)) (fun he ↦ h₁ (Subtype.ext he)), ncard_empty,
      Nat.cast_zero]
  · exact h.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf (by omega)

end IsMorseSmale

omit [ConnectedSpace M] in
/-- **The integral Morse boundary of a maximum from its trajectories.** Let `p` be a critical point
of index `1`, with exactly one trajectory to a critical point `q₀` of index `0`, some trajectories
to another critical point `q₁` of index `0`, and none to any other point but `p`. Then the integral
Morse boundary of `p` has coefficient `±1` at `q₀`, coefficients cancelling at `q₀` and `q₁` once
weighted by the augmentation signs, and `0` elsewhere. -/
private theorem signedMorseBoundaryCoeff_of_morseTrajectorySlice (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) (𝔬 : MorseOrientation f X) {p q₀ q₁ : criticalPoints 𝓘(ℝ, E) f}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hQ : q₀ ≠ q₁)
    (hq₀ : manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0)
    (hy₀ : ∃ y₀, hX.morseTrajectorySlice p q₀ = {y₀})
    (hempty : ∀ q : M, q ≠ p → q ≠ q₀ → q ≠ q₁ → hX.morseTrajectorySlice p q = ∅) :
    (hX.signedMorseBoundaryCoeff 𝔬 p q₀ = 1 ∨ hX.signedMorseBoundaryCoeff 𝔬 p q₀ = -1) ∧
      𝔬.augmentationSign q₁ * hX.signedMorseBoundaryCoeff 𝔬 p q₁ =
        -(𝔬.augmentationSign q₀ * hX.signedMorseBoundaryCoeff 𝔬 p q₀) ∧
      ∀ q, q ≠ q₀ → q ≠ q₁ → hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  classical
  have h := hX.isMorseSmale_of_finrank_eq_one hf hE
  obtain ⟨y₀, hy₀⟩ := hy₀
  -- Away from `q₀` and `q₁` there is no trajectory, so the coefficient vanishes.
  have hzero (q : criticalPoints 𝓘(ℝ, E) f) (h₀ : q ≠ q₀) (h₁ : q ≠ q₁) :
      hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
    by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
    · have hqp : (q : M) ≠ p := fun he ↦ by rw [Subtype.ext he] at hpq; omega
      rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq, signedTrajectoryCount_def,
        hempty q hqp (fun he ↦ h₀ (Subtype.ext he)) (fun he ↦ h₁ (Subtype.ext he)),
        finsum_mem_empty]
    · exact signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq
  -- At `q₀` there is a single trajectory, of sign `±1`.
  have hpq₀ : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q₀ + 1 := by
    rw [hpi, hq₀]
  have hsign : hX.signedMorseBoundaryCoeff 𝔬 p q₀ = 1 ∨
      hX.signedMorseBoundaryCoeff 𝔬 p q₀ = -1 := by
    have hmem : y₀ ∈ hX.morseTrajectorySlice p q₀ := hy₀ ▸ mem_singleton y₀
    rw [hX.mem_morseTrajectorySlice] at hmem
    rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq₀, signedTrajectoryCount_def, hy₀,
      finsum_mem_singleton]
    exact trajectorySign_eq_one_or_eq_neg_one (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q₀)
      h hf ⟨hmem.1, hmem.2.1⟩
  -- The weighted coefficients add up to zero.
  have hsum := h.finsum_augmentationSign_mul_signedMorseBoundaryCoeff hf 𝔬 p
  rw [finsum_eq_sum_of_support_subset (s := {q₀, q₁}) _ fun q hq ↦ by
      by_contra hmem
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        not_or] at hmem
      exact hq (by simp [hzero q hmem.1 hmem.2]),
    Finset.sum_pair hQ] at hsum
  exact ⟨hsign, eq_neg_of_add_eq_zero_right hsum, hzero⟩

/-- **The integral Morse boundary of a maximum on a one-dimensional manifold.** Let `p` be a
critical point of index `1` on a compact connected manifold of dimension `1`, and suppose that `f`
has a critical point `c` other than `p` whose index is not `0`. For every choice of orientations,
the integral Morse boundary of `p` has coefficients `±1` at two distinct critical points `q₀` and
`q₁` of index `0` and `0` elsewhere, and the two coefficients cancel once weighted by the
augmentation signs: the two trajectories leave `p` in opposite directions. -/
theorem exists_ne_signedMorseBoundaryCoeff_of_finrank_eq_one (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) (𝔬 : MorseOrientation f X) {p c : criticalPoints 𝓘(ℝ, E) f}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hcp : c ≠ p)
    (hci : manifoldMorseIndex 𝓘(ℝ, E) f c ≠ 0) :
    ∃ q₀ q₁ : criticalPoints 𝓘(ℝ, E) f, q₀ ≠ q₁ ∧ manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f q₁ = 0 ∧
      (hX.signedMorseBoundaryCoeff 𝔬 p q₀ = 1 ∨ hX.signedMorseBoundaryCoeff 𝔬 p q₀ = -1) ∧
      𝔬.augmentationSign q₁ * hX.signedMorseBoundaryCoeff 𝔬 p q₁ =
        -(𝔬.augmentationSign q₀ * hX.signedMorseBoundaryCoeff 𝔬 p q₀) ∧
      ∀ q, q ≠ q₀ → q ≠ q₁ → hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  obtain ⟨q₀, q₁, hQ, hq₀, hq₁, hy₀, -, hempty⟩ :=
    hX.exists_ne_morseTrajectorySlice_eq_singleton_of_finrank_eq_one hf hE hpi hcp hci
  exact ⟨q₀, q₁, hQ, hq₀, hq₁,
    hX.signedMorseBoundaryCoeff_of_morseTrajectorySlice hf hE 𝔬 hpi hQ hq₀ hy₀ hempty⟩

/-! ### Morse cocycles of degree zero -/

omit [ConnectedSpace M] in
/-- **The boundary of a maximum with two different ends.** Let `p` be a critical point of index
`1` on a one-dimensional manifold whose two trajectories end at different critical points `q₀` and
`q₁`. Then the integral Morse boundary of `p` is `c₀ q₀ + c₁ q₁` with `c₀² = c₁² = 1` and
`ε(q₀) c₀ + ε(q₁) c₁ = 0`, where `ε` is the augmentation sign. -/
private theorem exists_signedMorseBoundary_single_eq (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) (𝔬 : MorseOrientation f X) (R : Type*) [CommRing R]
    {p q₀ q₁ : criticalPoints 𝓘(ℝ, E) f} (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1)
    (hQ : q₀ ≠ q₁) (hq₀ : manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0)
    (hq₁ : manifoldMorseIndex 𝓘(ℝ, E) f q₁ = 0) {w b : Fin 2 → M} (hb₀ : (q₀ : M) = b 0)
    (hb₁ : (q₁ : M) = b 1)
    (hslice : ∀ q : M, (p : M) ≠ q → hX.morseTrajectorySlice p q = w '' {i | b i = q}) :
    ∃ c₀ c₁ : R, c₀ * c₀ = 1 ∧ c₁ * c₁ = 1 ∧
      (𝔬.augmentationSign q₀ : R) * c₀ + 𝔬.augmentationSign q₁ * c₁ = 0 ∧
      hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p 1) =
        Finsupp.single q₀ c₀ + Finsupp.single q₁ c₁ := by
  have hb01 : b 0 ≠ b 1 := fun he ↦ hQ (Subtype.ext (hb₀.trans (he.trans hb₁.symm)))
  -- Each end is reached by exactly one trajectory, and no other point by any.
  obtain ⟨hs, hempty⟩ := hX.morseTrajectorySlice_eq_singleton_and_eq_empty hpi
    (fun i ↦ by fin_cases i; exacts [hb₀ ▸ hq₀, hb₁ ▸ hq₁]) hb01 hslice
  obtain ⟨hc₀, hsum, hzero⟩ := hX.signedMorseBoundaryCoeff_of_morseTrajectorySlice hf hE 𝔬 hpi
    hQ hq₀ ⟨w 0, hb₀ ▸ hs 0⟩ fun q h h₀ h₁ ↦ hempty q h (hb₀ ▸ h₀) (hb₁ ▸ h₁)
  obtain ⟨hc₁, -, -⟩ := hX.signedMorseBoundaryCoeff_of_morseTrajectorySlice hf hE 𝔬 hpi
    hQ.symm hq₁ ⟨w 1, hb₁ ▸ hs 1⟩ fun q h h₁ h₀ ↦ hempty q h (hb₀ ▸ h₀) (hb₁ ▸ h₁)
  refine ⟨hX.signedMorseBoundaryCoeff 𝔬 p q₀, hX.signedMorseBoundaryCoeff 𝔬 p q₁,
    by rcases hc₀ with h | h <;> simp [h], by rcases hc₁ with h | h <;> simp [h], ?_, ?_⟩
  · have := congrArg (Int.cast : ℤ → R) hsum
    push_cast at this
    linear_combination this
  ext r
  rw [signedMorseBoundary_single_apply, one_mul, add_apply]
  by_cases h₀ : r = q₀
  · subst h₀
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hQ, add_zero]
  by_cases h₁ : r = q₁
  · subst h₁
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hQ), zero_add]
  rw [Finsupp.single_eq_of_ne h₀, Finsupp.single_eq_of_ne h₁, add_zero, hzero r h₀ h₁,
    Int.cast_zero]

omit [ConnectedSpace M] in
/-- **A degree-zero cocycle is balanced at the two ends of a maximum.** Let `η` be a linear form of
degree zero on the Morse chains with coefficients in a commutative ring `R`, with `η ∘ ∂ = 0`. If
`p` is a critical point of index `1` on a one-dimensional manifold and `q`, `q'` are critical points
of index `0` reached by trajectories leaving `p`, then `ε(q) η(q) = ε(q') η(q')`, where `ε` is the
augmentation sign. -/
private theorem augmentationSign_mul_eq_of_comp_signedMorseBoundary_eq_zero
    (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1) (𝔬 : MorseOrientation f X) {R : Type*}
    [CommRing R] {η : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) {p q q' : criticalPoints 𝓘(ℝ, E) f}
    (hpi : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0)
    (hq' : manifoldMorseIndex 𝓘(ℝ, E) f q' = 0)
    (hy : (hX.flow.unstableSet p ∩ hX.flow.stableSet q).Nonempty)
    (hy' : (hX.flow.unstableSet p ∩ hX.flow.stableSet q').Nonempty) :
    (𝔬.augmentationSign q : R) * η (Finsupp.single q 1) =
      (𝔬.augmentationSign q' : R) * η (Finsupp.single q' 1) := by
  have hp := mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property
  obtain ⟨w, b, hb, -, -, -, hslice⟩ :=
    IsMorseSmale.exists_morseTrajectorySlice_eq_image_of_morseIndex_eq_one
      (hX.isMorseSmale_of_finrank_eq_one hf hE) hf hp hpi
  set B : Fin 2 → criticalPoints 𝓘(ℝ, E) f :=
    fun i ↦ ⟨b i, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hb i).1⟩
  -- `q` and `q'` are among the two ends `B 0` and `B 1`.
  have hend {c : criticalPoints 𝓘(ℝ, E) f} (hc : manifoldMorseIndex 𝓘(ℝ, E) f c = 0)
      (hy : (hX.flow.unstableSet p ∩ hX.flow.stableSet c).Nonempty) : ∃ i, c = B i := by
    obtain ⟨y, hy⟩ := hy
    have hcp : (c : M) ≠ p := fun he ↦ by
      rw [Subtype.ext he, hpi] at hc
      exact one_ne_zero hc
    -- The trajectory through `y` crosses the middle level, so the slice towards `c` is nonempty.
    obtain ⟨t, ht, -⟩ :=
      hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet hcp.symm hy
    have hmem : hX.flow t y ∈ hX.morseTrajectorySlice p c :=
      hX.mem_morseTrajectorySlice.2 ⟨(Flow.apply_mem_unstableSet_iff _ t).2 hy.1,
        (Flow.apply_mem_stableSet_iff _ t).2 hy.2, ht⟩
    rw [hslice _ hcp.symm] at hmem
    obtain ⟨i, hi, -⟩ := hmem
    exact ⟨i, Subtype.ext hi.symm⟩
  suffices key : (𝔬.augmentationSign (B 0) : R) * η (Finsupp.single (B 0) 1) =
      (𝔬.augmentationSign (B 1) : R) * η (Finsupp.single (B 1) 1) by
    obtain ⟨i, rfl⟩ := hend hq hy
    obtain ⟨j, rfl⟩ := hend hq' hy'
    fin_cases i <;> fin_cases j
    exacts [rfl, key, key.symm, rfl]
  by_cases h01 : B 0 = B 1
  · rw [h01]
  -- The ends differ: the boundary of `p` is `c₀ B₀ + c₁ B₁`, and `η` vanishes on it.
  obtain ⟨c₀, c₁, hc₀, hc₁, hsum, hbd⟩ := hX.exists_signedMorseBoundary_single_eq hf hE 𝔬 R hpi
    h01 (hb 0).2 (hb 1).2 rfl rfl hslice
  have hcoc : c₀ * η (Finsupp.single (B 0) 1) + c₁ * η (Finsupp.single (B 1) 1) = 0 := by
    have h := LinearMap.congr_fun hη₀ (Finsupp.single p 1)
    rwa [LinearMap.comp_apply, hbd, map_add, ← Finsupp.smul_single_one (B 0) c₀,
      ← Finsupp.smul_single_one (B 1) c₁, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      LinearMap.zero_apply] at h
  linear_combination ((𝔬.augmentationSign (B 0) : R) * c₀) * hcoc -
    (c₁ * η (Finsupp.single (B 1) 1)) * hsum -
    (𝔬.augmentationSign (B 0) : R) * η (Finsupp.single (B 0) 1) * hc₀ +
    (𝔬.augmentationSign (B 1) : R) * η (Finsupp.single (B 1) 1) * hc₁

/-- The **basin** of a set `T` of critical points of index `0`: the points flowing to `T`, together
with the unstable manifolds of the critical points of index `1` with a trajectory ending in `T`. -/
private noncomputable def indexZeroBasin (T : Set (criticalPoints 𝓘(ℝ, E) f)) : Set M :=
  (⋃ q ∈ T, hX.flow.stableSet (q : M)) ∪
    ⋃ p ∈ {p : criticalPoints 𝓘(ℝ, E) f | manifoldMorseIndex 𝓘(ℝ, E) f p = 1 ∧
      ∃ q ∈ T, (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty},
      hX.flow.unstableSet (p : M)

omit [ConnectedSpace M] in
/-- In dimension one, the basin of a set of critical points of index `0` is open. -/
private theorem isOpen_indexZeroBasin (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1)
    {T : Set (criticalPoints 𝓘(ℝ, E) f)} (hT : ∀ q ∈ T, manifoldMorseIndex 𝓘(ℝ, E) f q = 0) :
    IsOpen (hX.indexZeroBasin T) := by
  refine (isOpen_biUnion fun q hq ↦ ?_).union (isOpen_biUnion fun p hp ↦ ?_)
  · exact hX.isOpen_stableSet_of_manifoldMorseIndex_eq_zero
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property) (hT q hq)
  · exact hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property) (hp.1.trans hE.symm)

omit [ConnectedSpace M] in
/-- In dimension one, every point lies in the basin of the critical points of index `0` satisfying
a predicate `P` or in that of those not satisfying it: it flows to a critical point of index `0`,
or it is a critical point of index `1`. -/
private theorem mem_indexZeroBasin_or (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1)
    (P : criticalPoints 𝓘(ℝ, E) f → Prop) (z : M) :
    z ∈ hX.indexZeroBasin {q | manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧ P q} ∨
      z ∈ hX.indexZeroBasin {q | manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧ ¬P q} := by
  obtain ⟨b, hb, hzb⟩ := hX.exists_tendsto_atTop z
  have hzs : z ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hzb
  set B : criticalPoints 𝓘(ℝ, E) f := ⟨b, mem_criticalPoints_iff_mfderiv_eq_zero.2 hb⟩
  by_cases hb0 : manifoldMorseIndex 𝓘(ℝ, E) f b = 0
  · by_cases hPB : P B
    · exact .inl (.inl (mem_biUnion (x := B) ⟨hb0, hPB⟩ hzs))
    · exact .inr (.inl (mem_biUnion (x := B) ⟨hb0, hPB⟩ hzs))
  -- Otherwise `z = b` has index `1`, and lies in its own unstable manifold.
  have hb1 : manifoldMorseIndex 𝓘(ℝ, E) f b = 1 :=
    ((manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one hE f b).resolve_left
      hb0).trans hE
  obtain ⟨w, c, hc, hwmem, -⟩ :=
    IsMorseSmale.exists_morseTrajectorySlice_eq_image_of_morseIndex_eq_one
      (hX.isMorseSmale_of_finrank_eq_one hf hE) hf hb hb1
  set C : criticalPoints 𝓘(ℝ, E) f := ⟨c 0, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hc 0).1⟩
  have hzu : z ∈ hX.flow.unstableSet (B : M) :=
    hX.eq_of_mem_stableSet_of_finrank_eq_one hE hb hb0 hzs ▸
      Flow.self_mem_unstableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hb)
  by_cases hPC : P C
  · exact .inl (.inr (mem_biUnion (x := B) ⟨hb1, C, ⟨(hc 0).2, hPC⟩, w 0, hwmem 0⟩ hzu))
  · exact .inr (.inr (mem_biUnion (x := B) ⟨hb1, C, ⟨(hc 0).2, hPC⟩, w 0, hwmem 0⟩ hzu))

omit [ConnectedSpace M] in
/-- If a predicate `P` on the critical points of index `0` holds at both ends of every maximum or at
neither, the basins of the critical points of index `0` satisfying `P` and of those not satisfying
it are disjoint. -/
private theorem disjoint_indexZeroBasin {P : criticalPoints 𝓘(ℝ, E) f → Prop}
    (hP : ∀ p q q' : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 →
      manifoldMorseIndex 𝓘(ℝ, E) f q = 0 → manifoldMorseIndex 𝓘(ℝ, E) f q' = 0 →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q' : M)).Nonempty → P q → P q') :
    Disjoint (hX.indexZeroBasin {q | manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧ P q})
      (hX.indexZeroBasin {q | manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧ ¬P q}) := by
  refine Set.disjoint_left.2 fun z hz₁ hz₂ ↦ ?_
  rcases hz₁ with hz₁ | hz₁ <;> rcases hz₂ with hz₂ | hz₂
  · obtain ⟨q₁, ⟨-, hP₁⟩, hz₁⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨q₂, ⟨-, hP₂⟩, hz₂⟩ := mem_iUnion₂.1 hz₂
    obtain rfl : q₁ = q₂ := Subtype.ext (tendsto_nhds_unique (Flow.mem_stableSet.1 hz₁)
      (Flow.mem_stableSet.1 hz₂))
    exact hP₂ hP₁
  · obtain ⟨q₁, ⟨hq₁, hP₁⟩, hz₁⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨p₂, ⟨hp₂, q₂, ⟨hq₂, hP₂⟩, hy₂⟩, hz₂⟩ := mem_iUnion₂.1 hz₂
    exact hP₂ (hP p₂ q₁ q₂ hp₂ hq₁ hq₂ ⟨z, hz₂, hz₁⟩ hy₂ hP₁)
  · obtain ⟨p₁, ⟨hp₁, q₁, ⟨hq₁, hP₁⟩, hy₁⟩, hz₁⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨q₂, ⟨hq₂, hP₂⟩, hz₂⟩ := mem_iUnion₂.1 hz₂
    exact hP₂ (hP p₁ q₁ q₂ hp₁ hq₁ hq₂ hy₁ ⟨z, hz₁, hz₂⟩ hP₁)
  · obtain ⟨p₁, ⟨hp₁, q₁, ⟨hq₁, hP₁⟩, hy₁⟩, hz₁⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨p₂, ⟨-, q₂, ⟨hq₂, hP₂⟩, hy₂⟩, hz₂⟩ := mem_iUnion₂.1 hz₂
    obtain rfl : p₁ = p₂ := Subtype.ext (tendsto_nhds_unique (Flow.mem_unstableSet.1 hz₁)
      (Flow.mem_unstableSet.1 hz₂))
    exact hP₂ (hP p₁ q₁ q₂ hp₁ hq₁ hq₂ hy₁ hy₂ hP₁)

/-- **The minima are joined through the maxima.** On a compact connected manifold of dimension
`1`, a predicate `P` on the critical points of index `0` that holds at both ends of every critical
point of index `1` or at neither holds at all of them or at none: the basins of the critical points
of index `0` satisfying `P` and of those not satisfying it are disjoint open sets covering `M`. -/
private theorem forall_of_finrank_eq_one (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 1)
    {P : criticalPoints 𝓘(ℝ, E) f → Prop}
    (hP : ∀ p q q' : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 →
      manifoldMorseIndex 𝓘(ℝ, E) f q = 0 → manifoldMorseIndex 𝓘(ℝ, E) f q' = 0 →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q : M)).Nonempty →
      (hX.flow.unstableSet (p : M) ∩ hX.flow.stableSet (q' : M)).Nonempty → P q → P q')
    {q₀ : criticalPoints 𝓘(ℝ, E) f} (hq₀ : manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0) (hP₀ : P q₀)
    {q : criticalPoints 𝓘(ℝ, E) f} (hq : manifoldMorseIndex 𝓘(ℝ, E) f q = 0) : P q := by
  have hdisj := hX.disjoint_indexZeroBasin hP
  have hself (c : criticalPoints 𝓘(ℝ, E) f) : (c : M) ∈ hX.flow.stableSet (c : M) :=
    (hX.mem_unstableSet_inter_stableSet_self
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 c.property)).2
  have hclopen : IsClopen (hX.indexZeroBasin {q | manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧ P q}) := by
    refine ⟨isOpen_compl_iff.1 ?_, hX.isOpen_indexZeroBasin hf hE fun q hq ↦ hq.1⟩
    rw [Set.Subset.antisymm (fun z hz ↦ (hX.mem_indexZeroBasin_or hf hE P z).resolve_left hz)
      hdisj.subset_compl_left]
    exact hX.isOpen_indexZeroBasin hf hE fun q hq ↦ hq.1
  -- On a connected manifold the first basin, which contains `q₀`, is everything.
  have huniv := (isClopen_iff.1 hclopen).resolve_left
    (Nonempty.ne_empty ⟨q₀, .inl (mem_biUnion (x := q₀) ⟨hq₀, hP₀⟩ (hself q₀))⟩)
  by_contra hPq
  exact Set.disjoint_left.1 hdisj (huniv ▸ mem_univ (q : M))
    (.inl (mem_biUnion (x := q) ⟨hq, hPq⟩ (hself q)))

/-- **Degree-zero Morse cocycles in dimension one.** On a compact connected manifold of dimension
`1`, let `f` be a Morse function, `X` an adapted pseudo-gradient and `𝔬` orientation data. A linear
form `η` of degree zero on the Morse chains with coefficients in a commutative ring `R`, with
`η ∘ ∂ = 0`, is the multiple `(ε(q₀) η(q₀)) • ε` of the augmentation `ε`, for every critical point
`q₀` of index `0`. So the Morse cohomology of degree zero is spanned by the augmentation. -/
theorem eq_smul_signedMorseAugmentation_of_finrank_eq_one (hf : IsMorse 𝓘(ℝ, E) f)
    (hE : finrank ℝ E = 1) (𝔬 : MorseOrientation f X) {R : Type*} [CommRing R]
    {η : (criticalPoints 𝓘(ℝ, E) f →₀ R) →ₗ[R] R}
    (hη : ∀ p : criticalPoints 𝓘(ℝ, E) f,
      manifoldMorseIndex 𝓘(ℝ, E) f p ≠ 0 → η (Finsupp.single p 1) = 0)
    (hη₀ : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0) {q₀ : criticalPoints 𝓘(ℝ, E) f}
    (hq₀ : manifoldMorseIndex 𝓘(ℝ, E) f q₀ = 0) :
    η = ((𝔬.augmentationSign q₀ : R) * η (Finsupp.single q₀ 1)) •
      𝔬.signedMorseAugmentation R := by
  -- `ε(q) η(q)` is the same at both ends of every maximum, hence at every minimum.
  have hconst (x : criticalPoints 𝓘(ℝ, E) f) (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0) :
      (𝔬.augmentationSign x : R) * η (Finsupp.single x 1) =
        𝔬.augmentationSign q₀ * η (Finsupp.single q₀ 1) :=
    hX.forall_of_finrank_eq_one hf hE (fun p q q' hpi hq hq' hy hy' hPq ↦
      (hX.augmentationSign_mul_eq_of_comp_signedMorseBoundary_eq_zero hf hE 𝔬 hη₀ hpi hq' hq hy'
        hy).trans hPq) hq₀ rfl hx
  -- So `η(x) = ε(x) ε(q₀) η(q₀)` at every critical point `x` of index `0`, as `ε(x)² = 1`.
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply,
    MorseOrientation.signedMorseAugmentation_single, smul_eq_mul, one_mul]
  by_cases hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0
  · linear_combination (𝔬.augmentationSign x : R) * hconst x hx -
      η (Finsupp.single x 1) * 𝔬.augmentationSign_mul_self (R := R) hx
  · rw [hη x hx, 𝔬.augmentationSign_of_morseIndex_ne_zero hx]
    simp

end IsAdaptedPseudoGradient

end TauCeti
