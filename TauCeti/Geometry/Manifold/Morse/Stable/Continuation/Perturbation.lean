/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Manifold
public import TauCeti.Topology.Connected.SublevelSaturated
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.Measure.SubmersiveFamily
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Generic

/-!
# Perturbing a map between sublevels to a Morse–Smale map

Let `f₀` and `f₁` be Morse functions on closed manifolds `M` and `M'`, with adapted pseudo-gradients
`X₀` and `X₁`, and let `g : M → M'` be a smooth map sending a region `W₀` of `M` into a region `W₁`
of `M'`. The direct map of Morse complexes along `g` needs `g` to be Morse–Smale
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmaleMap`). This file replaces `g` by a Morse–Smale map
which still sends `W₀` into `W₁`, and is homotopic to `g` through maps from `W₀` to `W₁`
(`TauCeti.IsAdaptedPseudoGradient.exists_isMorseSmaleMap_mapsTo_homotopic`).

A small perturbation of `g` is Morse–Smale, but it can leave `W₁` when the image of `W₀` comes
arbitrarily close to the frontier of `W₁`, as it does for a map between strict sublevels `{f₀ < t}`
and `{f₁ < t}` which preserves the levels. So let `W₁` be open and saturated for the sublevels of
`f₁` (`TauCeti.IsSublevelSaturated`), with no critical point of `f₁` on its frontier. The flow of
`X₁` then moves the closure of `W₁` into `W₁` at every positive time
(`TauCeti.IsAdaptedPseudoGradient.flow_mem_of_mem_closure`). After it, the image of the compact
closure of `W₀` is a compact subset of `W₁`, and small perturbations stay in `W₁`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `flow_mem_of_mem`, `flow_mem_of_mem_closure`: the flow preserves a saturated region, and moves its
  closure into it when no critical point lies on the frontier.
* `exists_homotopy_isMorseSmaleMap`: small Morse–Smale perturbations of a smooth map.
* `exists_isMorseSmaleMap_mapsTo_homotopic`: the perturbation of a map between regions.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 6 (the transversality
  assumptions on a map in the construction of its direct map).
* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 3, §2 (the transversality theorems).
-/

public section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAdaptedPseudoGradient

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {W : Set M}

/-- A point is joined to the points of its forward orbit within its sublevel. -/
theorem joinedIn_flow (hX : IsAdaptedPseudoGradient f X) (x : M) {t : ℝ} (ht : 0 ≤ t) :
    JoinedIn {y | f y ≤ f x} x (hX.flow t x) := by
  refine JoinedIn.ofLine (f := fun s ↦ hX.flow (s * t) x) ?_ ?_ ?_ ?_
  · exact (hX.flow.continuous (continuous_id.mul continuous_const) continuous_const).continuousOn
  · simp
  · simp
  · rintro _ ⟨s, hs, rfl⟩
    simpa using hX.antitone_flow x (mul_nonneg hs.1 ht)

/-- The flow of an adapted pseudo-gradient preserves a region saturated for the sublevels, at
nonnegative times. -/
theorem flow_mem_of_mem (hX : IsAdaptedPseudoGradient f X) (hW : IsSublevelSaturated f W) {x : M}
    (hx : x ∈ W) {t : ℝ} (ht : 0 ≤ t) : hX.flow t x ∈ W :=
  hW.mem_of_joinedIn hx (hX.joinedIn_flow x ht)

/-- **The flow moves the closure of a region into the region.** Let `W` be saturated for the
sublevels of `f`, with no critical point of `f` on its frontier, such as a strict sublevel
`{f < a}` at a regular value `a`. Then the flow of an adapted pseudo-gradient sends the closure of
`W` into `W` at every positive time. -/
theorem flow_mem_of_mem_closure (hX : IsAdaptedPseudoGradient f X) (hW : IsSublevelSaturated f W)
    (hfr : ∀ x ∈ frontier W, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) {x : M} (hx : x ∈ closure W) {t : ℝ}
    (ht : 0 < t) : hX.flow t x ∈ W := by
  by_cases hxW : x ∈ W
  · exact hX.flow_mem_of_mem hW hxW ht.le
  have hf := hX.mdifferentiable.continuous
  -- The orbit of `x` descends below some level `b < f x`.
  have hlt : f (hX.flow t x) < f x := by
    simpa using hX.strictAnti_flow_of_mfderiv_ne_zero
      (hfr x ⟨hx, fun h ↦ hxW (interior_subset h)⟩) ht
  obtain ⟨b, hb, hbx⟩ := exists_between hlt
  have := ChartedSpace.locallyPathConnectedSpace E M
  obtain ⟨N, ⟨hN, hNc⟩, hNb⟩ := (path_connected_basis (hX.flow t x)).mem_iff.1
    ((isOpen_lt hf continuous_const).mem_nhds hb)
  -- A point `w` of `W` close to `x` lies above `b`, and its orbit reaches a path-connected
  -- neighbourhood of `flow t x` below `b`.
  obtain ⟨w, hwW, hwN, hwb⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
    (((hX.flow.continuous continuous_const continuous_id).continuousAt.eventually_mem hN).and
      (hf.continuousAt.eventually_const_lt hbx))).exists
  exact hW.mem_of_joinedIn hwW ((hX.joinedIn_flow w ht.le).trans
    ((hNc.joinedIn _ hwN _ (mem_of_mem_nhds hN)).mono fun z hz ↦ ((hNb hz).trans hwb).le))

end Flow

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M']
  {f₀ : M → ℝ} {f₁ : M' → ℝ} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X₁ : (x : M') → TangentSpace 𝓘(ℝ, E') x}

/-- **Small Morse–Smale perturbations.** For Morse functions on closed manifolds with adapted
pseudo-gradients, a smooth map `g : M → M'` is the value at `s = 0` of a homotopy `H` whose value at
`s = 1` is smooth and Morse–Smale, and `H` can be chosen to send a given compact set `K` into a
given open set containing `g(K)`. -/
theorem exists_homotopy_isMorseSmaleMap (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    (g : C(M, M')) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) {K : Set M} (hK : IsCompact K)
    {U : Set M'} (hU : IsOpen U) (hKU : MapsTo g K U) :
    ∃ (φ : C(M, M')) (H : g.Homotopy φ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧
      IsMorseSmaleMap hX₀ hX₁ φ ∧ ∀ s, ∀ x ∈ K, H (s, x) ∈ U := by
  obtain ⟨k, V, hV, hsurj⟩ :=
    exists_eventually_forall_surjective_mfderiv_orderedFlowOf (I := 𝓘(ℝ, E')) (M := M')
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  have hΨ := contMDiff_orderedFlowOf_uncurry le_top hV hc
  have hcont := hΨ.continuous
  have h0 (x : M') : orderedFlowOf V 0 x = x := congrFun (orderedFlowOf_zero V) x
  -- For small times the ordered flow keeps `g(K)` in `U`.
  have hsmall : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x ∈ K, orderedFlowOf V t (g x) ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x hx ↦
      (hcont.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))).continuousAt
        (hU.mem_nhds (by simpa [h0] using hKU hx))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  -- For times arbitrarily close to zero, `g` followed by the ordered flow is Morse–Smale.
  have hMS := ContMDiff.frequently_nhds_zero_of_forall_isNullSet (U := univ)
    (Φ := fun p : M × (Fin k → ℝ) ↦ orderedFlowOf V p.2 (g p.1))
    (P := fun φ ↦ IsMorseSmaleMap hX₀ hX₁ φ)
    (hΨ.comp (contMDiff_snd.prodMk (hg.comp contMDiff_fst)))
    (hsurj.mono fun _ ht x _ ↦ ht (g x)) fun _ hΨ hs ↦
      isNullSet_setOf_not_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁ (n := ⊤) hΨ le_top fun x ↦ hs x trivial
  obtain ⟨t, ht, htε⟩ := (hMS.and_eventually (Metric.ball_mem_nhds 0 hε)).exists
  refine ⟨⟨fun x ↦ orderedFlowOf V t (g x),
      hcont.comp (continuous_const.prodMk g.continuous)⟩,
    ⟨⟨fun p ↦ orderedFlowOf V ((p.1 : ℝ) • t) (g p.2),
      hcont.comp (f := fun p : unitInterval × M ↦ ((p.1 : ℝ) • t, g p.2)) (by fun_prop)⟩,
      fun x ↦ by simp [h0], fun x ↦ by simp⟩,
    hΨ.comp (contMDiff_const.prodMk hg), ht, fun s x hx ↦ hball _ ?_ x hx⟩
  rw [dist_zero_right] at htε
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg t) s.property.2).trans_lt htε

/-- **Morse–Smale perturbations of a map between regions.** Let `f₀` and `f₁` be Morse functions on
closed manifolds `M` and `M'` with adapted pseudo-gradients, and let `W₁` be an open region of `M'`
saturated for the sublevels of `f₁`, with no critical point of `f₁` on its frontier. Then every
smooth map `g : M → M'` sending a set `W₀` into `W₁` is homotopic, through maps from `W₀` to `W₁`,
to a smooth Morse–Smale map. -/
theorem exists_isMorseSmaleMap_mapsTo_homotopic (hX₀ : IsAdaptedPseudoGradient f₀ X₀)
    (hX₁ : IsAdaptedPseudoGradient f₁ X₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E') f₁)
    {W₀ : Set M} {W₁ : Set M'} (hWo : IsOpen W₁) (hW₁ : IsSublevelSaturated f₁ W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) f₁ x ≠ 0) (g : C(M, M'))
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ g) (hgW : MapsTo g W₀ W₁) :
    ∃ (φ : C(M, M')) (hφ : MapsTo φ W₀ W₁), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ φ ∧
      IsMorseSmaleMap hX₀ hX₁ φ ∧ (g.mapsToRestrict hgW).Homotopic (φ.mapsToRestrict hφ) := by
  have hflow : Continuous fun p : ℝ × M' ↦ hX₁.flow p.1 p.2 :=
    hX₁.flow.continuous continuous_fst continuous_snd
  -- First `g` is pushed by the flow, which moves the image of the closure of `W₀` into `W₁`.
  let g₁ : C(M, M') := ⟨fun x ↦ hX₁.flow 1 (g x), hflow.comp (continuous_const.prodMk g.continuous)⟩
  have hK : MapsTo g₁ (closure W₀) W₁ := fun x hx ↦
    hX₁.flow_mem_of_mem_closure hW₁ hfr (map_mem_closure g.continuous hx hgW) one_pos
  obtain ⟨φ, H, hφ, hMS, hH⟩ := exists_homotopy_isMorseSmaleMap hX₀ hX₁ hf₀ hf₁ g₁
    ((hX₁.contMDiff_flow_apply 1).comp hg) isClosed_closure.isCompact hWo hK
  have hφW : MapsTo φ W₀ W₁ := fun x hx ↦ by simpa using hH 1 x (subset_closure hx)
  refine ⟨φ, hφW, hφ, hMS, .trans (g := g₁.mapsToRestrict (hK.mono_left subset_closure)) ?_ ?_⟩
  · exact ⟨⟨⟨fun p ↦ ⟨hX₁.flow p.1 (g p.2), hX₁.flow_mem_of_mem hW₁ (hgW p.2.property)
      p.1.property.1⟩,
      (hflow.comp (f := fun p : unitInterval × W₀ ↦ ((p.1 : ℝ), g p.2))
        (by fun_prop)).subtype_mk _⟩, fun x ↦ Subtype.ext (by simp),
      fun x ↦ Subtype.ext (by simp [g₁])⟩⟩
  · exact ⟨⟨⟨fun p ↦ ⟨H (p.1, p.2), hH p.1 _ (subset_closure p.2.property)⟩,
      (H.continuous.comp (f := fun p : unitInterval × W₀ ↦ (p.1, (p.2 : M)))
        (by fun_prop)).subtype_mk _⟩, fun x ↦ Subtype.ext (by simp),
      fun x ↦ Subtype.ext (by simp)⟩⟩

end Perturbation

end IsAdaptedPseudoGradient

end TauCeti
