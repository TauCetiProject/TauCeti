/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Morse.Boundary.Compactification
public import TauCeti.Geometry.Manifold.Morse.Gluing.Transverse
import Mathlib.Topology.Order.IsLocallyClosed
import TauCeti.Geometry.Manifold.Boundary.LocalModels
import TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing
import TauCeti.Topology.LocallyClosed

/-!
# Broken index-two trajectories are limits of unbroken ones

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient field
adapted to `f` satisfying the Morse–Smale condition, and `p`, `r` critical points with
`ind p = ind r + 2`. Record trajectories from `p` to `r` by their points on two levels `c₁` and
`c₂`, as in `TauCeti.IsAdaptedPseudoGradient.morseTrajectoryPairs`. The compactified space of
these trajectories is the closure of the unbroken pairs in `M × M`. When the two levels separate
the intermediate critical values from the endpoint values,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseTrajectoryPairs_subset` shows that it
adds only broken pairs. This file proves the converse: every trajectory broken once, at a
critical point `q` of intermediate index, is a limit of unbroken trajectories. So the points the
compactification adds are exactly the broken trajectories.

The converse is the gluing theorem at a broken trajectory,
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.mem_closure_of_mem_unstableSet_inter_stableSet`,
restated for the sets `morseTrajectoryPairs` and `morseBrokenTrajectoryPairs`.

The half-open gluing arc of `IsMorseSmale.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet`
gives each broken pair a neighbourhood in the compactified space homeomorphic to `[0, δ)`. This
local chart works for any recording levels at which the broken pair occurs. For separating levels,
the charts at the unbroken pairs complete a compact space modelled on the half-line with boundary
the broken pairs, so the broken pairs have a collar.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `morseBrokenTrajectoryPairs_subset_closure`: every broken pair is a limit of unbroken pairs.
* `closure_morseTrajectoryPairs`: the compactified space is the union of the unbroken and the
  broken pairs.
* `closure_diff_morseTrajectoryPairs`: the points the compactification adds are exactly the
  broken pairs.
* `exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet`: a half-open chart among the
  trajectory pairs and a specified broken pair.
* `exists_path_of_mem_unstableSet_inter_stableSet`: the same half-open chart read as a continuous
  path of trajectory pairs, injective on `[0, s₁]` and starting at the broken pair, with an open
  window whose only points among the broken pair and the unbroken pairs lie on the path.
* `exists_homeomorph_Ico_of_mem_morseBrokenTrajectoryPairs`: every broken pair has a
  neighbourhood in the compactified space homeomorphic to a half-open interval `[0, δ)`.
* `isCollared_closure_diff_morseTrajectoryPairs`: the broken pairs have a collar in the
  compactified space.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

include h hf in
/-- **Broken trajectories are limits of unbroken ones.** Let `p` and `r` be critical points whose
Morse indices differ by two. Every pair of points on the levels `c₁` and `c₂` of a trajectory from
`p` to `r` broken once, at a critical point of intermediate index, is a limit of pairs of points
on these levels of unbroken trajectories from `p` to `r`. -/
theorem morseBrokenTrajectoryPairs_subset_closure (p r : M) (c₁ c₂ : ℝ) :
    hX.morseBrokenTrajectoryPairs p r c₁ c₂ ⊆ closure (hX.morseTrajectoryPairs p r c₁ c₂) := by
  rintro ⟨y₁, y₂⟩ hw
  simp only [mem_morseBrokenTrajectoryPairs] at hw
  obtain ⟨q, -, hpq, hqr, hy₁, rfl, hy₂, rfl⟩ := hw
  exact closure_mono (fun w hw ↦ hX.mem_morseTrajectoryPairs.2 hw)
    (h.mem_closure_of_mem_unstableSet_inter_stableSet hf (by rintro rfl; omega)
      (by rintro rfl; omega) hy₁ hy₂)

include h hf in
/-- **The compactified space of index-two trajectories.** Let `p` and `r` be critical points with
`ind p = ind r + 2`, and let the levels `f r < c₂ < c₁ < f p` separate every critical value
strictly between `f r` and `f p` from `f r` and `f p`. The closure of the pairs of points on these
levels of trajectories from `p` to `r` consists of these pairs together with the pairs of points
of trajectories broken once, at a critical point of intermediate index. -/
theorem closure_morseTrajectoryPairs {p r : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) {c₁ c₂ : ℝ}
    (hr₂ : f r < c₂) (h₂₁ : c₂ < c₁) (h₁p : c₁ < f p)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Ioo (f r) (f p) → f x ∈ Ioo c₂ c₁) :
    closure (hX.morseTrajectoryPairs p r c₁ c₂) =
      hX.morseTrajectoryPairs p r c₁ c₂ ∪ hX.morseBrokenTrajectoryPairs p r c₁ c₂ :=
  (h.closure_morseTrajectoryPairs_subset hf hind hr₂ h₂₁ h₁p hgap).antisymm
    (union_subset subset_closure (h.morseBrokenTrajectoryPairs_subset_closure hf p r c₁ c₂))

include h hf in
/-- **The compactification adds exactly the broken trajectories.** Under the hypotheses of
`closure_morseTrajectoryPairs`, the points of the closure of the unbroken trajectory pairs that are
not unbroken pairs are the broken trajectory pairs. -/
theorem closure_diff_morseTrajectoryPairs {p r : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) {c₁ c₂ : ℝ}
    (hr₂ : f r < c₂) (h₂₁ : c₂ < c₁) (h₁p : c₁ < f p)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Ioo (f r) (f p) → f x ∈ Ioo c₂ c₁) :
    closure (hX.morseTrajectoryPairs p r c₁ c₂) \ hX.morseTrajectoryPairs p r c₁ c₂ =
      hX.morseBrokenTrajectoryPairs p r c₁ c₂ := by
  rw [h.closure_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap, union_sdiff_left,
    (hX.disjoint_morseTrajectoryPairs_morseBrokenTrajectoryPairs p r c₁ c₂).symm.sdiff_eq_left]

/-- **The level cut of a stable manifold at a broken trajectory.** For a point `a₂` of a
trajectory from `q` to `r`, with `ind q = ind r + 1`, the level cut `W^s(r) ∩ {f = f a₂}` is
flattened near `a₂` by a chart of the maximal atlas onto a subspace of dimension `n - ind q`, and
is transverse to `W^u(q)` there whenever the two invariant manifolds meet transversely at `a₂`. -/
private theorem exists_isSliceChart_stableSet_inter_level
    (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {q r a₂ : M}
    (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) a₂) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet r) a₂) = ⊤) :
    ∃ (L : Submodule ℝ E) (φZ : OpenPartialHomeomorph M E),
      φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φZ (L : Set E) (hX.flow.stableSet r ∩ f ⁻¹' {f a₂}) ∧ a₂ ∈ φZ.source ∧
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f q = Module.finrank ℝ E ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet r ∩ f ⁻¹' {f a₂}) a₂) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) a₂) = ⊤ := by
  have hqr' := ne_of_manifoldMorseIndex_eq_add_one hqr
  -- The level cut is the level slice of the invariant set `W^s(r)` at `a₂`, where `df ≠ 0`.
  obtain ⟨L, φr, -, ha₂φr, hφr, hSr⟩ :=
    hX.exists_isSliceChart_stableSet (hX.mfderiv_eq_zero_of_mem_stableSet ha₂.2) ha₂.2
  have hB := hX.isBottAdaptedPseudoGradient
  have hTr : IsInvariant hB.flow (hX.flow.stableSet r) :=
    hX.isBottAdaptedPseudoGradient_flow ▸ hX.flow.isInvariant_stableSet r
  have hy0 := hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hqr' ha₂
  set T := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet r) a₂) with hTdef
  set U := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) a₂)
  let V := Submodule.span ℝ
    (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q ∩ hX.flow.stableSet r) a₂)
  let K : Submodule ℝ E := (mvfderiv 𝓘(ℝ, E) f a₂).ker
  have hlevel : {x | f x = f a₂} = f ⁻¹' {f a₂} := by ext; simp
  obtain ⟨φZ, ha₂φZ, hφZ, hZ⟩ := hB.exists_isSliceChart_inter_level_of_isInvariant hfs
    hTr ha₂.2 hy0 hφr ha₂φr hSr rfl
  have hspan := hB.span_mtangentConeAt_inter_level_of_isInvariant hfs hTr ha₂.2 hy0 hφr
    ha₂φr hSr rfl
  rw [hlevel] at hZ hspan
  -- It has dimension `n - ind q`: cutting `W^s(r)` by the transverse hyperplane `ker df`.
  have hdim : Module.finrank ℝ ↥(T ⊓ (mvfderiv 𝓘(ℝ, E) f a₂).ker) +
      manifoldMorseIndex 𝓘(ℝ, E) f q = Module.finrank ℝ E := by
    have hcut := hB.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant hTr ha₂.2 hy0
    have hT := hX.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex ha₂.2
    rw [← hTdef] at hT hcut
    omega
  refine ⟨_, φZ, hφZ, hZ, ha₂φZ, hdim, ?_⟩
  rw [hspan]
  -- The trajectory tangent lies in both tangent spaces and is transverse to the level.
  have hVT : V ≤ T := Submodule.span_mono (mtangentConeAt_mono inter_subset_right _)
  have hVU : V ≤ U := Submodule.span_mono (mtangentConeAt_mono inter_subset_left _)
  have hVK : V ⊔ K = ⊤ :=
    hX.span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top hqr' ha₂
  refine top_unique (htr.symm.le.trans (sup_le le_sup_right ?_))
  calc
    T = (V ⊔ K) ⊓ T := by rw [hVK, top_inf_eq]
    _ = V ⊔ K ⊓ T := sup_inf_assoc_of_le K hVT
    _ ≤ T ⊓ K ⊔ U := sup_le (hVU.trans le_sup_right) (by rw [inf_comm K T]; exact le_sup_left)

include h hf in
/-- **Gluing at a broken trajectory.** Let `X` be a Morse–Smale adapted pseudo-gradient for a
Morse function `f` on a compact manifold, and `p`, `q`, `r` critical points of consecutive indices
`ind p = ind q + 1 = ind r + 2`. Record trajectories from `p` to `r` by their points on two levels:
take a point `a₁` of a trajectory from `p` to `q` and a point `a₂` of a trajectory from `q` to `r`,
and let `S` be the set of pairs `(w₁, w₂)` of points of one trajectory from `p` to `r` with
`f w₁ = f a₁` and `f w₂ = f a₂`. Then the broken trajectory `(a₁, a₂)` has a neighbourhood `N` in
`S ∪ {(a₁, a₂)}` homeomorphic to a half-open interval `[0, δ)`, with `(a₁, a₂)` corresponding to
`0`.

So the broken trajectories are endpoints of the compactified space of index-two trajectories
recorded on two levels, and every broken trajectory is a limit of unbroken ones. This is the case
of `IsMorseSmale.exists_homeomorph_Ico_of_isSliceChart` in which the transverse set is the level
cut `W^s(r) ∩ {f = f a₂}`. -/
theorem exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet
    {p q r a₁ a₂ : M}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    ∃ (N : Set (M × M)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : M × M) = (a₁, a₂) ∧
      N ⊆ insert (a₁, a₂) (hX.morseTrajectoryPairs p r (f a₁) (f a₂)) ∧
      N ∈ 𝓝[insert (a₁, a₂) (hX.morseTrajectoryPairs p r (f a₁) (f a₂))] (a₁, a₂) := by
  -- The transverse set is the level cut `W^s(r) ∩ {f = f a₂}`.
  obtain ⟨L, φZ, hφZ, hZ, ha₂φZ, hdim, htr⟩ :=
    exists_isSliceChart_stableSet_inter_level hf.contMDiff hqr ha₂
      (h.span_mtangentConeAt_sup_eq_top ha₂)
  obtain ⟨N, δ, hδ, e, he₀, hN, hNw⟩ :=
    h.exists_homeomorph_Ico_of_isSliceChart hf hpq ha₁ ha₂.1 hφZ hZ ha₂φZ ⟨ha₂.2, rfl⟩ hdim
      htr
  -- The recorded points of `W^u(p) ∩ Z` are the pairs of points of trajectories from `p` to `r`.
  have hS : {w : M × M | w.2 ∈ hX.flow.unstableSet p ∩ (hX.flow.stableSet r ∩ f ⁻¹' {f a₂}) ∧
      f w.1 = f a₁ ∧ ∃ t, hX.flow t w.1 = w.2} =
      hX.morseTrajectoryPairs p r (f a₁) (f a₂) := by
    ext w
    simp only [mem_morseTrajectoryPairs, mem_ofPred_eq, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    constructor
    · rintro ⟨⟨hu, hs, hw2⟩, hw1, t, ht⟩
      rw [← ht] at hu hs
      exact ⟨⟨(Flow.apply_mem_unstableSet_iff _ _).1 hu, (Flow.apply_mem_stableSet_iff _ _).1 hs⟩,
        hw1, hw2, t, ht⟩
    · rintro ⟨⟨hu, hs⟩, hw1, hw2, t, ht⟩
      refine ⟨⟨?_, ?_, hw2⟩, hw1, t, ht⟩
      · rw [← ht]; exact (Flow.apply_mem_unstableSet_iff _ _).2 hu
      · rw [← ht]; exact (Flow.apply_mem_stableSet_iff _ _).2 hs
  rw [hS] at hN hNw
  exact ⟨N, δ, hδ, e, he₀, hN, hNw⟩

include h hf in
/-- **The gluing arc at a broken trajectory, as a path.** For a trajectory broken once, at `q`,
through the points `a₁` and `a₂`, the half-open gluing arc of
`IsMorseSmale.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet` is read here as a continuous
path `γ` of trajectory pairs, injective on `[0, s₁]` and starting at the broken pair, together with
an open set `W` around the broken pair whose only points among the broken pair `(a₁, a₂)` and the
unbroken trajectory pairs are those of the arc on `[0, s₁)`. -/
theorem exists_path_of_mem_unstableSet_inter_stableSet {p q r a₁ a₂ : M}
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
    (ha₁ : a₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (ha₂ : a₂ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) :
    ∃ (s₁ : ℝ) (γ : ℝ → M × M) (W : Set (M × M)), 0 < s₁ ∧ Continuous γ ∧
      InjOn γ (Icc 0 s₁) ∧ γ 0 = (a₁, a₂) ∧
      (∀ s ∈ Ioc 0 s₁, γ s ∈ hX.morseTrajectoryPairs p r (f a₁) (f a₂)) ∧ IsOpen W ∧
      (∀ s ∈ Ico 0 s₁, γ s ∈ W) ∧
      ∀ w ∈ W, w ∈ insert (a₁, a₂) (hX.morseTrajectoryPairs p r (f a₁) (f a₂)) →
        ∃ s ∈ Ico 0 s₁, γ s = w := by
  obtain ⟨N, δ, hδ, e, he₀, hN, hNw⟩ :=
    h.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet hf hpq hqr ha₁ ha₂
  obtain ⟨W₁, hW₁, haW₁, hW₁N⟩ := mem_nhdsWithin.1 hNw
  -- The arc, clamped to `[0, δ / 2]`.
  have hcl (s : ℝ) : max 0 (min s (δ / 2)) ∈ Ico 0 δ :=
    ⟨le_max_left _ _, max_lt hδ ((min_le_right _ _).trans_lt (half_lt_self hδ))⟩
  set γ : ℝ → M × M := fun s ↦ (e ⟨_, hcl s⟩ : M × M)
  have hγ : Continuous γ := continuous_subtypeVal.comp (e.continuous.comp
    ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _))
  have hγs {s : ℝ} (hs : s ∈ Icc 0 (δ / 2)) : max 0 (min s (δ / 2)) = s := by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hγ0 : γ 0 = (a₁, a₂) := by simpa only [γ, hγs ⟨le_rfl, (half_pos hδ).le⟩] using he₀
  -- Near `0` the arc stays in `W₁`.
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds
    (x := 0) (hW₁.mem_nhds (hγ0 ▸ haW₁)))
  set s₁ := min (ε / 2) (δ / 2)
  have hs₁ : 0 < s₁ := lt_min (half_pos hε) (half_pos hδ)
  have hs₁δ {s : ℝ} (hs : s ∈ Icc 0 s₁) : s ∈ Icc 0 (δ / 2) := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  -- The part of the arc before `s₁` is open in the arc.
  obtain ⟨W₂, hW₂, hW₂e⟩ := isOpen_induced_iff.1 (e.isOpenMap {s | (s : ℝ) < s₁}
    (isOpen_lt continuous_subtypeVal continuous_const))
  refine ⟨s₁, γ, W₁ ∩ W₂, hs₁, hγ, fun s hs s' hs' hss' ↦ ?_, ?_, fun s hs ↦ ?_,
    hW₁.inter hW₂, fun s hs ↦ ⟨?_, ?_⟩, fun w hw hwS ↦ ?_⟩
  · have := e.injective (Subtype.val_injective hss')
    simpa only [Subtype.mk.injEq, hγs (hs₁δ hs), hγs (hs₁δ hs')] using this
  · exact hγ0
  · -- Away from `0` the arc consists of unbroken pairs.
    refine ((hN (e _).property).resolve_left fun h0 ↦ hs.1.ne' ?_)
    have := e.injective (Subtype.val_injective (h0.trans he₀.symm))
    simpa only [Subtype.mk.injEq, hγs (hs₁δ (Ioc_subset_Icc_self hs))] using this
  · refine hεW ?_
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)
  · have : e ⟨_, hcl s⟩ ∈ e '' {s | (s : ℝ) < s₁} :=
      ⟨_, by simpa only [mem_ofPred_eq, hγs (hs₁δ (Ico_subset_Icc_self hs))] using hs.2, rfl⟩
    rw [← hW₂e] at this
    exact this
  · -- The broken pair or an unbroken pair in `W` lies on the arc before `s₁`.
    have hwN : w ∈ N := hW₁N ⟨hw.1, hwS⟩
    have : (⟨w, hwN⟩ : N) ∈ Subtype.val ⁻¹' W₂ := hw.2
    rw [hW₂e] at this
    obtain ⟨s, hs, hsw⟩ := this
    refine ⟨s, ⟨s.property.1, hs⟩, ?_⟩
    have hs' : (s : ℝ) ∈ Icc 0 (δ / 2) := hs₁δ ⟨s.property.1, (le_of_lt hs)⟩
    simp only [γ, hγs hs']
    exact congrArg Subtype.val hsw

include h hf in
/-- **A broken trajectory is an endpoint of the compactified space.** A broken pair has a
neighbourhood in the closure of the unbroken pairs homeomorphic to a half-open interval, with the
broken pair corresponding to its endpoint. -/
theorem exists_homeomorph_Ico_of_mem_morseBrokenTrajectoryPairs {p r : M} {c₁ c₂ : ℝ}
    (w : closure (hX.morseTrajectoryPairs p r c₁ c₂))
    (hwB : (w : M × M) ∈ hX.morseBrokenTrajectoryPairs p r c₁ c₂) :
    ∃ N ∈ 𝓝 w, ∃ (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : closure (hX.morseTrajectoryPairs p r c₁ c₂)) = w := by
  let S := hX.morseTrajectoryPairs p r c₁ c₂
  obtain ⟨⟨a₁, a₂⟩, hw⟩ := w
  obtain ⟨q, -, hpq, hqr, ha₁, hc₁, ha₂, hc₂⟩ := hX.mem_morseBrokenTrajectoryPairs.1 hwB
  simp only at ha₁ hc₁ ha₂ hc₂
  obtain ⟨N, δ, hδ, e, he₀, hN, hNw⟩ :=
    h.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet hf hpq hqr ha₁ ha₂
  rw [hc₁, hc₂] at hN hNw
  -- The chart is locally compact, hence locally closed in the Hausdorff ambient space.
  -- Near its endpoint it agrees with the union of the broken pair and the unbroken pairs.
  have : LocallyCompactSpace N :=
    e.locallyCompactSpace_iff.1 isLocallyClosed_Ico.locallyCompactSpace
  have hlocal : IsLocallyClosedAt N (a₁, a₂) :=
    isLocallyClosed_iff_isLocallyClosedAt.1 isLocallyClosed_of_locallyCompactSpace _
      (he₀ ▸ (e ⟨0, left_mem_Ico.2 hδ⟩).property)
  have hnear := mem_nhdsWithin_iff_eventuallyEqSet.1 hNw
  rw [inter_eq_right.2 hN] at hnear
  have hloc : 𝓝[closure S] (a₁, a₂) ≤ 𝓝[insert (a₁, a₂) S] (a₁, a₂) :=
    (nhdsWithin_mono _ (closure_mono (subset_insert _ _))).trans
      (nhdsWithin_eq_iff_eventuallyEqSet.2
        (isLocallyClosedAt_iff_eventuallyEqSet_closure.1 (hlocal.congr hnear.symm)).symm).le
  -- The half-open arc, viewed in the compactified space.
  let g : Ico (0 : ℝ) δ → closure S := codRestrict (Subtype.val ∘ e) (closure S) fun s ↦
    insert_subset hw subset_closure (hN (e s).property)
  have hg : IsEmbedding g := (IsEmbedding.subtypeVal.comp e.isEmbedding).codRestrict _ _
  have hrange : (↑) '' range g = N := by
    rw [← range_comp]
    exact (range_comp Subtype.val e).trans (by rw [e.range_coe, image_univ, Subtype.range_coe])
  refine ⟨range g, mem_nhds_subtype_iff_nhdsWithin.2 (hrange ▸ hloc hNw), δ, hδ, hg.toHomeomorph,
    Subtype.ext he₀⟩

include h hf in
/-- **The boundary of the compactified space of index-two trajectory pairs is collared.** Under the
hypotheses of `closure_morseTrajectoryPairs`, the points of the closure of the unbroken pairs that
are not unbroken pairs, which are the broken pairs, have a collar: an open embedding of their set
times `[0, 1)` into the closure which is the inclusion at depth `0`. The closure is a compact space
modelled on the half-line whose boundary is the set of broken pairs, so this boundary is collared
(`TauCeti.isCollared_of_forall_exists_homeomorph_Ico`). -/
theorem isCollared_closure_diff_morseTrajectoryPairs {p r : M}
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f r + 2) {c₁ c₂ : ℝ}
    (hr₂ : f r < c₂) (h₂₁ : c₂ < c₁) (h₁p : c₁ < f p)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Ioo (f r) (f p) → f x ∈ Ioo c₂ c₁) :
    IsCollared (Subtype.val : {x : closure (hX.morseTrajectoryPairs p r c₁ c₂) |
      (x : M × M) ∉ hX.morseTrajectoryPairs p r c₁ c₂} →
        closure (hX.morseTrajectoryPairs p r c₁ c₂)) := by
  have : CompactSpace (closure (hX.morseTrajectoryPairs p r c₁ c₂)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  exact isCollared_of_forall_exists_homeomorph_Ico (F := ℝ) (Module.finrank_self ℝ)
    (fun x hx ↦ h.exists_homeomorph_Ico_of_mem_morseBrokenTrajectoryPairs hf x (by
        rw [← h.closure_diff_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap]
        exact ⟨x.property, hx⟩))
    fun x hx ↦ h.exists_nhds_homeomorph_of_mem_morseTrajectoryPairs hf hind hr₂ h₂₁ h₁p hgap
      x.property (not_not.1 hx)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
