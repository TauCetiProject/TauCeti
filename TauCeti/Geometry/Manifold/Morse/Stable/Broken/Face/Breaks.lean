/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Basic

/-!
# The breaks of nearby broken trajectories, and reading them on levels

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, and record broken trajectories on countably many levels `c i` that avoid the critical values
and are dense between any two of them. For critical points `x` and `y`, let `L(x, y)` be the
compactified space of trajectories from `x` to `y`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`). A point `w` of `L(x, y)` **breaks**
at a critical point `q` when it lies on the face of `q`, the image of the composition map
`L(x, q) × L(q, y) → L(x, y)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceComp`).
Its breaks, together with `x` and `y`, cut the interval `(f y, f x)` into gaps.

This file describes `L(x, y)` near a trajectory broken any number of times, in every index
difference.

* The point of `w` on a level `a` that is not the value of one of its breaks lies on a trajectory
  from a break of `w` above `a` (or from `x`) to a break of `w` below `a` (or to `y`)
  (`IsAdaptedPseudoGradient.exists_morseLevelPoint_mem_unstableSet_inter_stableSet`). This holds
  for every broken trajectory, by induction on its first break.
* Under the Morse–Smale condition, a trajectory near `w` breaks only at breaks of `w`
  (`IsMorseSmale.eventually_forall_mem_range_imp_mem_range_morseBrokenTrajectorySpaceComp`, in
  the namespace `TauCeti.IsAdaptedPseudoGradient`): each face is closed, and there are finitely
  many.
* So if a trajectory `w'` breaks only at breaks of `w`, its point on a level `a` in a gap
  `(f q', f q)` of `w` lies on a trajectory from a break of `w'` at or above `q` to a break of `w'`
  at or below `q'` (`IsAdaptedPseudoGradient.exists_morseLevelPoint_mem_of_forall_mem_range`).
* Hence such a `w'` is determined by its points on any set `A` of levels meeting every gap of `w`
  (`IsAdaptedPseudoGradient.eq_of_forall_morseLevelPoint_eq`): a broken trajectory contains the
  whole orbit of each of its regular points, so its point on a level of `A` determines it across
  that gap.
* Near `w`, reading the points on the levels of `A` is therefore injective
  (`IsAdaptedPseudoGradient.IsMorseSmale.exists_isOpen_injOn_morseLevelPoint`).

For a trajectory broken at `k` critical points, one level in each of its `k + 1` gaps suffices.
This injective reading near a trajectory broken `k` times is the input of a chart of `L(x, y)` at
that point onto a corner of codimension `k`, the coordinates being the gluing parameters at the
breaks (`TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Chart`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp`: a break lies strictly between the
  ends of the trajectory in value.
* `exists_morseLevelPoint_mem_unstableSet_inter_stableSet`: the point of a broken trajectory on a
  level lies between two of its breaks.
* `morseLevelPoint_eq_of_mem_range_morseBrokenTrajectorySpaceComp`: at the level of a break, the
  point of a trajectory is the break.
* `mem_range_morseBrokenTrajectorySpaceComp_of_morseLevelPoint_mem_unstableSet`: a trajectory
  breaks at the critical point from which one of its pieces comes.
* `IsMorseSmale.eventually_forall_mem_range_imp_mem_range_morseBrokenTrajectorySpaceComp`: nearby
  trajectories break only where `w` does.
* `exists_morseLevelPoint_mem_of_forall_mem_range`: the points of such a trajectory lie between
  breaks around the gaps of `w`.
* `eq_of_forall_morseLevelPoint_eq`: such a trajectory is determined by its points on levels
  meeting every gap of `w`.
* `IsMorseSmale.exists_isOpen_injOn_morseLevelPoint`: near `w`, reading these levels is injective.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1, the
  compactified trajectory spaces are manifolds with corners).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  {x y : criticalPoints 𝓘(ℝ, E) f} (hdense : Ioo (f y) (f x) ⊆ closure (range c))

/-- A break of a trajectory lies strictly between its ends in value. -/
theorem value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp {q : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseBrokenTrajectorySpace c x y}
    (hw : w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) : f q ∈ Ioo (f y) (f x) := by
  obtain ⟨⟨a, b⟩, -⟩ := hw
  exact ⟨value_lt_of_mem_morseBrokenTrajectorySpace b.property,
    value_lt_of_mem_morseBrokenTrajectorySpace a.property⟩

/-- The start of a trajectory or one of its breaks lies at or below the start in value. -/
private theorem value_le_of_eq_or_mem_range {q : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseBrokenTrajectorySpace c x y}
    (hq : q = x ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) : f q ≤ f x :=
  hq.elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp hc h).2.le

/-- The end of a trajectory or one of its breaks lies at or above the end in value. -/
private theorem le_value_of_eq_or_mem_range {q : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseBrokenTrajectorySpace c x y}
    (hq : q = y ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) : f y ≤ f q :=
  hq.elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (value_mem_Ioo_of_mem_range_morseBrokenTrajectorySpaceComp hc h).1.le

include hc hdense in
/-- **The point of a broken trajectory on a level lies between two of its breaks.** Let `w` be a
broken trajectory from `x` to `y`, recorded on levels dense between `f y` and `f x`, and `a` a level
strictly between `f y` and `f x` which is not the value of a critical point at which `w` breaks.
Then the point of `w` on the level `a` lies on a trajectory from `q` to `q'`, where
`f q' < a < f q`, `q` is `x` or a break of `w`, and `q'` is `y` or a break of `w`. -/
theorem exists_morseLevelPoint_mem_unstableSet_inter_stableSet (hf : IsMorse 𝓘(ℝ, E) f)
    (w : hX.morseBrokenTrajectorySpace c x y) {a : ℝ} (ha : a ∈ Ioo (f y) (f x))
    (hreg : ∀ q : criticalPoints 𝓘(ℝ, E) f, f q = a →
      w ∉ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) :
    ∃ q q' : criticalPoints 𝓘(ℝ, E) f,
      (q = x ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) ∧
      (q' = y ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q' y)) ∧
      a ∈ Ioo (f q') (f q) ∧
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
        hX.flow.unstableSet q ∩ hX.flow.stableSet q' := by
  have := hf.finite_criticalPoints.to_subtype
  -- Induction on the number of critical points below `x`, which drops at the first break.
  obtain ⟨n, hn⟩ : ∃ n, {q : criticalPoints 𝓘(ℝ, E) f | f q < f x}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with | _ n ih => ?_
  by_cases hw : w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y
  · obtain ⟨z, a₀, b₀, ha₀, rfl⟩ :=
      hX.exists_morseBrokenTrajectorySpaceComp_eq_of_mem_morseBrokenTrajectorySpaceBoundary hc hw
    have hz : hX.morseBrokenTrajectorySpaceComp hc x z y (a₀, b₀) ∈
        range (hX.morseBrokenTrajectorySpaceComp hc x z y) := ⟨_, rfl⟩
    have hza : f z ≠ a := fun h ↦ hreg z h hz
    rcases hza.lt_or_gt with hlt | hgt
    · -- Above the first break the trajectory is its unbroken first factor.
      refine ⟨x, z, .inl rfl, .inr hz, ⟨hlt, ha.2⟩, ?_⟩
      have hdz : Ioo (f z) (f x) ⊆ closure (range c) := (Ioo_subset_Ioo_left
        (value_lt_of_mem_morseBrokenTrajectorySpace b₀.property).le).trans hdense
      rw [hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc hdense hdz hf _ hlt.le]
      exact hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf hdz ha₀
        ⟨hlt, ha.2⟩
    · -- Below the first break it is the second factor, which starts lower.
      have hzx : f z < f x := value_lt_of_mem_morseBrokenTrajectorySpace a₀.property
      have hlt : {q : criticalPoints 𝓘(ℝ, E) f | f q < f z}.ncard < n :=
        hn ▸ ncard_lt_ncard ((ssubset_iff_of_subset fun q hq ↦ lt_trans hq hzx).2
          ⟨z, hzx, by simp⟩)
      have hdz : Ioo (f y) (f z) ⊆ closure (range c) := (Ioo_subset_Ioo_right hzx.le).trans hdense
      obtain ⟨q, q', hq, hq', haq, hm⟩ := ih _ hlt hdz b₀ ⟨ha.1, hgt⟩
        (fun q hqa hb ↦ hreg q hqa (hX.mem_range_morseBrokenTrajectorySpaceComp_of_snd hc hb)) rfl
      refine ⟨q, q', ?_, hq'.imp_right (hX.mem_range_morseBrokenTrajectorySpaceComp_of_snd hc), haq,
        ?_⟩
      · rcases hq with rfl | hq
        exacts [.inr hz, .inr (hX.mem_range_morseBrokenTrajectorySpaceComp_of_snd hc hq)]
      · rwa [hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc hdense hdz hf _ hgt.le]
  · exact ⟨x, y, .inl rfl, .inl rfl, ha,
      hX.morseLevelPoint_mem_of_notMem_morseBrokenTrajectorySpaceBoundary hf hdense hw ha⟩

include hc hdense in
/-- **At the level of a break, the point of a trajectory is the break.** If `w` breaks at `q`, its
point on the level `f q` is `q`. -/
theorem morseLevelPoint_eq_of_mem_range_morseBrokenTrajectorySpaceComp (hf : IsMorse 𝓘(ℝ, E) f)
    {w : hX.morseBrokenTrajectorySpace c x y} {q : criticalPoints 𝓘(ℝ, E) f}
    (hw : w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) :
    hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (f q) = q := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hw
  have hdq : Ioo (f y) (f q) ⊆ closure (range c) := (Ioo_subset_Ioo_right
    (value_lt_of_mem_morseBrokenTrajectorySpace a.property).le).trans hdense
  rw [hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc hdense hdq hf _ le_rfl]
  exact hX.morseLevelPoint_of_apply_le le_rfl

include hc hdense in
/-- **A trajectory breaks at the critical point from which one of its pieces comes.** If the point
of `w` on a level `a`, which is not the value of a break of `w`, lies on the unstable manifold of a
critical point `q ≠ x`, then `w` breaks at `q`. -/
theorem mem_range_morseBrokenTrajectorySpaceComp_of_morseLevelPoint_mem_unstableSet
    (hf : IsMorse 𝓘(ℝ, E) f) {w : hX.morseBrokenTrajectorySpace c x y}
    {q : criticalPoints 𝓘(ℝ, E) f} (hqx : q ≠ x) {a : ℝ} (ha : a ∈ Ioo (f y) (f x))
    (hreg : ∀ q : criticalPoints 𝓘(ℝ, E) f, f q = a →
      w ∉ range (hX.morseBrokenTrajectorySpaceComp hc x q y))
    (hm : hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w a ∈
      hX.flow.unstableSet q) : w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y) := by
  obtain ⟨q₁, _, hq₁, -, -, hm₁⟩ :=
    exists_morseLevelPoint_mem_unstableSet_inter_stableSet hc hdense hf w ha hreg
  obtain rfl : q₁ = q := Subtype.ext (by_contra fun hne ↦
    (Flow.disjoint_unstableSet hne).ne_of_mem hm₁.1 hm rfl)
  exact hq₁.resolve_left hqx

include hc hdense in
/-- **The points of a trajectory breaking only where `w` does, around the gaps of `w`.** Let
`q` and `q'` be critical points with `f q' < f q`, each an end or a break of `w`, such that `w` does
not break at any critical value strictly between `f q'` and `f q`. If `w'` breaks only at breaks of
`w`, then its point on a level `a` strictly between `f q'` and `f q` lies on a trajectory from `r`
to `r'`, where `f q ≤ f r`, `f r' ≤ f q'`, `r` is `x` or a break of `w'`, and `r'` is `y` or a break
of `w'`. -/
theorem exists_morseLevelPoint_mem_of_forall_mem_range (hf : IsMorse 𝓘(ℝ, E) f)
    {w w' : hX.morseBrokenTrajectorySpace c x y}
    (hw' : ∀ q : criticalPoints 𝓘(ℝ, E) f,
      w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y) →
      w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y))
    {q q' : criticalPoints 𝓘(ℝ, E) f}
    (hq : q = x ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y))
    (hq' : q' = y ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q' y))
    (hgap : ∀ p : criticalPoints 𝓘(ℝ, E) f,
      w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x p y) → f p ∉ Ioo (f q') (f q))
    {a : ℝ} (ha : a ∈ Ioo (f q') (f q)) :
    ∃ r r' : criticalPoints 𝓘(ℝ, E) f,
      (r = x ∨ w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc x r y)) ∧
      (r' = y ∨ w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc x r' y)) ∧
      f q ≤ f r ∧ f r' ≤ f q' ∧
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a ∈
        hX.flow.unstableSet r ∩ hX.flow.stableSet r' := by
  have hqx := value_le_of_eq_or_mem_range hc hq
  have hyq' := le_value_of_eq_or_mem_range hc hq'
  obtain ⟨r, r', hr, hr', har, hm⟩ :=
    exists_morseLevelPoint_mem_unstableSet_inter_stableSet hc hdense hf w'
      ⟨hyq'.trans_lt ha.1, ha.2.trans_le hqx⟩
      fun p hpa hp ↦ hgap p (hw' p hp) (hpa ▸ ha)
  -- A break of `w'` above `a` is a break of `w` above `a`, hence not in the gap.
  refine ⟨r, r', hr, hr', ?_, ?_, hm⟩
  · rcases hr with rfl | hr
    · exact hqx
    · exact not_lt.1 fun hlt ↦ hgap r (hw' r hr) ⟨ha.1.trans har.2, hlt⟩
  · rcases hr' with rfl | hr'
    · exact hyq'
    · exact not_lt.1 fun hlt ↦ hgap r' (hw' r' hr') ⟨hlt, har.1.trans ha.2⟩

include hc hdense in
/-- **A trajectory breaking only where `w` does is determined by levels meeting the gaps of `w`.**
Let `A` be a set of levels meeting every gap of `w`: for critical points `q` and `q'` with
`f q' < f q`, each an end or a break of `w`, such that `w` does not break at any critical value
strictly between `f q'` and `f q`, some level of `A` lies strictly between `f q'` and `f q`. If `w₁`
breaks only at breaks of `w`, and `w₁` and `w₂` have the same points on the levels of `A`, then
`w₁ = w₂`. -/
theorem eq_of_forall_morseLevelPoint_eq (hf : IsMorse 𝓘(ℝ, E) f)
    {w w₁ w₂ : hX.morseBrokenTrajectorySpace c x y} {A : Set ℝ}
    (hA : ∀ q q' : criticalPoints 𝓘(ℝ, E) f,
      (q = x ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) →
      (q' = y ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q' y)) → f q' < f q →
      (∀ p : criticalPoints 𝓘(ℝ, E) f,
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x p y) → f p ∉ Ioo (f q') (f q)) →
      (A ∩ Ioo (f q') (f q)).Nonempty)
    (hw₁ : ∀ q : criticalPoints 𝓘(ℝ, E) f,
      w₁ ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y) →
      w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y))
    (heq : ∀ a ∈ A, hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₁ a =
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w₂ a) :
    w₁ = w₂ := by
  have := hf.finite_criticalPoints.to_subtype
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have hwr₁ := (mem_morseBrokenTrajectorySpace.1 w₁.property).2
  have hwr₂ := (mem_morseBrokenTrajectorySpace.1 w₂.property).2
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [← hX.morseLevelPoint_apply_level hf hd hwr₁ i, ← hX.morseLevelPoint_apply_level hf hd hwr₂ i]
  have ht : (c ⁻¹' Ioo (f y) (f x)).domRestrict c i ∈ Ioo (f y) (f x) := i.property
  -- The gap of `w` containing the recorded level: its nearest end or break above, and below.
  obtain ⟨q, ⟨hq, hqt⟩, hqmin⟩ := exists_min_image
    {p | (p = x ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x p y)) ∧
      (c ⁻¹' Ioo (f y) (f x)).domRestrict c i < f p} (fun p ↦ f p) (toFinite _) ⟨x, .inl rfl, ht.2⟩
  obtain ⟨q', ⟨hq', hq't⟩, hq'max⟩ := exists_max_image
    {p | (p = y ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x p y)) ∧
      f p < (c ⁻¹' Ioo (f y) (f x)).domRestrict c i} (fun p ↦ f p) (toFinite _) ⟨y, .inl rfl, ht.1⟩
  have hgap : ∀ p : criticalPoints 𝓘(ℝ, E) f,
      w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x p y) → f p ∉ Ioo (f q') (f q) :=
    fun p hp hpI ↦ (hc i p).lt_or_gt.elim (fun hlt ↦ (hqmin p ⟨.inr hp, hlt⟩).not_gt hpI.2)
    fun hgt ↦ (hq'max p ⟨.inr hp, hgt⟩).not_gt hpI.1
  obtain ⟨a, haA, ha⟩ := hA q q' hq hq' (hq't.trans hqt) hgap
  obtain ⟨r, r', -, -, hrq, hr'q', hm⟩ :=
    exists_morseLevelPoint_mem_of_forall_mem_range hc hdense hf hw₁ hq hq' hgap ha
  -- Across the gap, the point on the level `a` determines the trajectory.
  have hqx := value_le_of_eq_or_mem_range hc hq
  have hyq' := le_value_of_eq_or_mem_range hc hq'
  exact hX.morseLevelPoint_eq_of_morseLevelPoint_eq hf hd hwr₁ hwr₂
    ⟨(hyq'.trans ha.1.le), ha.2.le.trans hqx⟩ (heq a haA)
    (fun h ↦ (hr'q'.trans_lt (ha.1.trans (ha.2.trans_le hrq))).ne' (congrArg f h)) hm
    ⟨hr'q'.trans_lt hq't, hqt.trans_le hrq⟩

namespace IsMorseSmale

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)

include h hf hc in
/-- **Nearby trajectories break only where `w` does.** Under the Morse–Smale condition, every
trajectory of `L(x, y)` near `w` breaks only at critical points at which `w` breaks: the faces of
the other critical points are closed and miss `w`. -/
theorem eventually_forall_mem_range_imp_mem_range_morseBrokenTrajectorySpaceComp [Countable ι]
    (w : hX.morseBrokenTrajectorySpace c x y) :
    ∀ᶠ w' in 𝓝 w, ∀ q : criticalPoints 𝓘(ℝ, E) f,
      w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y) →
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y) := by
  have := hf.finite_criticalPoints.to_subtype
  exact (locallyFinite_of_finite fun q ↦ range (hX.morseBrokenTrajectorySpaceComp hc x q y))
    |>.eventually_subset (fun q ↦ h.isClosed_range_morseBrokenTrajectorySpaceComp hc hf x q y) w

include h hf hc hdense in
/-- **Near a broken trajectory, reading levels meeting its gaps is injective.** Let `w` be a point
of `L(x, y)` and `A` a set of levels meeting every gap of `w`: for critical points `q` and `q'` with
`f q' < f q`, each an end or a break of `w`, such that `w` does not break at any critical value
strictly between `f q'` and `f q`, some level of `A` lies strictly between `f q'` and `f q`. Under
the Morse–Smale condition some open neighbourhood of `w` consists of trajectories breaking only at
breaks of `w`, and on it the points on the levels of `A` determine the trajectory. For a trajectory
broken at `k` critical points, `A` may consist of one level in each of its `k + 1` gaps. -/
theorem exists_isOpen_injOn_morseLevelPoint [Countable ι] (w : hX.morseBrokenTrajectorySpace c x y)
    {A : Set ℝ}
    (hA : ∀ q q' : criticalPoints 𝓘(ℝ, E) f,
      (q = x ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) →
      (q' = y ∨ w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q' y)) → f q' < f q →
      (∀ p : criticalPoints 𝓘(ℝ, E) f,
        w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x p y) → f p ∉ Ioo (f q') (f q)) →
      (A ∩ Ioo (f q') (f q)).Nonempty) :
    ∃ O : Set (hX.morseBrokenTrajectorySpace c x y), IsOpen O ∧ w ∈ O ∧
      (∀ w' ∈ O, ∀ q : criticalPoints 𝓘(ℝ, E) f,
        w' ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y) →
          w ∈ range (hX.morseBrokenTrajectorySpaceComp hc x q y)) ∧
      InjOn (fun (w' : hX.morseBrokenTrajectorySpace c x y) (a : A) ↦
        hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w' a) O := by
  obtain ⟨O, hOw, hO, hwO⟩ :=
    mem_nhds_iff.1
      (h.eventually_forall_mem_range_imp_mem_range_morseBrokenTrajectorySpaceComp hc hf w)
  exact ⟨O, hO, hwO, fun _ hw' ↦ hOw hw', fun w₁ hw₁ w₂ _ heq ↦
    eq_of_forall_morseLevelPoint_eq hc hdense hf hA (hOw hw₁) fun a ha ↦ congrFun heq ⟨a, ha⟩⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
