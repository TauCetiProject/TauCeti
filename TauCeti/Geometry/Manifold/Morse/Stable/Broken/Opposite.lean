/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
public import TauCeti.Topology.Order.Interval.Basic

/-!
# Spaces of broken trajectories of the reversed pseudo-gradient

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient
adapted to `f`, so that `-X` is a pseudo-gradient adapted to `-f`
(`TauCeti.IsAdaptedPseudoGradient.neg`), whose flow is the flow of `X` run backwards
(`TauCeti.IsAdaptedPseudoGradient.neg_flow`). A broken trajectory of `X` from `x` to `y`, read
backwards, is a broken trajectory of `-X` from `y` to `x`: the chain of critical points is
reversed, and so is the order of its components. Its points on the levels `c i` of `f` are its
points on the levels `-c i` of `-f`. So the records of broken trajectories of `X` from `x` to `y`
on the levels `c` are the records of broken trajectories of `-X` from `y` to `x` on the levels `-c`
(`TauCeti.IsAdaptedPseudoGradient.mem_morseBrokenTrajectoryRecords_neg`).

On the trajectory spaces (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) the two
families of levels are indexed by the same set of indices, the levels of `c` strictly between
`f y` and `f x`, which are the levels of `-c` strictly between `-f x` and `-f y`. This gives a
homeomorphism from the trajectory space of `X` from `x` to `y` onto the trajectory space of `-X`
from `y` to `x` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph`) that
does not move the recorded points. It reverses concatenation: concatenating at `z` a broken
trajectory `a` from `x` to `z` with a broken trajectory `b` from `z` to `y` and reading the result
backwards is concatenating at `z` the reversal of `b` with the reversal of `a`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_concat`). On levels dense
between `f y` and `f x`, the point of the backward reading on a level `a` of `-f` is the point of
the broken trajectory on the level `-a` of `f`
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint_morseBrokenTrajectorySpaceNegHomeomorph`), so the
backward reading runs along the reversed Moore path
(`TauCeti.IsAdaptedPseudoGradient.symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph`).

The trajectories of `X` arriving at a critical point `r` are the trajectories of `-X` leaving `r`.
This is how a stable manifold of `X` and its compactification are read off from the unstable
manifold of `-X` and its Latour cell, and how the composition maps of these cells are compared
with those of the trajectory spaces of `X`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mem_morseBrokenTrajectoryRecords_neg`: the records of `-X` from
  `r` to `p` on the levels `-c` are the records of `X` from `p` to `r` on the levels `c`.
* `TauCeti.IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpace_neg_iff`: reindexed records lie
  in a trajectory space of `-X` exactly when they lie in the reversed trajectory space of `X`.
* `TauCeti.IsAdaptedPseudoGradient.mem_morseTrajectoryRecords_neg`: likewise for the records of
  unbroken trajectories.
* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph`: the trajectory space
  of `X` from `x` to `y` is homeomorphic to the trajectory space of `-X` from `y` to `x`.
* `morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff`:
  this homeomorphism preserves the boundaries, the broken trajectories that are not unbroken.
* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_concat`,
  `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_comp`: this
  homeomorphism reverses concatenation and the composition maps.
* `TauCeti.IsAdaptedPseudoGradient.symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph`:
  read backwards, a broken trajectory runs along the reversal of its Moore path.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the trajectories of `-f`).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (spaces of broken trajectories).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

/-- If no level `c i` is the value of `f` at a critical point, no level `-c i` is the value of
`-f` at a critical point of `-f`, as these are the critical points of `f` (`criticalPoints_neg`). -/
theorem neg_apply_ne_of_forall_criticalPoints_ne {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {ι : Type*} {c : ι → ℝ}
    (hc : ∀ i (x : criticalPoints I f), c i ≠ f x) (i : ι) (x : criticalPoints I (-f)) :
    (-c) i ≠ (-f) x :=
  neg_injective.ne (hc i ⟨x, by simpa using x.property⟩)

/-- If the levels `c` are dense between the values of `f` at any two critical points, the levels
`-c` are dense between the values of `-f` at a critical point `x` of `f` and at any critical point
of `-f`, as these are the critical points of `f` (`criticalPoints_neg`). This is the density
hypothesis of the Latour paths of `-f` leaving `x`. -/
theorem Ioo_neg_apply_subset_closure_range_neg {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {ι : Type*} {c : ι → ℝ}
    (hdense : ∀ x y : criticalPoints I f, Ioo (f y) (f x) ⊆ closure (range c))
    (x : criticalPoints I f) (y : criticalPoints I (-f)) :
    Ioo ((-f) y) ((-f) x) ⊆ closure (range (-c)) :=
  Ioo_neg_neg_subset_closure_range_neg (hdense (Set.equivOfEq criticalPoints_neg y) x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### Records of the reversed pseudo-gradient -/

section Records

/-- Reading a broken trajectory backwards: if the flow of `Y` is the flow of `X` run backwards and
`g = -f`, a record of a broken trajectory of `X` from `p` to `r` on the levels `c` is a record of a
broken trajectory of `Y` from `r` to `p` on the levels `-c`. -/
private theorem mem_morseBrokenTrajectoryRecords_of_reverse {g : M → ℝ}
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY : IsAdaptedPseudoGradient g Y)
    (hflow : hY.flow = hX.flow.reverse) (hg : g = -f) {p r : M} {c : ι → ℝ} {w : ι → M}
    (hw : w ∈ hX.morseBrokenTrajectoryRecords p r c) :
    w ∈ hY.morseBrokenTrajectoryRecords r p (-c) := by
  subst hg
  obtain ⟨k, x, z, h0, hk, hcrit, hne, hz, hrec⟩ := hX.mem_morseBrokenTrajectoryRecords.1 hw
  -- The chain of critical points and the components are reversed.
  refine hY.mem_morseBrokenTrajectoryRecords.2 ⟨k, x ∘ Fin.rev, z ∘ Fin.rev, by simpa using hk,
    by simpa using h0, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · exact mfderiv_neg_eq_zero_iff.2 (hcrit _)
  · simpa [Fin.rev_castSucc, Fin.rev_succ] using (hne (Fin.rev j)).symm
  · simpa [hflow, Fin.rev_castSucc, Fin.rev_succ, and_comm] using hz (Fin.rev j)
  · obtain ⟨hfi, j, t, ht⟩ := hrec i
    exact ⟨by simp [hfi], Fin.rev j, -t, by simp [hflow, ht]⟩

/-- **The records of the reversed pseudo-gradient.** For a Morse function `f`, the records of
broken trajectories of `-X` from `r` to `p` on the levels `-c` of `-f` are the records of broken
trajectories of `X` from `p` to `r` on the levels `c` of `f`. -/
theorem mem_morseBrokenTrajectoryRecords_neg (hf : IsMorse 𝓘(ℝ, E) f) {p r : M} {c : ι → ℝ}
    {w : ι → M} :
    w ∈ (hX.neg hf).morseBrokenTrajectoryRecords r p (-c) ↔
      w ∈ hX.morseBrokenTrajectoryRecords p r c := by
  refine ⟨fun hw ↦ ?_, hX.mem_morseBrokenTrajectoryRecords_of_reverse (hX.neg hf)
    (hX.neg_flow hf) rfl⟩
  simpa using (hX.neg hf).mem_morseBrokenTrajectoryRecords_of_reverse hX
    (by rw [hX.neg_flow hf, Flow.reverse_reverse]) (neg_neg f).symm hw

/-- **The records of unbroken trajectories of the reversed pseudo-gradient.** For a Morse function
`f`, the records of trajectories of `-X` from `r` to `p` on the levels `-c` of `-f` are the records
of trajectories of `X` from `p` to `r` on the levels `c` of `f`: reversing the flow exchanges the
unstable and stable manifolds, and the orbits are the same. -/
theorem mem_morseTrajectoryRecords_neg (hf : IsMorse 𝓘(ℝ, E) f) {p r : M} {c : ι → ℝ}
    {w : ι → M} :
    w ∈ (hX.neg hf).morseTrajectoryRecords r p (-c) ↔ w ∈ hX.morseTrajectoryRecords p r c := by
  simp only [mem_morseTrajectoryRecords, hX.neg_flow hf, Flow.unstableSet_reverse,
    Flow.stableSet_reverse, Flow.reverse_apply, Pi.neg_apply, neg_inj, mem_inter_iff]
  -- The point of the orbit at time `t` for `-X` is its point at time `-t` for `X`.
  refine exists_congr fun y ↦ and_congr and_comm (forall_congr' fun i ↦ and_congr_right' ?_)
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by rwa [neg_neg]⟩⟩

end Records

/-! ### The trajectory spaces of the reversed pseudo-gradient -/

section Spaces

variable (hf : IsMorse 𝓘(ℝ, E) f) (c : ι → ℝ)

variable {c} in
/-- **Membership in the trajectory spaces of the reversed pseudo-gradient.** For a Morse function
`f`, records `w` on the levels of `c` strictly between `f y` and `f x`, reindexed along the equality
of these levels with the levels of `-c` strictly between `-f x` and `-f y`
(`TauCeti.neg_preimage_Ioo_neg_neg`), lie in the trajectory space of `-X` from `y` to `x` exactly
when `w` lies in the trajectory space of `X` from `x` to `y`. -/
theorem mem_morseBrokenTrajectorySpace_neg_iff {x y : M} {w : c ⁻¹' Ioo (f y) (f x) → M} :
    w ∘ Set.equivOfEq (neg_preimage_Ioo_neg_neg c (f y) (f x)) ∈
        (hX.neg hf).morseBrokenTrajectorySpace (-c) y x ↔
      w ∈ hX.morseBrokenTrajectorySpace c x y := by
  have h := neg_preimage_Ioo_neg_neg c (f y) (f x)
  have hlev : (c ⁻¹' Ioo (f y) (f x)).domRestrict c ∘ Set.equivOfEq h =
      -(((-c) ⁻¹' Ioo ((-f) x) ((-f) y)).domRestrict (-c)) := by
    funext i
    simp [Set.domRestrict]
  refine Iff.symm ?_
  rw [mem_morseBrokenTrajectorySpace, mem_morseBrokenTrajectorySpace, ne_comm,
    ← comp_mem_morseBrokenTrajectoryRecords_comp_iff (σ := Set.equivOfEq h) (Equiv.surjective _),
    hlev, ← hX.mem_morseBrokenTrajectoryRecords_neg hf, neg_neg]

/-- **The trajectory spaces of the reversed pseudo-gradient.** For a Morse function `f`, the space
of broken trajectories of `X` from `x` to `y` on the levels of `c` is homeomorphic to the space of
broken trajectories of `-X` from `y` to `x` on the levels of `-c`: a broken trajectory read
backwards has the same points on the same levels
(`TauCeti.IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpace_neg_iff`). -/
noncomputable def morseBrokenTrajectorySpaceNegHomeomorph (x y : M) :
    hX.morseBrokenTrajectorySpace c x y ≃ₜ (hX.neg hf).morseBrokenTrajectorySpace (-c) y x :=
  -- The levels of `-c` between `-f x` and `-f y` are the levels of `c` between `f y` and `f x`.
  (Homeomorph.piCongrLeft (Y := fun _ ↦ M)
    (Set.equivOfEq (neg_preimage_Ioo_neg_neg c (f y) (f x)))).symm.subtype fun w ↦ by
    rw [Homeomorph.piCongrLeft_symm_apply]
    exact (hX.mem_morseBrokenTrajectorySpace_neg_iff hf).symm

/-- The homeomorphism `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph`
does not move the recorded points: it only reindexes them along the equality of the two sets of
levels (`TauCeti.neg_preimage_Ioo_neg_neg`). -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceNegHomeomorph_apply {x y : M}
    (w : hX.morseBrokenTrajectorySpace c x y) :
    (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w : (-c) ⁻¹' Ioo ((-f) x) ((-f) y) → M) =
      (w : c ⁻¹' Ioo (f y) (f x) → M) ∘ Set.equivOfEq (neg_preimage_Ioo_neg_neg c (f y) (f x)) :=
  (rfl)

/-- The inverse of `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph` does
not move the recorded points either. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceNegHomeomorph_symm_apply {x y : M}
    (w : (hX.neg hf).morseBrokenTrajectorySpace (-c) y x) :
    ((hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y).symm w : c ⁻¹' Ioo (f y) (f x) → M) =
      (w : (-c) ⁻¹' Ioo ((-f) x) ((-f) y) → M) ∘
        (Set.equivOfEq (neg_preimage_Ioo_neg_neg c (f y) (f x))).symm :=
  (rfl)

variable {c} in
/-- A broken trajectory of `X` read backwards twice, a broken trajectory of `-(-X)` on the levels
`-(-c)`, has the same records as the trajectory, indexed along the equality of the two sets of
levels, `(-(-c)) ⁻¹' Ioo ((-(-f)) y) ((-(-f)) x) = c ⁻¹' Ioo (f y) (f x)`. -/
theorem coe_morseBrokenTrajectorySpaceNegHomeomorph_morseBrokenTrajectorySpaceNegHomeomorph
    {x y : M} (w : hX.morseBrokenTrajectorySpace c x y) :
    ((hX.neg hf).morseBrokenTrajectorySpaceNegHomeomorph hf.neg (-c) y x
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w) :
        (-(-c)) ⁻¹' Ioo ((-(-f)) y) ((-(-f)) x) → M) =
      (w : c ⁻¹' Ioo (f y) (f x) → M) ∘ Set.equivOfEq (by simp only [neg_neg]) := by
  rw [coe_morseBrokenTrajectorySpaceNegHomeomorph_apply,
    coe_morseBrokenTrajectorySpaceNegHomeomorph_apply]
  -- Reindexing along two `Set.equivOfEq` maps is reindexing along one: each only changes the
  -- stated index set, not the index, so the two sides agree definitionally.
  rfl

/-- **Reading backwards preserves the boundary.** A broken trajectory of `X` from `x` to `y` is
unbroken exactly when its backward reading, a broken trajectory of `-X` from `y` to `x`, is
unbroken (`TauCeti.IsAdaptedPseudoGradient.mem_morseTrajectoryRecords_neg`). -/
theorem morseBrokenTrajectorySpaceNegHomeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
    {x y : M} {w : hX.morseBrokenTrajectorySpace c x y} :
    hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w ∈
        (hX.neg hf).morseBrokenTrajectorySpaceBoundary (-c) y x ↔
      w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y := by
  -- The levels of `-c` between `-f x` and `-f y` are the levels of `c` between `f y` and `f x`.
  have h := neg_preimage_Ioo_neg_neg c (f y) (f x)
  have hlev : ((-c) ⁻¹' Ioo ((-f) x) ((-f) y)).domRestrict (-c) =
      -((c ⁻¹' Ioo (f y) (f x)).domRestrict c ∘ Set.equivOfEq h) := by
    funext i
    simp [Set.domRestrict]
  rw [mem_morseBrokenTrajectorySpaceBoundary, mem_morseBrokenTrajectorySpaceBoundary, not_iff_not,
    coe_morseBrokenTrajectorySpaceNegHomeomorph_apply, hlev, hX.mem_morseTrajectoryRecords_neg hf]
  simp only [mem_morseTrajectoryRecords, comp_apply, (Set.equivOfEq h).surjective.forall]
  -- The two sides differ only in writing the index set with `(-f) x` or with `-f x`.
  exact Iff.rfl

variable {c} {x z y : M}

/-- **Reading backwards reverses concatenation.** Concatenating at `z` a broken trajectory of `X`
from `x` to `z` with one from `z` to `y` and reading the result backwards is concatenating at `z`
the backward readings, a broken trajectory of `-X` from `y` to `z` followed by one from `z` to
`x`. -/
theorem morseBrokenTrajectorySpaceNegHomeomorph_concat (hz : ∀ i, c i ≠ f z)
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseBrokenTrajectorySpace c z y) :
    hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y (hX.morseBrokenTrajectorySpaceConcat hz w) =
      (hX.neg hf).morseBrokenTrajectorySpaceConcat (c := -c) (fun i ↦ neg_injective.ne (hz i))
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c z y w.2,
          hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x z w.1) := by
  refine Subtype.ext (funext fun i ↦ ?_)
  simp only [coe_morseBrokenTrajectorySpaceConcat_apply,
    coe_morseBrokenTrajectorySpaceNegHomeomorph_apply, comp_apply]
  rcases (hz i).lt_or_gt with h | h <;>
    simp [concatLevelRecords_of_lt, concatLevelRecords_of_gt, h]

/-- **Reading backwards reverses the composition maps.** For levels `c` avoiding the critical
values, reading backwards the composite at `y` of broken trajectories of `X` from `x` to `y` and
from `y` to `z` is the composite at `y` of their backward readings, broken trajectories of `-X`
from `z` to `y` and from `y` to `x`. The critical points of `-f` are those of `f`
(`TauCeti.criticalPoints_neg`), so the levels `-c` avoid the critical values of `-f`
(`TauCeti.neg_apply_ne_of_forall_criticalPoints_ne`). -/
theorem morseBrokenTrajectorySpaceNegHomeomorph_comp
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) (x y z : criticalPoints 𝓘(ℝ, E) f)
    (w : hX.morseBrokenTrajectorySpace c x y × hX.morseBrokenTrajectorySpace c y z) :
    hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x z
        (hX.morseBrokenTrajectorySpaceComp hc x y z w) =
      (hX.neg hf).morseBrokenTrajectorySpaceComp (neg_apply_ne_of_forall_criticalPoints_ne hc)
        (Set.equivOfEq criticalPoints_neg.symm z) (Set.equivOfEq criticalPoints_neg.symm y)
        (Set.equivOfEq criticalPoints_neg.symm x)
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c y z w.2,
          hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w.1) := by
  have hcomp : hX.morseBrokenTrajectorySpaceComp hc x y z w =
      hX.morseBrokenTrajectorySpaceConcat (fun i ↦ hc i y) w :=
    Subtype.ext <| (hX.coe_morseBrokenTrajectorySpaceComp_apply hc x y z w).trans
      (hX.coe_morseBrokenTrajectorySpaceConcat_apply _ w).symm
  rw [hcomp, morseBrokenTrajectorySpaceNegHomeomorph_concat]
  refine Subtype.ext ?_
  rw [coe_morseBrokenTrajectorySpaceComp_apply, coe_morseBrokenTrajectorySpaceConcat_apply]
  -- Both sides concatenate the same records at the same point of `M`: the splitting point is
  -- `↑(Set.equivOfEq criticalPoints_neg.symm y)` on the left and `↑y` on the right, and
  -- `Set.equivOfEq` does not change the underlying point. The remaining arguments are proofs.
  rfl

/-- **The points of a broken trajectory read backwards.** For records on levels dense between `f y`
and `f x`, the point on the level `a` of the backward reading of a broken trajectory of `X` from `x`
to `y`, a broken trajectory of `-X` from `y` to `x` on the levels `-c`, is the point of the broken
trajectory of `X` on the level `-a`. -/
theorem morseLevelPoint_morseBrokenTrajectorySpaceNegHomeomorph
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (w : hX.morseBrokenTrajectorySpace c x y)
    (a : ℝ) :
    (hX.neg hf).morseLevelPoint y x (((-c) ⁻¹' Ioo ((-f) x) ((-f) y)).domRestrict (-c))
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w) a =
      hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w (-a) := by
  have hw := hX.morseBrokenTrajectorySpace_subset x y w.property
  have hw' := (hX.neg hf).morseBrokenTrajectorySpace_subset y x
    (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w).property
  by_cases hxa : f x ≤ -a
  · -- Above the level of `x`, both points are `x`.
    rw [hX.morseLevelPoint_of_apply_le hxa,
      (hX.neg hf).morseLevelPoint_of_le_apply hw' (le_neg.2 hxa)]
  by_cases hay : -a ≤ f y
  · -- Below the level of `y`, both points are `y`.
    rw [hX.morseLevelPoint_of_le_apply hw hay,
      (hX.neg hf).morseLevelPoint_of_apply_le (neg_le.1 hay)]
  -- Strictly between the two levels, both points are continuous in the level and agree on the
  -- recorded levels, which are dense there.
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have hd' : Ioo ((-f) x) ((-f) y) ⊆
      closure (range (((-c) ⁻¹' Ioo ((-f) x) ((-f) y)).domRestrict (-c))) :=
    subset_closure_range_domRestrict_preimage isOpen_Ioo
      (Ioo_neg_neg_subset_closure_range_neg hdense)
  have h : (-c) ⁻¹' Ioo ((-f) x) ((-f) y) = c ⁻¹' Ioo (f y) (f x) :=
    neg_preimage_Ioo_neg_neg c (f y) (f x)
  have heq : EqOn (fun b ↦ (hX.neg hf).morseLevelPoint y x
      (((-c) ⁻¹' Ioo ((-f) x) ((-f) y)).domRestrict (-c))
        (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w) (-b))
      (hX.morseLevelPoint x y ((c ⁻¹' Ioo (f y) (f x)).domRestrict c) w)
      (range ((c ⁻¹' Ioo (f y) (f x)).domRestrict c)) := by
    rintro _ ⟨i, rfl⟩
    have hi : -(c ⁻¹' Ioo (f y) (f x)).domRestrict c i =
        ((-c) ⁻¹' Ioo ((-f) x) ((-f) y)).domRestrict (-c) ((Set.equivOfEq h).symm i) :=
      -- Both sides are `-c i`: `domRestrict` evaluates at the underlying index, which
      -- `Set.equivOfEq` does not change, and `-c` is evaluated pointwise.
      (rfl)
    simp only
    rw [hi, (hX.neg hf).morseLevelPoint_apply_level hf.neg hd' hw',
      hX.morseLevelPoint_apply_level hf hd hw, coe_morseBrokenTrajectorySpaceNegHomeomorph_apply,
      comp_apply, Equiv.apply_symm_apply]
  have hcont := ((hX.neg hf).continuous_morseLevelPoint hf.neg hd' hw').comp continuous_neg
  -- The agreement extends to the closure of the recorded levels, which contains `-a`; there the
  -- left side is the point of the backward reading on the level `-(-a) = a`.
  have h := heq.closure hcont (hX.continuous_morseLevelPoint hf hd hw)
    (hd ⟨not_le.1 hay, not_le.1 hxa⟩)
  simp only [neg_neg] at h
  exact h

/-- **A broken trajectory read backwards runs along the reversed Moore path.** For records on
levels dense between `f y` and `f x`, the Moore path of the backward reading of a broken trajectory
of `X` from `x` to `y`, parametrized by the values of `-f`, is the reversal of its Moore path,
parametrized by the values of `f`. -/
theorem symm_morseLevelPath_morseBrokenTrajectorySpaceNegHomeomorph
    (hdense : Ioo (f y) (f x) ⊆ closure (range c)) (w : hX.morseBrokenTrajectorySpace c x y) :
    ((hX.neg hf).morseLevelPath hf.neg (subset_closure_range_domRestrict_preimage isOpen_Ioo
        (Ioo_neg_neg_subset_closure_range_neg hdense))
      ⟨hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w,
        (hX.neg hf).morseBrokenTrajectorySpace_subset y x
          (hX.morseBrokenTrajectorySpaceNegHomeomorph hf c x y w).property⟩).symm =
      hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
        ⟨w, hX.morseBrokenTrajectorySpace_subset x y w.property⟩ := by
  have hw := hX.morseBrokenTrajectorySpace_subset x y w.property
  have hL : (((-f) y - (-f) x).toNNReal : ℝ) = f x - f y := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg,
      Real.coe_toNNReal _ (sub_nonneg.2 (hX.value_le_of_mem_morseBrokenTrajectoryRecords hw))]
  refine MoorePath.ext ?_ fun t ↦ ?_
  · rw [MoorePath.length_symm, length_morseLevelPath, length_morseLevelPath, Pi.neg_apply,
      Pi.neg_apply, neg_sub_neg]
  rw [MoorePath.symm_apply, morseLevelPath_apply, morseLevelPath_apply, length_morseLevelPath]
  dsimp only
  rw [morseLevelPoint_morseBrokenTrajectorySpaceNegHomeomorph hX hf hdense]
  rcases le_total t ((-f) y - (-f) x).toNNReal with ht | ht
  · rw [NNReal.coe_sub ht, hL, Pi.neg_apply]
    congr 1
    ring
  · have ht' := NNReal.coe_le_coe.2 ht
    rw [hL] at ht'
    rw [tsub_eq_zero_of_le ht, NNReal.coe_zero, sub_zero, Pi.neg_apply, neg_neg,
      hX.morseLevelPoint_of_le_apply hw le_rfl, hX.morseLevelPoint_of_le_apply hw (by linarith)]

end Spaces

end IsAdaptedPseudoGradient

end TauCeti
