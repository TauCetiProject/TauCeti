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
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_concat`).

The trajectories of `X` arriving at a critical point `r` are the trajectories of `-X` leaving `r`.
This is how a stable manifold of `X` and its compactification are read off from the unstable
manifold of `-X` and its Latour cell, and how the composition maps of these cells are compared
with those of the trajectory spaces of `X`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mem_morseBrokenTrajectoryRecords_neg`: the records of `-X` from
  `r` to `p` on the levels `-c` are the records of `X` from `p` to `r` on the levels `c`.
* `TauCeti.IsAdaptedPseudoGradient.mem_morseBrokenTrajectorySpace_neg_iff`: reindexed records lie
  in a trajectory space of `-X` exactly when they lie in the reversed trajectory space of `X`.
* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph`: the trajectory space
  of `X` from `x` to `y` is homeomorphic to the trajectory space of `-X` from `y` to `x`.
* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_concat`,
  `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceNegHomeomorph_comp`: this
  homeomorphism reverses concatenation and the composition maps.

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

end Spaces

end IsAdaptedPseudoGradient

end TauCeti
