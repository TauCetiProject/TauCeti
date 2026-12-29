/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Compactification
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Compactified unstable manifolds, recorded on countably many levels

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient field
adapted to `f`, and `p` a critical point. Choose levels `c i`, for `i` in a type `ι`, below `f p`.
A point `y` of the unstable manifold `W^u(p)` is the end of the half-trajectory `t ↦ flow t y`,
`t ≤ 0`, coming from `p`. Its backward orbit crosses each level `c i` above `f y` exactly once, so
the half-trajectory is recorded by `y` together with the family `w` of the points
`w i = upperLevelPoint (c i) y` of its orbit on the levels `max (f y) (c i)`
(`TauCeti.IsAdaptedPseudoGradient.morseUnstableRecords`). The records of the points of `W^u(p)`
form a copy of `W^u(p)`, read off from the first component
(`TauCeti.IsAdaptedPseudoGradient.exists_homeomorph_morseUnstableRecords`). The compactified
unstable manifold is the closure of these records in the compact Hausdorff space `M × (ι → M)`.

A *broken half-trajectory* from `p` is a chain of critical points `p = x 0, x 1, …, x k`,
consecutive ones distinct, with a point `z j` on a trajectory from `x j` to `x (j + 1)` for each
`j`, followed by an end `y` in the unstable manifold of `x k`; the end may be `x k` itself. It is
recorded in the same way, by `y` and the points `w i` of its components on the levels
`max (f y) (c i)` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenUnstableRecords`). An unbroken
half-trajectory is a broken one with no break
(`TauCeti.IsAdaptedPseudoGradient.morseUnstableRecords_subset_morseBrokenUnstableRecords`).

For a Morse–Smale pseudo-gradient and countably many levels below `f p` containing no critical
point, the compactified unstable manifold is exactly the space of broken half-trajectories:

* **Broken convergence is convergence of the records**
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_tendsto_broken`). If points `u a`
  of `W^u(p)` converge to the end `y` of a broken half-trajectory, and the points of their orbits at
  suitable times converge to its components, then their records converge to its record. This needs
  no transversality.
* **The compactification adds only broken half-trajectories**
  (`IsMorseSmale.closure_morseUnstableRecords_subset`). Reversing the flow, the backward orbits of
  a sequence of points of `W^u(p)` converging to `y` break along a chain from the backward limit of
  `y` up to `p`, by the sequential compactness of trajectories
  (`IsMorseSmale.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet`).
* **Every broken half-trajectory is a limit of unbroken ones**
  (`IsMorseSmale.morseBrokenUnstableRecords_subset_closure`). The chain, prolonged by the
  trajectory through `y` when `y` is not critical, is glued by
  `IsMorseSmale.exists_mem_unstableSet_inter_stableSet_forall_flow_mem`.

So the compactified unstable manifold is compact and equals the records of broken
half-trajectories (`IsMorseSmale.closure_morseUnstableRecords`), the Morse index drops strictly
along the chain of a broken half-trajectory
(`IsMorseSmale.strictAnti_manifoldMorseIndex_of_chain`), and evaluation at the end maps the
compactification continuously onto the closure of `W^u(p)`
(`IsMorseSmale.image_fst_morseBrokenUnstableRecords`). A break strictly lowers the index of the
last critical point of the chain
(`IsMorseSmale.exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords`), and half-trajectories
broken once are determined by their end and one point above the break
(`IsMorseSmale.eq_of_apply_eq_of_notMem_morseUnstableRecords`). Charts with corners on the
compactification, its fundamental chain and its smooth evaluation are not constructed here.

## Main declarations

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseUnstableRecords`: the points of `W^u(p)`, recorded on the levels `c`.
* `morseBrokenUnstableRecords`: the broken half-trajectories from `p`, recorded on the levels `c`.
* `exists_homeomorph_morseUnstableRecords`: the records of the points of `W^u(p)` form a copy of
  `W^u(p)`.
* `injOn_fst_morseUnstableRecords`: a record of a point of `W^u(p)` is determined by its end.
* `lowerLevelPoint_eq_apply_of_mem_morseUnstableRecords_neg`: read on the levels of `-f`, a
  record of a point of `W^s(r)` lists the lower level points of its end.
* `mk_self_mem_morseBrokenUnstableRecords`: a critical point records the constant half-trajectory.
* `exists_mem_morseBrokenUnstableRecords`: every broken half-trajectory has a record on regular
  levels.
* `apply_flow_le_of_chain`: the orbit of the end of a broken half-trajectory stays below its chain.
* `value_fst_le_of_mem_morseBrokenUnstableRecords`: the end of a broken half-trajectory lies below
  its start.
* `value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords`: its recorded points lie on the
  levels `max (f y) (c i)`.
* `exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords`,
  `snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords`: a recorded point at most as high as the
  orbit of the end lies on that orbit, at the point of the orbit on its level.
* `snd_apply_notMem_unstableSet_of_mem_morseBrokenUnstableRecords`: they miss the unstable
  manifolds of points above its start.
* `tendsto_upperLevelPoint_of_tendsto_broken`: broken convergence gives convergence of the records.
* `tendsto_upperLevelPoint_flow_atTop`: the records of the points of a trajectory converge to the
  record of the broken half-trajectory stopping at its target.
* `IsMorseSmale.closure_morseUnstableRecords`: the compactified unstable manifold is the space of
  broken half-trajectories.
* `IsMorseSmale.isCompact_morseBrokenUnstableRecords`,
  `IsMorseSmale.image_fst_morseBrokenUnstableRecords`: it is compact, and its ends form the closure
  of `W^u(p)`.
* `IsMorseSmale.exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords`: the end of a broken
  half-trajectory lies on the unstable manifold of a critical point of at most the same index, of
  smaller index if the half-trajectory breaks.
* `IsMorseSmale.exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords`,
  `IsMorseSmale.eq_of_apply_eq_of_notMem_morseUnstableRecords`: a half-trajectory that breaks
  where the index drops by one breaks once, and is determined by its end and one point above the
  break.
* `IsMorseSmale.exists_of_mem_morseBrokenUnstableRecords`: the end of a broken half-trajectory
  from `p` lies in the unstable manifold of a critical point of index at most that of `p`, with no
  break when the indices are equal.
* `IsMorseSmale.manifoldMorseIndex_le_of_mem_morseBrokenUnstableRecords_neg`,
  `IsMorseSmale.eq_of_mem_morseBrokenUnstableRecords_neg_of_le`: a broken half-trajectory of `X`
  leaving `p` and one of `-X` leaving `r` with a common end have `ind r ≤ ind p`, with equality
  only for `r = p` and constant half-trajectories.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (spaces of broken trajectories).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the compactified descending manifolds in the comparison
  with singular homology).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- The points of the unstable manifold `W^u(p)` recorded on the levels `c`: the pairs `(y, w)`
with `y ∈ W^u(p)` and `w i` the point of the orbit of `y` on the level `max (f y) (c i)`, its upper
level point at `c i`. -/
def morseUnstableRecords (p : M) (c : ι → ℝ) : Set (M × (ι → M)) :=
  {yw | yw.1 ∈ hX.flow.unstableSet p ∧ ∀ i, yw.2 i = hX.upperLevelPoint (c i) yw.1}

/-- The broken half-trajectories from `p` recorded on the levels `c`: the pairs `(y, w)` with
`f (w i) = max (f y) (c i)` and each `w i` on a component of one broken half-trajectory ending at
`y`. A broken half-trajectory is a chain of critical points `p = x 0, …, x k`, consecutive ones
distinct, with a point `z j` of a trajectory from `x j` to `x (j + 1)` for each `j`, and an end `y`
in the unstable manifold of `x k`; its last component is the backward orbit of `y`. -/
def morseBrokenUnstableRecords (p : M) (c : ι → ℝ) : Set (M × (ι → M)) :=
  {yw | ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧
    (∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
    (∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ)) ∧
    yw.1 ∈ hX.flow.unstableSet (x (Fin.last k)) ∧
    ∀ i, f (yw.2 i) = max (f yw.1) (c i) ∧
      ((∃ j t, hX.flow t (z j) = yw.2 i) ∨ ∃ t, hX.flow t yw.1 = yw.2 i)}

/-- Membership in the records of the points of `W^u(p)`. -/
@[simp]
theorem mem_morseUnstableRecords {p : M} {c : ι → ℝ} {yw : M × (ι → M)} :
    yw ∈ hX.morseUnstableRecords p c ↔
      yw.1 ∈ hX.flow.unstableSet p ∧ ∀ i, yw.2 i = hX.upperLevelPoint (c i) yw.1 :=
  Iff.rfl

/-- Membership in the records of broken half-trajectories. -/
@[simp]
theorem mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ} {yw : M × (ι → M)} :
    yw ∈ hX.morseBrokenUnstableRecords p c ↔
      ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧
        (∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
        (∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ)) ∧
        yw.1 ∈ hX.flow.unstableSet (x (Fin.last k)) ∧
        ∀ i, f (yw.2 i) = max (f yw.1) (c i) ∧
          ((∃ j t, hX.flow t (z j) = yw.2 i) ∨ ∃ t, hX.flow t yw.1 = yw.2 i) :=
  Iff.rfl

/-- On an unbroken half-trajectory of `X` arriving at `r`, recorded as one of `-X` on the levels
`-c`, the point on the level `c j` is the point of the `X`-orbit of its end on that level. -/
theorem lowerLevelPoint_eq_apply_of_mem_morseUnstableRecords_neg (hf : IsMorse 𝓘(ℝ, E) f)
    {c : ι → ℝ} {r : M} {j : (-c) ⁻¹' Iio ((-f) r)} {v : M × ((-c) ⁻¹' Iio ((-f) r) → M)}
    (hv : v ∈ (hX.neg hf).morseUnstableRecords r (((-c) ⁻¹' Iio ((-f) r)).domRestrict (-c))) :
    hX.lowerLevelPoint (c j) v.1 = v.2 j := by
  obtain ⟨hy, hv⟩ := (hX.neg hf).mem_morseUnstableRecords.1 hv
  rw [hX.lowerLevelPoint_eq_upperLevelPoint_neg hf
    ((hX.stableSet_eq_unstableSet_neg hf r).symm ▸ hy) (neg_lt_neg_iff.1 j.property), hv j]
  simp only [Set.domRestrict_apply, Pi.neg_apply]

/-- **A critical point records the constant half-trajectory**: on levels at most `f p`, the pair
`(p, fun _ ↦ p)` records the broken half-trajectory leaving `p` with no break that rests at `p`. -/
theorem mk_self_mem_morseBrokenUnstableRecords {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0)
    {c : ι → ℝ} (hc : ∀ i, c i ≤ f p) :
    (p, fun _ ↦ p) ∈ hX.morseBrokenUnstableRecords p c :=
  hX.mem_morseBrokenUnstableRecords.2 ⟨0, fun _ ↦ p, Fin.elim0, rfl, fun _ ↦ hp, fun j ↦ j.elim0,
    fun j ↦ j.elim0, (hX.mem_unstableSet_inter_stableSet_self hp).1,
    fun i ↦ ⟨(max_eq_left (hc i)).symm, Or.inr ⟨0, Flow.map_zero_apply _ _⟩⟩⟩

/-- **A point of `W^u(p)` is recorded by its upper level points.** -/
theorem mk_mem_morseUnstableRecords {p y : M} (hy : y ∈ hX.flow.unstableSet p) (c : ι → ℝ) :
    (y, fun i ↦ hX.upperLevelPoint (c i) y) ∈ hX.morseUnstableRecords p c :=
  ⟨hy, fun _ ↦ rfl⟩

/-- **Unbroken half-trajectories are broken half-trajectories without a break.** -/
theorem morseUnstableRecords_subset_morseBrokenUnstableRecords {p : M} {c : ι → ℝ}
    (hc : ∀ i, c i < f p) :
    hX.morseUnstableRecords p c ⊆ hX.morseBrokenUnstableRecords p c := by
  rintro ⟨y, w⟩ ⟨hy, hw⟩
  refine ⟨0, fun _ ↦ p, Fin.elim0, rfl, fun _ ↦ hX.mfderiv_eq_zero_of_mem_unstableSet hy,
    Fin.elim0, fun j ↦ j.elim0, hy, fun i ↦ ⟨?_, Or.inr ?_⟩⟩
  · rw [hw i]
    exact hX.apply_upperLevelPoint_eq_max hy (hc i)
  · obtain ⟨t, ht⟩ := hX.exists_flow_upperLevelPoint_eq (c i) y
    refine ⟨-t, ?_⟩
    rw [hw i]
    exact (congrArg (hX.flow (-t)) ht).symm.trans (Flow.map_neg_apply_map _ _ _)

/-- **A broken half-trajectory without a break is unbroken.** -/
theorem mem_morseUnstableRecords_of_chain_zero {p y : M} {c : ι → ℝ} (hc : ∀ i, c i < f p)
    {x : Fin 1 → M} {z : Fin 0 → M} {w : ι → M} (hx0 : x 0 = p)
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last 0)))
    (hw : ∀ i, f (w i) = max (f y) (c i) ∧
      ((∃ j t, hX.flow t (z j) = w i) ∨ ∃ t, hX.flow t y = w i)) :
    (y, w) ∈ hX.morseUnstableRecords p c := by
  have hy' : y ∈ hX.flow.unstableSet p := hx0 ▸ hy
  refine ⟨hy', fun i ↦ ?_⟩
  obtain ⟨hwi, ⟨j, -⟩ | ⟨t, ht⟩⟩ := hw i
  · exact j.elim0
  · exact (hX.upperLevelPoint_eq_of_apply_eq_max hy' (hc i) ht hwi).symm

/-- **The records of the points of `W^u(p)` form a copy of `W^u(p)`.** For levels `c i < f p`,
reading off the first component identifies the records of the points of the unstable manifold
`W^u(p)` with `W^u(p)`: the upper level points depend continuously on the point
(`TauCeti.IsAdaptedPseudoGradient.continuousOn_upperLevelPoint`). -/
theorem exists_homeomorph_morseUnstableRecords {p : M} {c : ι → ℝ} (hc : ∀ i, c i < f p) :
    ∃ Φ : hX.morseUnstableRecords p c ≃ₜ hX.flow.unstableSet p,
      ∀ yw, (Φ yw : M) = (yw : M × (ι → M)).1 := by
  have hg : Continuous fun y : hX.flow.unstableSet p ↦ ((y : M),
      fun i ↦ hX.upperLevelPoint (c i) (y : M)) :=
    continuous_subtypeVal.prodMk (continuous_pi fun i ↦
      (hX.continuousOn_upperLevelPoint (hc i)).comp_continuous continuous_subtypeVal
        Subtype.property)
  refine ⟨
    { toFun yw := ⟨yw.val.1, yw.property.1⟩
      invFun y := ⟨_, hX.mk_mem_morseUnstableRecords y.property c⟩
      left_inv yw := Subtype.ext (Prod.ext rfl (funext fun i ↦ (yw.property.2 i).symm))
      right_inv _ := rfl
      continuous_toFun := (continuous_fst.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := hg.subtype_mk _ }, fun _ ↦ rfl⟩

/-- The ends of the records of the points of `W^u(p)` form `W^u(p)`. -/
theorem image_fst_morseUnstableRecords (p : M) (c : ι → ℝ) :
    Prod.fst '' hX.morseUnstableRecords p c = hX.flow.unstableSet p :=
  Subset.antisymm (image_subset_iff.2 fun _ h ↦ h.1) fun _ hy ↦
    ⟨_, hX.mk_mem_morseUnstableRecords hy c, rfl⟩

/-- **A record of a point of `W^u(p)` is determined by its end**: the record is the end together
with its upper level points. -/
theorem injOn_fst_morseUnstableRecords (p : M) (c : ι → ℝ) :
    InjOn Prod.fst (hX.morseUnstableRecords p c) := fun _ hu _ hu' h₁ ↦
  Prod.ext h₁ (funext fun i ↦ by rw [hu.2 i, hu'.2 i, h₁])

/-! ### Records of broken half-trajectories -/

/-- **Every broken half-trajectory has a record.** For levels `c i < f p` containing no critical
point, every broken half-trajectory from `p`, with chain `x`, components `z j` and end `y`, has
points `w i` on the levels `max (f y) (c i)`: such a level is either the level of `y`, or a regular
level crossed by one of its components. -/
theorem exists_forall_apply_eq_max_of_chain {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p)
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} {y : M} (hx0 : x 0 = p)
    (hxc : ∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0)
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last k))) :
    ∃ w : ι → M, ∀ i, f (w i) = max (f y) (c i) ∧
      ((∃ j t, hX.flow t (z j) = w i) ∨ ∃ t, hX.flow t y = w i) := by
  -- For each level, a point of the broken half-trajectory on the level `max (f y) (c i)`.
  have key : ∀ i, ∃ w, f w = max (f y) (c i) ∧
      ((∃ j t, hX.flow t (z j) = w) ∨ ∃ t, hX.flow t y = w) := by
    intro i
    rcases le_or_gt (c i) (f y) with hcy | hyc
    · exact ⟨y, (max_eq_left hcy).symm, Or.inr ⟨0, Flow.map_zero_apply _ _⟩⟩
    rw [max_eq_right hyc.le]
    rcases lt_or_ge (c i) (f (x (Fin.last k))) with hcx | hxc'
    · -- The level is crossed by the backward orbit of `y`.
      obtain ⟨t, ht⟩ := hX.exists_flow_eq_of_mem_unstableSet hy hcx hyc
      exact ⟨_, ht, Or.inr ⟨t, rfl⟩⟩
    · -- The level is crossed by a component of the chain.
      have hne : ∀ j, f (x j) ≠ c i := fun j he ↦ hreg i _ he (hxc j)
      obtain ⟨j, hlo, hhi⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (x j)) hne
        (by rw [hx0]; exact hc i) (lt_of_le_of_ne hxc' (hne _))
      obtain ⟨t, ht, -⟩ :=
        hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet (hz j) hlo hhi
      exact ⟨_, ht, Or.inl ⟨j, t, rfl⟩⟩
  choose w hw using key
  exact ⟨w, hw⟩

/-- **Every broken half-trajectory has a record.** For levels `c i < f p` containing no critical
point, every broken half-trajectory from `p` is recorded on the levels `c`. -/
theorem exists_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p)
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} {y : M} (hx0 : x 0 = p)
    (hxc : ∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0) (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last k))) :
    ∃ w, (y, w) ∈ hX.morseBrokenUnstableRecords p c :=
  have ⟨w, hw⟩ := hX.exists_forall_apply_eq_max_of_chain hreg hc hx0 hxc hz hy
  ⟨w, k, x, z, hx0, hxc, hxne, hz, hy, hw⟩

/-- **The orbit of the end of a broken half-trajectory stays below its chain.** If `y` lies in the
unstable set of the last point of a chain `x` joined by the orbits of the points `z j`, then `f` is
at most `f (x j)` along the orbit of `y`, for every `j`: the backward orbit of `y` comes from the
last point of the chain, and `f` decreases along the chain. -/
theorem apply_flow_le_of_chain {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} {y : M}
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last k))) (j : Fin (k + 1)) (t : ℝ) :
    f (hX.flow t y) ≤ f (x j) :=
  (Flow.le_of_mem_unstableSet_of_antitone ((Flow.apply_mem_unstableSet_iff _ t).2 hy)
    hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)).trans
      (hX.antitone_apply_of_chain hz (Fin.le_last j))

/-- **The backward orbit of the end of a broken half-trajectory stays below the start.** If
`(y, w)` records a broken half-trajectory leaving `p`, on any levels, then `f` is at most `f p`
along the orbit of `y`. -/
theorem apply_flow_le_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ} {yw : M × (ι → M)}
    (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) (t : ℝ) : f (hX.flow t yw.1) ≤ f p := by
  obtain ⟨k, x, z, rfl, -, -, hz, hy, -⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  exact hX.apply_flow_le_of_chain hz hy 0 t

/-- **The end of a broken half-trajectory lies below its start.** If `(y, w)` records a broken
half-trajectory leaving `p`, on any levels, then `f y ≤ f p`. -/
theorem value_fst_le_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ} {yw : M × (ι → M)}
    (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) : f yw.1 ≤ f p := by
  simpa only [Flow.map_zero_apply] using hX.apply_flow_le_of_mem_morseBrokenUnstableRecords hyw 0

/-- **A broken half-trajectory misses the unstable manifolds of higher points.** Every recorded
point of a broken half-trajectory leaving `p` lies on the unstable manifold of a critical point of
its chain, whose value is at most `f p`, so not on the unstable manifold of a point `x` with
`f p < f x`. -/
theorem snd_apply_notMem_unstableSet_of_mem_morseBrokenUnstableRecords {p x : M} {c : ι → ℝ}
    {yw : M × (ι → M)} (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) (hpx : f p < f x)
    (i : ι) : yw.2 i ∉ hX.flow.unstableSet x := by
  obtain ⟨k, xs, zs, hx0, -, -, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  have hne (j : Fin (k + 1)) : xs j ≠ x := fun h ↦
    ((hX.antitone_apply_of_chain hz (Fin.zero_le j)).trans_lt (by simpa only [hx0] using hpx)).ne
      (congrArg f h)
  intro hmem
  rcases (hrec i).2 with ⟨j, t, ht⟩ | ⟨t, ht⟩
  · exact (Flow.disjoint_unstableSet (hne j.castSucc)).notMem_of_mem_left
      ((Flow.apply_mem_unstableSet_iff _ t).2 (hz j).1) (ht ▸ hmem)
  · exact (Flow.disjoint_unstableSet (hne (Fin.last k))).notMem_of_mem_left
      ((Flow.apply_mem_unstableSet_iff _ t).2 hy) (ht ▸ hmem)

/-- The recorded points of a broken half-trajectory ending at `y` lie on the levels
`max (f y) (c i)`. -/
theorem value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ}
    {yw : M × (ι → M)} (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) (i : ι) :
    f (yw.2 i) = max (f yw.1) (c i) := by
  obtain ⟨_, _, _, -, -, -, -, -, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  exact (hrec i).1

/-- **A recorded point at most as high as the orbit of the end lies on that orbit.** Let `(y, w)`
record a broken half-trajectory leaving `p`. If some point `φₛ(y)` of the orbit of `y` lies at or
above the level `max (f y) (c i)` of the recorded point `w i`, then `w i` lies on the orbit of `y`:
the components of the broken half-trajectory before its last break lie strictly above the last
critical point of its chain, which lies above the whole orbit of `y`. -/
theorem exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ}
    {yw : M × (ι → M)} (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) {i : ι} {s : ℝ}
    (hs : max (f yw.1) (c i) ≤ f (hX.flow s yw.1)) : ∃ t, hX.flow t yw.1 = yw.2 i := by
  obtain ⟨k, x, z, -, -, hxne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  refine (hrec i).2.resolve_left fun ⟨j, t, ht⟩ ↦ ?_
  -- A point of the component `j` lies strictly above `x j.succ`, hence above the orbit of `y`.
  have hzj := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (hxne j)
    (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz j))
  have hchain := hX.antitone_apply_of_chain hz (Fin.le_last j.succ)
  have hle := hX.apply_flow_le_of_chain hz hy (Fin.last k) s
  have hwi := (hrec i).1
  rw [← ht] at hwi
  linarith [hzj.1]

/-- **The recorded point on the level of a point of the orbit of the end.** Let `(y, w)` record a
broken half-trajectory leaving `p`, and let the point `φₛ(y)` of the orbit of `y` lie on the level
`max (f y) (c i)` of the recorded point `w i`. Then `w i = φₛ(y)`. -/
theorem snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ}
    {yw : M × (ι → M)} (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) {i : ι} {s : ℝ}
    (hs : f (hX.flow s yw.1) = max (f yw.1) (c i)) : yw.2 i = hX.flow s yw.1 := by
  obtain ⟨t, ht⟩ := hX.exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords hyw hs.ge
  -- Two points of one orbit on one level are equal.
  have heq : f (hX.flow (t - s) (hX.flow s yw.1)) = f (hX.flow s yw.1) := by
    rw [← Flow.map_add, sub_add_cancel, ht, hs,
      hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords hyw]
  have := hX.flow_eq_self_of_apply_flow_eq heq
  rwa [← Flow.map_add, sub_add_cancel, ht] at this

/-- **Broken convergence gives convergence of the records.** Let `(y, w)` record a broken
half-trajectory from `p`, with chain `x` and components `z j`, on levels `c i < f p` containing no
critical point. Let `u a` be points of `W^u(p)` converging to the end `y`, such that for each
component `j` the points of their orbits at the times `s j a` converge to `z j`. Then the upper
level points of the `u a` converge to `w`: the records of the `u a` converge to `(y, w)`. -/
theorem tendsto_upperLevelPoint_of_tendsto_broken {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p)
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} {y : M} {w : ι → M}
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last k)))
    (hw : ∀ i, f (w i) = max (f y) (c i) ∧
      ((∃ j t, hX.flow t (z j) = w i) ∨ ∃ t, hX.flow t y = w i))
    {α : Type*} {l : Filter α} {u : α → M} (hu : ∀ a, u a ∈ hX.flow.unstableSet p)
    (hlim : Tendsto u l (𝓝 y)) {s : Fin k → α → ℝ}
    (hzlim : ∀ j, Tendsto (fun a ↦ hX.flow (s j a) (u a)) l (𝓝 (z j))) :
    Tendsto (fun a i ↦ hX.upperLevelPoint (c i) (u a)) l (𝓝 w) := by
  have hcont : Continuous f := hX.mdifferentiable.continuous
  have hfu : Tendsto (fun a ↦ f (u a)) l (𝓝 (f y)) := (hcont.tendsto y).comp hlim
  have hyx : f y ≤ f (x (Fin.last k)) :=
    Flow.le_of_mem_unstableSet_of_antitone hy hcont.continuousAt (hX.antitone_flow y)
  -- A point of a component lies strictly above the end `y`.
  have hzy : ∀ j t, f y < f (hX.flow t (z j)) := fun j t ↦ by
    have hj := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (hxne j)
      (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz j))
    exact hyx.trans_lt ((hX.antitone_apply_of_chain hz (Fin.le_last j.succ)).trans_lt hj.1)
  -- On a level at or below `f y`, the record of `(y, w)` is `y` itself.
  have hwy : ∀ i, c i ≤ f y → w i = y := fun i hcy ↦ by
    obtain ⟨hwi, ⟨j, t, ht⟩ | ⟨t, ht⟩⟩ := hw i
    · rw [max_eq_left hcy, ← ht] at hwi
      exact absurd hwi (hzy j t).ne'
    · rw [max_eq_left hcy, ← ht] at hwi
      rw [← ht, hX.flow_eq_self_of_apply_flow_eq hwi]
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  rcases lt_trichotomy (c i) (f y) with hcy | hcy | hyc
  · -- Below the level of `y`, the upper level points are eventually the points `u a`.
    rw [hwy i hcy.le]
    exact hlim.congr' ((hfu.eventually (lt_mem_nhds hcy)).mono fun a ha ↦
      (hX.upperLevelPoint_of_le ha.le).symm)
  · -- On the level of `y`, which is regular.
    rw [hwy i hcy.le]
    exact hX.tendsto_upperLevelPoint_of_apply_eq (hreg i y hcy.symm) hcy.symm (hc i) hu hlim
  -- Above the level of `y`, the `u a` eventually lie below the level, and the record lies on a
  -- component or on the backward orbit of `y`.
  have hbelow : ∀ᶠ a in l, f (u a) < c i := hfu.eventually (gt_mem_nhds hyc)
  obtain ⟨hwi, ⟨j, t, ht⟩ | ⟨t, ht⟩⟩ := hw i <;> rw [max_eq_right hyc.le] at hwi
  · have hval := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (hxne j)
      (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz j))
    rw [ht, hwi] at hval
    exact hX.tendsto_upperLevelPoint_of_tendsto_flow (hz j) hval.1 hval.2 (hc i) ht hwi
      (.of_forall hu) (hzlim j) hbelow
  · -- The orbit of `y` leaves the level of `y`, so `y` is not the critical point `x k`, and it runs
    -- from `x k` to a critical point `r ≠ x k`.
    have hyx : y ≠ x (Fin.last k) := fun he ↦ by
      rw [he, hX.flow_apply_of_mfderiv_eq_zero (hX.mfderiv_eq_zero_of_mem_unstableSet hy), ← he]
        at ht
      exact hyc.ne (by rw [ht, hwi])
    obtain ⟨r, hxr, hyr⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hy hyx
    have hval := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxr
      (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t hyr)
    rw [ht, hwi] at hval
    exact hX.tendsto_upperLevelPoint_of_tendsto_flow hyr hval.1 hval.2 (hc i) ht hwi
      (.of_forall hu) (s := fun _ ↦ 0) (by simpa only [Flow.map_zero_apply] using hlim) hbelow

/-- **The records of the points of a trajectory converge to the record of the broken
half-trajectory ending at its target.** Let `p` lie on a trajectory from `x` to `z`, and let the
levels `c i` lie below `f x` and avoid `f z`. As `t → ∞`, the upper level
points of `flow t p` converge to the points of the trajectory on the levels above `f z`, and to `z`
on the levels below. This is the case of a single trajectory in
`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_tendsto_broken`, with no regularity
asked of the levels other than avoiding `f z`. -/
theorem tendsto_upperLevelPoint_flow_atTop {c : ι → ℝ} {x z p : M}
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z) (hcz : ∀ i, c i ≠ f z)
    (hcx : ∀ i, c i < f x) :
    Tendsto (fun t i ↦ hX.upperLevelPoint (c i) (hX.flow t p)) atTop
      (𝓝 fun i ↦ if f z < c i then hX.levelPoint (c i) p else z) := by
  rcases eq_or_ne x z with rfl | hxz
  · -- A trajectory from `x` back to itself is the rest point `x`, recorded by `x` on every level.
    obtain rfl := hX.eq_of_mem_unstableSet_inter_stableSet hp
    have hfix (t : ℝ) : hX.flow t p = p :=
      hX.flow_apply_of_mfderiv_eq_zero (hX.mfderiv_eq_zero_of_mem_unstableSet hp.1) t
    refine tendsto_const_nhds.congr fun t ↦ funext fun i ↦ ?_
    rw [hfix, hX.upperLevelPoint_of_le (hcx i).le]
    simp only [(hcx i).not_gt, ↓reduceIte]
  have hcont : Continuous f := hX.mdifferentiable.continuous
  have hlim : Tendsto (fun t ↦ hX.flow t p) atTop (𝓝 z) := Flow.mem_stableSet.1 hp.2
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  split_ifs with hzi
  · -- Above the level of `z`, the orbit eventually lies below `c i`, and its upper level point is
    -- then the point of the trajectory on that level.
    have hex := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hp hzi (hcx i)).exists
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [((hcont.tendsto z).comp hlim).eventually (gt_mem_nhds hzi)] with t ht
    rw [hX.upperLevelPoint_of_lt ht, hX.levelPoint_flow hxz hp hex]
  · -- Below the level of `z`, the upper level point is the point of the orbit itself.
    have hiz : c i < f z := lt_of_le_of_ne (not_lt.1 hzi) (hcz i)
    refine hlim.congr fun t ↦ (hX.upperLevelPoint_of_le ?_).symm
    exact hiz.le.trans (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxz
      (Flow.isInvariant_unstableSet_inter_stableSet hX.flow x z t hp)).1.le

/-! ### The compactified unstable manifold -/

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
include h hf

/-- **The compactified unstable manifold adds only broken half-trajectories.** Let `X` satisfy the
Morse–Smale condition, and record the points of `W^u(p)` on countably many levels `c i < f p`
containing no critical point. Then every limit of records of points of `W^u(p)` is the record of a
broken half-trajectory from `p`. Reversing the flow, the backward orbits of a sequence of points of
`W^u(p)` converging to `y` break along a chain from the backward limit of `y` up to `p`
(`IsMorseSmale.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet`), and along it the records
converge (`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_tendsto_broken`).
Countability makes `M × (ι → M)` metrizable, so that its closure is sequential. -/
theorem closure_morseUnstableRecords_subset [Countable ι] {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p) :
    closure (hX.morseUnstableRecords p c) ⊆ hX.morseBrokenUnstableRecords p c := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  rintro ⟨y, w⟩ hyw
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1 hyw
  set u : ℕ → M := fun n ↦ (v n).1
  have hu (n : ℕ) : u n ∈ hX.flow.unstableSet p := (hv n).1
  have hulim : Tendsto u atTop (𝓝 y) := (continuous_fst.tendsto _).comp hvlim
  have hwlim : Tendsto (fun n i ↦ hX.upperLevelPoint (c i) (u n)) atTop (𝓝 w) :=
    ((continuous_snd.tendsto _).comp hvlim).congr fun n ↦ funext (hv n).2
  -- The end `y` lies in the unstable manifold of its backward limit `b`. For the reversed flow,
  -- the `u n` lie in the stable manifold of `p` and converge to a point of that of `b`.
  obtain ⟨b, -, hb⟩ := hX.exists_tendsto_atBot y
  obtain ⟨k, x', z', s', n, hn, hx0', hxk', hxc', hxi', hz', -, -, hzlim'⟩ :=
    (h.neg hf).exists_subseq_tendsto_broken_of_tendsto_mem_stableSet hf.neg (b := b) (r := p)
      (by rw [← hX.unstableSet_eq_stableSet_neg hf]; exact Flow.mem_unstableSet.2 hb) hulim
      fun n ↦ by rw [← hX.unstableSet_eq_stableSet_neg hf]; exact hu n
  -- Read backwards, the chain of the reversed flow runs from `p` to `b`.
  set x : Fin (k + 1) → M := fun j ↦ x' j.rev
  set z : Fin k → M := fun j ↦ z' j.rev
  have hx0 : x 0 = p := by simp only [x, Fin.rev_zero, hxk']
  have hxk : x (Fin.last k) = b := by simp only [x, Fin.rev_last, hx0']
  have hxc (j : Fin (k + 1)) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0 :=
    mfderiv_neg_eq_zero_iff.1 (hxc' j.rev)
  have hxne (j : Fin k) : x j.castSucc ≠ x j.succ := fun he ↦ by
    simp only [x, Fin.rev_castSucc, Fin.rev_succ] at he
    exact (hxi' (Fin.castSucc_lt_succ (i := j.rev))).ne (congrArg _ he)
  have hz (j : Fin k) :
      z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ) := by
    have := hz' j.rev
    rw [← hX.unstableSet_eq_stableSet_neg hf, ← hX.stableSet_eq_unstableSet_neg hf] at this
    simp only [x, z, Fin.rev_castSucc, Fin.rev_succ]
    exact ⟨this.2, this.1⟩
  have hy : y ∈ hX.flow.unstableSet (x (Fin.last k)) := hxk ▸ Flow.mem_unstableSet.2 hb
  have hzlim (j : Fin k) :
      Tendsto (fun m ↦ hX.flow (-s' j.rev m) (u (n m))) atTop (𝓝 (z j)) := by
    simpa only [hX.neg_flow hf, Flow.reverse_apply] using hzlim' j.rev
  -- Along the subsequence the records converge to the record of this broken half-trajectory.
  obtain ⟨w₀, hw₀⟩ := hX.exists_forall_apply_eq_max_of_chain hreg hc hx0 hxc hz hy
  have hlim₀ := hX.tendsto_upperLevelPoint_of_tendsto_broken hreg hc hxne hz hy hw₀
    (fun m ↦ hu (n m)) (hulim.comp hn.tendsto_atTop) hzlim
  obtain rfl : w = w₀ := tendsto_nhds_unique (hwlim.comp hn.tendsto_atTop) hlim₀
  exact ⟨k, x, z, hx0, hxc, hxne, hz, hy, hw₀⟩

/-- Points of `W^u(p)` approximating a broken half-trajectory whose end `y` is not the last critical
point `x k` of its chain: the orbit of `y` runs from `x k` to its forward limit `r`, and the chain
prolonged by `r` is glued (`IsMorseSmale.exists_seq_tendsto_broken`). The points `v n` of the
glued trajectories near `y` tend to `y`, and the points of their orbits at the times `s j n` tend to
the components `z j`. -/
private theorem exists_seq_tendsto_broken_of_ne {p y : M} {k : ℕ} {x : Fin (k + 1) → M}
    {z : Fin k → M} (hx0 : x 0 = p) (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last k))) (hyx : y ≠ x (Fin.last k)) :
    ∃ (v : ℕ → M) (s : Fin k → ℕ → ℝ), (∀ n, v n ∈ hX.flow.unstableSet p) ∧
      Tendsto v atTop (𝓝 y) ∧ ∀ j, Tendsto (fun n ↦ hX.flow (s j n) (v n)) atTop (𝓝 (z j)) := by
  obtain ⟨r, hxr, hyr⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hy hyx
  obtain ⟨hxne', hz'⟩ := hX.chain_snoc hxne hz hxr hyr
  obtain ⟨u, s, hu, hlim⟩ := h.exists_seq_tendsto_broken hf hxne' hz'
  refine ⟨fun n ↦ hX.flow (s n (Fin.last k)) (u n),
    fun j n ↦ s n j.castSucc - s n (Fin.last k), fun n ↦ ?_, ?_, fun j ↦ ?_⟩
  · have hx0' : (Fin.snoc x r : Fin (k + 2) → M) 0 = p := by
      rw [← hx0, ← Fin.castSucc_zero]
      exact Fin.snoc_castSucc ..
    rw [Flow.apply_mem_unstableSet_iff, ← hx0']
    exact (hu n).1
  · simpa only [Fin.snoc_last] using hlim (Fin.last k)
  · have hj := hlim j.castSucc
    simp only [Fin.snoc_castSucc] at hj
    refine hj.congr fun n ↦ ?_
    rw [← Flow.map_add, sub_add_cancel]

/-- Points of `W^u(p)` approximating a broken half-trajectory with at least one component whose end
is the last critical point `x (k + 1)` of its chain: the chain is glued into trajectories from `p`
to `x (k + 1)` (`IsMorseSmale.exists_seq_tendsto_broken`), which are followed forward until they
come near `x (k + 1)`. -/
private theorem exists_seq_tendsto_broken_of_eq {p : M} {k : ℕ} {x : Fin (k + 2) → M}
    {z : Fin (k + 1) → M} (hx0 : x 0 = p) (hxne : ∀ j : Fin (k + 1), x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin (k + 1),
      z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ)) :
    ∃ (v : ℕ → M) (s : Fin (k + 1) → ℕ → ℝ), (∀ n, v n ∈ hX.flow.unstableSet p) ∧
      Tendsto v atTop (𝓝 (x (Fin.last (k + 1)))) ∧
      ∀ j, Tendsto (fun n ↦ hX.flow (s j n) (v n)) atTop (𝓝 (z j)) := by
  have := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨u, s, hu, hlim⟩ := h.exists_seq_tendsto_broken hf hxne hz
  obtain ⟨C, hC⟩ := (𝓝 (x (Fin.last (k + 1)))).exists_antitone_basis
  choose T hT using fun n ↦ ((Flow.mem_stableSet.1 (hu n).2).eventually (hC.mem n)).exists
  refine ⟨fun n ↦ hX.flow (T n) (u n), fun j n ↦ s n j - T n, fun n ↦ ?_,
    hC.tendsto hT, fun j ↦ (hlim j).congr fun n ↦ ?_⟩
  · rw [Flow.apply_mem_unstableSet_iff, ← hx0]
    exact (hu n).1
  · rw [← Flow.map_add, sub_add_cancel]

/-- **Broken half-trajectories are limits of unbroken ones.** Let `X` satisfy the Morse–Smale
condition, and record the half-trajectories from `p` on levels `c i < f p` containing no critical
point. Then every record of a broken half-trajectory from `p` is a limit of records of points of
`W^u(p)`. If the end `y` of the broken half-trajectory is not critical, its chain is prolonged by
the trajectory through `y` and glued
(`IsMorseSmale.exists_mem_unstableSet_inter_stableSet_forall_flow_mem`); the glued trajectories
pass near `y`. If `y` is the last critical point of the chain, the glued trajectories are followed
forward until they come near `y`. -/
theorem morseBrokenUnstableRecords_subset_closure {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p) :
    hX.morseBrokenUnstableRecords p c ⊆ closure (hX.morseUnstableRecords p c) := by
  rintro ⟨y, w⟩ ⟨k, x, z, hx0, -, hxne, hz, hy, hw⟩
  -- It suffices to find points `v n` of `W^u(p)` converging to `y` whose orbits pass, at the times
  -- `s j n`, through points converging to the components `z j`.
  suffices H : ∃ (v : ℕ → M) (s : Fin k → ℕ → ℝ), (∀ n, v n ∈ hX.flow.unstableSet p) ∧
      Tendsto v atTop (𝓝 y) ∧ ∀ j, Tendsto (fun n ↦ hX.flow (s j n) (v n)) atTop (𝓝 (z j)) by
    obtain ⟨v, s, hv, hvy, hvz⟩ := H
    exact mem_closure_of_tendsto
      (hvy.prodMk_nhds (hX.tendsto_upperLevelPoint_of_tendsto_broken hreg hc hxne hz hy hw hv hvy
        hvz)) (.of_forall fun n ↦ hX.mk_mem_morseUnstableRecords (hv n) c)
  by_cases hyx : y = x (Fin.last k)
  · obtain _ | k := k
    · -- Without a break, `y` is the critical point `p` itself.
      exact ⟨fun _ ↦ y, Fin.elim0, fun _ ↦ hx0 ▸ hy, tendsto_const_nhds, fun j ↦ j.elim0⟩
    · rw [hyx]
      exact h.exists_seq_tendsto_broken_of_eq hf hx0 hxne hz
  · exact h.exists_seq_tendsto_broken_of_ne hf hx0 hxne hz hy hyx

/-- **The compactified unstable manifold is the space of broken half-trajectories.** Let `X`
satisfy the Morse–Smale condition, and record the points of `W^u(p)` on countably many levels
`c i < f p` containing no critical point. Then the closure of these records in `M × (ι → M)` is
exactly the set of records of broken half-trajectories from `p`. -/
theorem closure_morseUnstableRecords [Countable ι] {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p) :
    closure (hX.morseUnstableRecords p c) = hX.morseBrokenUnstableRecords p c :=
  (h.closure_morseUnstableRecords_subset hf hreg hc).antisymm
    (h.morseBrokenUnstableRecords_subset_closure hf hreg hc)

/-- **The compactified unstable manifold is compact.** Under the hypotheses of
`IsMorseSmale.closure_morseUnstableRecords`, the records of broken half-trajectories from `p` form
a compact subset of `M × (ι → M)`. -/
theorem isCompact_morseBrokenUnstableRecords [Countable ι] {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p) :
    IsCompact (hX.morseBrokenUnstableRecords p c) := by
  rw [← h.closure_morseUnstableRecords hf hreg hc]
  exact isClosed_closure.isCompact

/-- **Evaluation at the end maps the compactified unstable manifold onto `closure W^u(p)`.** Under
the hypotheses of `IsMorseSmale.closure_morseUnstableRecords`, the ends of the broken
half-trajectories from `p` form the closure of the unstable manifold `W^u(p)`, the union of the
unstable manifolds of the critical points reached from `p` by chains of trajectories
(`IsMorseSmale.closure_unstableSet`). -/
theorem image_fst_morseBrokenUnstableRecords [Countable ι] {p : M} {c : ι → ℝ}
    (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hc : ∀ i, c i < f p) :
    Prod.fst '' hX.morseBrokenUnstableRecords p c = closure (hX.flow.unstableSet p) := by
  rw [← h.closure_morseUnstableRecords hf hreg hc,
    ← continuous_fst.isClosedMap.closure_image_eq_of_continuous continuous_fst,
    hX.image_fst_morseUnstableRecords]

/-- **The end of a broken half-trajectory and the index of its last critical point.** Under the
Morse–Smale condition, the end of a broken half-trajectory leaving `p`, recorded on levels below
`f p`, lies on the unstable manifold of a critical point `a` with `ind a ≤ ind p`, the last point
of its chain of critical points; if the half-trajectory is not unbroken, then `ind a < ind p`. -/
theorem exists_mem_unstableSet_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ}
    (hc : ∀ i, c i < f p) {u : M × (ι → M)} (hu : u ∈ hX.morseBrokenUnstableRecords p c) :
    ∃ a ∈ criticalPoints 𝓘(ℝ, E) f, u.1 ∈ hX.flow.unstableSet a ∧
      manifoldMorseIndex 𝓘(ℝ, E) f a ≤ manifoldMorseIndex 𝓘(ℝ, E) f p ∧
      (u ∉ hX.morseUnstableRecords p c →
        manifoldMorseIndex 𝓘(ℝ, E) f a < manifoldMorseIndex 𝓘(ℝ, E) f p) := by
  obtain ⟨y, w⟩ := u
  obtain ⟨k, x, z, hx0, hxc, hxne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hu
  have hk := h.add_manifoldMorseIndex_le_of_chain hf hx0 rfl hxne hz
  refine ⟨x (Fin.last k), mem_criticalPoints_iff_mfderiv_eq_zero.2 (hxc _), hy, by omega,
    fun hu' ↦ lt_of_not_ge fun hle ↦ hu' ?_⟩
  -- A chain without a step records an unbroken half-trajectory.
  obtain rfl : k = 0 := by omega
  exact hX.mem_morseUnstableRecords_of_chain_zero hc hx0 hy hrec

/-- **A half-trajectory broken once.** Under the Morse–Smale condition, let `u` record a broken
half-trajectory leaving `p` that is not unbroken, with end on the unstable manifold of `a`, where
`ind p ≤ ind a + 1`. Then it breaks once, at `a`: there is a point `z` of a trajectory from `p` to
`a`, and the recorded points above `f a` lie on the orbit of `z`, those below `f a` on the orbit of
the end. -/
theorem exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords {p a : M}
    {c : ι → ℝ} (hc : ∀ i, c i < f p) {u : M × (ι → M)}
    (hu : u ∈ hX.morseBrokenUnstableRecords p c) (hu' : u ∉ hX.morseUnstableRecords p c)
    (ha : u.1 ∈ hX.flow.unstableSet a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f a + 1) :
    f a < f p ∧ ∃ z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a, ∀ i,
      (f a < c i → f (u.2 i) = c i ∧ ∃ t, hX.flow t z = u.2 i) ∧
      (c i < f a → u.2 i = hX.upperLevelPoint (c i) u.1) := by
  obtain ⟨y, w⟩ := u
  obtain ⟨k, x, z, hx0, hxc, hxne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hu
  -- The chain ends at `a`, since the end lies on the unstable manifolds of both.
  have hxa : x (Fin.last k) = a := by
    by_contra hne
    exact (Flow.disjoint_unstableSet hne).notMem_of_mem_left hy ha
  have hk := h.add_manifoldMorseIndex_le_of_chain hf hx0 hxa hxne hz
  -- The chain has exactly one step, since a chain without a step is unbroken.
  obtain rfl : k = 1 := by
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · obtain rfl : k = 0 := by omega
      exact absurd (hX.mem_morseUnstableRecords_of_chain_zero hc hx0 hy hrec) hu'
    · omega
  have hz0 : z 0 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a := by
    rw [← hx0, ← hxa]
    exact hz 0
  have hpa : p ≠ a := by
    rw [← hx0, ← hxa]
    exact hxne 0
  -- Along the trajectory `f` lies strictly between `f a` and `f p`, and below `f a` along the
  -- orbit of the end.
  have hzv (t : ℝ) : f (hX.flow t (z 0)) ∈ Ioo (f a) (f p) :=
    hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa
      (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t hz0)
  have hyv (t : ℝ) : f (hX.flow t y) ≤ f a := hxa ▸ hX.apply_flow_le_of_chain hz hy _ t
  have hya : f y ≤ f a := by simpa only [Flow.map_zero_apply] using hyv 0
  refine ⟨(hzv 0).1.trans (hzv 0).2, z 0, hz0, fun i ↦ ⟨fun hci ↦ ?_, fun hci ↦ ?_⟩⟩
  · have hwi : f (w i) = c i := (hrec i).1.trans (max_eq_right (hya.trans hci.le))
    rcases (hrec i).2 with ⟨j, t, ht⟩ | ⟨t, ht⟩
    · obtain rfl := Subsingleton.elim j 0
      exact ⟨hwi, t, ht⟩
    · have := hyv t
      rw [ht, hwi] at this
      exact absurd hci this.not_gt
  · rcases (hrec i).2 with ⟨j, t, ht⟩ | ⟨t, ht⟩
    · obtain rfl := Subsingleton.elim j 0
      have := (hzv t).1
      rw [ht, (hrec i).1] at this
      exact absurd (max_le hya hci.le) this.not_ge
    · exact (hX.upperLevelPoint_eq_of_apply_eq_max ha hci ht (hrec i).1).symm

/-- **Half-trajectories broken once are determined by their end and one point above the break.**
Under the Morse–Smale condition, let `u` and `u'` record broken half-trajectories leaving `p` that
are not unbroken, with the same end, on the unstable manifold of a critical point `a` with
`ind p ≤ ind a + 1` whose value is no level. If they have the same point on one level above
`f a`, they are equal. -/
theorem eq_of_apply_eq_of_notMem_morseUnstableRecords {p a : M} {c : ι → ℝ} (hc : ∀ i, c i < f p)
    (hca : ∀ i, c i ≠ f a)
    {u u' : M × (ι → M)} (hu : u ∈ hX.morseBrokenUnstableRecords p c)
    (hu' : u' ∈ hX.morseBrokenUnstableRecords p c) (hnu : u ∉ hX.morseUnstableRecords p c)
    (hnu' : u' ∉ hX.morseUnstableRecords p c) (ha : u.1 ∈ hX.flow.unstableSet a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f a + 1)
    (h₁ : u.1 = u'.1) {j : ι} (hj : f a < c j) (h₂ : u.2 j = u'.2 j) : u = u' := by
  obtain ⟨-, z, hz, hzi⟩ :=
    h.exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords hf hc hu hnu ha hind
  obtain ⟨-, z', -, hzi'⟩ := h.exists_mem_unstableSet_inter_stableSet_of_notMem_morseUnstableRecords
    hf hc hu' hnu' (h₁ ▸ ha) hind
  -- The trajectory through `z'` is the one through `z`, as they meet on the level `c j`.
  obtain ⟨-, t, ht⟩ := (hzi j).1 hj
  obtain ⟨-, t', ht'⟩ := (hzi' j).1 hj
  have hz' : z' = hX.flow (t - t') z := by
    rw [sub_eq_neg_add, Flow.map_add, ht, h₂, ← ht', Flow.map_neg_apply_map]
  refine Prod.ext h₁ (funext fun i ↦ ?_)
  rcases (hca i).lt_or_gt with hi | hi
  · rw [(hzi i).2 hi, (hzi' i).2 hi, h₁]
  · -- Both points lie on the trajectory through `z` on the level `c i`, which it crosses once.
    obtain ⟨hv, s, hs⟩ := (hzi i).1 hi
    obtain ⟨hv', s', hs'⟩ := (hzi' i).1 hi
    rw [hz', ← Flow.map_add] at hs'
    obtain rfl := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hz hi (hc i)).unique
      (hs ▸ hv) (hs' ▸ hv')
    exact hs.symm.trans hs'
/-! ### Broken half-trajectories of `X` and of `-X` with a common end -/

/-- The end of a broken half-trajectory of `X` leaving `p` lies in the unstable manifold of a
critical point `a` of index at most that of `p`; if the index of `a` is that of `p`, the
half-trajectory has no break, `a = p`, and every recorded point lies on the orbit of the end. -/
theorem exists_of_mem_morseBrokenUnstableRecords {p : M} {c : ι → ℝ} {yw : M × (ι → M)}
    (hyw : yw ∈ hX.morseBrokenUnstableRecords p c) :
    ∃ a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 ∧ yw.1 ∈ hX.flow.unstableSet a ∧
      manifoldMorseIndex 𝓘(ℝ, E) f a ≤ manifoldMorseIndex 𝓘(ℝ, E) f p ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f a →
        a = p ∧ ∀ i, ∃ t, hX.flow t yw.1 = yw.2 i) := by
  obtain ⟨k, x, z, rfl, hcrit, hne, hz, hy, hrec⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  have hanti := h.strictAnti_manifoldMorseIndex_of_chain hf hne hz
  refine ⟨x (Fin.last k), hcrit _, hy, hanti.antitone (Fin.zero_le _), fun hle ↦ ?_⟩
  -- Every break lowers the index, so a chain ending at the index of its start has no break.
  obtain rfl : k = 0 := by
    by_contra hk
    exact (hanti (Fin.lt_def.2 (by simpa using Nat.pos_of_ne_zero hk))).not_ge hle
  exact ⟨rfl, fun i ↦ ((hrec i).2.resolve_left fun ⟨j, _⟩ ↦ j.elim0)⟩

/-- The end of a broken half-trajectory of `-X` leaving `r` lies in the stable manifold for `X` of
a critical point `b` of index at least that of `r`; if the index of `b` is that of `r`, the
half-trajectory has no break, `b = r`, and every recorded point lies on the orbit of the end for
`-X`. -/
private theorem exists_of_mem_morseBrokenUnstableRecords_neg {r : M} {c : ι → ℝ} {yw : M × (ι → M)}
    (hyw : yw ∈ (hX.neg hf).morseBrokenUnstableRecords r c) :
    ∃ b, yw.1 ∈ hX.flow.stableSet b ∧
      manifoldMorseIndex 𝓘(ℝ, E) f r ≤ manifoldMorseIndex 𝓘(ℝ, E) f b ∧
      (manifoldMorseIndex 𝓘(ℝ, E) f b ≤ manifoldMorseIndex 𝓘(ℝ, E) f r →
        b = r ∧ ∀ i, ∃ t, (hX.neg hf).flow t yw.1 = yw.2 i) := by
  obtain ⟨k, x, z, rfl, -, hne, hz, hy, hrec⟩ := (hX.neg hf).mem_morseBrokenUnstableRecords.1 hyw
  -- Read backwards, each component of the chain of `-X` is a trajectory of `X`, along which the
  -- index drops, so the index rises along the chain.
  have hmono : StrictMono fun j ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x j) := by
    refine Fin.strictMono_iff_lt_succ.2 fun j ↦ h.manifoldMorseIndex_lt hf (hne j).symm ⟨z j, ?_⟩
    rw [hX.unstableSet_eq_stableSet_neg hf, hX.stableSet_eq_unstableSet_neg hf]
    exact (hz j).symm
  refine ⟨x (Fin.last k), by rwa [hX.stableSet_eq_unstableSet_neg hf],
    hmono.monotone (Fin.zero_le _), fun hle ↦ ?_⟩
  obtain rfl : k = 0 := by
    by_contra hk
    exact (hmono (Fin.lt_def.2 (by simpa using Nat.pos_of_ne_zero hk))).not_ge hle
  exact ⟨rfl, fun i ↦ ((hrec i).2.resolve_left fun ⟨j, _⟩ ↦ j.elim0)⟩

/-- **The index drops from `p` to `r` through a common end.** Under the Morse–Smale condition, if
a broken half-trajectory of `X` leaving `p` and a broken half-trajectory of `-X` leaving `r` end at
the same point, then the Morse index of `r` is at most that of `p`: together they form a broken
trajectory of `X` from `p` to `r`. -/
theorem manifoldMorseIndex_le_of_mem_morseBrokenUnstableRecords_neg
    {p r y : M} {c : ι → ℝ} {ι' : Type*} {c' : ι' → ℝ} {w : ι → M} {w' : ι' → M}
    (hu : (y, w) ∈ hX.morseBrokenUnstableRecords p c)
    (hv : (y, w') ∈ (hX.neg hf).morseBrokenUnstableRecords r c') :
    manifoldMorseIndex 𝓘(ℝ, E) f r ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := by
  obtain ⟨a, -, ha, hap, -⟩ := h.exists_of_mem_morseBrokenUnstableRecords hf hu
  obtain ⟨b, hb, hrb, -⟩ := h.exists_of_mem_morseBrokenUnstableRecords_neg hf hv
  rcases eq_or_ne a b with rfl | hab
  · exact hrb.trans hap
  · exact hrb.trans ((h.manifoldMorseIndex_lt hf hab ⟨y, ha, hb⟩).le.trans hap)

/-- **Through a common end, the index can only stay constant along constant half-trajectories.**
Under the Morse–Smale condition, if a broken half-trajectory of `X` leaving `p` and a broken
half-trajectory of `-X` leaving `r` end at the same point `y`, and the index of `p` is at most that
of `r`, then `r = p`, `y = p`, and both half-trajectories are constant at `p`. -/
theorem eq_of_mem_morseBrokenUnstableRecords_neg_of_le
    {p r y : M} {c : ι → ℝ} {ι' : Type*} {c' : ι' → ℝ} {w : ι → M} {w' : ι' → M}
    (hu : (y, w) ∈ hX.morseBrokenUnstableRecords p c)
    (hv : (y, w') ∈ (hX.neg hf).morseBrokenUnstableRecords r c')
    (hle : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f r) :
    r = p ∧ y = p ∧ w = (fun _ ↦ p) ∧ w' = fun _ ↦ p := by
  obtain ⟨a, hacrit, ha, hap, hpa⟩ := h.exists_of_mem_morseBrokenUnstableRecords hf hu
  obtain ⟨b, hb, hrb, hbr⟩ := h.exists_of_mem_morseBrokenUnstableRecords_neg hf hv
  -- The two ends meet at one critical point: otherwise the index would drop between them.
  obtain rfl : a = b := by
    by_contra hab
    have := h.manifoldMorseIndex_lt hf hab ⟨y, ha, hb⟩
    omega
  obtain ⟨rfl, hw⟩ := hpa (hle.trans hrb)
  obtain ⟨rfl, hw'⟩ := hbr (hap.trans hle)
  obtain rfl : y = a := hX.eq_of_mem_unstableSet_inter_stableSet ⟨ha, hb⟩
  refine ⟨rfl, rfl, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · obtain ⟨t, ht⟩ := hw i
    exact ht.symm.trans (hX.flow_apply_of_mfderiv_eq_zero hacrit t)
  · obtain ⟨t, ht⟩ := hw' i
    exact ht.symm.trans
      ((hX.neg hf).flow_apply_of_mfderiv_eq_zero (mfderiv_neg_eq_zero_iff.2 hacrit) t)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
