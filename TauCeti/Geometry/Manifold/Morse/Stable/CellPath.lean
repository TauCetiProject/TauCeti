/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Compactification
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelPath

/-!
# The Moore paths of the Latour cells

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` an adapted pseudo-gradient,
`x` a critical point and `c` a family of levels of `f`. A point `(y, w)` of the Latour cell `Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) records a broken half-trajectory leaving `x`
and ending at `y`, by its points `w i` on the levels `max (f y) (c i)`. Parametrized by the values
of `f`, such a half-trajectory is a Moore path from `x` to `y` of length `f x - f y`. This file
constructs it and shows that it depends continuously on the point of the cell
(`TauCeti.IsAdaptedPseudoGradient.morseLatourPath`), for a Morse–Smale pseudo-gradient and
countably many levels, dense between the critical values and containing none of them.

The point of the half-trajectory on a level `a` between `f y` and `f x`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourLevelPoint`) is read off a broken trajectory
prolonging it: following the orbit of `y` forward to its limit, a critical point `r`, extends the
half-trajectory to a broken trajectory from `x` to `r`, recorded on the levels between `f r` and
`f x` (`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`). Any broken trajectory from `x` through
`y` and the recorded points `w i` gives the same points on the levels between `f y` and `f x`,
since these recorded levels are dense there
(`TauCeti.IsAdaptedPseudoGradient.morseLatourLevelPoint_eq`).

The continuity of these points in the cell and the level together
(`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseLatourLevelPoint`) comes from that of the
points of broken trajectories (`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseLevelPoint`) and
from the compactness of the spaces of broken trajectories. Along an ultrafilter converging to a
point `(y, w)` of the cell, the end `r` of the chosen prolongations is eventually constant, as
there are finitely many critical points, and the prolongations converge to a record of a broken
trajectory from `x` to `r`, since the Morse–Smale condition makes the records of broken
trajectories a closed set
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseTrajectoryRecords`). That limit
passes through `y` and the points `w i`, so it prolongs `(y, w)`, and its points are
the limits of the points of the prolongations.

A broken trajectory from `x` to `q` followed by a broken half-trajectory leaving `q` is a broken
half-trajectory leaving `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`), and its Moore
path is the concatenation of the two Moore paths
(`TauCeti.IsAdaptedPseudoGradient.morseLatourPath_morseLatourCellComp`). This is the equivariance
of the evaluation of the cells along the composition maps under which a cell chain system gives
solutions of the cocycle equation of the Barraud–Cornea cocycle
(`TauCeti.CellChainSystem.linearCombination_evaluatedChain`).

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLatourLevelPoint`: the point on a level of the broken half-trajectory recorded by a point
  of a Latour cell.
* `morseLatourPath`: the Moore path of a point of a Latour cell, from its critical point to its end.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLatourLevelPoint_eq`: the points of a half-trajectory are those of any recorded broken
  trajectory passing through its end and its recorded points.
* `exists_morseLatourLevelPoint_eq`: such a broken trajectory exists.
* `morseLatourLevelPoint_apply_snd`, `morseLatourLevelPoint_of_le_apply`,
  `morseLatourLevelPoint_of_apply_le`: on a recorded level the point is the recorded point, below
  the level of the end it is the end, and above the level of the start it is the start.
* `morseLatourLevelPoint_mem_unstableSet`: if the end lies in the unstable manifold of the start, so
  do all the points of the half-trajectory.
* `continuousOn_morseLatourLevelPoint`: the point depends continuously on the point of the cell and
  the level.
* `morseLatourLevelPoint_morseLatourCellComp_of_le`,
  `morseLatourLevelPoint_morseLatourCellComp_of_ge`: the points of a composite are those of the
  broken trajectory above the level of the breaking point, and those of the half-trajectory below.
* `source_morseLatourPath`, `target_morseLatourPath`: the Moore path of a point of a Latour cell
  runs from the critical point to the end.
* `apply_morseLatourPath_mem_Icc`: along that path, `f` stays between its values at the ends.
* `morseLatourPath_morseLatourCellComp`: the Moore path of a composite is the concatenation of the
  Moore paths.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, §2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the evaluation of the
  Latour cells into the based path space in the proof of the fibration theorem).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### Prolongations of broken half-trajectories -/

section Prolongation

variable {c : ι → ℝ} {x : M}

/-- `W` records a broken trajectory from `x` to `r`, on the levels of `c` strictly between `f r`
and `f x`, passing through the end `yw.1` and the recorded points `yw.2 i` of a broken
half-trajectory leaving `x`. -/
private def IsProlongation (c : ι → ℝ) (x : M) (yw : M × (c ⁻¹' Iio (f x) → M)) (r : M)
    (W : c ⁻¹' Ioo (f r) (f x) → M) : Prop :=
  W ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ∧
    hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (f yw.1) = yw.1 ∧
    ∀ i, hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (f (yw.2 i)) = yw.2 i

variable {hX}

/-- **A broken half-trajectory extends to a broken trajectory.** Following the orbit of the end `y`
of a broken half-trajectory forward to its limit `r` gives a broken trajectory ending at `r`
through all the points of the half-trajectory. If `y` is itself a critical point, it is the last
point of the chain, and the chain is already a broken trajectory. -/
private theorem exists_chain_of_mem_unstableSet {k : ℕ} {xs : Fin (k + 1) → M} {z : Fin k → M}
    {y : M} (hxc : ∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (xs j) = 0)
    (hxne : ∀ j : Fin k, xs j.castSucc ≠ xs j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (xs j.castSucc) ∩ hX.flow.stableSet (xs j.succ))
    (hy : y ∈ hX.flow.unstableSet (xs (Fin.last k))) :
    ∃ (k' : ℕ) (x' : Fin (k' + 1) → M) (z' : Fin k' → M), x' 0 = xs 0 ∧
      (∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x' j) = 0) ∧ (∀ j : Fin k', x' j.castSucc ≠ x' j.succ) ∧
      (∀ j : Fin k', z' j ∈ hX.flow.unstableSet (x' j.castSucc) ∩ hX.flow.stableSet (x' j.succ)) ∧
      ∀ m, ((∃ j t, hX.flow t (z j) = m) ∨ ∃ t, hX.flow t y = m) →
        (∃ l, x' l = m) ∨ ∃ j t, hX.flow t (z' j) = m := by
  by_cases hyc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
  · -- The end is the last critical point of the chain.
    have hyx := hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero hyc hy
    refine ⟨k, xs, z, rfl, hxc, hxne, hz, fun m hm ↦ ?_⟩
    rcases hm with hm | ⟨t, rfl⟩
    · exact Or.inr hm
    · exact Or.inl ⟨Fin.last k, by rw [hX.flow_apply_of_mfderiv_eq_zero hyc, hyx]⟩
  -- Otherwise the orbit of `y` is a trajectory from the last point of the chain to its limit.
  obtain ⟨r, hrc, hyr⟩ := hX.exists_mem_stableSet y
  have hne : xs (Fin.last k) ≠ r := by
    rintro rfl
    exact hyc (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hy, hyr⟩ ▸ hxc _)
  obtain ⟨hxne', hz'⟩ := hX.chain_snoc hxne hz hne ⟨hy, hyr⟩
  refine ⟨k + 1, (Fin.snoc xs r : Fin (k + 2) → M), (Fin.snoc z y : Fin (k + 1) → M),
    by rw [← Fin.castSucc_zero, Fin.snoc_castSucc], fun j ↦ ?_, hxne', hz', fun m hm ↦ ?_⟩
  · induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hrc
    | cast j => rw [Fin.snoc_castSucc]; exact hxc j
  · rcases hm with ⟨j, t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inr ⟨j.castSucc, t, by rw [Fin.snoc_castSucc]⟩
    · exact Or.inr ⟨Fin.last k, t, by rw [Fin.snoc_last]⟩

variable (hf : IsMorse 𝓘(ℝ, E) f)
  (hdense : ∀ r : criticalPoints 𝓘(ℝ, E) f, Ioo (f r) (f x) ⊆ closure (range c))
include hf hdense

/-- **Every point of a Latour cell has a prolongation**, a recorded broken trajectory through its
end and its recorded points. -/
private theorem exists_isProlongation (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), c i ≠ f q)
    {yw : M × (c ⁻¹' Iio (f x) → M)} (hyw : yw ∈ hX.morseLatourCell c x) :
    ∃ (r : M) (W : c ⁻¹' Ioo (f r) (f x) → M), hX.IsProlongation c x yw r W := by
  obtain ⟨k, xs, z, hx0, hxc, hxne, hz, hy, hrec⟩ :=
    hX.mem_morseBrokenUnstableRecords.1 (mem_morseLatourCell.1 hyw)
  obtain ⟨k', x', z', hx0', hxc', hxne', hz', hon⟩ := exists_chain_of_mem_unstableSet hxc hxne hz hy
  rw [hx0] at hx0'
  set r := x' (Fin.last k')
  have hrc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0 := hxc' _
  -- Record the broken trajectory as a half-trajectory ending at its last point `r`.
  obtain ⟨W, hW⟩ := hX.exists_forall_apply_eq_max_of_chain
    (c := (c ⁻¹' Ioo (f r) (f x)).domRestrict c) (mfderiv_ne_zero_of_apply_eq fun i ↦ hc i.val)
    (fun i ↦ i.property.2) hx0' hxc' hz' (hX.mem_unstableSet_inter_stableSet_self hrc).1
  have hWrec : ∀ i, f (W i) = (c ⁻¹' Ioo (f r) (f x)).domRestrict c i ∧
      ∃ j t, hX.flow t (z' j) = W i := fun i ↦ by
    obtain ⟨hWi, hWz | ⟨t, ht⟩⟩ := hW i
    · exact ⟨hWi.trans (max_eq_right i.property.1.le), hWz⟩
    · rw [← ht, hX.flow_apply_of_mfderiv_eq_zero hrc] at hWi
      exact absurd hWi (ne_of_lt (lt_max_of_lt_right i.property.1))
  have hdR := subset_closure_range_domRestrict_preimage isOpen_Ioo
    (hdense ⟨r, mem_criticalPoints_iff_mfderiv_eq_zero.2 hrc⟩)
  refine ⟨r, W, hX.mem_morseBrokenTrajectoryRecords.2 ⟨k', x', z', hx0', rfl, hxc', hxne', hz',
    hWrec⟩, ?_, fun i ↦ ?_⟩
  · exact hX.morseLevelPoint_eq hf hdR hx0' rfl hxc' hxne' hz' hWrec
      (hon _ (Or.inr ⟨0, Flow.map_zero_apply _ _⟩))
  · exact hX.morseLevelPoint_eq hf hdR hx0' rfl hxc' hxne' hz' hWrec (hon _ (hrec i).2)

omit hf hdense in
/-- The end of a prolongation lies below the end of the half-trajectory. -/
private theorem IsProlongation.apply_le {yw : M × (c ⁻¹' Iio (f x) → M)} {r : M}
    {W : c ⁻¹' Ioo (f r) (f x) → M} (h : hX.IsProlongation c x yw r W) : f r ≤ f yw.1 := by
  by_contra! hlt
  have hy := h.2.1
  rw [hX.morseLevelPoint_of_le_apply h.1 hlt.le] at hy
  rw [← hy] at hlt
  exact lt_irrefl _ hlt

/-- **Two prolongations of a point of a Latour cell agree between its end and its start**: their
points agree on the recorded levels, which are dense there. -/
private theorem IsProlongation.eq {yw : M × (c ⁻¹' Iio (f x) → M)}
    (hyw : yw ∈ hX.morseLatourCell c x) {r r' : M} {W : c ⁻¹' Ioo (f r) (f x) → M}
    {W' : c ⁻¹' Ioo (f r') (f x) → M} (h : hX.IsProlongation c x yw r W)
    (h' : hX.IsProlongation c x yw r' W') (a : ℝ) :
    hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (max (f yw.1) a) =
      hX.morseLevelPoint x r' ((c ⁻¹' Ioo (f r') (f x)).domRestrict c) W' (max (f yw.1) a) := by
  by_cases hxa : f x ≤ max (f yw.1) a
  · rw [morseLevelPoint_of_apply_le hxa, morseLevelPoint_of_apply_le hxa]
  have hyx : f yw.1 < f x := (le_max_left _ _).trans_lt (not_le.1 hxa)
  have hdr := hdense ⟨r, hX.mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords h.1⟩
  -- The recorded levels between `f y` and `f x` are dense there.
  have hs : Ioo (f yw.1) (f x) ⊆ closure (range fun i ↦ f (yw.2 i)) := fun b hb ↦ by
    refine closure_mono ?_ (isOpen_Ioo.inter_closure ⟨hb, hdr (Ioo_subset_Ioo_left h.apply_le hb)⟩)
    rintro _ ⟨hi, i, rfl⟩
    refine ⟨⟨i, hi.2⟩, ?_⟩
    dsimp only
    rw [hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 hyw)]
    exact max_eq_right hi.1.le
  refine hX.morseLevelPoint_eqOn_Icc hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdr)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo
      (hdense ⟨r', hX.mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords h'.1⟩)) h.1 h'.1 hyx
    hs ?_
    ⟨le_max_left _ _, (not_le.1 hxa).le⟩
  rintro _ ⟨i, rfl⟩
  rw [h.2.2 i, h'.2.2 i]

end Prolongation

/-! ### Points on the levels of a broken half-trajectory -/

section LevelPoint

variable {c : ι → ℝ} {x : M}

open Classical in
/-- **The point on the level `a` of the broken half-trajectory recorded by a point `yw` of a
Latour cell.** It is the point on the level `max (f yw.1) a` of a recorded broken trajectory through
the end and the recorded points of the half-trajectory, which agree there
(`TauCeti.IsAdaptedPseudoGradient.morseLatourLevelPoint_eq`): the start `x` above the level of `x`,
and the end `yw.1` below the level of the end. For pairs `yw` that are not points of the cell it is
not meaningful. -/
noncomputable def morseLatourLevelPoint (c : ι → ℝ) (x : M) (yw : M × (c ⁻¹' Iio (f x) → M))
    (a : ℝ) : M :=
  if h : ∃ (r : M) (W : c ⁻¹' Ioo (f r) (f x) → M), hX.IsProlongation c x yw r W then
    hX.morseLevelPoint x h.choose ((c ⁻¹' Ioo (f h.choose) (f x)).domRestrict c)
      h.choose_spec.choose (max (f yw.1) a)
  else yw.1

variable {hX}

/-- The point on a level below the end is the point on the level of the end. -/
theorem morseLatourLevelPoint_max (yw : M × (c ⁻¹' Iio (f x) → M)) (a : ℝ) :
    hX.morseLatourLevelPoint c x yw (max (f yw.1) a) = hX.morseLatourLevelPoint c x yw a := by
  unfold morseLatourLevelPoint
  split_ifs
  · rw [← max_assoc, max_self]
  · rfl

private theorem morseLatourLevelPoint_of_le_apply_fst (yw : M × (c ⁻¹' Iio (f x) → M)) {a : ℝ}
    (ha : a ≤ f yw.1) :
    hX.morseLatourLevelPoint c x yw a = hX.morseLatourLevelPoint c x yw (f yw.1) := by
  rw [← morseLatourLevelPoint_max, max_eq_left ha, ← morseLatourLevelPoint_max, max_self]

variable (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), c i ≠ f q)
  (hdense : ∀ r : criticalPoints 𝓘(ℝ, E) f, Ioo (f r) (f x) ⊆ closure (range c))
  {yw : M × (c ⁻¹' Iio (f x) → M)} (hyw : yw ∈ hX.morseLatourCell c x)
include hf hdense hyw

/-- **The points of a broken half-trajectory are those of a broken trajectory prolonging it.** Let
`W` record a broken trajectory from `x` to `r`, on the levels of `c` between `f r` and `f x`, whose
points on the levels of the end `yw.1` and of the recorded points `yw.2 i` of a point `yw` of the
Latour cell of `x` are these points. Then the point of `yw` on the level `a` is the point of `W` on
the level `max (f yw.1) a`. -/
theorem morseLatourLevelPoint_eq {r : M} {W : c ⁻¹' Ioo (f r) (f x) → M}
    (hW : W ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c))
    (hWy : hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (f yw.1) = yw.1)
    (hWw : ∀ i, hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (f (yw.2 i)) =
      yw.2 i) (a : ℝ) :
    hX.morseLatourLevelPoint c x yw a =
      hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (max (f yw.1) a) := by
  have h : ∃ (r : M) (W : c ⁻¹' Ioo (f r) (f x) → M), hX.IsProlongation c x yw r W :=
    ⟨r, W, hW, hWy, hWw⟩
  simp only [morseLatourLevelPoint, h, ↓reduceDIte]
  exact IsProlongation.eq hf hdense hyw h.choose_spec.choose_spec ⟨hW, hWy, hWw⟩ a

include hc in
/-- **Every point of a Latour cell is prolonged by a recorded broken trajectory**, to which
`TauCeti.IsAdaptedPseudoGradient.morseLatourLevelPoint_eq` applies: following the orbit of the end
forward to its limit `r`. -/
theorem exists_morseLatourLevelPoint_eq :
    ∃ (r : M) (W : c ⁻¹' Ioo (f r) (f x) → M),
      W ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ∧
      ∀ a, hX.morseLatourLevelPoint c x yw a =
        hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W (max (f yw.1) a) := by
  obtain ⟨r, W, hW, hWy, hWw⟩ := exists_isProlongation hf hdense hc hyw
  exact ⟨r, W, hW, morseLatourLevelPoint_eq hf hdense hyw hW hWy hWw⟩

include hc in
/-- **The end of a broken half-trajectory is its point on the level of the end, and below.** -/
theorem morseLatourLevelPoint_of_le_apply {a : ℝ} (ha : a ≤ f yw.1) :
    hX.morseLatourLevelPoint c x yw a = yw.1 := by
  obtain ⟨r, W, hW, hWy, hWw⟩ := exists_isProlongation hf hdense hc hyw
  rw [morseLatourLevelPoint_eq hf hdense hyw hW hWy hWw, max_eq_left ha, hWy]

include hc in
/-- **The start of a broken half-trajectory is its point on the level of the start, and above.** -/
theorem morseLatourLevelPoint_of_apply_le {a : ℝ} (ha : f x ≤ a) :
    hX.morseLatourLevelPoint c x yw a = x := by
  obtain ⟨r, W, hW, hWy, hWw⟩ := exists_isProlongation hf hdense hc hyw
  rw [morseLatourLevelPoint_eq hf hdense hyw hW hWy hWw,
    morseLevelPoint_of_apply_le (ha.trans (le_max_right _ _))]

include hc in
/-- **On the level of a recorded point, the point of a broken half-trajectory is the recorded
point.** -/
theorem morseLatourLevelPoint_apply_snd (i : c ⁻¹' Iio (f x)) :
    hX.morseLatourLevelPoint c x yw (f (yw.2 i)) = yw.2 i := by
  obtain ⟨r, W, hW, hWy, hWw⟩ := exists_isProlongation hf hdense hc hyw
  have hle : f yw.1 ≤ f (yw.2 i) := by
    rw [hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 hyw)]
    exact le_max_left _ _
  rw [morseLatourLevelPoint_eq hf hdense hyw hW hWy hWw, max_eq_right hle, hWw]

include hc in
/-- **An unbroken half-trajectory stays in the unstable manifold.** If the end of a broken
half-trajectory leaving `x` lies in `W^u(x)`, no trajectory breaks off, and all the points of the
half-trajectory lie in `W^u(x)`. -/
theorem morseLatourLevelPoint_mem_unstableSet (hy : yw.1 ∈ hX.flow.unstableSet x) (a : ℝ) :
    hX.morseLatourLevelPoint c x yw a ∈ hX.flow.unstableSet x := by
  have hx := hX.mfderiv_eq_zero_of_mem_unstableSet hy
  have hxu : x ∈ hX.flow.unstableSet x := (hX.mem_unstableSet_inter_stableSet_self hx).1
  rcases eq_or_ne yw.1 x with hyx | hyx
  · rcases le_total a (f x) with ha | ha
    · rwa [morseLatourLevelPoint_of_le_apply hf hc hdense hyw (ha.trans_eq (by rw [hyx]))]
    · rwa [morseLatourLevelPoint_of_apply_le hf hc hdense hyw ha]
  -- The orbit of the end runs from `x` to a critical point `r`; record it on the levels of `c`.
  obtain ⟨r, hxr, hyr⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hy hyx
  have hr := hX.mfderiv_eq_zero_of_mem_stableSet hyr.2
  have hyI := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxr hyr
  have hdr := subset_closure_range_domRestrict_preimage isOpen_Ioo
    (hdense ⟨r, mem_criticalPoints_iff_mfderiv_eq_zero.2 hr⟩)
  have hlevel {b : ℝ} (hb : b ∈ Ioo (f r) (f x)) :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hyr hb.1 hb.2).exists
  choose t ht using fun i : c ⁻¹' Ioo (f r) (f x) ↦ hlevel i.property
  have hW : ∀ i, f (hX.flow (t i) yw.1) = (c ⁻¹' Ioo (f r) (f x)).domRestrict c i ∧
      ∃ s, hX.flow s yw.1 = hX.flow (t i) yw.1 := fun i ↦ ⟨ht i, t i, rfl⟩
  have hWm := hX.mem_morseTrajectoryRecords.2 ⟨yw.1, hyr, hW⟩
  rw [morseLatourLevelPoint_eq hf hdense hyw
    (hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords hx hr hxr _ hWm)
    (hX.morseLevelPoint_eq_of_orbit hf hdr hx hr hxr hyr hW
      (.inr (.inr ⟨0, Flow.map_zero_apply _ _⟩))) fun i ↦ ?_]
  · rcases le_or_gt (f x) (max (f yw.1) a) with hb | hb
    · rwa [morseLevelPoint_of_apply_le hb]
    · exact (hX.morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf hdr hx hr hxr hWm
        ⟨lt_max_of_lt_left hyI.1, hb⟩).1
  · -- The recorded points of the half-trajectory lie on the orbit of its end.
    obtain ⟨s, hs⟩ := hlevel (b := max (f yw.1) (c i)) ⟨lt_max_of_lt_left hyI.1,
      max_lt hyI.2 i.property⟩
    exact hX.morseLevelPoint_eq_of_orbit hf hdr hx hr hxr hyr hW (.inr (.inr
      (hX.exists_flow_eq_snd_apply_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 hyw)
        hs.ge)))

omit hyw in
/-- **Limits of prolongations are prolongations.** Let points `q n` of the product of the Latour
cell of `x` with `ℝ` converge to `q₀`, and let records `W n` of broken trajectories from `x` to one
critical point `r`, prolonging the `(q n).1`, converge to a record `W` of a broken trajectory. Then
`W` prolongs `q₀.1`, and the points of the `(q n).1` on the levels `(q n).2` converge to the point
of `q₀.1` on the level `q₀.2`. -/
private theorem tendsto_morseLatourLevelPoint_of_isProlongation {α : Type*} {l : Filter α}
    [l.NeBot] {q : α → (M × (c ⁻¹' Iio (f x) → M)) × ℝ} {q₀ : (M × (c ⁻¹' Iio (f x) → M)) × ℝ}
    (hq : Tendsto q l (𝓝 q₀)) (hq₀ : q₀.1 ∈ hX.morseLatourCell c x)
    (hS : ∀ᶠ n in l, (q n).1 ∈ hX.morseLatourCell c x) {r : criticalPoints 𝓘(ℝ, E) f}
    {Wn : α → c ⁻¹' Ioo (f r) (f x) → M} {W : c ⁻¹' Ioo (f r) (f x) → M}
    (hWt : Tendsto Wn l (𝓝 W)) (hWn : ∀ᶠ n in l, hX.IsProlongation c x (q n).1 r (Wn n))
    (hW : W ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c)) :
    Tendsto (fun n ↦ hX.morseLatourLevelPoint c x (q n).1 (q n).2) l
      (𝓝 (hX.morseLatourLevelPoint c x q₀.1 q₀.2)) := by
  have hcont := hX.continuousOn_morseLevelPoint hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense r))
  -- The points of the prolongations converge to those of `W`.
  have key : ∀ {b : α → ℝ} {b₀ : ℝ}, Tendsto b l (𝓝 b₀) →
      Tendsto (fun n ↦ hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) (Wn n) (b n))
        l (𝓝 (hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) W b₀)) :=
    fun hb ↦ (hcont (W, _) ⟨hW, mem_univ _⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hWt.prodMk_nhds hb, hWn.mono fun n hn ↦ ⟨hn.1, mem_univ _⟩⟩)
  have hfc : Continuous f := hX.mdifferentiable.continuous
  have hy : Tendsto (fun n ↦ (q n).1.1) l (𝓝 q₀.1.1) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hq
  -- `W` passes through the limits of the ends and of the recorded points.
  have hext : hX.IsProlongation c x q₀.1 r W := by
    refine ⟨hW, tendsto_nhds_unique (key ((hfc.tendsto _).comp hy))
      (hy.congr' (hWn.mono fun n hn ↦ hn.2.1.symm)), fun i ↦ ?_⟩
    have hwi : Tendsto (fun n ↦ (q n).1.2 i) l (𝓝 (q₀.1.2 i)) :=
      ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).continuousAt.tendsto.comp hq
    exact tendsto_nhds_unique (key ((hfc.tendsto _).comp hwi))
      (hwi.congr' (hWn.mono fun n hn ↦ (hn.2.2 i).symm))
  rw [morseLatourLevelPoint_eq hf hdense hq₀ hext.1 hext.2.1 hext.2.2]
  refine (key (((hfc.tendsto _).comp hy).max
    ((continuous_snd.continuousAt.tendsto).comp hq))).congr' ?_
  filter_upwards [hWn, hS] with n hn hn'
  exact (morseLatourLevelPoint_eq hf hdense hn' hn.1 hn.2.1 hn.2.2 _).symm

include hc in
omit hyw in
/-- **The points on the levels of the broken half-trajectories of a Latour cell depend continuously
on the point of the cell and the level together**, for a Morse–Smale pseudo-gradient and countably
many levels, dense between the critical values and containing none of them. -/
theorem continuousOn_morseLatourLevelPoint [Countable ι] (h : hX.IsMorseSmale) :
    ContinuousOn (fun q : (M × (c ⁻¹' Iio (f x) → M)) × ℝ ↦ hX.morseLatourLevelPoint c x q.1 q.2)
      (hX.morseLatourCell c x ×ˢ univ) := by
  intro q₀ hq₀
  refine tendsto_nhds_of_unique_mapClusterPt fun m hm ↦ ?_
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hm
  have hS : hX.morseLatourCell c x ×ˢ (univ : Set ℝ) ∈ U.toFilter := hUl self_mem_nhdsWithin
  -- Along `U`, the ends of the prolongations are eventually one critical point `r`, as there are
  -- finitely many critical points.
  have hfin : (univ : Set (criticalPoints 𝓘(ℝ, E) f)).Finite :=
    haveI := hf.finite_criticalPoints.to_subtype
    finite_univ
  have hcover : (⋃ r ∈ (univ : Set (criticalPoints 𝓘(ℝ, E) f)),
      {q : (M × (c ⁻¹' Iio (f x) → M)) × ℝ |
        ∃ W : c ⁻¹' Ioo (f r) (f x) → M, hX.IsProlongation c x q.1 r W}) ∈ U.toFilter := by
    filter_upwards [hS] with q hq'
    obtain ⟨r, W, hW⟩ := exists_isProlongation hf hdense hc hq'.1
    exact mem_biUnion
      (mem_univ ⟨r, hX.mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords hW.1⟩) ⟨W, hW⟩
  obtain ⟨r, -, hr⟩ := (Ultrafilter.finite_biUnion_mem_iff hfin).1 hcover
  classical
  let Wf : (M × (c ⁻¹' Iio (f x) → M)) × ℝ → c ⁻¹' Ioo (f r) (f x) → M := fun q ↦
    if hq : ∃ W : c ⁻¹' Ioo (f r) (f x) → M, hX.IsProlongation c x q.1 r W then hq.choose
    else fun _ ↦ x
  have hWf : ∀ᶠ q in U.toFilter, hX.IsProlongation c x q.1 r (Wf q) := by
    filter_upwards [Ultrafilter.mem_coe.2 hr] with q hq
    simp only [Wf, hq, ↓reduceDIte]
    exact hq.choose_spec
  -- The prolongations converge, by compactness, to a record of a broken trajectory, since these
  -- records form a closed set.
  obtain ⟨W, -, hW⟩ := isCompact_iff_ultrafilter_le_nhds.1 isCompact_univ (U.map Wf) (by simp)
  have hWmem := (h.isClosed_morseBrokenTrajectoryRecords hf
    (mfderiv_ne_zero_of_apply_eq fun i ↦ hc i.val) fun i ↦ i.property).mem_of_tendsto hW
    (hWf.mono fun q hq ↦ hq.1)
  exact tendsto_nhds_unique hU (tendsto_morseLatourLevelPoint_of_isProlongation hf hdense
    (q := id) (tendsto_id'.2 (hUl.trans nhdsWithin_le_nhds)) hq₀.1
    (Filter.mem_of_superset hS fun q hq ↦ hq.1) hW
    hWf hWmem)

end LevelPoint

/-! ### The Moore path of a broken half-trajectory -/

section Path

variable {c : ι → ℝ} {x : M} [Countable ι]

/-- **The Moore path of a point of a Latour cell.** For a Morse–Smale pseudo-gradient and countably
many levels, dense between the critical values and containing none of them, the Moore path of
length `f x - f y` whose point at time `t` is the point of the broken half-trajectory recorded by
`(y, w)` on the level `f x - t`. It runs from `x` to `y`, and depends continuously on the point of
the cell. -/
noncomputable def morseLatourPath (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), c i ≠ f q)
    (hdense : ∀ r : criticalPoints 𝓘(ℝ, E) f, Ioo (f r) (f x) ⊆ closure (range c)) :
    C(hX.morseLatourCell c x, MoorePath M) where
  toFun yw :=
    { toFun := fun t ↦ hX.morseLatourLevelPoint c x yw (f x - t)
      continuous_toFun :=
        (continuousOn_morseLatourLevelPoint (hX := hX) hf hc hdense h).comp_continuous
          (continuous_const.prodMk (continuous_const.sub NNReal.continuous_coe))
          fun _ ↦ ⟨yw.property, mem_univ _⟩
      length := (f x - f yw.val.1).toNNReal
      apply_of_length_le' := fun t ht ↦ by
        have hyx := hX.value_fst_le_of_mem_morseBrokenUnstableRecords
          (mem_morseLatourCell.1 yw.property)
        have ht' := Real.toNNReal_le_iff_le_coe.1 ht
        have h₁ : f x - t ≤ f yw.val.1 := by linarith
        have h₂ : f x - ((f x - f yw.val.1).toNNReal : ℝ) ≤ f yw.val.1 := by
          rw [Real.coe_toNNReal _ (sub_nonneg.2 hyx)]
          linarith
        rw [morseLatourLevelPoint_of_le_apply_fst (a := f x - t) _ h₁,
          morseLatourLevelPoint_of_le_apply_fst (a := f x - ((f x - f yw.val.1).toNNReal : ℝ)) _
            h₂] }
  continuous_toFun := MoorePath.continuous_iff.2 ⟨continuous_real_toNNReal.comp
      (continuous_const.sub (hX.mdifferentiable.continuous.comp
        (continuous_fst.comp continuous_subtypeVal))),
    (continuousOn_morseLatourLevelPoint (hX := hX) hf hc hdense h).comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_const.sub (NNReal.continuous_coe.comp continuous_snd)))
      fun q ↦ ⟨q.1.property, mem_univ _⟩⟩

variable (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), c i ≠ f q)
  (hdense : ∀ r : criticalPoints 𝓘(ℝ, E) f, Ioo (f r) (f x) ⊆ closure (range c))
  (yw : hX.morseLatourCell c x)

/-- The point at time `t` of the Moore path of a point of a Latour cell is its point on the level
`f x - t`. -/
@[simp]
theorem morseLatourPath_apply (t : ℝ≥0) :
    hX.morseLatourPath h hf hc hdense yw t = hX.morseLatourLevelPoint c x yw (f x - t) :=
  (rfl)

/-- The Moore path of a point `(y, w)` of the Latour cell of `x` has length `f x - f y`. -/
@[simp]
theorem length_morseLatourPath :
    (hX.morseLatourPath h hf hc hdense yw).length = (f x - f yw.val.1).toNNReal :=
  (rfl)

/-- The Moore path of a point of the Latour cell of `x` starts at `x`. -/
@[simp]
theorem source_morseLatourPath : (hX.morseLatourPath h hf hc hdense yw).source = x := by
  rw [MoorePath.source_def, morseLatourPath_apply, NNReal.coe_zero, sub_zero,
    morseLatourLevelPoint_of_apply_le hf hc hdense yw.property le_rfl]

/-- The Moore path of a point `(y, w)` of a Latour cell ends at `y`. -/
@[simp]
theorem target_morseLatourPath :
    (hX.morseLatourPath h hf hc hdense yw).target = yw.val.1 := by
  rw [MoorePath.target_def, morseLatourPath_apply, length_morseLatourPath,
    morseLatourLevelPoint_of_le_apply hf hc hdense yw.property
      (sub_le_comm.1 (Real.le_coe_toNNReal _))]

/-- Along the Moore path of a point `(y, w)` of the Latour cell of `x`, the function `f` stays
between `f y` and `f x`. -/
theorem apply_morseLatourPath_mem_Icc (t : ℝ≥0) :
    f (hX.morseLatourPath h hf hc hdense yw t) ∈ Icc (f yw.val.1) (f x) := by
  obtain ⟨r, W, hW, hWa⟩ := exists_morseLatourLevelPoint_eq hf hc hdense yw.property
  rw [morseLatourPath_apply, hWa, hX.apply_morseLevelPoint_eq_max_min hW]
  exact ⟨le_max_of_le_right (le_min (le_max_left _ _)
      (hX.value_fst_le_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 yw.property))),
    max_le (hX.value_le_of_mem_morseBrokenTrajectoryRecords hW) (min_le_right _ _)⟩

end Path

/-! ### Concatenation -/

section Concat

variable {c : ι → ℝ} (hf : IsMorse 𝓘(ℝ, E) f) (hc : ∀ i (q : criticalPoints 𝓘(ℝ, E) f), c i ≠ f q)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {x q : criticalPoints 𝓘(ℝ, E) f} (u : hX.morseBrokenTrajectorySpace c x q)
  (v : hX.morseLatourCell c q)

include hf hdense

/-- **A prolongation of a half-trajectory prolongs its composites**: a broken trajectory from `x`
to `q` concatenated with a prolongation of a broken half-trajectory leaving `q` prolongs their
composite in the Latour cell of `x`. -/
private theorem IsProlongation.morseLatourCellComp {r : M} {W : c ⁻¹' Ioo (f r) (f q) → M}
    (hW : hX.IsProlongation c q v.val r W) :
    hX.IsProlongation c x (hX.morseLatourCellComp hc x q (u, v)).val r
      (concatLevelRecords c (fun i ↦ hc i q) u.val W) := by
  have hq : ∀ i, c i ≠ f q := fun i ↦ hc i q
  have hu := morseBrokenTrajectorySpace_subset (hX := hX) (c := c) _ _ u.property
  have hv := mem_morseLatourCell.1 v.property
  have hr' := hX.mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords hW.1
  have hdR := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x ⟨r, hr'⟩)
  have hd₁ := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x q)
  have hd₂ := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense q ⟨r, hr'⟩)
  have hge : ∀ a, a ≤ f q → _ := fun a ha ↦
    hX.morseLevelPoint_concatLevelRecords_of_ge hq hu hW.1 hf hdR hd₂ (a := a) ha
  refine ⟨hX.concatLevelRecords_mem hq hu hW.1, ?_, fun i ↦ ?_⟩
  · rw [coe_morseLatourCellComp_apply]
    exact (hge _ (hX.value_fst_le_of_mem_morseBrokenUnstableRecords hv)).trans hW.2.1
  simp only [coe_morseLatourCellComp_apply]
  rcases (hc i.val q).lt_or_gt with hiq | hiq
  · -- Below the level of `q`, the recorded point is that of the half-trajectory.
    rw [concatUnstableRecords_of_gt _ _ _ hiq]
    have hvi : f (v.val.2 ⟨i, hiq⟩) ≤ f q := by
      rw [hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords hv]
      exact max_le (hX.value_fst_le_of_mem_morseBrokenUnstableRecords hv) hiq.le
    rw [hge _ hvi]
    exact hW.2.2 _
  · -- Above the level of `q`, it is that of the trajectory.
    rw [concatUnstableRecords_of_lt _ _ _ hiq]
    have hui := hX.value_apply_eq_of_mem_morseBrokenTrajectoryRecords hu ⟨i, hiq, i.property⟩
    have hui' : f q ≤ f (u.val ⟨i, hiq, i.property⟩) := by
      rw [hui]
      exact hiq.le
    rw [hX.morseLevelPoint_concatLevelRecords_of_le hq hu hW.1 hf hdR hd₁ hui', hui]
    exact hX.morseLevelPoint_apply_level hf hd₁ hu _

/-- **Above the level of `q`, the points of a composite in the Latour cells are those of the broken
trajectory.** -/
theorem morseLatourLevelPoint_morseLatourCellComp_of_le {a : ℝ} (ha : f q ≤ a) :
    hX.morseLatourLevelPoint c x (hX.morseLatourCellComp hc x q (u, v)).val a =
      hX.morseLevelPoint x q ((c ⁻¹' Ioo (f q) (f x)).domRestrict c) u.val a := by
  obtain ⟨r, W, hW⟩ := exists_isProlongation hf (hdense q) hc v.property
  have hP := IsProlongation.morseLatourCellComp hX hf hc hdense u v hW
  have hr' := hX.mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords hW.1
  have hya : f (hX.morseLatourCellComp hc x q (u, v)).val.1 ≤ a := by
    rw [coe_morseLatourCellComp_apply]
    exact (hX.value_fst_le_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 v.property)).trans ha
  rw [morseLatourLevelPoint_eq hf (hdense x) (hX.morseLatourCellComp hc x q (u, v)).property hP.1
    hP.2.1 hP.2.2, max_eq_right hya]
  exact hX.morseLevelPoint_concatLevelRecords_of_le (fun i ↦ hc i q)
    (morseBrokenTrajectorySpace_subset (hX := hX) (c := c) _ _ u.property) hW.1 hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x ⟨r, hr'⟩))
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x q)) ha

/-- **Below the level of `q`, the points of a composite in the Latour cells are those of the broken
half-trajectory.** -/
theorem morseLatourLevelPoint_morseLatourCellComp_of_ge {a : ℝ} (ha : a ≤ f q) :
    hX.morseLatourLevelPoint c x (hX.morseLatourCellComp hc x q (u, v)).val a =
      hX.morseLatourLevelPoint c q v.val a := by
  obtain ⟨r, W, hW⟩ := exists_isProlongation hf (hdense q) hc v.property
  have hP := IsProlongation.morseLatourCellComp hX hf hc hdense u v hW
  have hr' := hX.mem_criticalPoints_of_mem_morseBrokenTrajectoryRecords hW.1
  have hy : (hX.morseLatourCellComp hc x q (u, v)).val.1 = v.val.1 := by
    rw [coe_morseLatourCellComp_apply]
  rw [morseLatourLevelPoint_eq hf (hdense x) (hX.morseLatourCellComp hc x q (u, v)).property hP.1
    hP.2.1 hP.2.2, morseLatourLevelPoint_eq hf (hdense q) v.property hW.1 hW.2.1 hW.2.2, hy]
  exact hX.morseLevelPoint_concatLevelRecords_of_ge (fun i ↦ hc i q)
    (morseBrokenTrajectorySpace_subset (hX := hX) (c := c) _ _ u.property) hW.1 hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x ⟨r, hr'⟩))
    (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense q ⟨r, hr'⟩))
    (max_le (hX.value_fst_le_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 v.property))
      ha)

/-- **The Moore path of a composite in the Latour cells is the concatenation of the Moore paths**:
a broken trajectory from `x` to `q` followed by a broken half-trajectory leaving `q` runs along the
Moore path of the trajectory followed by that of the half-trajectory. -/
theorem morseLatourPath_morseLatourCellComp [Countable ι] (h : hX.IsMorseSmale) :
    hX.morseLatourPath h hf hc (hdense x) (hX.morseLatourCellComp hc x q (u, v)) =
      ((hX.morseLevelPath hf (subset_closure_range_domRestrict_preimage isOpen_Ioo
          (hdense x q))).comp (ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _))
          u).trans
        (hX.morseLatourPath h hf hc (hdense q) v)
        (by rw [ContinuousMap.comp_apply, target_morseLevelPath, source_morseLatourPath]) := by
  have hqx := hX.value_le_of_mem_morseBrokenTrajectoryRecords
    (morseBrokenTrajectorySpace_subset (hX := hX) (c := c) _ _ u.property)
  have hyq := hX.value_fst_le_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 v.property)
  have hy : (hX.morseLatourCellComp hc x q (u, v)).val.1 = v.val.1 := by
    rw [coe_morseLatourCellComp_apply]
  refine MoorePath.ext ?_ fun t ↦ ?_
  · rw [MoorePath.length_trans, length_morseLatourPath, ContinuousMap.comp_apply,
      length_morseLevelPath, length_morseLatourPath, hy,
      ← Real.toNNReal_add (sub_nonneg.2 hqx) (sub_nonneg.2 hyq), sub_add_sub_cancel]
  rw [MoorePath.trans_apply, ContinuousMap.comp_apply, length_morseLevelPath, morseLatourPath_apply]
  split_ifs with ht
  · have ht' := (Real.le_toNNReal_iff_coe_le (sub_nonneg.2 hqx)).1 ht
    rw [morseLevelPath_apply, hX.morseLatourLevelPoint_morseLatourCellComp_of_le hf hc hdense u v
      (by linarith)]
    simp [ContinuousMap.inclusion]
  · have ht' := (Real.toNNReal_lt_iff_lt_coe (sub_nonneg.2 hqx)).1 (not_le.1 ht)
    rw [morseLatourPath_apply, NNReal.coe_sub (not_le.1 ht).le,
      Real.coe_toNNReal _ (sub_nonneg.2 hqx), show f q - (t - (f x - f q)) = f x - t by ring,
      hX.morseLatourLevelPoint_morseLatourCellComp_of_ge hf hc hdense u v (by linarith)]

end Concat

end IsAdaptedPseudoGradient

end TauCeti
