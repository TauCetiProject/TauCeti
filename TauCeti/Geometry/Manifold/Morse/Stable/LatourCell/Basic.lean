/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace
public import TauCeti.Geometry.Manifold.Morse.Stable.Concatenation
public import TauCeti.Geometry.Manifold.Morse.Stable.Unstable.Compactification
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Order.OrderClosed

/-!
# The composition maps of the Latour cells

Let `f` be a smooth function on a compact boundaryless manifold `M`, `X` a pseudo-gradient field
adapted to `f`, and `c : ι → ℝ` a family of levels of `f`. A broken half-trajectory leaving a
critical point `p` is recorded by its end `y` and its points `w i` on the levels `max (f y) (c i)`,
for the levels `c i < f p` (`TauCeti.IsAdaptedPseudoGradient.morseBrokenUnstableRecords`). For a
Morse function, a Morse–Smale pseudo-gradient and countably many regular levels, these records
are the closure of the records of the unstable manifold of `p`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseUnstableRecords`), and form a compact
space. This space stands for the *Latour cell* `Ū(p)` of Barraud, Damian, Humilière and Oancea, the
union of the unstable manifold of `p` and, over the other critical points `q`, of the pairs of a
broken trajectory from `p` to `q` and a point of the unstable manifold of `q`. The comparison needs
enough levels: with too few, different broken trajectories with the same end can have the same
record. For the height function on the circle and no level between the two critical values, both
trajectories from the maximum to the minimum, followed by the constant half-trajectory there, have
the same record. A broken trajectory from `p` to a critical point `q` followed by a broken
half-trajectory leaving `q` is a broken half-trajectory leaving `p`. This file constructs these
composition maps `κ : L(p, q) × Ū(q) → Ū(p)` and identifies their images with the boundary of the
cell.

On records, a record `w₁` of a trajectory from `p` to `q`, on the levels strictly between `f q`
and `f p`, and the record `(y, w₂)` of a half-trajectory leaving `q`, on the levels below `f q`,
are **concatenated** (`TauCeti.concatUnstableRecords`): the result is `w₁` above the level of `q`
and `w₂` below it, with the same end `y`. As for the concatenation of trajectories
(`TauCeti.concatLevelRecords`), no level may be the level of `q`. Then:

* concatenation is continuous (`TauCeti.continuous_concatUnstableRecords`) and associative with
  the concatenation of trajectories (`TauCeti.concatUnstableRecords_assoc`);
* it sends a broken trajectory from `p` to `q` and a broken half-trajectory leaving `q` to a broken
  half-trajectory leaving `p` (`TauCeti.IsAdaptedPseudoGradient.concatUnstableRecords_mem`),
  through the two chains of critical points put end to end;
* if some level lies strictly between `f q` and `f p`, a concatenation is not the record of an
  unbroken half-trajectory, a point of the unstable manifold of `p`
  (`TauCeti.IsAdaptedPseudoGradient.concatUnstableRecords_notMem_morseUnstableRecords`), since an
  unbroken half-trajectory leaving a point above `q` and ending below `q` meets no broken
  trajectory ending at `q`
  (`apply_ne_of_mem_morseBrokenTrajectoryRecords_of_mem_morseUnstableRecords` in
  `IsAdaptedPseudoGradient`);
* every broken half-trajectory leaving `p` is unbroken or the concatenation at its first breaking
  point `q` of an unbroken trajectory from `p` to `q` and a broken half-trajectory leaving `q`
  (`TauCeti.IsAdaptedPseudoGradient.morseBrokenUnstableRecords_eq_union`).

Indexed by the critical points, with a single family of levels avoiding the critical values,
the **Latour cell** of `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) is the space of
records of broken half-trajectories leaving `x` on the levels below `f x`, and its **boundary**
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`) is made of the broken ones. The
composition maps (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`) are associative with the
composition maps of the trajectory spaces
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp_assoc`). Every point of the boundary of the
cell of `x` is in the image of the composition map at its first break
(`exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary` in `IsAdaptedPseudoGradient`), so
when the levels are dense between the critical values, the boundary is exactly the union of their
images (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary_eq_iUnion_range`). When `f` has
finitely many critical points, every point of the boundary is also in the image of the composition
map at its last break, with an unbroken second factor
(`exists_morseLatourCellComp_eq_and_notMem_morseLatourCellBoundary` in `IsAdaptedPseudoGradient`).
Every critical point `x` carries the **trivial half-trajectory** `(x, (x)ᵢ)`, which stays at `x`,
as a point of its Latour cell (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`). These are the
spaces `U x`, the maps `κ x y` and the associativity hypothesis of a cell chain system
(`TauCeti.CellChainSystem`), and the decomposition of the boundary of `U x` into the faces
`L(x, y) × U y` along which its gluing condition is checked. How these faces fit together is
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face`.

## Main definitions

* `TauCeti.concatUnstableRecords`: the concatenation of a record of a trajectory with a record of
  a half-trajectory.
* `TauCeti.IsAdaptedPseudoGradient.morseUnstableRecordsConcat`: the concatenation of a broken
  trajectory with a broken half-trajectory, as a continuous map.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCell`,
  `TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary`: the Latour cells and their
  boundaries.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`: the composition maps of the Latour cells,
  indexed by the critical points.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`: the trivial half-trajectory at a
  critical point, as a point of its Latour cell.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellOfMemUnstableSet`: the unbroken half-trajectory
  ending at a point of the unstable manifold, as a point of the Latour cell.

## Main results

* `TauCeti.concatUnstableRecords_assoc`: concatenation is associative.
* `TauCeti.IsAdaptedPseudoGradient.concatUnstableRecords_mem`: the concatenation of a broken
  trajectory with a broken half-trajectory is a broken half-trajectory.
* `apply_ne_of_mem_morseBrokenTrajectoryRecords_of_mem_morseUnstableRecords` in
  `TauCeti.IsAdaptedPseudoGradient`: an unbroken half-trajectory leaving a higher point misses a
  broken trajectory.
* `TauCeti.IsAdaptedPseudoGradient.concatUnstableRecords_notMem_morseUnstableRecords`: it is not
  unbroken, if some level lies strictly between `f q` and `f p`.
* `TauCeti.IsAdaptedPseudoGradient.morseBrokenUnstableRecords_eq_union`: if no level is a critical
  value, a broken half-trajectory is unbroken or a concatenation at its first breaking point.
* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCompact_morseLatourCell`,
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.compactSpace_morseLatourCell`: the Latour cells of
  a Morse–Smale pseudo-gradient of a Morse function are compact, for countably many levels that
  contain no critical point.
* `TauCeti.IsAdaptedPseudoGradient.mk_self_mem_morseLatourCell`: the constant half-trajectory at a
  critical point lies in its Latour cell.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp_assoc`: the composition maps are
  associative.
* `exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary` in
  `TauCeti.IsAdaptedPseudoGradient`: the first break of a broken half-trajectory.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCell_induction`: induction on the first break of a
  half-trajectory.
* `exists_morseLatourCellComp_eq_and_notMem_morseLatourCellBoundary` in
  `TauCeti.IsAdaptedPseudoGradient`: the last break of a broken half-trajectory, when `f` has
  finitely many critical points.
* `TauCeti.IsAdaptedPseudoGradient.morseLatourCellBoundary_eq_iUnion_range`: the boundary of a
  Latour cell is the union of the images of the composition maps, when the levels are dense between
  the value at the start and the lower critical values.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Section 2 and Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  and the fibration theorem).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Concatenation of records -/

section Concat

variable {M : Type*} {f : M → ℝ} {ι : Type*} {p q : M} {c : ι → ℝ}

variable (c) in
/-- **Concatenation of a record of a trajectory with a record of a half-trajectory.** A record
`w₁` on the levels of `c` between `f q` and `f p` and a record `w₂` on the levels below `f q`, none
of which is the level of `q`, give the record on the levels below `f p` that is `w₁` above the
level of `q` and `w₂` below it. -/
noncomputable def concatUnstableRecords (hq : ∀ i, c i ≠ f q) (w₁ : c ⁻¹' Ioo (f q) (f p) → M)
    (w₂ : c ⁻¹' Iio (f q) → M) (i : c ⁻¹' Iio (f p)) : M :=
  if h : f q < c i then w₁ ⟨i, h, i.property⟩
  else w₂ ⟨i, lt_of_le_of_ne (not_lt.1 h) (hq i)⟩

variable (hq : ∀ i, c i ≠ f q) (w₁ : c ⁻¹' Ioo (f q) (f p) → M) (w₂ : c ⁻¹' Iio (f q) → M)

/-- Above the level of `q`, a concatenation is the record of the trajectory. -/
theorem concatUnstableRecords_of_lt {i : c ⁻¹' Iio (f p)} (h : f q < c i) :
    concatUnstableRecords c hq w₁ w₂ i = w₁ ⟨i, h, i.property⟩ := by
  simp only [concatUnstableRecords, h, ↓reduceDIte]

/-- Below the level of `q`, a concatenation is the record of the half-trajectory. -/
theorem concatUnstableRecords_of_gt {i : c ⁻¹' Iio (f p)} (h : c i < f q) :
    concatUnstableRecords c hq w₁ w₂ i = w₂ ⟨i, h⟩ := by
  simp only [concatUnstableRecords, h.not_gt, ↓reduceDIte]

/-- **The values of a concatenation are those of the two records.** If every value of `w₁` and
every value of `w₂` satisfies `P` at its level, so does every value of their concatenation. -/
theorem concatUnstableRecords_induction {P : ι → M → Prop}
    (h₁ : ∀ i : c ⁻¹' Ioo (f q) (f p), P i (w₁ i)) (h₂ : ∀ i : c ⁻¹' Iio (f q), P i (w₂ i))
    (i : c ⁻¹' Iio (f p)) : P i (concatUnstableRecords c hq w₁ w₂ i) := by
  rcases lt_or_gt_of_ne (hq i) with h | h
  · rw [concatUnstableRecords_of_gt hq w₁ w₂ h]
    exact h₂ ⟨i, h⟩
  · rw [concatUnstableRecords_of_lt hq w₁ w₂ h]
    exact h₁ ⟨i, h, i.property⟩

/-- **Concatenation at the source is trivial.** No level lies strictly between `f p` and itself, so
concatenating at `p` returns the record of the half-trajectory. -/
@[simp]
theorem concatUnstableRecords_self_left (hp : ∀ i, c i ≠ f p) (w₁ : c ⁻¹' Ioo (f p) (f p) → M)
    (w₂ : c ⁻¹' Iio (f p) → M) : concatUnstableRecords c hp w₁ w₂ = w₂ :=
  funext fun i ↦ concatUnstableRecords_of_gt hp w₁ w₂ i.property

/-- **Concatenation is associative.** If `f s ≤ f q` and no level of `c` is the level of `q` or of
`s`, concatenating trajectories at `q` and then a half-trajectory at `s` is concatenating
half-trajectories at `s` and then at `q`. -/
theorem concatUnstableRecords_assoc {s : M} (hs : ∀ i, c i ≠ f s) (hsq : f s ≤ f q)
    (a : c ⁻¹' Ioo (f q) (f p) → M) (b : c ⁻¹' Ioo (f s) (f q) → M) (d : c ⁻¹' Iio (f s) → M) :
    concatUnstableRecords c hs (concatLevelRecords c hq a b) d =
      concatUnstableRecords c hq a (concatUnstableRecords c hs b d) := by
  funext i
  -- Compare the level `c i` with `f s ≤ f q`; it is neither of them.
  rcases lt_or_gt_of_ne (hs i) with his | his
  · simp only [concatUnstableRecords, his.not_gt, (his.trans_le hsq).not_gt, ↓reduceDIte]
  · rcases lt_or_gt_of_ne (hq i) with hiq | hiq
    · simp only [concatUnstableRecords, his, hiq.not_gt, ↓reduceDIte]
      exact concatLevelRecords_of_gt hq a b (i := ⟨i, his, i.property⟩) hiq
    · simp only [concatUnstableRecords, his, hiq, ↓reduceDIte]
      exact concatLevelRecords_of_lt hq a b (i := ⟨i, his, i.property⟩) hiq

/-- Concatenation is continuous. -/
@[fun_prop]
theorem continuous_concatUnstableRecords [TopologicalSpace M] :
    Continuous fun w : (c ⁻¹' Ioo (f q) (f p) → M) × (c ⁻¹' Iio (f q) → M) ↦
      concatUnstableRecords c hq w.1 w.2 :=
  continuous_pi fun i ↦ by
    by_cases h : f q < c i
    · simp only [concatUnstableRecords, h, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_fst
    · simp only [concatUnstableRecords, h, ↓reduceDIte]
      exact (continuous_apply _).comp continuous_snd

end Concat

/-! ### Concatenation of a broken trajectory with a broken half-trajectory -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

section Concat

variable {p q y : M} {c : ι → ℝ} (hq : ∀ i, c i ≠ f q) {w₁ : c ⁻¹' Ioo (f q) (f p) → M}
  {w₂ : c ⁻¹' Iio (f q) → M}

variable {hX} in
/-- **The concatenation of a broken trajectory with a broken half-trajectory is a broken
half-trajectory**, through the two chains of critical points put end to end. -/
theorem concatUnstableRecords_mem
    (hw₁ : w₁ ∈ hX.morseBrokenTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
    (hw₂ : (y, w₂) ∈ hX.morseBrokenUnstableRecords q ((c ⁻¹' Iio (f q)).domRestrict c)) :
    (y, concatUnstableRecords c hq w₁ w₂) ∈
      hX.morseBrokenUnstableRecords p ((c ⁻¹' Iio (f p)).domRestrict c) := by
  obtain ⟨k₁, x₁, z₁, hx0₁, hxk₁, hxc₁, hxne₁, hz₁, hrec₁⟩ :=
    hX.mem_morseBrokenTrajectoryRecords.1 hw₁
  obtain ⟨k₂, x₂, z₂, hx0₂, hxc₂, hxne₂, hz₂, hy, hrec₂⟩ := hX.mem_morseBrokenUnstableRecords.1 hw₂
  have hyq : f y ≤ f q := hX.value_fst_le_of_mem_morseBrokenUnstableRecords hw₂
  -- The broken half-trajectory runs through the broken trajectory up to `q`, and then through the
  -- broken half-trajectory leaving `q`.
  obtain ⟨h0, hxc, hxne, hz⟩ := chain_append (hxk₁.trans hx0₂.symm) hxc₁ hxne₁ hz₁ hxc₂ hxne₂ hz₂
  refine hX.mem_morseBrokenUnstableRecords.2 ⟨k₁ + k₂, (Fin.append (Fin.init x₁) x₂ :),
    Fin.append z₁ z₂, h0.trans hx0₁, hxc, hxne, hz, by rwa [Fin.append_init_last],
    concatUnstableRecords_induction
      (P := fun i m ↦ f m = max (f y) (c i) ∧
        ((∃ j t, hX.flow t (Fin.append z₁ z₂ j) = m) ∨ ∃ t, hX.flow t y = m)) hq w₁ w₂
      (fun i ↦ ?_) (fun i ↦ ?_)⟩
  · -- Above the level of `q`, which is above the end `y`, the point lies on the first chain.
    obtain ⟨hf, j, t, ht⟩ := hrec₁ i
    exact ⟨hf.trans (max_eq_right (hyq.trans i.property.1.le)).symm,
      .inl ⟨Fin.castAdd k₂ j, t, by rwa [Fin.append_left]⟩⟩
  · obtain ⟨hf, ⟨j, t, ht⟩ | ⟨t, ht⟩⟩ := hrec₂ i
    · exact ⟨hf, .inl ⟨Fin.natAdd k₁ j, t, by rwa [Fin.append_right]⟩⟩
    · exact ⟨hf, .inr ⟨t, ht⟩⟩

variable {hX} in
/-- **An unbroken half-trajectory leaving a higher point misses a broken trajectory.** Let `w`
record a broken trajectory from `p` to `q`, and `(y, w')` the half-trajectory ending at a point `y`
of the unstable manifold of `r`, with `f y ≤ f q < f r`. Then no point of `w` is a point of `w'`:
such a point would lie on the backward orbit of `y` and in the stable set of a point of the chain,
at or above `f q`, so the forward orbit of `y` would stay at or above `f y`, and `y` would be the
critical point `r`. -/
theorem apply_ne_of_mem_morseBrokenTrajectoryRecords_of_mem_morseUnstableRecords
    {κ κ' : Type*} {r : M} {d : κ → ℝ} {d' : κ' → ℝ} {w : κ → M} {w' : κ' → M}
    (hw : w ∈ hX.morseBrokenTrajectoryRecords p q d) (hyw : (y, w') ∈ hX.morseUnstableRecords r d')
    (hyq : f y ≤ f q) (hqr : f q < f r) (i : κ) (i' : κ') : w i ≠ w' i' := by
  intro h
  obtain ⟨hyr, hw'⟩ := hX.mem_morseUnstableRecords.1 hyw
  have hwi' : w' i' = hX.upperLevelPoint (d' i') y := hw' i'
  -- The common point lies on a component of the broken trajectory, from `x j` to `x (j + 1)`, and
  -- on the backward orbit of `y`.
  obtain ⟨k, x, z, -, hxk, -, -, hz, hrec⟩ := hX.mem_morseBrokenTrajectoryRecords.1 hw
  obtain ⟨-, j, t, ht⟩ := hrec i
  obtain ⟨s, hs⟩ := hX.exists_flow_upperLevelPoint_eq (d' i') y
  have hys : y ∈ hX.flow.stableSet (x j.succ) := by
    rw [← hs, Flow.apply_mem_stableSet_iff, ← hwi', ← h, ← ht, Flow.apply_mem_stableSet_iff]
    exact (hz j).2
  -- So the forward orbit of `y` stays at or above `f (x (j + 1)) ≥ f q ≥ f y`: `f` is constant
  -- along it, and `y` is a critical point of `W^u(r)`, that is `r`, whose value is above `f q`.
  have hqx : f q ≤ f (x j.succ) := hxk ▸ hX.antitone_apply_of_chain hz (Fin.le_last _)
  have h₁ : f (x j.succ) ≤ f (hX.flow 1 y) :=
    Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff _ 1).2 hys)
      hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
  by_cases hyc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
  · obtain rfl := hX.eq_of_mem_unstableSet_of_mfderiv_eq_zero hyc hyr
    exact absurd (hyq.trans_lt hqr) (lt_irrefl _)
  · have h₂ := hX.strictAnti_flow_of_mfderiv_ne_zero hyc zero_lt_one
    simp only [Flow.map_zero_apply] at h₂
    exact absurd (hyq.trans (hqx.trans h₁)) (not_le.2 h₂)

variable {hX} in
/-- **Concatenations are not unbroken.** If some level of `c` lies strictly between `f q` and
`f p`, the concatenation of a broken trajectory from `p` to `q` with a broken half-trajectory
leaving `q` is not the record of a point of the unstable manifold of `p`. -/
theorem concatUnstableRecords_notMem_morseUnstableRecords {i₀ : ι}
    (hi₀ : c i₀ ∈ Ioo (f q) (f p))
    (hw₁ : w₁ ∈ hX.morseBrokenTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
    (hw₂ : (y, w₂) ∈ hX.morseBrokenUnstableRecords q ((c ⁻¹' Iio (f q)).domRestrict c)) :
    (y, concatUnstableRecords c hq w₁ w₂) ∉
      hX.morseUnstableRecords p ((c ⁻¹' Iio (f p)).domRestrict c) := by
  intro hmem
  -- On the level `c i₀`, the concatenation is the point of the broken trajectory.
  refine apply_ne_of_mem_morseBrokenTrajectoryRecords_of_mem_morseUnstableRecords hw₁ hmem
    (hX.value_fst_le_of_mem_morseBrokenUnstableRecords hw₂) (hi₀.1.trans hi₀.2) ⟨i₀, hi₀⟩
    ⟨i₀, hi₀.2⟩ ?_
  rw [concatUnstableRecords_of_lt hq w₁ w₂ hi₀.1]

end Concat

section ConcatMap

variable {p q : M} {c : ι → ℝ}

/-- **Concatenation of a broken trajectory with a broken half-trajectory**, as a continuous map
from pairs of a record of a broken trajectory from `p` to `q` and a record of a broken
half-trajectory leaving `q` to records of broken half-trajectories leaving `p`, on the levels of
`c` below the levels of the starts. -/
noncomputable def morseUnstableRecordsConcat (hq : ∀ i, c i ≠ f q) :
    C(hX.morseBrokenTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) ×
        hX.morseBrokenUnstableRecords q ((c ⁻¹' Iio (f q)).domRestrict c),
      hX.morseBrokenUnstableRecords p ((c ⁻¹' Iio (f p)).domRestrict c)) where
  toFun w := ⟨(w.2.val.1, concatUnstableRecords c hq w.1.val w.2.val.2),
    concatUnstableRecords_mem hq w.1.property w.2.property⟩
  continuous_toFun := ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
    ((continuous_concatUnstableRecords hq).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))))).subtype_mk _

/-- The record underlying a concatenation: the end of the half-trajectory, and the concatenation of
the records. -/
@[simp]
theorem coe_morseUnstableRecordsConcat (hq : ∀ i, c i ≠ f q)
    (w : hX.morseBrokenTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c) ×
      hX.morseBrokenUnstableRecords q ((c ⁻¹' Iio (f q)).domRestrict c)) :
    (hX.morseUnstableRecordsConcat hq w : M × (c ⁻¹' Iio (f p) → M)) =
      (w.2.val.1, concatUnstableRecords c hq w.1.val w.2.val.2) :=
  (rfl)

/-- **Concatenation is associative.** If no level of `c` is the level of `q` or of `s`,
concatenating broken trajectories at `q` and then a broken half-trajectory at `s` is concatenating
broken half-trajectories at `s` and then at `q`. -/
theorem morseUnstableRecordsConcat_assoc {s : M} (hq : ∀ i, c i ≠ f q) (hs : ∀ i, c i ≠ f s)
    (a : hX.morseBrokenTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
    (b : hX.morseBrokenTrajectoryRecords q s ((c ⁻¹' Ioo (f s) (f q)).domRestrict c))
    (d : hX.morseBrokenUnstableRecords s ((c ⁻¹' Iio (f s)).domRestrict c)) :
    hX.morseUnstableRecordsConcat hs (hX.morseRecordsConcat hq (a, b), d) =
      hX.morseUnstableRecordsConcat hq (a, hX.morseUnstableRecordsConcat hs (b, d)) :=
  Subtype.ext <| Prod.ext rfl <| by
    simp only [coe_morseUnstableRecordsConcat, coe_morseRecordsConcat]
    exact concatUnstableRecords_assoc hq hs
      (hX.value_le_of_mem_morseBrokenTrajectoryRecords b.property) _ _ _

end ConcatMap

/-! ### Splitting a broken half-trajectory at its first breaking point -/

section Split

variable {p : M} {c : ι → ℝ}

/-- **Splitting a broken half-trajectory at its first breaking point.** Let no level of `c` be a
critical value of `f`. A broken half-trajectory leaving `p` with at least two components, through
the chain `x 0 = p, x 1, …, x (k + 1)` and with end `y`, is the concatenation at `q = x 1` of the
unbroken trajectory from `p` to `q` formed by its first component and the broken half-trajectory
leaving `q` formed by the others. -/
private theorem mem_iUnion_image2_concatUnstableRecords_of_chain {k : ℕ}
    {x : Fin (k + 1 + 1) → M} {z : Fin (k + 1) → M} {y : M} {w : c ⁻¹' Iio (f p) → M}
    (hx0 : x 0 = p) (hxc : ∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0)
    (hne : ∀ j : Fin (k + 1), x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin (k + 1),
      z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hy : y ∈ hX.flow.unstableSet (x (Fin.last (k + 1))))
    (hw : ∀ i, f (w i) = max (f y) (c i) ∧
      ((∃ j t, hX.flow t (z j) = w i) ∨ ∃ t, hX.flow t y = w i))
    (hc : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → ∀ i, c i ≠ f y) :
    (y, w) ∈ ⋃ (q : M) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ q ≠ p),
      image2 (fun w₁ yw ↦ (yw.1, concatUnstableRecords c (hc q hq.1) w₁ yw.2))
        (hX.morseTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
        (hX.morseBrokenUnstableRecords q ((c ⁻¹' Iio (f q)).domRestrict c)) := by
  set q := x 1
  have hqp : f q < f p := hx0 ▸ hX.strictAnti_apply_of_chain hne hz Fin.zero_lt_one
  -- The backward orbit of the end `y` comes from the last critical point, at or below `q`.
  have horb : ∀ t, f (hX.flow t y) ≤ f q := hX.apply_flow_le_of_chain hz hy 1
  have hyq : f y ≤ f q := by simpa only [Flow.map_zero_apply] using horb 0
  refine mem_iUnion₂.2 ⟨q, ⟨hxc 1, fun h ↦ hqp.ne (congrArg f h)⟩, fun i ↦ w ⟨i, i.property.2⟩,
    hX.mem_morseTrajectoryRecords_of_chain hx0 rfl hz (fun i ↦ ?_) fun i ↦ i.property,
    (y, fun i ↦ w ⟨i, i.property.trans hqp⟩), hX.mem_morseBrokenUnstableRecords.2 ⟨k, Fin.tail x,
      Fin.tail z, rfl, fun j ↦ hxc _, ?_, ?_, by simpa [Fin.tail, Fin.succ_last] using hy, ?_⟩,
    Prod.ext rfl (funext fun i ↦ ?_)⟩
  · -- Above the level of `q`, the point lies on the first component: not on the backward orbit
    -- of `y`, which stays at or below `q`.
    obtain ⟨hf, ⟨j, t, ht⟩ | ⟨t, ht⟩⟩ := hw ⟨i, i.property.2⟩
    · exact ⟨hf.trans (max_eq_right (hyq.trans i.property.1.le)), j, t, ht⟩
    · rw [max_eq_right (hyq.trans i.property.1.le), ← ht] at hf
      exact absurd (horb t) (not_le.2 (hf ▸ i.property.1))
  · intro j
    simpa [Fin.tail, ← Fin.succ_castSucc] using hne j.succ
  · intro j
    simpa [Fin.tail, ← Fin.succ_castSucc] using hz j.succ
  · intro i
    -- Below the level of `q`, the point does not lie on the first component, whose values are
    -- above `f q`.
    obtain ⟨hf, ⟨j, t, ht⟩ | ⟨t, ht⟩⟩ := hw ⟨i, i.property.trans hqp⟩
    · induction j using Fin.cases with
      | zero =>
        have h := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (hne 0)
          (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t (hz 0))
        rw [ht, hf] at h
        simp only [Fin.succ_zero_eq_one] at h
        exact absurd h.1 (not_lt.2 (max_le hyq i.property.le))
      | succ j => exact ⟨hf, .inl ⟨j, t, ht⟩⟩
    · exact ⟨hf, .inr ⟨t, ht⟩⟩
  · -- The two parts concatenate to the record, since no level is `f q`.
    dsimp only
    rcases lt_or_gt_of_ne (hc q (hxc 1) i) with h | h
    · rw [concatUnstableRecords_of_gt _ _ _ h]
    · rw [concatUnstableRecords_of_lt _ _ _ h]

/-- **A broken half-trajectory is unbroken, or a concatenation at its first breaking point.** Let
no level of `c` be a critical value of `f`. A broken half-trajectory leaving `p`,
recorded on the levels of `c` below `f p`, is either unbroken, or the concatenation at a
critical point `q ≠ p` of an unbroken trajectory from `p` to `q` and a broken half-trajectory
leaving `q`; conversely all of these are broken half-trajectories leaving `p`. -/
theorem morseBrokenUnstableRecords_eq_union
    (hc : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → ∀ i, c i ≠ f y) :
    hX.morseBrokenUnstableRecords p ((c ⁻¹' Iio (f p)).domRestrict c) =
      hX.morseUnstableRecords p ((c ⁻¹' Iio (f p)).domRestrict c) ∪
        ⋃ (q : M) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ q ≠ p),
          image2 (fun w₁ yw ↦ (yw.1, concatUnstableRecords c (hc q hq.1) w₁ yw.2))
            (hX.morseTrajectoryRecords p q ((c ⁻¹' Ioo (f q) (f p)).domRestrict c))
            (hX.morseBrokenUnstableRecords q ((c ⁻¹' Iio (f q)).domRestrict c)) := by
  refine subset_antisymm ?_ (union_subset
    (hX.morseUnstableRecords_subset_morseBrokenUnstableRecords fun i ↦ i.property)
    (iUnion₂_subset fun q ⟨hq, hqp⟩ ↦ image2_subset_iff.2 fun w₁ h₁ yw h₂ ↦
      concatUnstableRecords_mem (hc q hq)
        (hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords hqp.symm _ h₁) h₂))
  rintro ⟨y, w⟩ hyw
  obtain ⟨k, x, z, hx0, hxc, hne, hz, hy, hw⟩ := hX.mem_morseBrokenUnstableRecords.1 hyw
  -- A broken half-trajectory with no break is unbroken, and otherwise it splits at its first
  -- breaking point.
  obtain _ | k := k
  · exact Or.inl (hX.mem_morseUnstableRecords_of_chain_zero (fun i ↦ i.property) hx0 hy hw)
  · exact Or.inr (hX.mem_iUnion_image2_concatUnstableRecords_of_chain hx0 hxc hne hz hy hw hc)

end Split

/-! ### The Latour cells and their composition maps -/

section Cells

variable (c : ι → ℝ)

/-- **The Latour cell of `x`**: the records of the broken half-trajectories leaving `x`, on the
levels of `c` below `f x`. For a Morse function, a Morse–Smale pseudo-gradient, a critical point `x`
and countably many regular levels, it is the closure of the records of the unstable manifold of `x`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.closure_morseUnstableRecords`). With too few levels
this need not be the Latour cell of Barraud, Damian, Humilière and Oancea, since a record then need
not determine the broken trajectory; see the introduction of this file. -/
def morseLatourCell (x : M) : Set (M × (c ⁻¹' Iio (f x) → M)) :=
  hX.morseBrokenUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c)

/-- **The boundary of the Latour cell of `x`**: its broken half-trajectories that are not
unbroken, that is, whose records are not the records of points of the unstable manifold of `x`. -/
def morseLatourCellBoundary (x : M) : Set (hX.morseLatourCell c x) :=
  {yw | (yw : M × (c ⁻¹' Iio (f x) → M)) ∉
    hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c)}

variable {hX c}

/-- Membership in a Latour cell. -/
@[simp]
theorem mem_morseLatourCell {x : M} {yw : M × (c ⁻¹' Iio (f x) → M)} :
    yw ∈ hX.morseLatourCell c x ↔
      yw ∈ hX.morseBrokenUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) :=
  Iff.rfl

/-- A broken half-trajectory leaving `x` ends at a point of value at most `f x`. -/
theorem apply_fst_morseLatourCell_le {x : M} (w : hX.morseLatourCell c x) :
    f w.val.1 ≤ f x :=
  hX.value_fst_le_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 w.property)

variable (hX c) in
/-- **The constant half-trajectory at a critical point lies in its Latour cell.** -/
theorem mk_self_mem_morseLatourCell {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) :
    (p, fun _ ↦ p) ∈ hX.morseLatourCell c p :=
  mem_morseLatourCell.2 <| hX.mk_self_mem_morseBrokenUnstableRecords hp fun i ↦ le_of_lt i.property

/-- Membership in the boundary of a Latour cell. -/
@[simp]
theorem mem_morseLatourCellBoundary {x : M} {yw : hX.morseLatourCell c x} :
    yw ∈ hX.morseLatourCellBoundary c x ↔ (yw : M × (c ⁻¹' Iio (f x) → M)) ∉
      hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) :=
  Iff.rfl

/-- A point of a Latour cell lies outside the boundary exactly when it records an unbroken
half-trajectory. -/
theorem notMem_morseLatourCellBoundary {x : M} {yw : hX.morseLatourCell c x} :
    yw ∉ hX.morseLatourCellBoundary c x ↔ (yw : M × (c ⁻¹' Iio (f x) → M)) ∈
      hX.morseUnstableRecords x ((c ⁻¹' Iio (f x)).domRestrict c) :=
  not_not

/-- **The Latour cells are compact.** For a Morse function, a Morse–Smale pseudo-gradient and
countably many levels `c` containing no critical point, the Latour cell of every point is compact
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCompact_morseBrokenUnstableRecords`). -/
theorem IsMorseSmale.isCompact_morseLatourCell [Countable ι] (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (x : M) :
    IsCompact (hX.morseLatourCell c x) :=
  h.isCompact_morseBrokenUnstableRecords hf (fun i y hy ↦ hreg i y hy) fun i ↦ i.property

/-- **The Latour cells are compact spaces**, the `CompactSpace` form of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isCompact_morseLatourCell`. -/
theorem IsMorseSmale.compactSpace_morseLatourCell [Countable ι] (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hreg : ∀ i y, f y = c i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (x : M) :
    CompactSpace (hX.morseLatourCell c x) :=
  isCompact_iff_compactSpace.1 (h.isCompact_morseLatourCell hf hreg x)

end Cells

section Comp

variable {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

/-- **The composition maps of the Latour cells**, indexed by the critical points of `f`: a broken
trajectory from `x` to `y` followed by a broken half-trajectory leaving `y`, concatenated at `y`. -/
noncomputable def morseLatourCellComp (x y : criticalPoints 𝓘(ℝ, E) f) :
    C(hX.morseBrokenTrajectorySpace c x y × hX.morseLatourCell c y, hX.morseLatourCell c x) :=
  (hX.morseUnstableRecordsConcat fun i ↦ hc i y).comp
    ((ContinuousMap.inclusion (morseBrokenTrajectorySpace_subset _ _)).prodMap
      (ContinuousMap.id _))

/-- The record underlying a composite: the end of the half-trajectory, and the concatenation of the
records. -/
@[simp]
theorem coe_morseLatourCellComp_apply (x y : criticalPoints 𝓘(ℝ, E) f)
    (w : hX.morseBrokenTrajectorySpace c x y × hX.morseLatourCell c y) :
    (hX.morseLatourCellComp hc x y w : M × (c ⁻¹' Iio (f x) → M)) =
      ((w.2 : M × (c ⁻¹' Iio (f y) → M)).1, concatUnstableRecords c (fun i ↦ hc i y) w.1.val
        (w.2 : M × (c ⁻¹' Iio (f y) → M)).2) :=
  (rfl)

variable {hX} in
/-- A composite ends where its second factor does. -/
theorem fst_morseLatourCellComp {x z : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) :
    (hX.morseLatourCellComp hc x z w).val.1 = w.2.val.1 := by
  rw [coe_morseLatourCellComp_apply]

variable {hX} in
/-- Above the level of `z`, the recorded points of a composite at `z` are those of the first
factor. -/
theorem snd_apply_morseLatourCellComp_of_lt {x z : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) {i : c ⁻¹' Iio (f x)}
    (hi : f z < c i) :
    (hX.morseLatourCellComp hc x z w).val.2 i = w.1.val ⟨i, hi, i.property⟩ := by
  rw [coe_morseLatourCellComp_apply]
  exact concatUnstableRecords_of_lt (fun i ↦ hc i z) _ _ hi

variable {hX} in
/-- Below the level of `z`, the recorded points of a composite at `z` are those of the second
factor. -/
theorem snd_apply_morseLatourCellComp_of_gt {x z : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) {i : c ⁻¹' Iio (f x)}
    (hi : c i < f z) : (hX.morseLatourCellComp hc x z w).val.2 i = w.2.val.2 ⟨i, hi⟩ := by
  rw [coe_morseLatourCellComp_apply]
  exact concatUnstableRecords_of_gt (fun i ↦ hc i z) _ _ hi

/-- **The composition maps of the Latour cells are associative** with those of the trajectory
spaces, in the form of the hypothesis on the composition maps of a cell chain system
(`TauCeti.cubicalChainDifferential_cellChainSum`). -/
theorem morseLatourCellComp_assoc (x y z : criticalPoints 𝓘(ℝ, E) f)
    (a : hX.morseBrokenTrajectorySpace c x y) (b : hX.morseBrokenTrajectorySpace c y z)
    (d : hX.morseLatourCell c z) :
    hX.morseLatourCellComp hc x z (hX.morseBrokenTrajectorySpaceComp hc x y z (a, b), d) =
      hX.morseLatourCellComp hc x y (a, hX.morseLatourCellComp hc y z (b, d)) :=
  Subtype.ext <| Prod.ext rfl <| by
    simp only [coe_morseLatourCellComp_apply, coe_morseBrokenTrajectorySpaceComp_apply]
    exact concatUnstableRecords_assoc _ _
      (value_lt_of_mem_morseBrokenTrajectorySpace b.property).le _ _ _

variable {hX} in
/-- If the second factor of a composite breaks at `q`, so does the composite. -/
theorem mem_range_morseLatourCellComp_of_snd {x z q : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z} {b : hX.morseLatourCell c z}
    (hb : b ∈ range (hX.morseLatourCellComp hc z q)) :
    hX.morseLatourCellComp hc x z (a, b) ∈ range (hX.morseLatourCellComp hc x q) := by
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := hb
  exact ⟨(hX.morseBrokenTrajectorySpaceComp hc x z q (a, b₁), b₂),
    hX.morseLatourCellComp_assoc hc x z q a b₁ b₂⟩

/-- **The composition maps take values in the boundary.** If the levels of `c` are dense between
`f y` and `f x`, a broken trajectory from `x` to `y` followed by a broken half-trajectory leaving
`y` is a broken half-trajectory leaving `x` that is not unbroken. -/
theorem morseLatourCellComp_mem_morseLatourCellBoundary {x y : criticalPoints 𝓘(ℝ, E) f}
    (hdense : Ioo (f y) (f x) ⊆ closure (range c))
    (w : hX.morseBrokenTrajectorySpace c x y × hX.morseLatourCell c y) :
    hX.morseLatourCellComp hc x y w ∈ hX.morseLatourCellBoundary c x := by
  obtain ⟨i₀, hi₀⟩ := exists_mem_Ioo_of_Ioo_subset_closure_range
    (value_lt_of_mem_morseBrokenTrajectorySpace w.1.property) hdense
  rw [mem_morseLatourCellBoundary, coe_morseLatourCellComp_apply]
  exact concatUnstableRecords_notMem_morseUnstableRecords _ hi₀
    (mem_morseBrokenTrajectorySpace.1 w.1.property).2 w.2.property

/-- **A broken half-trajectory breaks first at a critical point.** A point of the boundary of the
Latour cell of `x` is the concatenation, at some critical point `z`, of an unbroken trajectory from
`x` to `z` and a broken half-trajectory leaving `z`: the point `z` is the end of the first
component. -/
theorem exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary
    {x : criticalPoints 𝓘(ℝ, E) f} {w : hX.morseLatourCell c x}
    (hw : w ∈ hX.morseLatourCellBoundary c x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseLatourCell c z),
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z ∧
        hX.morseLatourCellComp hc x z (a, b) = w := by
  obtain h | h := (hX.morseBrokenUnstableRecords_eq_union fun y hy i ↦
    hc i ⟨y, mem_criticalPoints_iff_mfderiv_eq_zero.2 hy⟩).subset (mem_morseLatourCell.1 w.property)
  · exact absurd h (mem_morseLatourCellBoundary.1 hw)
  obtain ⟨q, ⟨hq, hqx⟩, w₁, h₁, yw₂, h₂, heq⟩ := mem_iUnion₂.1 h
  exact ⟨⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 hq⟩,
    ⟨w₁, mem_morseBrokenTrajectorySpace.2 ⟨hqx.symm,
      hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords hqx.symm _ h₁⟩⟩,
    ⟨yw₂, mem_morseLatourCell.2 h₂⟩, notMem_morseBrokenTrajectorySpaceBoundary.2 h₁,
    Subtype.ext (by rw [coe_morseLatourCellComp_apply]; exact heq)⟩

variable {hX} in
include hc in
/-- **The boundary of a Latour cell ends below a lower critical value.** A broken half-trajectory
leaving `x` that breaks ends at a point of value at most `a`, when every critical value below `f x`
is at most `a`: after its first break, at a critical point `z` with `f z < f x`, the
half-trajectory descends from `z`. -/
theorem apply_fst_le_of_mem_morseLatourCellBoundary {x : criticalPoints 𝓘(ℝ, E) f} {a : ℝ}
    (ha : ∀ z ∈ criticalPoints 𝓘(ℝ, E) f, f z < f x → f z ≤ a) {w : hX.morseLatourCell c x}
    (hw : w ∈ hX.morseLatourCellBoundary c x) : f w.val.1 ≤ a := by
  obtain ⟨z, u, v, -, rfl⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
  rw [fst_morseLatourCellComp]
  exact (apply_fst_morseLatourCell_le v).trans
    (ha z z.property (value_lt_of_mem_morseBrokenTrajectorySpace u.property))

variable {hX} in
/-- **Induction on the first break of a half-trajectory.** A property of broken half-trajectories
holds for all of them if it holds for the unbroken ones, and passes from `b` to the half-trajectory
that runs along an unbroken trajectory `a` and then along `b`. -/
@[elab_as_elim]
theorem morseLatourCell_induction [Finite (criticalPoints 𝓘(ℝ, E) f)]
    {P : ∀ x : criticalPoints 𝓘(ℝ, E) f, hX.morseLatourCell c x → Prop}
    (unbroken : ∀ (x : criticalPoints 𝓘(ℝ, E) f) (w : hX.morseLatourCell c x),
      w ∉ hX.morseLatourCellBoundary c x → P x w)
    (comp : ∀ (x z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseLatourCell c z), a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z → P z b →
        P x (hX.morseLatourCellComp hc x z (a, b)))
    (x : criticalPoints 𝓘(ℝ, E) f) (w : hX.morseLatourCell c x) : P x w := by
  let r : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Prop := fun y x ↦ f y < f x
  have : IsTrans _ r := ⟨fun _ _ _ ↦ lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  induction x using (Finite.wellFounded_of_trans_of_irrefl r).induction with | _ x ih
  by_cases hw : w ∈ hX.morseLatourCellBoundary c x
  · obtain ⟨z, a, b, ha, rfl⟩ :=
      hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
    exact comp x z a b ha (ih z (value_lt_of_mem_morseBrokenTrajectorySpace a.property) b)
  · exact unbroken x w hw

/-- **A broken half-trajectory breaks last at a critical point.** When `f` has finitely many
critical points, a point of the boundary of the Latour cell of `x` is the concatenation, at some
critical point `z`, of a broken trajectory from `x` to `z` and an unbroken half-trajectory leaving
`z`: the point `z` is the start of the last component. -/
theorem exists_morseLatourCellComp_eq_and_notMem_morseLatourCellBoundary
    [Finite (criticalPoints 𝓘(ℝ, E) f)] {x : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseLatourCell c x} (hw : w ∈ hX.morseLatourCellBoundary c x) :
    ∃ (z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseLatourCell c z),
      hX.morseLatourCellComp hc x z (a, b) = w ∧ b ∉ hX.morseLatourCellBoundary c z := by
  -- Split `w` at its first break `z`, and split the rest at its last break.
  induction x, w using morseLatourCell_induction hc with
  | unbroken x w hwb => exact absurd hw hwb
  | comp x z a b _ ih => ?_
  by_cases hb : b ∈ hX.morseLatourCellBoundary c z
  · obtain ⟨y, a', b', rfl, hb'⟩ := ih hb
    exact ⟨y, hX.morseBrokenTrajectorySpaceComp hc x z y (a, a'), b',
      hX.morseLatourCellComp_assoc hc x z y a a' b', hb'⟩
  · exact ⟨z, a, b, rfl, hb⟩

/-- **A broken half-trajectory through a stable manifold first breaks there.** If every critical
value below `f x` lies below the level `c j`, a point of the boundary of the Latour cell of `x`
whose record on `c j` lies in the stable manifold of a critical point `q` is an unbroken trajectory
from `x` to `q` followed by a broken half-trajectory leaving `q`. -/
theorem exists_morseLatourCellComp_eq_of_apply_mem_stableSet
    {x q : criticalPoints 𝓘(ℝ, E) f} {j : c ⁻¹' Iio (f x)}
    (hj : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y < f x → f y < c j)
    {w : hX.morseLatourCell c x} (hw : w ∈ hX.morseLatourCellBoundary c x)
    (hq : (w : M × (c ⁻¹' Iio (f x) → M)).2 j ∈ hX.flow.stableSet q) :
    ∃ (a : hX.morseBrokenTrajectorySpace c x q) (b : hX.morseLatourCell c q),
      a ∉ hX.morseBrokenTrajectorySpaceBoundary c x q ∧
        hX.morseLatourCellComp hc x q (a, b) = w := by
  obtain ⟨z, a, b, ha, rfl⟩ :=
    hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
  have hzj : f z < c j := hj z z.property (value_lt_of_mem_morseBrokenTrajectorySpace a.property)
  obtain ⟨p, hp, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  rw [coe_morseLatourCellComp_apply] at hq
  dsimp only at hq
  rw [concatUnstableRecords_of_lt _ _ _ hzj] at hq
  obtain ⟨-, t, ht⟩ := hap ⟨j, hzj, j.property⟩
  obtain rfl : z = q := Subtype.ext <| by
    by_contra hne
    exact (Flow.disjoint_stableSet hne).notMem_of_mem_left
      ((Flow.apply_mem_stableSet_iff _ t).2 hp.2) (ht ▸ hq)
  exact ⟨a, b, ha, rfl⟩

/-- **The boundary of a Latour cell is the union of the images of the composition maps.** If no
level of `c` is a critical value and the levels are dense between the value at `x` and the values
at the other critical points, a point of the Latour cell of `x` lies in its boundary exactly when it
is a broken trajectory from `x` to some critical point `y` followed by a broken half-trajectory
leaving `y`. -/
theorem morseLatourCellBoundary_eq_iUnion_range (x : criticalPoints 𝓘(ℝ, E) f)
    (hdense : ∀ y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c)) :
    hX.morseLatourCellBoundary c x = ⋃ y, range (hX.morseLatourCellComp hc x y) := by
  refine subset_antisymm (fun yw hyw ↦ ?_) (iUnion_subset fun y ↦ range_subset_iff.2
    (hX.morseLatourCellComp_mem_morseLatourCellBoundary hc (hdense y)))
  obtain ⟨z, a, b, -, h⟩ := hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hyw
  exact mem_iUnion.2 ⟨z, (a, b), h⟩

end Comp

/-! ### The trivial half-trajectory -/

section Base

variable (c : ι → ℝ)

/-- **The trivial half-trajectory at a critical point** `x`, which stays at `x`: the end `x` with
every record equal to `x`, as an unbroken point of the Latour cell of `x`. -/
def morseLatourCellBase (x : criticalPoints 𝓘(ℝ, E) f) : hX.morseLatourCell c x :=
  ⟨((x : M), fun _ ↦ (x : M)),
    hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
      (hX.mem_morseUnstableRecords.2 ⟨hX.mem_unstableSet_self x.property,
        fun i ↦ (hX.upperLevelPoint_of_le i.property.le).symm⟩)⟩

/-- The trivial half-trajectory at `x` ends at `x`, with every record equal to `x`. -/
@[simp]
theorem coe_morseLatourCellBase (x : criticalPoints 𝓘(ℝ, E) f) :
    (hX.morseLatourCellBase c x : M × (c ⁻¹' Iio (f x) → M)) = ((x : M), fun _ ↦ (x : M)) :=
  (rfl)

end Base

/-! ### The unbroken half-trajectories -/

section Unbroken

variable (c : ι → ℝ)

/-- **The unbroken half-trajectory ending at a point of the unstable manifold**: the record of the
unbroken half-trajectory leaving `x` and ending at a point `q` of `W^u(x)`, as a point of the Latour
cell of `x`. -/
noncomputable def morseLatourCellOfMemUnstableSet {x q : M} (hq : q ∈ hX.flow.unstableSet x) :
    hX.morseLatourCell c x :=
  ⟨(q, fun i : c ⁻¹' Iio (f x) ↦ hX.upperLevelPoint (c i) q), mem_morseLatourCell.2 <|
    hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
      (hX.mk_mem_morseUnstableRecords hq _)⟩

/-- The unbroken half-trajectory ending at `q` ends at `q`, with its records the points of the
trajectory of `q` on the levels. -/
@[simp]
theorem coe_morseLatourCellOfMemUnstableSet {x q : M} (hq : q ∈ hX.flow.unstableSet x) :
    (hX.morseLatourCellOfMemUnstableSet c hq : M × (c ⁻¹' Iio (f x) → M)) =
      (q, fun i : c ⁻¹' Iio (f x) ↦ hX.upperLevelPoint (c i) q) :=
  (rfl)

/-- The unbroken half-trajectory ending at a point of `W^u(x)` is not in the boundary of the Latour
cell of `x`. -/
theorem morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary {x q : M}
    (hq : q ∈ hX.flow.unstableSet x) :
    hX.morseLatourCellOfMemUnstableSet c hq ∉ hX.morseLatourCellBoundary c x :=
  notMem_morseLatourCellBoundary.2 (hX.mk_mem_morseUnstableRecords hq _)

variable {c}

/-- A point of the Latour cell of `x` outside its boundary ends at a point of `W^u(x)`. -/
theorem fst_mem_unstableSet_of_notMem_morseLatourCellBoundary {x : M}
    {w : hX.morseLatourCell c x} (hw : w ∉ hX.morseLatourCellBoundary c x) :
    (w : M × (c ⁻¹' Iio (f x) → M)).1 ∈ hX.flow.unstableSet x :=
  (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hw)).1

/-- The records of a point of the Latour cell of `x` outside its boundary are the points of the
trajectory of its end point on the levels. -/
theorem apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary {x : M}
    {w : hX.morseLatourCell c x} (hw : w ∉ hX.morseLatourCellBoundary c x)
    (i : c ⁻¹' Iio (f x)) :
    (w : M × (c ⁻¹' Iio (f x) → M)).2 i =
      hX.upperLevelPoint (c i) (w : M × (c ⁻¹' Iio (f x) → M)).1 := by
  simpa only [Set.domRestrict_apply] using
    (hX.mem_morseUnstableRecords.1 (notMem_morseLatourCellBoundary.1 hw)).2 i

/-- **A point of the Latour cell outside its boundary is unbroken**: it is the unbroken
half-trajectory `TauCeti.IsAdaptedPseudoGradient.morseLatourCellOfMemUnstableSet` ending at its end
point, the converse of
`TauCeti.IsAdaptedPseudoGradient.morseLatourCellOfMemUnstableSet_notMem_morseLatourCellBoundary`
(the end point lies in `W^u(x)` by
`TauCeti.IsAdaptedPseudoGradient.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary`). -/
theorem eq_morseLatourCellOfMemUnstableSet_of_notMem_morseLatourCellBoundary {x : M}
    {w : hX.morseLatourCell c x} (hw : w ∉ hX.morseLatourCellBoundary c x) :
    w = hX.morseLatourCellOfMemUnstableSet c
      (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw) :=
  Subtype.ext <| Prod.ext rfl
    (funext (hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hw))

end Unbroken

end IsAdaptedPseudoGradient

end TauCeti
