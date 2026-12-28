/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelPath
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality

/-!
# Sliding along the trajectories into a Latour cell

Let `f` be a Morse function on a compact boundaryless manifold, with an adapted pseudo-gradient,
and record broken half-trajectories on the levels of a family `c` that avoids the critical values.
Every critical point `x` carries the **trivial half-trajectory** `(x, (x)ᵢ)`, which stays at `x`,
as a point of its Latour cell `Ū(x)` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`, in
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic`).

A broken trajectory `ρ` from `x` to `r` **stopped at a level `τ`**
(`TauCeti.IsAdaptedPseudoGradient.morseStopRecord`) is the broken half-trajectory that runs along
`ρ` down to its point on the level `τ` (`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`) and
stops there; its records are the points of `ρ` on the levels `max τ (c i)`. Stopped at the level
of `r`, it is `ρ` followed by the trivial half-trajectory at `r`.

For a second critical point `z`, putting a broken trajectory `w` from `x` to `z` in front of the
trivial half-trajectory at `z` is the composition map `κ (w, (z, (z)ᵢ))` of the Latour cells
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`), a map `L(x, z) → Ū(x)` into the boundary
of `Ū(x)`. When no trajectory from `x` to `z` breaks, this map is homotopic to the constant map at
the trivial half-trajectory at `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellSlide`): at
time `t` the half-trajectory is `w` stopped at the level `f x - t (f x - f z)`. At `t = 0` the
half-trajectory stays at `x`; at `t = 1` it is all of `w`, followed by `z`. The stopped records
depend continuously on the trajectory and the level together
(`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseStopRecord`), so this is a homotopy.

This is the deformation that contracts the face `L(x, z) × {(z, (z)ᵢ)}` of the Latour cell of `x`
to a point. It is what the cell chain systems of the Latour cells need when the face is the only
one: the cell sum of `x` is then the push-forward of a cycle of `L(x, z)` along the composition
map, which the homotopy makes a boundary.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseStopRecord`: a broken trajectory stopped at a level, as a record of a broken
  half-trajectory.
* `morseLatourCellSlide`: the homotopy from the constant map at the trivial half-trajectory at `x`
  to `w ↦ κ (w, (z, (z)ᵢ))`, sliding along the trajectories from `x` to `z`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.continuousOn_morseStopRecord`: the stopped records depend
  continuously on the broken trajectory and the level together.
* `TauCeti.IsAdaptedPseudoGradient.morseStopRecord_morseBrokenTrajectorySpaceComp`: a composite
  of broken trajectories stopped below its break is the first one followed by the second one
  stopped there.
* `TauCeti.IsAdaptedPseudoGradient.coe_morseLatourCellComp_morseLatourCellBase`: a trajectory
  followed by the trivial half-trajectory at its end is the trajectory stopped at its end.
* `TauCeti.IsAdaptedPseudoGradient.coe_morseLatourCellSlide_apply`: the half-trajectory of the
  slide at time `t`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the Latour cells and
  the fibration theorem).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### Stopping a broken trajectory on a level -/

section Stop

variable {c : ι → ℝ}

variable (c) in
/-- The broken half-trajectory that runs along the broken trajectory from `x` to `r` recorded by
`ρ` down to the level `τ` and stops there, as a record on the levels of `c` below `f x`: its end is
the point of `ρ` on the level `τ`, and its point on the level `c i` is the point of `ρ` on the level
`max τ (c i)`. -/
def morseStopRecord (x r : M) (ρ : c ⁻¹' Ioo (f r) (f x) → M) (τ : ℝ) :
    M × (c ⁻¹' Iio (f x) → M) :=
  (hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ τ,
    fun i ↦ hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (max τ (c i)))

/-- The end of a stopped record is the point of the broken trajectory on the level of the stop. -/
theorem morseStopRecord_fst (x r : M) (ρ : c ⁻¹' Ioo (f r) (f x) → M) (τ : ℝ) :
    (hX.morseStopRecord c x r ρ τ).1 =
      hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ τ :=
  (rfl)

/-- The point of a stopped record on the level `c i` is the point of the broken trajectory on the
level `max τ (c i)`. -/
theorem morseStopRecord_snd_apply (x r : M) (ρ : c ⁻¹' Ioo (f r) (f x) → M) (τ : ℝ)
    (i : c ⁻¹' Iio (f x)) :
    (hX.morseStopRecord c x r ρ τ).2 i =
      hX.morseLevelPoint x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ρ (max τ (c i)) :=
  (rfl)

variable {hX} (hf : IsMorse 𝓘(ℝ, E) f) {x r : M} (hdense : Ioo (f r) (f x) ⊆ closure (range c))
  {ρ : c ⁻¹' Ioo (f r) (f x) → M}
  (hρ : ρ ∈ hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c))

include hf hdense in
/-- The stopped records depend continuously on the broken trajectory and the level together. -/
theorem continuousOn_morseStopRecord :
    ContinuousOn (fun q : (c ⁻¹' Ioo (f r) (f x) → M) × ℝ ↦ hX.morseStopRecord c x r q.1 q.2)
      (hX.morseBrokenTrajectoryRecords x r ((c ⁻¹' Ioo (f r) (f x)).domRestrict c) ×ˢ univ) := by
  have hL := hX.continuousOn_morseLevelPoint hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
  refine hL.prodMk (continuousOn_pi.2 fun i ↦ ?_)
  exact hL.comp (f := fun q : (c ⁻¹' Ioo (f r) (f x) → M) × ℝ ↦ (q.1, max q.2 (c i)))
    (continuous_fst.prodMk (continuous_snd.max continuous_const)).continuousOn
    fun q hq ↦ ⟨(mem_prod.1 hq).1, mem_univ _⟩

include hρ in
/-- The end of a stopped record lies on the level at which it stops. -/
theorem apply_morseStopRecord_fst {τ : ℝ} (hτ : τ ∈ Icc (f r) (f x)) :
    f (hX.morseStopRecord c x r ρ τ).1 = τ :=
  hX.apply_morseLevelPoint hρ hτ

include hf hdense hρ in
/-- Above the level at which it stops, a stopped record reads the broken trajectory. -/
theorem morseStopRecord_snd_of_lt {τ : ℝ} (j : c ⁻¹' Ioo (f r) (f x)) (hτ : τ < c j) :
    (hX.morseStopRecord c x r ρ τ).2 ⟨j, j.property.2⟩ = ρ j := by
  rw [morseStopRecord_snd_apply, max_eq_right hτ.le]
  exact hX.morseLevelPoint_apply_level hf
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense) hρ j

include hρ in
/-- Stopped at the level of `r` or below, a stopped record ends at `r`. -/
theorem morseStopRecord_fst_of_le_apply {τ : ℝ} (hτ : τ ≤ f r) :
    (hX.morseStopRecord c x r ρ τ).1 = r :=
  hX.morseLevelPoint_of_le_apply hρ hτ

/-- At or above the level of `x`, a stopped record is the trivial half-trajectory at `x`. -/
theorem morseStopRecord_of_apply_le {τ : ℝ} (hτ : f x ≤ τ) :
    hX.morseStopRecord c x r ρ τ = ((x : M), fun _ ↦ (x : M)) :=
  Prod.ext (hX.morseLevelPoint_of_apply_le hτ)
    (funext fun _ ↦ hX.morseLevelPoint_of_apply_le (le_max_of_le_left hτ))

end Stop

/-! ### Stopping a composite of broken trajectories -/

section StopComp

variable {c : ι → ℝ} {hX} (hf : IsMorse 𝓘(ℝ, E) f)
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)

include hf hc in
/-- **Stopping a composite below its break.** A broken trajectory `ρ₁ ⋆ ρ₂` from `x` through `z`
to `r`, stopped at a level `τ ≤ f z`, is `ρ₁` followed by `ρ₂` stopped at `τ`. -/
theorem morseStopRecord_morseBrokenTrajectorySpaceComp {x z r : criticalPoints 𝓘(ℝ, E) f}
    (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
    (ρ₁ : hX.morseBrokenTrajectorySpace c x z) (ρ₂ : hX.morseBrokenTrajectorySpace c z r)
    {τ : ℝ} (hτ : τ ≤ f z) :
    hX.morseStopRecord c x r (hX.morseBrokenTrajectorySpaceComp hc x z r (ρ₁, ρ₂)) τ =
      ((hX.morseStopRecord c z r ρ₂ τ).1, concatUnstableRecords c (fun i ↦ hc i z) ρ₁.val
        (hX.morseStopRecord c z r ρ₂ τ).2) := by
  have hρ₁ := (mem_morseBrokenTrajectorySpace.1 ρ₁.property).2
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [morseStopRecord_fst]
    exact hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hdense x r) (hdense z r) hf
      (ρ₁, ρ₂) hτ
  dsimp only
  rcases (hc i z).lt_or_gt with hi | hi
  · -- Below the level of `z`, the stopped records are those of `ρ₂`.
    rw [concatUnstableRecords_of_gt _ _ _ hi, morseStopRecord_snd_apply, morseStopRecord_snd_apply]
    exact hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_ge hc (hdense x r) (hdense z r) hf
      (ρ₁, ρ₂) (max_le hτ hi.le)
  · -- Above the level of `z`, they are the records of `ρ₁`.
    rw [concatUnstableRecords_of_lt _ _ _ hi, morseStopRecord_snd_apply,
      max_eq_right (hτ.trans hi.le),
      hX.morseLevelPoint_morseBrokenTrajectorySpaceComp_of_le hc (hdense x r) (hdense x z) hf
        (ρ₁, ρ₂) hi.le]
    exact hX.morseLevelPoint_apply_level hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x z)) hρ₁ ⟨i, hi, i.property⟩

end StopComp

/-! ### Sliding along the trajectories -/

section Slide

variable {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hf : IsMorse 𝓘(ℝ, E) f) {x z : criticalPoints 𝓘(ℝ, E) f}
  (hdense : Ioo (f z) (f x) ⊆ closure (range c))
  (hxz : hX.morseBrokenTrajectorySpaceBoundary c x z = ∅)

/-- The level `a - t (a - b)` of the slide at time `t`, from `a` at `t = 0` to `b` at `t = 1`. -/
private def slideLevel (a b : ℝ) (t : I) : ℝ :=
  a - t * (a - b)

/-- The level of the slide lies between the levels of the ends. -/
private theorem slideLevel_mem_Icc {a b : ℝ} (hba : b < a) (t : I) :
    slideLevel a b t ∈ Icc b a := by
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.le_one t
  constructor <;> simp only [slideLevel] <;> nlinarith

include hf hdense in
/-- **Following a trajectory into `z` and staying at `z` is stopping it at `z`.** The composite of
a broken trajectory `w` from `x` to `z` with the trivial half-trajectory at `z` is `w` stopped at
the level of `z`. -/
theorem coe_morseLatourCellComp_morseLatourCellBase (w : hX.morseBrokenTrajectorySpace c x z) :
    (hX.morseLatourCellComp hc x z (w, hX.morseLatourCellBase c z) : M × (c ⁻¹' Iio (f x) → M)) =
      hX.morseStopRecord c x z w (f z) := by
  have hw := (mem_morseBrokenTrajectorySpace.1 w.property).2
  rw [coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  refine Prod.ext (hX.morseStopRecord_fst_of_le_apply hw le_rfl).symm (funext fun i ↦ ?_)
  dsimp only
  rcases (hc i z).lt_or_gt with hi | hi
  · rw [concatUnstableRecords_of_gt _ _ _ hi, morseStopRecord_snd_apply, max_eq_left hi.le]
    exact (hX.morseLevelPoint_of_le_apply hw le_rfl).symm
  · rw [concatUnstableRecords_of_lt _ _ _ hi]
    exact (hX.morseStopRecord_snd_of_lt hf hdense hw ⟨i, hi, i.property⟩ hi).symm

include hc hf hdense hxz in
/-- The half-trajectory of the slide lies in the Latour cell of `x`. -/
private theorem morseStopRecord_slideLevel_mem (q : I × hX.morseBrokenTrajectorySpace c x z) :
    hX.morseStopRecord c x z q.2.val (slideLevel (f x) (f z) q.1) ∈ hX.morseLatourCell c x := by
  obtain ⟨t, w⟩ := q
  have hw := morseBrokenTrajectorySpace_subset _ _ w.property
  have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  have hzx := value_lt_of_mem_morseBrokenTrajectorySpace w.property
  have hne : (x : M) ≠ z := (mem_morseBrokenTrajectorySpace.1 w.property).1
  have hx := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
  have hz := mem_criticalPoints_iff_mfderiv_eq_zero.1 z.property
  -- No trajectory from `x` to `z` breaks.
  have hwu : (w : c ⁻¹' Ioo (f z) (f x) → M) ∈
      hX.morseTrajectoryRecords x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c) :=
    notMem_morseBrokenTrajectorySpaceBoundary.1 (hxz ▸ notMem_empty w)
  have ha := slideLevel_mem_Icc hzx t
  set a := slideLevel (f x) (f z) t
  rcases eq_or_lt_of_le ha.1 with haz | haz
  · -- At the level of `z` the slide is a composite.
    rw [← haz, ← hX.coe_morseLatourCellComp_morseLatourCellBase hc hf hdense w]
    exact Subtype.property _
  -- Above the level of `z` the slide is unbroken.
  have hb (i : c ⁻¹' Iio (f x)) : max a (c i) ∈ Icc (f z) (f x) :=
    ⟨le_max_of_le_left ha.1, max_le ha.2 (le_of_lt i.property)⟩
  rcases eq_or_lt_of_le ha.2 with hax | hax
  · -- At the level of `x` the slide is the trivial half-trajectory at `x`.
    rw [morseStopRecord_of_apply_le hax.ge, ← coe_morseLatourCellBase]
    exact Subtype.property _
  -- Strictly between the levels, the point lies on a trajectory from `x` to `z`.
  have hyu := hX.morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf hdense' hx hz hne hwu
    ⟨haz, hax⟩
  -- The slide is unbroken: each record is the point of the orbit through the end on the level
  -- `max a (c i)`, its upper level point.
  rw [mem_morseLatourCell]
  refine hX.morseUnstableRecords_subset_morseBrokenUnstableRecords (fun i ↦ i.property)
    (hX.mem_morseUnstableRecords.2 ⟨hyu.1, fun i ↦ ?_⟩)
  have hbi : max a (c i) ∈ Ioo (f z) (f x) :=
    ⟨haz.trans_le (le_max_left _ _), max_lt hax i.property⟩
  obtain ⟨s, hs⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hyu hbi.1 hbi.2).exists
  refine (hX.upperLevelPoint_eq_of_apply_eq_max hyu.1 i.property (t := s) ?_ ?_).symm
  · rw [morseStopRecord_snd_apply, ← hs, hX.morseLevelPoint_apply_flow hf hdense' hw ha
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hne hyu) s]
  · rw [morseStopRecord_snd_apply, hX.apply_morseLevelPoint hw (hb i),
      hX.apply_morseLevelPoint hw ha]

/-- **Sliding along the trajectories from `x` to `z`.** Let no level of `c` be a critical value,
let the levels be dense between `f z` and `f x`, and let no trajectory from `x` to `z` break. Then
the map `w ↦ κ (w, (z, (z)ᵢ))`, putting a trajectory from `x` to `z` in front of the trivial
half-trajectory at `z`, is homotopic in the Latour cell of `x` to the constant map at the trivial
half-trajectory at `x`. At time `t` the half-trajectory runs along `w` down to the level
`f x - t (f x - f z)` (`TauCeti.IsAdaptedPseudoGradient.coe_morseLatourCellSlide_apply`). -/
def morseLatourCellSlide :
    (ContinuousMap.const (hX.morseBrokenTrajectorySpace c x z)
        (hX.morseLatourCellBase c x)).Homotopy ((hX.morseLatourCellComp hc x z).comp
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (hX.morseLatourCellBase c z)))) where
  toFun q := ⟨hX.morseStopRecord c x z q.2.val (slideLevel (f x) (f z) q.1),
    hX.morseStopRecord_slideLevel_mem hc hf hdense hxz q⟩
  continuous_toFun := by
    have hlev : Continuous fun q : I × hX.morseBrokenTrajectorySpace c x z ↦
        slideLevel (f x) (f z) q.1 := by
      unfold slideLevel
      fun_prop
    exact ((continuousOn_morseStopRecord hf hdense).comp_continuous
      ((continuous_subtypeVal.comp continuous_snd).prodMk hlev)
      fun q ↦ ⟨morseBrokenTrajectorySpace_subset _ _ q.2.property, mem_univ _⟩).subtype_mk _
  map_zero_left w := Subtype.ext <|
    (morseStopRecord_of_apply_le (by simp [slideLevel])).trans (hX.coe_morseLatourCellBase c x).symm
  map_one_left w := Subtype.ext <|
    (congrArg (hX.morseStopRecord c x z w) (by simp [slideLevel])).trans
      (hX.coe_morseLatourCellComp_morseLatourCellBase hc hf hdense w).symm

/-- **The half-trajectory of the slide at time `t`** runs along `w` down to its point on the level
`f x - t (f x - f z)`, recording the points of `w` on the levels `max (f x - t (f x - f z)) (c i)`.
-/
@[simp]
theorem coe_morseLatourCellSlide_apply (t : I) (w : hX.morseBrokenTrajectorySpace c x z) :
    (hX.morseLatourCellSlide hc hf hdense hxz (t, w) : M × (c ⁻¹' Iio (f x) → M)) =
      (hX.morseLevelPoint x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c) w (f x - t * (f x - f z)),
        fun i : c ⁻¹' Iio (f x) ↦ hX.morseLevelPoint x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c)
          w (max (f x - t * (f x - f z)) (c i))) :=
  (rfl)

end Slide

end IsAdaptedPseudoGradient

end TauCeti
