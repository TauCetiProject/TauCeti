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
as a point of its Latour cell `Ū(x)` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellBase`).

For a second critical point `z`, putting a broken trajectory `w` from `x` to `z` in front of the
trivial half-trajectory at `z` is the composition map `κ (w, (z, (z)ᵢ))` of the Latour cells
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`), a map `L(x, z) → Ū(x)` into the boundary
of `Ū(x)`. When no trajectory from `x` to `z` breaks, this map is homotopic to the constant map at
the trivial half-trajectory at `x` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCellSlide`): at
time `t` the half-trajectory runs along `w` from `x` down to its point on the level
`f x - t (f x - f z)`, the point of `w` on that level
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`), and its records are the points of `w` on the
levels `max (f x - t (f x - f z)) (c i)`. At `t = 0` the half-trajectory stays at `x`; at `t = 1`
it is all of `w`, followed by `z`. The records depend continuously on the trajectory and the level
together (`TauCeti.IsAdaptedPseudoGradient.continuousOn_morseLevelPoint`), so this is a homotopy.

This is the deformation that contracts the face `L(x, z) × {(z, (z)ᵢ)}` of the Latour cell of `x`
to a point. It is what the cell chain systems of the Latour cells need when the face is the only
one: the cell sum of `x` is then the push-forward of a cycle of `L(x, z)` along the composition
map, which the homotopy makes a boundary.

## Main definitions

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLatourCellBase`: the trivial half-trajectory at a critical point, as a point of its Latour
  cell.
* `morseLatourCellSlide`: the homotopy from the constant map at the trivial half-trajectory at `x`
  to `w ↦ κ (w, (z, (z)ᵢ))`, sliding along the trajectories from `x` to `z`.

## Main results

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

/-! ### The trivial half-trajectory -/

section Base

variable (c : ι → ℝ)

/-- **The trivial half-trajectory at a critical point** `x`, which stays at `x`: the end `x` with
every record equal to `x`, as a point of the Latour cell of `x`. -/
def morseLatourCellBase (x : criticalPoints 𝓘(ℝ, E) f) : hX.morseLatourCell c x :=
  ⟨((x : M), fun _ ↦ (x : M)), by
    have hx := mem_criticalPoints_iff_mfderiv_eq_zero.1 x.property
    rw [mem_morseLatourCell, mem_morseBrokenUnstableRecords]
    exact ⟨0, fun _ ↦ x, Fin.elim0, rfl, fun _ ↦ hx,
      fun j ↦ j.elim0, fun j ↦ j.elim0, hX.mem_unstableSet_self x.property, fun i ↦
        ⟨(max_eq_left i.property.le).symm, Or.inr ⟨0, hX.flow_apply_of_mfderiv_eq_zero hx 0⟩⟩⟩⟩

/-- The trivial half-trajectory at `x` ends at `x`, with every record equal to `x`. -/
@[simp]
theorem coe_morseLatourCellBase (x : criticalPoints 𝓘(ℝ, E) f) :
    (hX.morseLatourCellBase c x : M × (c ⁻¹' Iio (f x) → M)) = ((x : M), fun _ ↦ (x : M)) :=
  (rfl)

end Base

/-! ### Sliding along the trajectories -/

section Slide

variable {c : ι → ℝ} (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hf : IsMorse 𝓘(ℝ, E) f) {x z : criticalPoints 𝓘(ℝ, E) f}
  (hdense : Ioo (f z) (f x) ⊆ closure (range c))
  (hxz : hX.morseBrokenTrajectorySpaceBoundary c x z = ∅)

/-- The level `a - t (a - b)` of the slide at time `t`, from `a` at `t = 0` to `b` at `t = 1`. -/
private def slideLevel (a b : ℝ) (t : I) : ℝ :=
  a - t * (a - b)

/-- The half-trajectory of the slide at time `t` along the trajectory `w`: the point of `w` on
the level of the slide, with the points of `w` on the levels `max (level) (c i)` as records. -/
private def slideRecord (x z : criticalPoints 𝓘(ℝ, E) f)
    (q : I × hX.morseBrokenTrajectorySpace c x z) : M × (c ⁻¹' Iio (f x) → M) :=
  (hX.morseLevelPoint x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c) q.2.val
      (slideLevel (f x) (f z) q.1),
    fun i ↦ hX.morseLevelPoint x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c) q.2.val
      (max (slideLevel (f x) (f z) q.1) (c i)))

/-- The level of the slide lies between the levels of the ends. -/
private theorem slideLevel_mem_Icc {a b : ℝ} (hba : b < a) (t : I) :
    slideLevel a b t ∈ Icc b a := by
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.le_one t
  constructor <;> simp only [slideLevel] <;> nlinarith

include hf hdense in
/-- At the level of `z`, the slide is the trajectory followed by the trivial half-trajectory at
`z`. -/
private theorem slideRecord_eq_of_slideLevel_eq (w : hX.morseBrokenTrajectorySpace c x z) {t : I}
    (ht : slideLevel (f x) (f z) t = f z) :
    hX.slideRecord x z (t, w) =
      (hX.morseLatourCellComp hc x z (w, hX.morseLatourCellBase c z) :
        M × (c ⁻¹' Iio (f x) → M)) := by
  have hw := morseBrokenTrajectorySpace_subset _ _ w.property
  have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
  rw [coe_morseLatourCellComp_apply, coe_morseLatourCellBase]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · exact (congrArg _ ht).trans (hX.morseLevelPoint_of_le_apply hw le_rfl)
  · simp only [slideRecord, ht]
    rcases lt_or_gt_of_ne (hc i z) with h | h
    · rw [concatUnstableRecords_of_gt _ _ _ h, max_eq_left h.le]
      exact hX.morseLevelPoint_of_le_apply hw le_rfl
    · rw [concatUnstableRecords_of_lt _ _ _ h, max_eq_right h.le]
      exact hX.morseLevelPoint_apply_level hf hdense' hw ⟨i, h, i.property⟩

/-- At the level of `x`, the slide is the trivial half-trajectory at `x`. -/
private theorem slideRecord_eq_of_slideLevel_eq_left (w : hX.morseBrokenTrajectorySpace c x z)
    {t : I} (ht : slideLevel (f x) (f z) t = f x) :
    hX.slideRecord x z (t, w) = (hX.morseLatourCellBase c x : M × (c ⁻¹' Iio (f x) → M)) :=
  Prod.ext (hX.morseLevelPoint_of_apply_le ht.ge)
    (funext fun _ ↦ hX.morseLevelPoint_of_apply_le (le_max_of_le_left ht.ge))

include hc hf hdense hxz in
/-- The half-trajectory of the slide lies in the Latour cell of `x`. -/
private theorem slideRecord_mem (q : I × hX.morseBrokenTrajectorySpace c x z) :
    hX.slideRecord x z q ∈ hX.morseLatourCell c x := by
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
  set a := slideLevel (f x) (f z) t with ha_def
  rcases eq_or_lt_of_le ha.1 with haz | haz
  · -- At the level of `z` the slide is a composite.
    rw [hX.slideRecord_eq_of_slideLevel_eq hc hf hdense w haz.symm]
    exact Subtype.property _
  -- Above the level of `z` the slide is unbroken.
  have hb (i : c ⁻¹' Iio (f x)) : max a (c i) ∈ Icc (f z) (f x) :=
    ⟨le_max_of_le_left ha.1, max_le ha.2 (le_of_lt i.property)⟩
  rcases eq_or_lt_of_le ha.2 with hax | hax
  · -- At the level of `x` the slide is the trivial half-trajectory at `x`.
    rw [hX.slideRecord_eq_of_slideLevel_eq_left w hax]
    exact Subtype.property _
  -- Strictly between the levels, the point lies on a trajectory from `x` to `z`.
  have hyu := hX.morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf hdense' hx hz hne hwu
    ⟨haz, hax⟩
  rw [mem_morseLatourCell, mem_morseBrokenUnstableRecords]
  refine ⟨0, fun _ ↦ x, Fin.elim0, rfl, fun _ ↦ hx,
    fun j ↦ j.elim0, fun j ↦ j.elim0, hyu.1, fun i ↦ ⟨?_, Or.inr ?_⟩⟩
  · simp only [slideRecord, ← ha_def]
    rw [hX.apply_morseLevelPoint hw (hb i), hX.apply_morseLevelPoint hw ha, domRestrict_apply]
  · -- The record on the level `max a (c i)` is a point of the orbit through the end.
    have hbi : max a (c i) ∈ Ioo (f z) (f x) :=
      ⟨haz.trans_le (le_max_left _ _), max_lt hax i.property⟩
    obtain ⟨s, hs⟩ :=
      (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hyu hbi.1 hbi.2).exists
    refine ⟨s, ?_⟩
    simp only [slideRecord, ← ha_def]
    rw [← hs, hX.morseLevelPoint_apply_flow hf hdense' hw ha
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hne hyu) s]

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
  toFun q := ⟨hX.slideRecord x z q, hX.slideRecord_mem hc hf hdense hxz q⟩
  continuous_toFun := by
    have hdense' := subset_closure_range_domRestrict_preimage isOpen_Ioo hdense
    have hlev : Continuous fun q : I × hX.morseBrokenTrajectorySpace c x z ↦
        slideLevel (f x) (f z) q.1 := by
      unfold slideLevel
      fun_prop
    have hcont := hX.continuousOn_morseLevelPoint hf hdense'
    have hrec (g : I × hX.morseBrokenTrajectorySpace c x z → ℝ) (hg : Continuous g) :
        Continuous fun q : I × hX.morseBrokenTrajectorySpace c x z ↦
          hX.morseLevelPoint x z ((c ⁻¹' Ioo (f z) (f x)).domRestrict c) q.2.val (g q) :=
      hcont.comp_continuous ((continuous_subtypeVal.comp continuous_snd).prodMk hg)
        fun q ↦ ⟨morseBrokenTrajectorySpace_subset _ _ q.2.property, mem_univ _⟩
    exact ((hrec _ hlev).prodMk (continuous_pi fun i ↦
      hrec _ (hlev.max continuous_const))).subtype_mk _
  map_zero_left w := Subtype.ext <|
    hX.slideRecord_eq_of_slideLevel_eq_left w (by simp [slideLevel])
  map_one_left w := Subtype.ext <|
    hX.slideRecord_eq_of_slideLevel_eq hc hf hdense w (by simp [slideLevel])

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
