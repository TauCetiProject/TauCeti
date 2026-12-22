/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.TrajectorySpace

/-!
# Broken trajectories under diffeomorphisms

Let `σ : M → M'` be a diffeomorphism between compact boundaryless manifolds, `X'` a pseudo-gradient
adapted to a function `f'` on `M'`, and `X` a pseudo-gradient adapted to `f' ∘ σ` on `M` which `σ`
intertwines with `X'`: `dσ (X y) = X' (σ y)`, as for the pullback `σ^* X'`
(`TauCeti.IsAdaptedPseudoGradient.mpullback`). Then `σ` conjugates the flows and carries critical
points, unstable and stable manifolds to critical points, unstable and stable manifolds. This file
shows that it carries the compactified spaces of trajectories of `X` onto those of `X'`, with
their boundaries and composition maps.

A family `w` of points of `M` on the levels of `c` records a broken trajectory from `p` to `r`
exactly when `σ ∘ w` records one from `σ p` to `σ r`
(`IsAdaptedPseudoGradient.comp_mem_morseBrokenTrajectoryRecords_iff`), and likewise for unbroken
trajectories (`IsAdaptedPseudoGradient.comp_mem_morseTrajectoryRecords_iff`): the levels need no
change, since `f' ∘ σ` takes the value `f' (σ m)` at `m`. The point of `σ ∘ w` on every level is the
image under `σ` of the point of `w` on that level
(`IsAdaptedPseudoGradient.morseLevelPoint_comp`), since both agree on the recorded levels and depend
continuously on the level; so the Moore path of `σ ∘ w` is the image under `σ` of the Moore path of
`w` (`IsAdaptedPseudoGradient.morseLevelPath_comp`).

On the trajectory spaces, composing with `σ` is therefore a homeomorphism
`L(x, y) ≃ₜ L'(σ x, σ y)`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph`) which keeps
the boundary
(`morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff`)
and commutes with the concatenation of broken trajectories
(`morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceConcat`) and,
between critical points, with the composition maps
(`morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceComp`)
(all three in the namespace `TauCeti.IsAdaptedPseudoGradient`). This is the transport of the
trajectory spaces that carries twisting chain systems, and with them the DG Morse complex, along
`σ`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph`: the
  homeomorphism `L(x, y) ≃ₜ L'(σ x, σ y)` of trajectory spaces induced by `σ`.
* `TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph`:
  the same between critical points, with target indexed by the matched critical points of `f'`.

## Main results

* `TauCeti.comp_concatLevelRecords`: `σ` commutes with the concatenation of records.

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `comp_mem_morseBrokenTrajectoryRecords_iff`, `comp_mem_morseTrajectoryRecords_iff`: `σ` carries
  the records of broken and of unbroken trajectories of `X` exactly onto those of `X'`.
* `morseLevelPoint_comp`, `morseLevelPath_comp`: it carries the points on the levels and the Moore
  paths of broken trajectories to those of their images.
* `morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff`:
  the homeomorphism of trajectory spaces keeps the boundary.
* `morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_symm_mem_boundary_iff`: so does
  the inverse of the homeomorphism of trajectory spaces between critical points.
* `morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceConcat`,
  `morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceComp`:
  the homeomorphisms of trajectory spaces commute with the concatenation of broken trajectories
  and with the composition maps.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (spaces of broken trajectories).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) ∞ M']
  [CompactSpace M'] [T2Space M']
  {f' : M' → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {X' : (x : M') → TangentSpace 𝓘(ℝ, E) x} {σ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M'} {ι : Type*}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M'] [CompactSpace M'] [T2Space M'] in
/-- **`σ` commutes with the concatenation of records**: the image under `σ` of the concatenation at
`z` of two records is the concatenation at `σ z` of their images. -/
theorem comp_concatLevelRecords {c : ι → ℝ} {p z r : M} (hz : ∀ i, c i ≠ (f' ∘ σ) z)
    (w₁ : c ⁻¹' Ioo ((f' ∘ σ) z) ((f' ∘ σ) p) → M) (w₂ : c ⁻¹' Ioo ((f' ∘ σ) r) ((f' ∘ σ) z) → M) :
    σ ∘ concatLevelRecords (f := f' ∘ σ) c hz w₁ w₂ =
      concatLevelRecords (f := f') (q := σ z) (p := σ p) (r := σ r) c hz (σ ∘ w₁) (σ ∘ w₂) := by
  refine funext fun i ↦ ?_
  -- Above the level of `z` both sides are the points of `w₁`, below it those of `w₂`.
  rcases lt_or_gt_of_ne (hz i).symm with h | h
  · rw [Function.comp_apply, concatLevelRecords_of_lt (f := f' ∘ σ) (q := z) _ _ _ h,
      concatLevelRecords_of_lt (f := f') (q := σ z) _ _ _ h]
    -- Both sides are `σ (w₁ i)`.
    rfl
  · rw [Function.comp_apply, concatLevelRecords_of_gt (f := f' ∘ σ) (q := z) _ _ _ h,
      concatLevelRecords_of_gt (f := f') (q := σ z) _ _ _ h]
    -- Both sides are `σ (w₂ i)`.
    rfl

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient (f' ∘ σ) X) (hX' : IsAdaptedPseudoGradient f' X')
  (hσX : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) σ y (X y) = X' (σ y))

include hσX

/-! ### Records of trajectories -/

/-- **`σ` carries the records of broken trajectories of `X` exactly onto those of `X'`**: a family
`w` of points on the levels of `c` records a broken trajectory of `X` from `p` to `r` exactly when
`σ ∘ w` records a broken trajectory of `X'` from `σ p` to `σ r`. -/
theorem comp_mem_morseBrokenTrajectoryRecords_iff {p r : M} {c : ι → ℝ} {w : ι → M} :
    σ ∘ w ∈ hX'.morseBrokenTrajectoryRecords (σ p) (σ r) c ↔
      w ∈ hX.morseBrokenTrajectoryRecords p r c := by
  simp only [mem_morseBrokenTrajectoryRecords]
  constructor
  · -- Pull the chain of critical points and the points of the components back along `σ`.
    rintro ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩
    refine ⟨k, σ.symm ∘ x, σ.symm ∘ z, by simp [hx0], by simp [hxk], fun j ↦ ?_, fun j ↦ ?_,
      fun j ↦ ?_, fun i ↦ ?_⟩
    · rw [Function.comp_apply, mfderiv_comp_diffeomorph_eq_zero_iff, σ.apply_symm_apply]
      exact hxc j
    · exact σ.symm.injective.ne (hxne j)
    · rw [← apply_mem_unstableSet_inter_stableSet_diffeomorph_iff hX hX' hσX]
      simpa using hz j
    · obtain ⟨hfi, j, t, ht⟩ := hw i
      refine ⟨hfi, j, t, (flow_apply_diffeomorph_eq_apply_iff hX hX' hσX t _ _).1 ?_⟩
      rwa [Function.comp_apply, σ.apply_symm_apply]
  · -- Push the chain of critical points and the points of the components forward along `σ`.
    rintro ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hw⟩
    refine ⟨k, σ ∘ x, σ ∘ z, by simp [hx0], by simp [hxk], fun j ↦ ?_, fun j ↦ ?_,
      fun j ↦ ?_, fun i ↦ ?_⟩
    · exact (mfderiv_comp_diffeomorph_eq_zero_iff (x j)).1 (hxc j)
    · exact σ.injective.ne (hxne j)
    · exact (apply_mem_unstableSet_inter_stableSet_diffeomorph_iff hX hX' hσX _ _ _).2 (hz j)
    · obtain ⟨hfi, j, t, ht⟩ := hw i
      exact ⟨hfi, j, t, (flow_apply_diffeomorph_eq_apply_iff hX hX' hσX t _ _).2 ht⟩

/-- **`σ` carries the records of trajectories of `X` exactly onto those of `X'`**: a family `w`
of points on the levels of `c` records a trajectory of `X` from `p` to `r` exactly when `σ ∘ w`
records a trajectory of `X'` from `σ p` to `σ r`. -/
theorem comp_mem_morseTrajectoryRecords_iff {p r : M} {c : ι → ℝ} {w : ι → M} :
    σ ∘ w ∈ hX'.morseTrajectoryRecords (σ p) (σ r) c ↔ w ∈ hX.morseTrajectoryRecords p r c := by
  simp only [mem_morseTrajectoryRecords]
  constructor
  · rintro ⟨y, hy, hw⟩
    refine ⟨σ.symm y, ?_, fun i ↦ ?_⟩
    · rw [← apply_mem_unstableSet_inter_stableSet_diffeomorph_iff hX hX' hσX, σ.apply_symm_apply]
      exact hy
    · obtain ⟨hfi, t, ht⟩ := hw i
      refine ⟨hfi, t, (flow_apply_diffeomorph_eq_apply_iff hX hX' hσX t _ _).1 ?_⟩
      rwa [σ.apply_symm_apply]
  · rintro ⟨y, hy, hw⟩
    refine ⟨σ y, (apply_mem_unstableSet_inter_stableSet_diffeomorph_iff hX hX' hσX _ _ _).2 hy,
      fun i ↦ ?_⟩
    obtain ⟨hfi, t, ht⟩ := hw i
    exact ⟨hfi, t, (flow_apply_diffeomorph_eq_apply_iff hX hX' hσX t _ _).2 ht⟩

/-! ### Points on the levels and Moore paths -/

variable (hf : IsMorse 𝓘(ℝ, E) f') {p r : M} {c : ι → ℝ}
  (hdense : Ioo (f' (σ r)) (f' (σ p)) ⊆ closure (range c))

include hf hdense

/-- **`σ` carries the points on the levels of a broken trajectory to those of its image**: for a
record `w` of a broken trajectory of `X` from `p` to `r`, on levels dense between the values at the
ends, the point of `σ ∘ w` on every level is the image under `σ` of the point of `w` on that
level. -/
theorem morseLevelPoint_comp {w : ι → M} (hw : w ∈ hX.morseBrokenTrajectoryRecords p r c)
    (a : ℝ) : hX'.morseLevelPoint (σ p) (σ r) c (σ ∘ w) a = σ (hX.morseLevelPoint p r c w a) := by
  have hw' := (comp_mem_morseBrokenTrajectoryRecords_iff hX hX' hσX).2 hw
  have hfσ : IsMorse 𝓘(ℝ, E) (f' ∘ σ) := (isMorse_comp_diffeomorph_iff σ).2 hf
  by_cases ha : a ∈ Ioo (f' (σ r)) (f' (σ p))
  · -- On the recorded levels both sides are `σ (w i)`; extend to their closure by continuity.
    refine Set.EqOn.closure (s := range c) ?_ (hX'.continuous_morseLevelPoint hf hdense hw')
      (σ.continuous.comp (hX.continuous_morseLevelPoint hfσ hdense hw)) (hdense ha)
    rintro _ ⟨i, rfl⟩
    simp only [Function.comp_apply, hX'.morseLevelPoint_apply_level hf hdense hw',
      hX.morseLevelPoint_apply_level hfσ hdense hw]
  · -- At or beyond the values at the ends both sides are the ends.
    rcases le_or_gt (f' (σ p)) a with hp | hp
    · rw [hX'.morseLevelPoint_of_apply_le hp, hX.morseLevelPoint_of_apply_le hp]
    · have hr : a ≤ f' (σ r) := not_lt.1 fun hr ↦ ha ⟨hr, hp⟩
      rw [hX'.morseLevelPoint_of_le_apply hw' hr, hX.morseLevelPoint_of_le_apply hw hr]

/-- **`σ` carries the Moore path of a broken trajectory to the Moore path of its image**: for a
record `w` of a broken trajectory of `X` from `p` to `r`, the Moore path of its image `σ ∘ w` is the
image under `σ` of the Moore path of `w`. -/
theorem morseLevelPath_comp (w : hX.morseBrokenTrajectoryRecords p r c)
    {w' : hX'.morseBrokenTrajectoryRecords (σ p) (σ r) c} (hw' : (w' : ι → M') = σ ∘ w) :
    hX'.morseLevelPath hf hdense w' =
      (hX.morseLevelPath ((isMorse_comp_diffeomorph_iff σ).2 hf) hdense w).map
        σ.toHomeomorph.toContinuousMap :=
  MoorePath.ext (by rw [length_morseLevelPath, MoorePath.length_map, length_morseLevelPath]; rfl)
    fun t ↦ by
      rw [morseLevelPath_apply, MoorePath.map_apply, morseLevelPath_apply, hw',
        morseLevelPoint_comp hX hX' hσX hf hdense w.property]
      -- The levels `f' (σ p) - t` and `(f' ∘ σ) p - t` agree.
      rfl

omit hf hdense

/-! ### The trajectory spaces -/

variable (c) in
/-- **The homeomorphism of trajectory spaces induced by a diffeomorphism.** Composing with `σ`
carries the space of broken trajectories of `X` from `x` to `y` homeomorphically onto the space of
broken trajectories of `X'` from `σ x` to `σ y`, recorded on the same levels. -/
noncomputable def morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph (x y : M) :
    hX.morseBrokenTrajectorySpace c x y ≃ₜ hX'.morseBrokenTrajectorySpace c (σ x) (σ y) :=
  (Homeomorph.piCongrRight fun _ ↦ σ.toHomeomorph).subtype fun w ↦ by
    rw [mem_morseBrokenTrajectorySpace, mem_morseBrokenTrajectorySpace, ne_eq, ne_eq,
      EmbeddingLike.apply_eq_iff_eq]
    exact and_congr_right' (comp_mem_morseBrokenTrajectoryRecords_iff hX hX' hσX).symm

variable {x y : M}

/-- The record of the image of a broken trajectory under `σ` is the image of its record. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_apply
    (w : hX.morseBrokenTrajectorySpace c x y) :
    (hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y w :
        c ⁻¹' Ioo (f' (σ y)) (f' (σ x)) → M') =
      σ ∘ (w : c ⁻¹' Ioo ((f' ∘ σ) y) ((f' ∘ σ) x) → M) :=
  (rfl)

/-- The record of the preimage of a broken trajectory under `σ` is the preimage of its record. -/
@[simp]
theorem coe_morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_symm_apply
    (w : hX'.morseBrokenTrajectorySpace c (σ x) (σ y)) :
    ((hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y).symm w :
        c ⁻¹' Ioo ((f' ∘ σ) y) ((f' ∘ σ) x) → M) =
      σ.symm ∘ (w : c ⁻¹' Ioo (f' (σ y)) (f' (σ x)) → M') :=
  (rfl)

/-- **The homeomorphism of trajectory spaces keeps the boundary**: the image of a broken trajectory
under `σ` is unbroken exactly when the trajectory is. -/
theorem morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
    (w : hX.morseBrokenTrajectorySpace c x y) :
    hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y w ∈
        hX'.morseBrokenTrajectorySpaceBoundary c (σ x) (σ y) ↔
      w ∈ hX.morseBrokenTrajectorySpaceBoundary c x y := by
  rw [mem_morseBrokenTrajectorySpaceBoundary, mem_morseBrokenTrajectorySpaceBoundary, not_iff_not,
    coe_morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_apply]
  exact comp_mem_morseTrajectoryRecords_iff hX hX' hσX

/-- **The homeomorphism of trajectory spaces commutes with concatenation**: the image under `σ` of
a concatenation at `z` of broken trajectories is the concatenation at `σ z` of their images. -/
theorem morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceConcat {z : M}
    (hz : ∀ i, c i ≠ (f' ∘ σ) z) (u : hX.morseBrokenTrajectorySpace c x z)
    (v : hX.morseBrokenTrajectorySpace c z y) :
    hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y
        (hX.morseBrokenTrajectorySpaceConcat hz (u, v)) =
      hX'.morseBrokenTrajectorySpaceConcat hz
        (hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x z u,
          hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c z y v) :=
  Subtype.ext <| by
    rw [coe_morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_apply,
      coe_morseBrokenTrajectorySpaceConcat_apply, coe_morseBrokenTrajectorySpaceConcat_apply,
      comp_concatLevelRecords]
    -- The records of the images are the images of the records.
    rfl

/-! ### Trajectory spaces between critical points -/

variable (c) in
/-- **The homeomorphism of trajectory spaces between critical points**: for critical points `x`, `y`
of `f' ∘ σ`, the homeomorphism `L(x, y) ≃ₜ L'(σ x, σ y)` composing with `σ`, with target the
trajectory space between the critical points of `f'` matched with `x` and `y` by
`TauCeti.criticalPointsEquivOfComp`. -/
noncomputable def morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph
    (x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)) :
    hX.morseBrokenTrajectorySpace c x y ≃ₜ hX'.morseBrokenTrajectorySpace c
      (criticalPointsEquivOfComp rfl x) (criticalPointsEquivOfComp rfl y) :=
  hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y

/-- The homeomorphism of trajectory spaces between critical points is the one between their
points of `M`. -/
theorem morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_apply
    {x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)} (w : hX.morseBrokenTrajectorySpace c x y) :
    hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y w =
      hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y w :=
  (rfl)

/-- The inverse of the homeomorphism of trajectory spaces between critical points is the inverse
of the one between their points of `M`. -/
theorem morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_symm_apply
    {x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)}
    (w : hX'.morseBrokenTrajectorySpace c (criticalPointsEquivOfComp rfl x)
      (criticalPointsEquivOfComp rfl y)) :
    (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y).symm w =
      (hX.morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph hX' hσX c x y).symm w :=
  (rfl)

-- The name shortens `morseBrokenTrajectorySpaceBoundary` to `boundary` to fit the line length.
/-- **The inverse homeomorphism of trajectory spaces between critical points keeps the
boundaries**: the preimage under `σ` of a broken trajectory of `X'` is unbroken exactly when the
trajectory is. -/
theorem morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_symm_mem_boundary_iff
    {x y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)}
    (w : hX'.morseBrokenTrajectorySpace c (criticalPointsEquivOfComp rfl x)
      (criticalPointsEquivOfComp rfl y)) :
    (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y).symm w ∈
        hX.morseBrokenTrajectorySpaceBoundary c x y ↔
      w ∈ hX'.morseBrokenTrajectorySpaceBoundary c (criticalPointsEquivOfComp rfl x)
        (criticalPointsEquivOfComp rfl y) := by
  conv_rhs => rw [← Homeomorph.apply_symm_apply
    (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y) w,
    morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_apply]
  exact
    (morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_mem_morseBrokenTrajectorySpaceBoundary_iff
      hX hX' hσX _).symm

/-- **The homeomorphism of trajectory spaces commutes with the composition maps**: for critical
points `x`, `z`, `y` of `f' ∘ σ`, the image under `σ` of a composite through `z` is the composite
through `σ z` of the images, a composition map of the trajectory spaces of `X'` between the
critical points matched with `x`, `z`, `y` by `TauCeti.criticalPointsEquivOfComp`. -/
theorem
    morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_morseBrokenTrajectorySpaceComp
    (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f'), c i ≠ f' x)
    (x z y : criticalPoints 𝓘(ℝ, E) (f' ∘ σ)) (u : hX.morseBrokenTrajectorySpace c x z)
    (v : hX.morseBrokenTrajectorySpace c z y) :
    hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x y
        (hX.morseBrokenTrajectorySpaceComp (ne_apply_of_comp rfl hc) x z y (u, v)) =
      hX'.morseBrokenTrajectorySpaceComp hc (criticalPointsEquivOfComp rfl x)
        (criticalPointsEquivOfComp rfl z) (criticalPointsEquivOfComp rfl y)
        (hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c x z u,
          hX.morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph hX' hσX c z y v) :=
  Subtype.ext <| by
    rw [morseBrokenTrajectorySpaceCriticalPointsHomeomorphOfDiffeomorph_apply,
      coe_morseBrokenTrajectorySpaceHomeomorphOfDiffeomorph_apply,
      coe_morseBrokenTrajectorySpaceComp_apply, coe_morseBrokenTrajectorySpaceComp_apply,
      comp_concatLevelRecords]
    -- The records of the images are the images of the records.
    rfl

end IsAdaptedPseudoGradient

end TauCeti
