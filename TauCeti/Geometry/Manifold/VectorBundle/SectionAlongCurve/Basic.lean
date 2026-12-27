/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Basic

/-!
# Coordinates of vector-bundle sections along curves

This file specializes `TauCeti.Manifold.sectionCoord` from
`VectorBundle/SectionAlongMap/Basic.lean` to curves, relating manifold differentiability of the
total-space section to `DifferentiableWithinAt` and `ContDiffWithinAt` regularity of its reading.

## Main results

* `TauCeti.Manifold.differentiableWithinAt_sectionCoord`: a differentiability entry point for
  `sectionCoord` within a parameter set.
* `TauCeti.Manifold.differentiableWithinAt_repr_sectionCoord`,
  `TauCeti.Manifold.differentiableAt_repr_sectionCoord`: differentiability of basis coordinates of
  `sectionCoord`.
* `TauCeti.Manifold.differentiableWithinAt_sectionCoord_sum`: finite sums of sections with
  differentiable readings have differentiable readings.
* `TauCeti.Manifold.contDiffWithinAt_sectionCoord_iff`: the `C^n` coordinate characterization
  for a section along a `C^n` base curve.
* `MDifferentiableAt.differentiableAt_sectionCoord_fst`,
  `MDifferentiableAt.differentiableAt_sectionCoord_snd`: a section along a map of the plane,
  differentiable into the total space, has differentiable readings along the coordinate lines.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

variable (γ : 𝕜 → M) (W : ∀ t, V (γ t))

/-! ### Differentiability of the coordinate reading -/

/-- If the coordinate reading `sectionCoord γ W x` is differentiable within `s` at `t`, then each
coordinate function in a model-fibre basis `b` is differentiable within `s` at `t`. -/
theorem differentiableWithinAt_repr_sectionCoord [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {ι : Type*} (b : Module.Basis ι 𝕜 F) {x : M} {s : Set 𝕜} {t : 𝕜}
    (hW : DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := F) γ W x) s t) (i : ι) :
    DifferentiableWithinAt 𝕜 (fun r ↦ b.repr (sectionCoord 𝕜 (F := F) γ W x r) i) s t :=
  (b.coord i).toContinuousLinearMap.differentiableAt.comp_differentiableWithinAt t hW

/-- If the coordinate reading `sectionCoord γ W x` is differentiable at `t`, then each coordinate
function in a model-fibre basis `b` is differentiable at `t`. -/
theorem differentiableAt_repr_sectionCoord [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {ι : Type*} (b : Module.Basis ι 𝕜 F) {x : M} {t : 𝕜}
    (hW : DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) γ W x) t) (i : ι) :
    DifferentiableAt 𝕜 (fun r ↦ b.repr (sectionCoord 𝕜 (F := F) γ W x r) i) t :=
  (b.coord i).toContinuousLinearMap.differentiableAt.comp t hW

/-- A finite sum of sections along a curve whose coordinate readings are differentiable within
`s` at `t` again has a coordinate reading differentiable within `s` at `t`. -/
theorem differentiableWithinAt_sectionCoord_sum {ι : Type*} {A : Finset ι}
    {U : ι → ∀ t, V (γ t)} {x : M} {s : Set 𝕜} {t : 𝕜}
    (hU : ∀ i ∈ A, DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := F) γ (U i) x) s t) :
    DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := F) γ (fun r ↦ ∑ i ∈ A, U i r) x) s t := by
  rw [sectionCoord_fun_sum]
  exact DifferentiableWithinAt.fun_sum hU

/-- Given a `C^n` base curve, a section along it is `C^n` as a map into the total space if
and only if its coordinate reading in any trivialization containing the base point is `C^n`.
This statement uses the section's original fibre carriers. -/
theorem contDiffWithinAt_sectionCoord_iff {n : ℕ∞ω} {s : Set 𝕜} {x : M} {t : 𝕜}
    [ContMDiffVectorBundle n F V I]
    (hγ : ContMDiffWithinAt 𝓘(𝕜, 𝕜) I n γ s t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    ContDiffWithinAt 𝕜 n (sectionCoord 𝕜 (F := F) γ W x) s t ↔
      ContMDiffWithinAt 𝓘(𝕜, 𝕜) (I.prod 𝓘(𝕜, F)) n
        (fun r ↦ TotalSpace.mk' F (γ r) (W r)) s t := by
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  exact contMDiffWithinAt_sectionCoord_iff γ W hγ hx

/-- A section along a curve which is differentiable within `s` at `t` as a map into the total
space has a differentiable coordinate reading in the canonical trivialization at any point `x`
whose base set contains `γ t`. -/
theorem differentiableWithinAt_sectionCoord {s : Set 𝕜} {x : M} {t : 𝕜}
    [ContMDiffVectorBundle 1 F V I]
    (h : MDifferentiableWithinAt 𝓘(𝕜, 𝕜) (I.prod 𝓘(𝕜, F))
      (fun r ↦ TotalSpace.mk' F (γ r) (W r)) s t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    DifferentiableWithinAt 𝕜 (sectionCoord 𝕜 (F := F) γ W x) s t :=
  (mdifferentiableWithinAt_sectionCoord γ W h hx).differentiableWithinAt

/-- A section along a curve which is differentiable at `t` as a map into the total space has a
differentiable coordinate reading in the canonical trivialization at any point `x` whose base set
contains `γ t`. -/
theorem differentiableAt_sectionCoord {x : M} {t : 𝕜} [ContMDiffVectorBundle 1 F V I]
    (h : MDifferentiableAt 𝓘(𝕜, 𝕜) (I.prod 𝓘(𝕜, F))
      (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) γ W x) t :=
  (mdifferentiableAt_sectionCoord γ W h hx).differentiableAt

/-- Given a differentiable base curve, differentiability of a section along it is equivalent
to differentiability of its reading in any bundle chart containing the current base point. -/
theorem differentiableAt_sectionCoord_iff {x : M} {t : 𝕜}
    [ContMDiffVectorBundle 1 F V I]
    (hγ : MDifferentiableAt 𝓘(𝕜, 𝕜) I γ t)
    (hx : γ t ∈ (trivializationAt F V x).baseSet) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) γ W x) t ↔
      MDifferentiableAt 𝓘(𝕜, 𝕜) (I.prod 𝓘(𝕜, F))
        (fun r ↦ TotalSpace.mk' F (γ r) (W r)) t := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  exact mdifferentiableAt_sectionCoord_iff γ W hγ hx

/-! ### Sections along maps of the plane, read along the coordinate lines -/

/-- A section along a map `u` of the plane which is differentiable at `(s, t)` as a map into the
total space has a differentiable coordinate reading at `s` along the horizontal line through
`(s, t)`. -/
theorem _root_.MDifferentiableAt.differentiableAt_sectionCoord_fst [ContMDiffVectorBundle 1 F V I]
    {u : 𝕜 × 𝕜 → M} {ξ : ∀ w, V (u w)} {z : 𝕜 × 𝕜}
    (h : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) (I.prod 𝓘(𝕜, F))
      (fun w ↦ TotalSpace.mk' F (u w) (ξ w)) z) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2)) (u z))
      z.1 :=
  differentiableAt_sectionCoord (fun s ↦ u (s, z.2)) (fun s ↦ ξ (s, z.2))
    (h.comp z.1 (f := fun s : 𝕜 ↦ (s, z.2))
      (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt)
    (FiberBundle.mem_baseSet_trivializationAt F V (u z))

/-- A section along a map `u` of the plane which is differentiable at `(s, t)` as a map into the
total space has a differentiable coordinate reading at `t` along the vertical line through
`(s, t)`. -/
theorem _root_.MDifferentiableAt.differentiableAt_sectionCoord_snd [ContMDiffVectorBundle 1 F V I]
    {u : 𝕜 × 𝕜 → M} {ξ : ∀ w, V (u w)} {z : 𝕜 × 𝕜}
    (h : MDifferentiableAt 𝓘(𝕜, 𝕜 × 𝕜) (I.prod 𝓘(𝕜, F))
      (fun w ↦ TotalSpace.mk' F (u w) (ξ w)) z) :
    DifferentiableAt 𝕜 (sectionCoord 𝕜 (F := F) (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t)) (u z))
      z.2 :=
  differentiableAt_sectionCoord (fun t ↦ u (z.1, t)) (fun t ↦ ξ (z.1, t))
    (h.comp z.2 (f := fun t : 𝕜 ↦ (z.1, t))
      ((differentiableAt_const _).prodMk differentiableAt_id).mdifferentiableAt)
    (FiberBundle.mem_baseSet_trivializationAt F V (u z))

end TauCeti.Manifold
