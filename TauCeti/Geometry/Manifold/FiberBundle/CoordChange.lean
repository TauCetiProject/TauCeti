/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic

/-!
# Coordinate changes of a smooth fibre bundle at a point

The coordinate change `(b, v) ↦ e.coordChange e' b v` between two trivializations of the atlas of
a `C^n` fibre bundle (`TauCeti.ContMDiffFiberBundle`) is `C^n` on the product of the overlap of
their base sets with the model fibre. Since this product is open, the coordinate change is `C^n` at
each of its points (`TauCeti.ContMDiffFiberBundle.contMDiffAt_coordChange`), which is the form used
to compose it with other maps.
-/

public section

open Bundle Set
open scoped ContDiff

namespace TauCeti.ContMDiffFiberBundle

variable {n : ℕ∞ω} {𝕜 B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*}
  [TopologicalSpace HF] {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [FiberBundle F E] [ContMDiffFiberBundle n F E IB IF]

/-- The coordinate change between two trivializations of the atlas of a `C^n` fibre bundle is
`C^n` at every point over the overlap of their base sets, as a map of the product manifold
`B × F`. -/
theorem contMDiffAt_coordChange (e e' : Trivialization F (π F E)) [MemTrivializationAtlas e]
    [MemTrivializationAtlas e'] {b : B} (hb : b ∈ e.baseSet ∩ e'.baseSet) (v : F) :
    ContMDiffAt (IB.prod IF) IF n (fun p : B × F ↦ e.coordChange e' p.1 p.2) (b, v) :=
  (ContMDiffFiberBundle.contMDiffOn_coordChange e e').contMDiffAt
    (((e.open_baseSet.inter e'.open_baseSet).prod isOpen_univ).mem_nhds ⟨hb, mem_univ v⟩)

end TauCeti.ContMDiffFiberBundle
