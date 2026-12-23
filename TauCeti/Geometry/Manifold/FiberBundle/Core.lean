/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Basic
import TauCeti.Topology.FiberBundle.Core

/-!
# Smooth fibre bundles glued from a fibre bundle core

A fibre bundle core `Z` over a manifold `B`, whose model fibre `F` is a manifold, glues to a fibre
bundle `Z.Fiber`. It is a `C^n` fibre bundle (`TauCeti.ContMDiffFiberBundle`) as soon as the
prescribed coordinate changes `(b, v) ↦ Z.coordChange i j b v` are `C^n` maps of `B × F` over the
overlaps of the base sets (`FiberBundleCore.contMDiffFiberBundle`). This is the analogue for
fibre bundles with arbitrary transition functions of Mathlib's
`VectorBundleCore.instContMDiffVectorBundle`.
-/

public section

open Bundle Set
open scoped ContDiff

namespace FiberBundleCore

variable {n : ℕ∞ω} {𝕜 ι B F : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]

/-- A fibre bundle glued from a fibre bundle core is a `C^n` fibre bundle as soon as the
coordinate changes of the core are `C^n` maps of `B × F` over the overlaps of their base sets: the
trivializations of its atlas are the local trivializations of the core, whose coordinate changes
are those of the core (`FiberBundleCore.localTriv_coordChange`). -/
theorem contMDiffFiberBundle (Z : FiberBundleCore ι B F)
    (h : ∀ i j, ContMDiffOn (IB.prod IF) IF n (fun p : B × F ↦ Z.coordChange i j p.1 p.2)
      ((Z.baseSet i ∩ Z.baseSet j) ×ˢ univ)) :
    TauCeti.ContMDiffFiberBundle n F Z.Fiber IB IF where
  contMDiffOn_coordChange e e' he he' := by
    obtain ⟨i, rfl⟩ := he.out
    obtain ⟨j, rfl⟩ := he'.out
    exact (h i j).congr fun p hp ↦ Z.localTriv_coordChange hp.1 p.2

end FiberBundleCore
