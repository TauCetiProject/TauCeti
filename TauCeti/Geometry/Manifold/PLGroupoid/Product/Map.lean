/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.PLGroupoid.Map
public import TauCeti.Geometry.Manifold.PLGroupoid.Product.Basic

/-!
# Products of PL maps

The product of two maps which are PL, or PL at given points, is PL for the product models
(`TauCeti.IsPLMap.prodMap`, `TauCeti.IsPLMapAt.prodMap`).
-/

open Function Set Filter Topology
open scoped Manifold

namespace TauCeti

variable {E F G D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem isPLWithinAt_prodMap {f : E → F} {g : G → D} {s : Set E} {t : Set G}
    {x : E} {y : G} (hf : IsPLWithinAt f s x) (hg : IsPLWithinAt g t y) :
    IsPLWithinAt (Prod.map f g) (s ×ˢ t) (x, y) := by
  obtain ⟨U, hxU, hU, hfU⟩ := isPLWithinAt_iff.mp hf
  obtain ⟨V, hyV, hV, hgV⟩ := isPLWithinAt_iff.mp hg
  exact isPLWithinAt_iff.mpr ⟨U ×ˢ V, ⟨hxU, hyV⟩, nhdsWithin_prod hU hV, hfU.prodMap hgV⟩

variable {H H' K K' M M' N N' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace K] [TopologicalSpace K']
  [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
  [ChartedSpace H M] [ChartedSpace H' M'] [ChartedSpace K N] [ChartedSpace K' N']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F H'}
  {J : ModelWithCorners ℝ G K} {J' : ModelWithCorners ℝ D K'}

/-- A product of two maps which are PL at the respective points is PL at the product point. -/
public theorem IsPLMapAt.prodMap {f : M → M'} {g : N → N'} {x : M} {y : N}
    (hf : IsPLMapAt I I' f x) (hg : IsPLMapAt J J' g y) :
    IsPLMapAt (I.prod J) (I'.prod J') (Prod.map f g) (x, y) := by
  rw [isPLMapAt_iff] at hf hg ⊢
  refine ⟨(hf.1.comp continuous_fst.continuousAt).prodMk
    (hg.1.comp continuous_snd.continuousAt), ?_⟩
  rw [ModelWithCorners.range_prod]
  exact isPLWithinAt_prodMap hf.2 hg.2

/-- The product of two PL maps is PL for the product models. -/
public theorem IsPLMap.prodMap {f : M → M'} {g : N → N'}
    (hf : IsPLMap I I' f) (hg : IsPLMap J J' g) :
    IsPLMap (I.prod J) (I'.prod J') (Prod.map f g) :=
  isPLMap_iff_forall_isPLMapAt.2 fun p => (hf.isPLMapAt p.1).prodMap (hg.isPLMapAt p.2)

end TauCeti
