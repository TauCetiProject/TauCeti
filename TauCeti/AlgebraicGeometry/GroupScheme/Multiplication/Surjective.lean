/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Etale
import TauCeti.AlgebraicGeometry.Fibers.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Basic

/-!
# Surjective multiplication on proper smooth commutative group schemes

The image of multiplication by an invertible integer is clopen. The unit section meets the
image in every fibre, so the map is surjective when the geometric fibres are connected.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

/-- Multiplication by an invertible integer on a proper smooth commutative group scheme
with geometrically connected fibres is surjective. -/
theorem surjective_zpow_left_of_isUnit {S : Scheme.{u}} (G : Over S) [CommGrpObj G]
    [Smooth G.hom] [IsProper G.hom] [GeometricallyConnected G.hom]
    {n : ℤ} (hn : IsUnit (n : Γ(S, ⊤))) : Surjective (𝟙 G ^ n).left := by
  let f := (𝟙 G ^ n).left
  let p := G.hom
  have : Etale f := etale_zpow_left_of_isUnit G hn
  have : IsProper f := inferInstance
  have hC : IsClopen (Set.range f) := by
    rw [← Set.image_univ]
    exact ⟨f.isClosedMap _ isClosed_univ, f.isOpenMap _ isOpen_univ⟩
  have he : η[G] ≫ 𝟙 G ^ n = η[G] := by
    rw [GrpObj.comp_zpow, Category.comp_id, MonObj.one_eq_one, one_zpow]
  have hη : η[G].left ≫ p = 𝟙 S := η[G].w
  have H : η[G].left ≫ f = η[G].left := congrArg Over.Hom.left he
  refine f.surjective_of_isClopen_range p (fun _ ↦ inferInstance) hC fun s ↦ ?_
  obtain ⟨t, ht⟩ : η[G].left s ∈ Set.range (p.fiberι s) := by
    rw [p.range_fiberι, Set.mem_preimage, Set.mem_singleton_iff, ← Scheme.Hom.comp_apply, hη]
    -- The identity scheme morphism acts by the identity on the underlying space.
    rfl
  exact ⟨t, η[G].left s, by rw [ht, ← Scheme.Hom.comp_apply, H]⟩

end TauCeti.GroupScheme
