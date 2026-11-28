/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.Topology.KrullDimension.Image
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# Dimensions of image closures over a field

For a morphism between schemes locally of finite type over the same field, the dimension of a
point closure is the dimension of its image point closure plus its dimension in the fiber. It
follows that image closures cannot increase dimension for subsets whose closures have finitely
many irreducible components. This includes every subset of a finite-type source.

The dimension of a closed subset is also preserved when pulling it back along a field extension.
The proof uses the reduced closed subscheme on that subset.
-/

public section

open CategoryTheory Limits Set TopologicalSpace AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- The dimension of the closure of an image is at most the dimension of the original closure,
assuming that the original closure has finitely many irreducible components. -/
theorem topologicalKrullDim_closure_image_le (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (A : Set X)
    (hA : (irreducibleComponents ↥(closure A)).Finite := by
      exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents) :
    topologicalKrullDim (closure (f '' A)) ≤ topologicalKrullDim (closure A) := by
  apply topologicalKrullDim_closure_image_le_of_singleton f.continuous A hA
  intro x _
  rw [← height_eq_topologicalKrullDim_closure_singleton,
    ← height_eq_topologicalKrullDim_closure_singleton, WithBot.coe_le_coe,
    height_eq_height_add_height_asFiber k f x]
  exact le_self_add

variable {k : Type u} [Field k]

/-- The dimension of an arbitrary closed subset of a scheme locally of finite type over
a field is unchanged by pullback to any field extension. -/
theorem topologicalKrullDim_preimage_closed_of_field (K : Type u) [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) [LocallyOfFiniteType G.hom] (Z : Closeds G.left) :
    topologicalKrullDim (pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      ⁻¹' (Z : Set G.left)) = topologicalKrullDim Z := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let H := Over.mk (I.subschemeι ≫ G.hom)
  let i : H ⟶ G := Over.homMk I.subschemeι
  have hr : Set.range i.left = (Z : Set G.left) := by
    rw [show i.left = I.subschemeι from rfl, I.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have hp := Over.isPullback_pullback_map_left φ i
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IsClosedImmersion ((Over.pullback φ).map i).left :=
    MorphismProperty.of_isPullback hp.flip inferInstance
  have : LocallyOfFiniteType H.hom := inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ G.hom))
  change topologicalKrullDim (pullback.fst G.hom φ ⁻¹' (Z : Set G.left)) = _
  rw [← hr, ← Scheme.Pullback.range_fst_of_isPullback hp,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion]
  exact (TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
    (L := K) H.hom).trans
    ((TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion i.left).symm.trans
      (congrArg (fun s : Set G.left ↦ topologicalKrullDim s) hr))

end TauCeti.AlgebraicGeometry
