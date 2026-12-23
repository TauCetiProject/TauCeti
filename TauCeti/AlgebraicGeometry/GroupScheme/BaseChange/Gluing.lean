/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Directed
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Sites.Hypercover.Zero.IsMonHom

/-!
# Gluing homomorphisms of group schemes

On a locally directed open cover, homomorphisms glue whenever their projections to the
original target agree under restriction. We glue the underlying maps over the base with
`Scheme.OpenCover.glueMorphismsOverOfLocallyDirected` and check the group laws locally.
For isomorphisms it suffices to check compatibility of the forward maps.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.OpenCover

variable {X : Scheme.{u}} (𝒰 : X.OpenCover) [Category* 𝒰.I₀] [𝒰.LocallyDirected]
  {G H : Grp (Over X)}

/-- Group scheme homomorphisms glue if their projections to the target agree on
the refinements of a locally directed open cover. -/
theorem exists_grp_hom
    (p : ∀ i, (Over.pullback (𝒰.f i)).mapGrp.obj G ⟶ (Over.pullback (𝒰.f i)).mapGrp.obj H)
    (hp : ∀ {i j : 𝒰.I₀}, (i ⟶ j) →
      ∀ k : pullback G.X.hom (𝒰.f i) ⟶ pullback G.X.hom (𝒰.f j),
        k ≫ pullback.fst G.X.hom (𝒰.f j) = pullback.fst G.X.hom (𝒰.f i) →
        k ≫ (p j).hom.hom.left ≫ pullback.fst H.X.hom (𝒰.f j) =
          (p i).hom.hom.left ≫ pullback.fst H.X.hom (𝒰.f i)) :
    ∃ a : G ⟶ H, ∀ i, (Over.pullback (𝒰.f i)).mapGrp.map a = p i := by
  -- 𝒰.pullback₁ and Over.pullback use the same chosen pullback. Its first projection
  -- is V.f i and its second is the structure map in Over.w. The dependent indices of V
  -- and the implicit slice objects in mapGrp prevent rewriting these projections directly.
  let V : G.X.left.OpenCover := 𝒰.pullback₁ G.X.hom
  let t (i : 𝒰.I₀) := (p i).hom.hom.left ≫ pullback.fst H.X.hom (𝒰.f i)
  have ht {i j : V.I₀} (h : i ⟶ j) : V.trans h ≫ t j = t i :=
    hp h _ (V.trans_map h)
  have hw (i : 𝒰.I₀) : t i ≫ H.X.hom = V.f i ≫ G.X.hom := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((p i).hom.hom.left ≫ ·) pullback.condition).trans ?_
    exact (Over.w_assoc (p i).hom.hom _).trans pullback.condition.symm
  let a : G.X ⟶ H.X := V.glueMorphismsOverOfLocallyDirected t ht hw
  have ha (i : 𝒰.I₀) : (Over.pullback (𝒰.f i)).map a = (p i).hom.hom := by
    apply Over.OverMorphism.ext
    refine pullback.hom_ext ?_ ((Over.w _).trans (Over.w _).symm)
    exact (Over.isPullback_pullback_map_left _ a).w.trans
      (V.map_glueMorphismsOverOfLocallyDirected_left (X := G.X) (Y := H.X) t ht hw i)
  have : IsMonHom a := 𝒰.isMonHom_of_pullback a fun i ↦ by
    rw [ha]
    exact (p i).hom.isMonHom_hom
  refine ⟨Grp.homMk a, fun i ↦ Grp.hom_ext _ _ ?_⟩
  rw [Functor.mapGrp_map_hom_hom, Grp.homMk_hom_hom, ha]

/-- Group scheme isomorphisms glue under the same compatibility condition on
their forward homomorphisms. -/
theorem exists_grp_iso
    (p : ∀ i, (Over.pullback (𝒰.f i)).mapGrp.obj G ≅ (Over.pullback (𝒰.f i)).mapGrp.obj H)
    (hp : ∀ {i j : 𝒰.I₀}, (i ⟶ j) →
      ∀ k : pullback G.X.hom (𝒰.f i) ⟶ pullback G.X.hom (𝒰.f j),
        k ≫ pullback.fst G.X.hom (𝒰.f j) = pullback.fst G.X.hom (𝒰.f i) →
        k ≫ (p j).hom.hom.hom.left ≫ pullback.fst H.X.hom (𝒰.f j) =
          (p i).hom.hom.hom.left ≫ pullback.fst H.X.hom (𝒰.f i)) :
    ∃ a : G ≅ H, ∀ i, (Over.pullback (𝒰.f i)).mapGrp.map a.hom = (p i).hom := by
  obtain ⟨a, ha⟩ := 𝒰.exists_grp_hom (fun i ↦ (p i).hom) hp
  have : IsIso a := 𝒰.isIso_of_mapGrp_pullback a fun i ↦ by rw [ha]; infer_instance
  exact ⟨asIso a, ha⟩

end AlgebraicGeometry.Scheme.OpenCover
