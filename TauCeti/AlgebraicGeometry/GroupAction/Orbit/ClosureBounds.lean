/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.Scheme.ImageDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.CategoryTheory.Comma.Over

/-!
# Dimension bounds for unions of orbits and translates

A finite union of geometric orbits has closure dimension at most that of the acting group.
For a subgroup Γ of its rational points, the bound for the closure of the Γ-translates is
the dimension of the Zariski closure of Γ in the group over the original field.

The estimates hold for monoid actions and arbitrary families of rational translating sections.
After extension of the ground field, both the action and the point acted on may be defined
over the larger field. The family of translating sections is still measured over the original
field.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Topology TopologicalSpace
open scoped CategoryTheory.Obj

namespace TauCeti.SchemeAction

universe u v

variable {k : Type u} [Field k]

private theorem topologicalKrullDim_closure_orbitMap_image_le
    (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [MonObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (A : Set G.left) :
    topologicalKrullDim (closure ((orbitMap G x).left '' A)) ≤ topologicalKrullDim (closure A) := by
  let : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (G.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.hom›
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact G.hom := (quasiCompact_iff_compactSpace G.hom).mpr inferInstance
  have : IsNoetherian G.left := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType G.hom
  have : (orbitMap G x).left.IsOver (Spec (.of k)) := ⟨(orbitMap G x).w⟩
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_image_le k _ A

/-- A finite union of geometric orbits has closure dimension at most that of the acting monoid.
The family may be empty. -/
theorem topologicalKrullDim_closure_iUnion_orbit_le {J : Type v} [Finite J]
    (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [MonObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
    (x : J → (𝟙_ (Over (Spec (.of k))) ⟶ X)) :
    topologicalKrullDim (closure (⋃ i, orbit G (x i))) ≤ topologicalKrullDim G.left := by
  rw [topologicalKrullDim_closure_iUnion]
  refine iSup_le fun i ↦ ?_
  have h := topologicalKrullDim_closure_orbitMap_image_le G (x i) Set.univ
  rw [Set.image_univ, closure_univ,
    (Homeomorph.Set.univ G.left).isHomeomorph.topologicalKrullDim_eq] at h
  exact (congrArg (fun A : Set X.left ↦ topologicalKrullDim (closure A))
    (orbit_def G (x i))).le.trans h

/-- After a field extension, the dimension of the closure of a finite union of geometric orbits
is bounded by the dimension of the original acting monoid. -/
theorem topologicalKrullDim_closure_iUnion_orbit_baseChange_le
    (K : Type u) [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) [MonObj G] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
    {X : Over (Spec (.of K))} [LocallyOfFiniteType X.hom]
    [ModObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G) X]
    {J : Type v} [Finite J] (x : J → (𝟙_ (Over (Spec (.of K))) ⟶ X)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
    topologicalKrullDim (closure (⋃ i, orbit ((Over.pullback f).obj G) (x i))) ≤
      topologicalKrullDim G.left := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
  exact (topologicalKrullDim_closure_iUnion_orbit_le ((Over.pullback f).obj G) x).trans_eq
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isPullback_Spec_map_of_field
      (IsPullback.of_hasPullback G.hom f))

/-- The closure of the translates of a point by a family of rational sections has dimension at
most that of the closure of the family in the acting monoid. -/
theorem topologicalKrullDim_closure_section_translates_le {J : Type v}
    (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [MonObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
    (points : J → (𝟙_ (Over (Spec (.of k))) ⟶ G)) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    topologicalKrullDim (closure (Set.range fun i ↦
      (points i • x).left (IsLocalRing.closedPoint k))) ≤
      topologicalKrullDim (closure (Set.range fun i ↦
        (points i).left (IsLocalRing.closedPoint k))) := by
  let coeff := fun i ↦ (points i).left (IsLocalRing.closedPoint k)
  have hmap : ((orbitMap G x).left ∘ coeff) = fun i ↦
      (points i • x).left (IsLocalRing.closedPoint k) :=
    funext fun i ↦ congrArg (fun p : Spec (.of k) ⟶ X.left ↦ p (IsLocalRing.closedPoint k))
      (left_comp_orbitMap_left G x (points i))
  have h := topologicalKrullDim_closure_orbitMap_image_le G x (Set.range coeff)
  rwa [← Set.range_comp, hmap] at h

private theorem baseChangeSection_point {K : Type u} [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := Over.pullback f
    pullback.fst G.hom f ((Functor.LaxMonoidal.ε F ≫ F.map g).left (IsLocalRing.closedPoint K)) =
      g.left (IsLocalRing.closedPoint k) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := Over.pullback f
  let t := (Functor.LaxMonoidal.ε F).left (IsLocalRing.closedPoint K)
  change (pullback.fst G.hom f) ((F.map g).left t) = _
  rw [← Scheme.Hom.comp_apply, (Over.isPullback_pullback_map_left f g).w, Scheme.Hom.comp_apply]
  apply congrArg g.left
  exact @Subsingleton.elim (Spec (.of k)) (inferInstanceAs (Subsingleton (PrimeSpectrum k))) _ _

/-- After a field extension, the translated orbit of a family of rational sections still has
dimension bounded by the closure of the family over the original field. In particular, take
the family to be all elements of a subgroup of rational points. -/
theorem topologicalKrullDim_closure_baseChange_section_translates_le {J : Type v}
    (K : Type u) [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) [MonObj G] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
    {X : Over (Spec (.of K))} [LocallyOfFiniteType X.hom]
    [ModObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G) X]
    (points : J → (𝟙_ (Over (Spec (.of k))) ⟶ G)) (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := Over.pullback f
    topologicalKrullDim (closure (Set.range fun i ↦
      ((Functor.LaxMonoidal.ε F ≫ F.map (points i)) • x).left (IsLocalRing.closedPoint K))) ≤
      topologicalKrullDim (closure (Set.range fun i ↦
        (points i).left (IsLocalRing.closedPoint k))) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let F := Over.pullback f
  let g := fun i ↦ Functor.LaxMonoidal.ε F ≫ F.map (points i)
  let A := Set.range fun i ↦ (points i).left (IsLocalRing.closedPoint k)
  let Z : Closeds G.left := ⟨closure A, isClosed_closure⟩
  let π := pullback.fst G.hom f
  have hsub : closure (Set.range fun i ↦ (g i).left (IsLocalRing.closedPoint K)) ⊆
      π ⁻¹' (Z : Set G.left) := by
    apply closure_minimal _ (Z.isClosed.preimage π.continuous)
    rintro _ ⟨i, rfl⟩
    exact subset_closure ⟨i, (baseChangeSection_point G (points i)).symm⟩
  exact (topologicalKrullDim_closure_section_translates_le (F.obj G) g x).trans
    ((IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_preimage_closed_of_field K G Z).le)

end TauCeti.SchemeAction
