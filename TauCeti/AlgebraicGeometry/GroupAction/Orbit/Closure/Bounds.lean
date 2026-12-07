/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.Scheme.ImageDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Spectral.Prespectral
import TauCeti.AlgebraicGeometry.Pullback.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Dimension bounds for unions of orbits and translates

A finite union of geometric orbits of a finite-type monoid over a field has closure dimension
at most that of the acting monoid. The target may be any scheme over the field.
For a subgroup Γ of its rational points, the bound for the closure of the Γ-translates is
the dimension of the Zariski closure of Γ in the group over the original field.

For a family of rational translating sections, the acting monoid need only be locally of
finite type when the closure of the family is quasi-compact.
After extension of the ground field, both the action and the point acted on may be defined
over the larger field. The family of translating sections is still measured over the original
field.

## References

* J. S. Milne, *Algebraic Groups*, 2015 course notes, (9.40) and A.99, for the classical
  orbit and image-dimension arguments for algebraic varieties.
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
    [LocallyOfFiniteType G.hom]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (A : Set G.left) (hc : IsCompact (closure A)) :
    topologicalKrullDim (closure ((orbitMap G x).left '' A)) ≤ topologicalKrullDim (closure A) := by
  let : G.left.Over (Spec (.of k)) := ⟨G.hom⟩
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (G.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType G.hom›
  let : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  let : NoetherianSpace (closure A) := TauCeti.AlgebraicGeometry.noetherianSpace_of_isCompact hc
  have : (orbitMap G x).left.IsOver (Spec (.of k)) := ⟨(orbitMap G x).w⟩
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_image_le k _ A

/-- A finite union of geometric orbits has closure dimension at most that of the finite-type
acting monoid.
The family may be empty. -/
theorem topologicalKrullDim_closure_iUnion_orbit_le {J : Type v} [Finite J]
    (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [MonObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom] [CompactSpace G.left]
    (x : J → (𝟙_ (Over (Spec (.of k))) ⟶ X)) :
    topologicalKrullDim (closure (⋃ i, orbit G (x i))) ≤ topologicalKrullDim G.left := by
  rw [topologicalKrullDim_closure_iUnion_of_finite]
  refine iSup_le fun i ↦ ?_
  have h := topologicalKrullDim_closure_orbitMap_image_le G (x i) Set.univ (by
    simpa only [closure_univ] using (isCompact_univ : IsCompact (Set.univ : Set G.left)))
  rw [Set.image_univ, closure_univ,
    (Homeomorph.Set.univ G.left).isHomeomorph.topologicalKrullDim_eq] at h
  exact (congrArg (fun A : Set X.left ↦ topologicalKrullDim (closure A))
    (orbit_def G (x i))).le.trans h

/-- After a field extension, the dimension of the closure of a finite union of geometric orbits
is bounded by the dimension of the original finite-type acting monoid. -/
theorem topologicalKrullDim_closure_iUnion_orbit_baseChange_le
    (K : Type u) [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) [MonObj G] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
    {X : Over (Spec (.of K))}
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
most that of the closure of the family in the locally finite-type acting monoid, provided
that this closure is quasi-compact. -/
theorem topologicalKrullDim_closure_range_smul_left_apply_le {J : Type v}
    (G : Over (Spec (.of k))) {X : Over (Spec (.of k))} [MonObj G] [ModObj G X]
    [LocallyOfFiniteType G.hom]
    (points : J → (𝟙_ (Over (Spec (.of k))) ⟶ G)) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hc : IsCompact (closure (Set.range fun i ↦ (points i).left (IsLocalRing.closedPoint k))) :=
      by exact isClosed_closure.isCompact) :
    topologicalKrullDim (closure (Set.range fun i ↦
      (points i • x).left (IsLocalRing.closedPoint k))) ≤
      topologicalKrullDim (closure (Set.range fun i ↦
        (points i).left (IsLocalRing.closedPoint k))) := by
  let coeff := fun i ↦ (points i).left (IsLocalRing.closedPoint k)
  have hmap : ((orbitMap G x).left ∘ coeff) = fun i ↦
      (points i • x).left (IsLocalRing.closedPoint k) :=
    funext fun i ↦
      (Scheme.Hom.comp_apply (points i).left (orbitMap G x).left _).symm.trans
        (congrArg (fun p : Spec (.of k) ⟶ X.left ↦ p (IsLocalRing.closedPoint k))
          (left_comp_orbitMap_left G x (points i)))
  have h := topologicalKrullDim_closure_orbitMap_image_le G x (Set.range coeff) hc
  rwa [← Set.range_comp, hmap] at h

/-- The closure of the translates of `x` by the base-changed rational sections `points i`
has dimension at most that of the quasi-compact closure of the original sections. A subgroup
of rational points gives the special case indexed by the elements of the subgroup. -/
theorem topologicalKrullDim_closure_range_smul_left_apply_baseChange_le {J : Type v}
    (K : Type u) [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) [MonObj G] [LocallyOfFiniteType G.hom]
    {X : Over (Spec (.of K))}
    [ModObj ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj G) X]
    (points : J → (𝟙_ (Over (Spec (.of k))) ⟶ G)) (x : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (hc : IsCompact (closure (Set.range fun i ↦ (points i).left (IsLocalRing.closedPoint k))) :=
      by exact isClosed_closure.isCompact) :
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
    have h := congrArg (fun a : Spec (.of K) ⟶ G.left ↦ a (IsLocalRing.closedPoint K))
      (Over.baseChange_section_left_fst f (points i))
    have heval : π ((g i).left (IsLocalRing.closedPoint K)) =
        (points i).left (f (IsLocalRing.closedPoint K)) :=
      (Scheme.Hom.comp_apply (g i).left π _).symm.trans
        (h.trans (Scheme.Hom.comp_apply f (points i).left _))
    have hpoint : f (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint k :=
      AlgebraicGeometry.Spec_closedPoint
    exact subset_closure ⟨i, (congrArg (points i).left hpoint).symm.trans heval.symm⟩
  obtain ⟨W, hZW, hWc⟩ := hc.exists_isCompact_open_superset
  have hcomp := (QuasiCompact.isCompact_preimage (f := π) _ W.isOpen hWc).of_isClosed_subset
    isClosed_closure (hsub.trans (Set.preimage_mono hZW))
  exact (topologicalKrullDim_closure_range_smul_left_apply_le (F.obj G) g x hcomp).trans
    ((IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_preimage_pullback_fst_eq_of_field K G Z).le)

end TauCeti.SchemeAction
