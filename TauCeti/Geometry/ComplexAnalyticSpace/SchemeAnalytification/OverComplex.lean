/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification
public import TauCeti.Topology.Algebra.PointTopology.Scheme.SectionValue
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Schemes over `Spec ℂ` as schemes over `Spec (ULift ℂ)`

The analytification functor is defined on schemes over `Spec (ULift.{u} ℂ)`, so that it makes sense
in every universe, whereas the complex manifold of a smooth scheme is built on the sections of a
morphism `f : X ⟶ Spec ℂ`. This file passes from the second setting to the first. It lives in
universe `0`, the only one in which `Spec ℂ` itself is a scheme.

* `TauCeti.LocallyOfFiniteTypeComplexScheme.ofHom f` is the object of the source category of the
  analytification functor given by `f`, and `ofHomMap j hj` is the morphism given by a morphism `j`
  over `Spec ℂ`.
* `TauCeti.LocallyOfFiniteTypeComplexScheme.uliftPointHomeomorph` identifies the spaces of points
  with values in `ℂ` and in `ULift ℂ`. Sections have the same values on both sides
  (`sectionValue_uliftPointEquiv`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §1.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, §2.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter
open TauCeti.SchemePointTopology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti.LocallyOfFiniteTypeComplexScheme

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))

/-- The isomorphism `Spec ℂ ≅ Spec (ULift ℂ)`. -/
def specULiftIso : Spec (.of ℂ) ≅ Spec (.of (ULift.{0} ℂ)) :=
  Scheme.Spec.mapIso (ULift.ringEquiv (R := ℂ)).toCommRingCatIso.op

/-- The isomorphism `specULiftIso` is the spectrum of the ring isomorphism `ULift ℂ ≃ ℂ`. -/
theorem specULiftIso_hom :
    specULiftIso.hom = Spec.map (CommRingCat.ofHom (ULift.ringEquiv (R := ℂ)).toRingHom) :=
  (rfl)

/-- The morphism `X ⟶ Spec (ULift ℂ)` corresponding to `f : X ⟶ Spec ℂ`. -/
@[expose]
def uliftStructureMap : X ⟶ Spec (.of (ULift.{0} ℂ)) :=
  f ≫ specULiftIso.hom

variable {f}

/-- The bijection between complex points and `ULift ℂ`-valued points, given by composition with the
isomorphism `Spec ℂ ≅ Spec (ULift ℂ)`. -/
def uliftPointEquiv : Points (R := ℂ) f ≃ Points (R := ULift.{0} ℂ) (uliftStructureMap f) :=
  specULiftIso.homFromEquiv.subtypeEquiv fun p ↦ by
    rw [Spec.algebraMap_self, Spec.algebraMap_self, Iso.homFromEquiv_apply, uliftStructureMap,
      Category.assoc, Iso.inv_comp_eq, Category.comp_id, ← Category.assoc]
    exact ⟨fun h ↦ by rw [h, Category.id_comp],
      fun h ↦ (cancel_mono specULiftIso.hom).mp (h.trans (Category.id_comp _).symm)⟩

/-- Corresponding points have the same underlying point of `X`. -/
@[simp]
theorem uliftPointEquiv_closedPoint (p : Points (R := ℂ) f) :
    (uliftPointEquiv p).val (closedPoint (ULift.{0} ℂ)) = p.val (closedPoint ℂ) := by
  refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg p.val ?_)
  exact Subsingleton.elim (α := PrimeSpectrum ℂ) _ _

/-- A section takes the same value at corresponding points. -/
@[simp]
theorem sectionValue_uliftPointEquiv (p : Points (R := ℂ) f) {U : X.Opens} (s : Γ(X, U)) :
    (uliftPointEquiv p).val.sectionValue s = ULift.up (p.val.sectionValue s) := by
  by_cases h : p.val (closedPoint ℂ) ∈ U
  · exact Scheme.Hom.sectionValue_specMap_comp _ _
      (Scheme.preimage_eq_top_of_closedPoint_mem _ h) s
  · rw [Scheme.Hom.sectionValue_of_apply_closedPoint_notMem _ h,
      Scheme.Hom.sectionValue_of_apply_closedPoint_notMem _ (by rwa [uliftPointEquiv_closedPoint])]
    rfl

/-- The spaces of complex points and of `ULift ℂ`-valued points are homeomorphic, as the topology on
either side is determined by the values of sections on affine open subsets. -/
def uliftPointHomeomorph :
    Points (R := ℂ) f ≃ₜ Points (R := ULift.{0} ℂ) (uliftStructureMap f) where
  toEquiv := uliftPointEquiv
  continuous_toFun := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := p.val (closedPoint ℂ)) (U := (⊤ : X.Opens)) trivial
    refine (continuousAt_iff_of_isAffineOpen hU
      (Set.mem_of_eq_of_mem (uliftPointEquiv_closedPoint p) hpU)).mpr fun s ↦ ?_
    exact (continuous_uliftUp.continuousAt.comp ((continuousAt_iff_of_isAffineOpen hU hpU).mp
      (continuousAt_id (x := p)) s)).congr
        (.of_forall fun q ↦ (sectionValue_uliftPointEquiv q s).symm)
  continuous_invFun := continuous_iff_continuousAt.mpr fun q ↦ by
    obtain ⟨p, rfl⟩ := uliftPointEquiv.surjective q
    obtain ⟨U, hU, hpU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := p.val (closedPoint ℂ)) (U := (⊤ : X.Opens)) trivial
    refine (continuousAt_iff_of_isAffineOpen hU ((congrArg (fun q : Points (R := ℂ) f ↦
      q.val (closedPoint ℂ) ∈ U) (uliftPointEquiv.symm_apply_apply p)).mpr hpU)).mpr fun s ↦ ?_
    have hid : ContinuousAt (fun q : Points (R := ULift.{0} ℂ) (uliftStructureMap f) ↦ q)
      (uliftPointEquiv p) := continuousAt_id
    refine (continuous_uliftDown.continuousAt.comp ((continuousAt_iff_of_isAffineOpen hU
      (by exact Set.mem_of_eq_of_mem (uliftPointEquiv_closedPoint p) hpU)).mp hid s)).congr
        (.of_forall fun q ↦ ?_)
    obtain ⟨p, rfl⟩ := uliftPointEquiv.surjective q
    exact (congrArg ULift.down (sectionValue_uliftPointEquiv p s)).trans
      (congrArg (·.val.sectionValue s) (uliftPointEquiv.symm_apply_apply p)).symm

/-- The homeomorphism of spaces of points is the bijection `uliftPointEquiv`. -/
@[simp]
theorem uliftPointHomeomorph_apply (p : Points (R := ℂ) f) :
    uliftPointHomeomorph p = uliftPointEquiv p :=
  (rfl)

variable (f) in
/-- The scheme over `Spec (ULift ℂ)` given by a morphism `f : X ⟶ Spec ℂ` locally of finite type. -/
@[expose]
def ofHom [LocallyOfFiniteType f] : LocallyOfFiniteTypeComplexScheme.{0} :=
  ⟨Over.mk (uliftStructureMap f),
    (inferInstance : LocallyOfFiniteType (f ≫ specULiftIso.hom))⟩

variable {Y : Scheme.{0}} {g : Y ⟶ Spec (.of ℂ)}

/-- A morphism over `Spec ℂ`, as a morphism over `Spec (ULift ℂ)`. -/
def ofHomMap [LocallyOfFiniteType f] [LocallyOfFiniteType g] (j : X ⟶ Y) (hj : j ≫ g = f) :
    ofHom f ⟶ ofHom g :=
  ObjectProperty.homMk <| Over.homMk j <|
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ specULiftIso.hom) hj)

/-- The underlying morphism of schemes of `ofHomMap j hj` is `j`. -/
@[simp]
theorem ofHomMap_hom_left [LocallyOfFiniteType f] [LocallyOfFiniteType g] (j : X ⟶ Y)
    (hj : j ≫ g = f) : (ofHomMap j hj).hom.left = j :=
  (rfl)

end TauCeti.LocallyOfFiniteTypeComplexScheme
