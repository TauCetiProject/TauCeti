/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Cech.DoubleComplex
import Mathlib.Topology.ContinuousMap.Sigma

/-!
# Unordered Čech columns

The singular simplices of a term of the Čech nerve of a cover split over all tuples of
cover members. In each tuple the summand consists of the singular simplices in the
intersection of those members. The decomposition follows from connectedness of the
source simplex and the universal property of the wide pullback.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TopologicalSpace Opposite
open scoped Simplicial

universe u v

namespace TauCeti.TopCat

variable {X : TopCat.{u}} {ι : Type u} {J : Type} (U : ι → Opens X)

/-- The intersection of the members selected by a tuple of indices. -/
def openCoverTupleIntersection (a : J → ι) : Set X :=
  ⋂ j, (U (a j) : Set X)

@[simp]
theorem mem_openCoverTupleIntersection (a : J → ι) (x : X) :
    x ∈ openCoverTupleIntersection U a ↔ ∀ j, x ∈ U (a j) := by
  simp [openCoverTupleIntersection]

/-- Inclusion of a tuple intersection into the wide pullback of the open-cover map. -/
def openCoverTupleInclusion (a : J → ι) :
    TopCat.of (openCoverTupleIntersection U a) ⟶
      widePullback X (fun _ : J ↦ TopCat.of (Σ i, U i)) (fun _ ↦ openCoverMap U) :=
  WidePullback.lift (TopCat.ofHom (ContinuousMap.subtypeVal _))
    (fun j ↦ TopCat.ofHom (⟨fun x ↦ ⟨a j, x.val, (mem_openCoverTupleIntersection U a _).1
      x.property j⟩, continuous_sigmaMk.comp (continuous_subtypeVal.subtype_mk _)⟩))
    (fun _ ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      rw [CategoryTheory.comp_apply, openCoverMap_apply]
      rfl)

@[reassoc (attr := simp)]
theorem openCoverTupleInclusion_base (a : J → ι) :
    openCoverTupleInclusion U a ≫ WidePullback.base (fun _ : J ↦ openCoverMap U) =
      TopCat.ofHom (ContinuousMap.subtypeVal _) :=
  WidePullback.lift_base _ _ _ _

/-- The projection to the disjoint union records the corresponding entry of the tuple. -/
theorem openCoverTupleInclusion_π_apply (a : J → ι) (j : J)
    (x : openCoverTupleIntersection U a) :
    (openCoverTupleInclusion U a ≫ WidePullback.π (fun _ : J ↦ openCoverMap U) j) x =
      ⟨a j, x.val, (mem_openCoverTupleIntersection U a _).1 x.property j⟩ := by
  rw [openCoverTupleInclusion, WidePullback.lift_π]
  rfl

/-- Maps from a connected source to the wide pullback are parametrized by a tuple and
a continuous map into its intersection. -/
theorem openCoverTupleInclusion_bijective {D : TopCat.{u}} [ConnectedSpace D] :
    Function.Bijective (fun z : Σ a : J → ι, D ⟶ TopCat.of (openCoverTupleIntersection U a) ↦
      z.2 ≫ openCoverTupleInclusion U z.1) := by
  constructor
  · rintro ⟨a, f⟩ ⟨b, g⟩ h
    change f ≫ openCoverTupleInclusion U a = g ≫ openCoverTupleInclusion U b at h
    have hab : a = b := by
      funext j
      let x : D := Classical.choice inferInstance
      let π := WidePullback.π (fun _ : J ↦ openCoverMap U) j
      have hp : f ≫ (openCoverTupleInclusion U a ≫ π) =
          g ≫ (openCoverTupleInclusion U b ≫ π) := by
        simpa only [← Category.assoc] using congrArg (· ≫ π) h
      have he := congrArg (fun k ↦ (k x).1) hp
      rw [CategoryTheory.comp_apply f (openCoverTupleInclusion U a ≫ π) x,
        CategoryTheory.comp_apply g (openCoverTupleInclusion U b ≫ π) x,
        openCoverTupleInclusion_π_apply, openCoverTupleInclusion_π_apply] at he
      exact he
    subst b
    apply congrArg (Sigma.mk a)
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    have hb := congrArg (fun k ↦ (k ≫ WidePullback.base (fun _ : J ↦ openCoverMap U)) x) h
    simpa only [Category.assoc, openCoverTupleInclusion_base, CategoryTheory.comp_apply,
      TopCat.hom_ofHom, ContinuousMap.subtypeVal_apply] using hb
  · intro f
    let b := f ≫ WidePullback.base (fun _ : J ↦ openCoverMap U)
    have hl (j : J) := (f ≫ WidePullback.π (fun _ : J ↦ openCoverMap U) j).hom.exists_lift_sigma
    choose a g hg using hl
    have hbase (j : J) (x : D) : ((g j x : U (a j)) : X) = b x := by
      have he := congrArg (fun h : C(D, Σ i, U i) ↦ ((h x).2 : X)) (hg j)
      have hp := congrArg (fun h : D ⟶ X ↦ h x) (by
        rw [Category.assoc, WidePullback.π_arrow] :
        (f ≫ WidePullback.π (fun _ : J ↦ openCoverMap U) j) ≫ openCoverMap U = b)
      simp only [CategoryTheory.comp_apply, openCoverMap_apply] at hp
      exact he.symm.trans hp
    let l : D ⟶ TopCat.of (openCoverTupleIntersection U a) :=
      TopCat.ofHom ⟨fun x ↦ ⟨b x, (mem_openCoverTupleIntersection U a _).2
        fun j ↦ hbase j x ▸ (g j x).property⟩, b.hom.continuous.subtype_mk _⟩
    refine ⟨⟨a, l⟩, WidePullback.hom_ext _ _ _ ?_ ?_⟩
    · intro j
      apply ConcreteCategory.hom_ext
      intro x
      rw [Category.assoc, CategoryTheory.comp_apply, openCoverTupleInclusion_π_apply]
      have he := congrArg (fun h : C(D, Σ i, U i) ↦ h x) (hg j)
      rw [he]
      apply congrArg (Sigma.mk (a j))
      exact Subtype.ext (hbase j x).symm
    · rw [Category.assoc, openCoverTupleInclusion_base]
      rfl

/-- A singular simplex in the wide pullback belongs to exactly one tuple summand. -/
theorem toSSet_openCoverTupleInclusion_bijective (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun z : Σ a : J → ι,
        (TopCat.toSSet.obj (TopCat.of (openCoverTupleIntersection U a))).obj n ↦
      (TopCat.toSSet.map (openCoverTupleInclusion U z.1)).app n z.2) := by
  let D := SimplexCategory.toTop.{u}.obj n.unop
  let : ConnectedSpace D := inferInstanceAs (ConnectedSpace (SimplexCategory.toTop.{u}.obj n.unop))
  exact Equiv.ulift.symm.bijective.comp ((openCoverTupleInclusion_bijective U (D := D)).comp
    (Equiv.sigmaCongrRight (fun _ ↦ Equiv.ulift)).bijective)

/-- The singular simplicial set of the wide pullback is the coproduct of the tuple intersections. -/
def isColimitOpenCoverTupleSSetCofan :
    IsColimit (Cofan.mk
      (TopCat.toSSet.obj
        (widePullback X (fun _ : J ↦ TopCat.of (Σ i, U i)) (fun _ ↦ openCoverMap U)))
      (fun a : J → ι ↦ TopCat.toSSet.map (openCoverTupleInclusion U a))) :=
  evaluationJointlyReflectsColimits _ fun n ↦ (isColimitMapCoconeCofanMkEquiv _ _ _).symm
    ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2
      (toSSet_openCoverTupleInclusion_bijective U n)).some

/-- The inclusion of a tuple intersection into its term of the open-cover Čech nerve. -/
abbrev openCoverCechTupleInclusion {p : ℕ} (a : Fin (p + 1) → ι) :
    TopCat.of (openCoverTupleIntersection U a) ⟶ (openCoverArrow U).cechNerve _⦋p⦌ :=
  openCoverTupleInclusion U a

variable {C : Type v} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

/-- A column of the unordered Čech–singular bicomplex is the coproduct of the singular
chain complexes of the tuple intersections. -/
def isColimitOpenCoverSingularColumnCofan (p : ℕ) :
    IsColimit (Cofan.mk ((openCoverSingularBicomplex U R).X p)
      (fun a : Fin (p + 1) → ι ↦
        ((singularChainComplexFunctor.{u} C).obj R).map (openCoverCechTupleInclusion U a))) :=
  isColimitCofanMkObjOfIsColimit ((SSet.chainComplexFunctor.{u} C).obj R) _ _
    (isColimitOpenCoverTupleSSetCofan U)

end TauCeti.TopCat
