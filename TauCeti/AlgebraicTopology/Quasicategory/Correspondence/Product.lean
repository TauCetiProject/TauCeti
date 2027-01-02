/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Pointwise
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Product

/-!
# Products of geometric setups and correspondences

The product of a family of geometric setups has the componentwise admissible edges.
A simplex of correspondences in this product is exactly a family of simplices of
correspondences. Thus the induced fan is a product, including for an empty family.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

variable {ι : Type v} {X : ι → SSet.{u}} {A : Fan X} (hA : IsLimit A)
  (E : ∀ i, Set (X i _⦋1⦌))

include hA

/-- The projections from a product are morphisms of setups. -/
lemma isGeometricSetupHom_proj (i : ι) :
    IsGeometricSetupHom (pointwiseEdges A.proj E) (E i) (A.proj i) :=
  isGeometricSetupHom_of_pointwise i fun _ hs _ ↦
    (isPullbackSquare_iff_of_isLimit_fan hA _).mp hs i

/-- A map into the product is a morphism of setups if and only if each component is. -/
lemma isGeometricSetupHom_iff_of_isLimit_fan {B : SSet.{u}} {D : Set (B _⦋1⦌)} (f : B ⟶ A.pt) :
    IsGeometricSetupHom D (pointwiseEdges A.proj E) f ↔
      ∀ i, IsGeometricSetupHom D (E i) (f ≫ A.proj i) := by
  refine ⟨fun hf i ↦ hf.comp (isGeometricSetupHom_proj hA E i), fun h ↦ ⟨?_, ?_⟩⟩
  · exact fun _ he ↦ mem_pointwiseEdges.mpr fun i ↦ (h i).mapsTo he
  · intro s hs he
    rw [isPullbackSquare_iff_of_isLimit_fan hA]
    intro i
    rw [Category.assoc]
    exact (h i).isPullbackSquare hs he

/-- The product setup on an arbitrary product of quasicategories. -/
theorem isGeometricSetup_of_isLimit_fan [∀ i, Quasicategory (X i)]
    (h : ∀ i, IsGeometricSetup (X i) (E i)) :
    IsGeometricSetup A.pt (pointwiseEdges A.proj E) := by
  refine isGeometricSetup_pointwise h ?_ (isGeometricSetupHom_proj hA E)
  intro q hq
  have hq' (i : ι) : yonedaEquiv (horn₂₂.ι₁₂ ≫ q ≫ A.proj i) ∈ E i := by
    rw [← Category.assoc, yonedaEquiv_comp]
    exact mem_pointwiseEdges.mp hq i
  choose s hs H using fun i ↦ (h i).exists_isPullbackSquare _ (hq' i)
  refine ⟨Fan.IsLimit.lift hA s, ?_, ?_⟩
  · refine Fan.IsLimit.hom_ext hA _ _ fun i ↦ ?_
    rw [square.cospan_def, Category.assoc, Category.assoc, Fan.IsLimit.fac, ← square.cospan_def,
      hs]
  · rw [isPullbackSquare_iff_of_isLimit_fan hA]
    intro i
    rw [Fan.IsLimit.fac]
    exact H i

namespace corr

/-- A diagram in the product defines a simplex of correspondences if and only if
each of its projections does. -/
lemma isSimplex_iff_of_isLimit_fan {n : SimplexCategory} (s : shape.obj n ⟶ A.pt) :
    IsSimplex (pointwiseEdges A.proj E) s ↔ ∀ i, IsSimplex (E i) (s ≫ A.proj i) := by
  refine ⟨fun hs i ↦ hs.postcomp (isGeometricSetupHom_proj hA E i), fun h ↦ ⟨?_, ?_⟩⟩
  · intro a j hj
    rw [mem_pointwiseEdges]
    intro i
    rw [← yonedaEquiv_comp, Category.assoc]
    exact (h i).mem a j hj
  · intro a b hab
    rw [isPullbackSquare_iff_of_isLimit_fan hA]
    intro i
    rw [Category.assoc]
    exact (h i).cartesian a b hab

/-- Combine a family of simplicial maps to correspondence objects. -/
noncomputable def lift {B : SSet.{u}} (f : ∀ i, B ⟶ corr (X i) (E i)) :
    B ⟶ corr A.pt (pointwiseEdges A.proj E) where
  app _ := ↾fun x ↦ ⟨Fan.IsLimit.lift hA (fun i ↦ ((f i).app _ x).val), by
    rw [isSimplex_iff_of_isLimit_fan hA]
    intro i
    rw [Fan.IsLimit.fac]
    exact ((f i).app _ x).property⟩
  naturality n m θ := by
    ext x
    apply Subtype.ext
    refine Fan.IsLimit.hom_ext hA _ _ fun i ↦ ?_
    change Fan.IsLimit.lift hA (fun i ↦ ((f i).app m (B.map θ x)).val) ≫ A.proj i =
      (shape.map θ.unop ≫ Fan.IsLimit.lift hA (fun i ↦ ((f i).app n x).val)) ≫ A.proj i
    rw [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac, NatTrans.naturality_apply]
    rfl

@[reassoc (attr := simp)]
lemma lift_proj {B : SSet.{u}} (f : ∀ i, B ⟶ corr (X i) (E i)) (i : ι) :
    lift hA E f ≫ map (isGeometricSetupHom_proj hA E i) = f i := by
  ext n x
  apply Subtype.ext
  exact Fan.IsLimit.fac hA (fun i ↦ ((f i).app n x).val) i

/-- The correspondence functor preserves products of geometric setups. -/
noncomputable def isLimitFan :
    IsLimit (Fan.mk (corr A.pt (pointwiseEdges A.proj E))
      (fun i ↦ map (isGeometricSetupHom_proj hA E i)) :
        Fan (fun i ↦ corr (X i) (E i))) := by
  refine Fan.IsLimit.mk _ (fun s ↦ lift hA E s.proj) (fun s i ↦ lift_proj hA E s.proj i) ?_
  intro s m hm
  ext n x
  apply Subtype.ext
  refine Fan.IsLimit.hom_ext hA _ _ fun i ↦ ?_
  have H : m ≫ map (isGeometricSetupHom_proj hA E i) =
      lift hA E s.proj ≫ map (isGeometricSetupHom_proj hA E i) :=
    (hm i).trans (lift_proj hA E s.proj i).symm
  exact congrArg (fun g ↦ (g.app n x).val) H

end corr

end SSet
