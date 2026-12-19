/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.AlgebraicTopology.SimplicialSet.Internal
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.Category.TopCat.GrpObj

/-!
# Pointwise operations on singular simplices

The simplices of a singular monoid are the continuous maps from the corresponding
topological simplex, with pointwise multiplication. For a topological group,
inversion is also pointwise.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj
open scoped CategoryTheory.Obj

attribute [local instance] TauCeti.topCatGrpObj

universe u

namespace TauCeti.TopCat

variable {T : Type u} [Monoid T] [TopologicalSpace T] [ContinuousMul T]
  {n : SimplexCategoryᵒᵖ}

/-- The singular monoid unit is constant with value the identity. -/
@[simp↓]
theorem simplexMap_toSSet_one_apply (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (η[TopCat.toSSet.obj (TopCat.of T)].app n PUnit.unit) t = (1 : T) := by
  rfl

/-- Multiplication of singular simplices in a topological monoid is pointwise. -/
@[simp↓]
theorem simplexMap_toSSet_mul_apply
    (g h : (TopCat.toSSet.obj (TopCat.of T)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (μ[TopCat.toSSet.obj (TopCat.of T)].app n (g, h)) t =
      (simplexMap g t : T) * simplexMap h t := by
  exact congrArg (fun z : T × T ↦ z.1 * z.2) (simplexMap_μ_apply g h t)

/-- Inversion of singular simplices in a topological group is pointwise. -/
@[simp↓]
theorem simplexMap_toSSet_inv_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : (TopCat.toSSet.obj (TopCat.of G)).obj n)
    (t : SimplexCategory.toTop.{u}.obj n.unop) :
    simplexMap (ι[TopCat.toSSet.obj (TopCat.of G)].app n g) t = (simplexMap g t : G)⁻¹ := by
  rfl

attribute [local instance] SSet.monObjMonoid

/-- The degreewise monoid of the singular complex is the pointwise monoid of continuous maps
from the corresponding topological simplex. -/
def simplexMapMulEquiv (T : Type u) [Monoid T] [TopologicalSpace T] [ContinuousMul T]
    (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj (TopCat.of T)).obj n ≃* C(SimplexCategory.toTop.{u}.obj n.unop, T) where
  toEquiv := Equiv.ulift.trans
    (TopCat.Hom.equivContinuousMap (SimplexCategory.toTop.obj n.unop) (TopCat.of T))
  map_mul' g h := ContinuousMap.ext fun t ↦ simplexMap_toSSet_mul_apply g h t

/-- The multiplicative equivalence forgets to the usual map of a singular simplex. -/
@[simp]
lemma simplexMapMulEquiv_apply (g : (TopCat.toSSet.obj (TopCat.of T)).obj n) :
    simplexMapMulEquiv T n g = simplexMap g := (rfl)

end TauCeti.TopCat
