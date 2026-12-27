/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import TauCeti.CategoryTheory.Sites.ContinuousMap

/-!
# Sheaves of continuous maps to topological groups on schemes

For a topological group `G`, `continuousMapSheafGrp G` is the sheaf of groups `T ↦ C(T, G)` on
schemes for the fppf topology. It is `ContinuousMap.yonedaGrpSheaf` for the underlying topological
spaces of schemes, and a sheaf by the fpqc sheaf theorem
`AlgebraicGeometry.isSheaf_fpqcTopology_continuousMapPresheaf` for continuous maps. This is the
analogue for groups of Mathlib's `AlgebraicGeometry.continuousMapPresheafAb`. The restriction to the
big fppf site of a scheme `S` is `Scheme.continuousMapGroup S G`.
The construction is functorial in continuous homomorphisms of the target group.
For discrete `G` this is the constant group sheaf.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe v u

namespace AlgebraicGeometry

/-- The sheaf of groups `T ↦ C(T, G)` on the big fppf site of schemes, for a topological group `G`.
If `G` is discrete, this is the constant sheaf of groups with value `G`.

The body is exposed because the sections over `T` are, by definition, the continuous maps
`C(T, G)`. -/
@[expose] def continuousMapSheafGrp (G : Type v) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Sheaf Scheme.fppfTopology.{u} GrpCat.{max v u} :=
  ContinuousMap.yonedaGrpSheaf Scheme.forgetToTop G <|
    .of_le Scheme.fppfTopology_le_fpqcTopology (isSheaf_fpqcTopology_continuousMapPresheaf G)

/-- Restriction along `f` in `continuousMapSheafGrp G` is precomposition with `f`. -/
@[simp]
lemma continuousMapSheafGrp_obj_map_apply {G : Type v} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] {T T' : Scheme.{u}ᵒᵖ} (f : T ⟶ T') (a : C(T.unop, G)) (x : T'.unop) :
    DFunLike.coe (F := C(T'.unop, G)) ((continuousMapSheafGrp G).obj.map f a) x = a (f.unop x) :=
  ContinuousMap.yonedaGrpSheaf_obj_map_apply (F := Scheme.forgetToTop)
    (.of_le Scheme.fppfTopology_le_fpqcTopology (isSheaf_fpqcTopology_continuousMapPresheaf G))
    f a x

namespace Scheme

/-- The sheaf of groups `T ↦ C(T, G)` on the big fppf site of a scheme `S`, for a topological
group `G`. If `G` is discrete, this is the constant group with value `G`.

The body is exposed because the sections over `T` are, by definition, the continuous maps
`C(T, G)`. Use `continuousMapGroup_map_apply` rather than unfolding the restrictions. -/
@[expose] def continuousMapGroup (S : Scheme.{u}) (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u} :=
  (continuousMapSheafGrp G).over S

variable (S : Scheme.{u}) {H G : Type u} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- Restriction along `f` in `continuousMapGroup S G` is precomposition with `f`. -/
@[simp]
lemma continuousMapGroup_map_apply {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') (a : C(T.unop.left, G))
    (x : T'.unop.left) :
    DFunLike.coe (F := C(T'.unop.left, G)) ((continuousMapGroup S G).obj.map f a) x =
      a (f.unop.left x) :=
  continuousMapSheafGrp_obj_map_apply f.unop.left.op a x

/-- The morphism of sheaves of groups `C(-, H) ⟶ C(-, G)` given by composition with a continuous
homomorphism `φ : H →ₜ* G`. -/
def continuousMapGroupMap (φ : H →ₜ* G) :
    continuousMapGroup S H ⟶ continuousMapGroup S G :=
  -- By the exposed definitions, `continuousMapGroup S G` is the image under `overPullback GrpCat S`
  -- of `continuousMapSheafGrp G`, which is `ContinuousMap.yonedaGrpSheaf Scheme.forgetToTop G _`.
  -- The proofs of `continuousMapGroupMap_id` and `continuousMapGroupMap_comp` also use this.
  (Scheme.fppfTopology.overPullback GrpCat S).map
    (ContinuousMap.yonedaGrpSheafMap (F := Scheme.forgetToTop)
      (.of_le Scheme.fppfTopology_le_fpqcTopology (isSheaf_fpqcTopology_continuousMapPresheaf H))
      (.of_le Scheme.fppfTopology_le_fpqcTopology (isSheaf_fpqcTopology_continuousMapPresheaf G)) φ)

/-- The morphism `continuousMapGroupMap S φ` is postcomposition with `φ` on sections. -/
@[simp]
lemma continuousMapGroupMap_hom_app_apply (φ : H →ₜ* G) (T : (Over S)ᵒᵖ) (a : C(T.unop.left, H))
    (x : T.unop.left) :
    DFunLike.coe (F := C(T.unop.left, G)) ((continuousMapGroupMap S φ).hom.app T a) x = φ (a x) :=
  ContinuousMap.yonedaGrpSheafMap_hom_app_apply (F := Scheme.forgetToTop) _ _ φ (op T.unop.left) a x

/-- The identity homomorphism induces the identity morphism. -/
@[simp]
lemma continuousMapGroupMap_id :
    continuousMapGroupMap S (ContinuousMonoidHom.id G) = 𝟙 (continuousMapGroup S G) := by
  rw [continuousMapGroupMap, ContinuousMap.yonedaGrpSheafMap_id]
  exact CategoryTheory.Functor.map_id _ _

/-- The morphism induced by a composite of homomorphisms is the composite of the induced
morphisms. -/
@[reassoc]
lemma continuousMapGroupMap_comp {K : Type u} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
    (ψ : H →ₜ* G) (φ : K →ₜ* H) :
    continuousMapGroupMap S (ψ.comp φ) =
      continuousMapGroupMap S φ ≫ continuousMapGroupMap S ψ := by
  rw [continuousMapGroupMap, ContinuousMap.yonedaGrpSheafMap_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

end Scheme

end AlgebraicGeometry
