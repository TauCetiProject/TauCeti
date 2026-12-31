/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Canonical
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp.Points

/-!
# The abelian sheaf of points of a commutative group object

Let `(C, J)` be a subcanonical site, where `C` is braided cartesian monoidal. For a commutative
group object `G` of `C`, the points `T ↦ (T ⟶ G)`, written additively, form a sheaf of abelian
groups on `C`, since the underlying presheaf of sets is representable. A homomorphism of
commutative group objects acts on points by postcomposition. This is the abelian counterpart of
the sheaf of groups of points `CategoryTheory.GrothendieckTopology.uliftYonedaGrp`, for instance
for a commutative group scheme over a base scheme `S` in `Over S` with the fppf topology.

## Main declarations

* `CategoryTheory.GrothendieckTopology.yonedaAddCommGrp`: the functor sending a commutative group
  object to its sheaf of points, with values in abelian groups.
* `CategoryTheory.GrothendieckTopology.yonedaAddCommGrpObjEquiv`: its sections over `T` are the
  points `T ⟶ G`, written additively; restriction is precomposition
  (`toMul_yonedaAddCommGrpObjEquiv_map`) and a homomorphism acts by postcomposition
  (`yonedaAddCommGrpObjEquiv_map_hom_app`).
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.MonObj

universe v u

namespace CategoryTheory.GrothendieckTopology

open CommGrp

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (J : GrothendieckTopology C) [J.Subcanonical]

/-- The sheaf of points of a commutative group object `G` of a subcanonical site: the sheaf of
abelian groups `T ↦ (T ⟶ G)`, under the pointwise group law of `G`, written additively. A morphism
`T' ⟶ T` acts by precomposition, and a homomorphism of commutative group objects acts by
postcomposition.

Use `yonedaAddCommGrpObjEquiv` to identify its sections with points of `G`. -/
noncomputable def yonedaAddCommGrp : CommGrp C ⥤ Sheaf J AddCommGrpCat.{v} :=
  ObjectProperty.lift _
    { obj G :=
        { obj T := AddCommGrpCat.of (Additive (T.unop ⟶ G.X))
          map t := AddCommGrpCat.ofHom
            { toFun x := .ofMul (t.unop ≫ x.toMul)
              map_zero' := Additive.toMul.injective (MonObj.comp_one t.unop)
              map_add' x y := Additive.toMul.injective (MonObj.comp_mul t.unop x.toMul y.toMul) }
          map_id _ := AddCommGrpCat.ext fun _ ↦ Additive.toMul.injective (by simp)
          map_comp _ _ := AddCommGrpCat.ext fun _ ↦ Additive.toMul.injective (by simp) }
      map φ :=
        { app T := AddCommGrpCat.ofHom (pointsPostcomp T.unop φ)
          naturality _ _ _ := AddCommGrpCat.ext fun _ ↦ Additive.toMul.injective (by simp) }
      map_id _ := by ext : 2; exact AddCommGrpCat.ext fun _ ↦ pointsPostcomp_id _
      map_comp _ _ := by ext : 2; exact AddCommGrpCat.ext fun _ ↦ pointsPostcomp_comp _ _ _ }
    fun G ↦ by
      refine Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{v}) ?_
      rw [isSheaf_iff_isSheaf_of_type]
      -- Forgetting the group structure leaves the representable presheaf `T ↦ (T ⟶ G)`, up to
      -- `Additive`, which is a sheaf as `J` is subcanonical.
      exact Presieve.isSheaf_iso J
        (NatIso.ofComponents (fun _ ↦ Additive.toMul.toIso) fun _ ↦ rfl :
          _ ≅ CategoryTheory.yoneda.obj G.X).symm (Subcanonical.isSheaf_of_isRepresentable _)

variable {J}

/-- The abelian group of sections of the sheaf of points of `G` over `T` is the group of points
`T ⟶ G`, written additively. -/
noncomputable def yonedaAddCommGrpObjEquiv (G : CommGrp C) (T : Cᵒᵖ) :
    (J.yonedaAddCommGrp.obj G).obj.obj T ≃+ Additive (T.unop ⟶ G.X) :=
  AddEquiv.refl _

/-- Restriction of sections of the sheaf of points is precomposition. -/
@[simp]
lemma toMul_yonedaAddCommGrpObjEquiv_map (G : CommGrp C) {T T' : Cᵒᵖ} (f : T ⟶ T')
    (x : (J.yonedaAddCommGrp.obj G).obj.obj T) :
    (yonedaAddCommGrpObjEquiv G T' ((J.yonedaAddCommGrp.obj G).obj.map f x)).toMul =
      f.unop ≫ (yonedaAddCommGrpObjEquiv G T x).toMul :=
  (rfl)

/-- A homomorphism of commutative group objects acts on sections of the sheaves of points by
postcomposition. -/
@[simp]
lemma yonedaAddCommGrpObjEquiv_map_hom_app {G H : CommGrp C} (φ : G ⟶ H) (T : Cᵒᵖ)
    (x : (J.yonedaAddCommGrp.obj G).obj.obj T) :
    yonedaAddCommGrpObjEquiv H T ((J.yonedaAddCommGrp.map φ).hom.app T x) =
      pointsPostcomp T.unop φ (yonedaAddCommGrpObjEquiv G T x) :=
  (rfl)

end CategoryTheory.GrothendieckTopology
