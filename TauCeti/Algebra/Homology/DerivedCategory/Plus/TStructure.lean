/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Concentrated objects and truncation triangles in the bounded below derived category

An object `Y` of the bounded below derived category `D⁺(C)` of an abelian category which is both
`≥ q` and `≤ q` for the canonical t-structure is isomorphic to its cohomology `Hᵠ(Y)` placed in
degree `q`, naturally in `Y` (`DerivedCategory.Plus.isoSingleFunctorHomology`). This is the
isomorphism `DerivedCategory.isoSingleFunctorHomology` of the derived category, lifted along the
full inclusion of `D⁺(C)`.

Let `K` be an object of `D⁺(C)` with cohomology in degrees `a, …, b`. The truncation triangle
`τ_{<b} K ⟶ K ⟶ τ_{≥b} K` lies in `D⁺(C)`, its third object is `Hᵇ(K)` placed in degree `b`, and
its first object has the cohomology of `K` in degrees `< b`
(`DerivedCategory.Plus.exists_distTriang_top`). This is the inductive step for statements about
objects with bounded cohomology which are known for the objects of `C` placed in a single degree.

The identification of an object concentrated in one degree is adapted from Richard Eager’s
unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object `Y` of the bounded below derived category which is both `≥ q` and `≤ q` is isomorphic
to its cohomology `Hᵠ(Y)` placed in degree `q`. After identifying the single objects via
`singleFunctorιIso`, it agrees with `DerivedCategory.isoSingleFunctorHomology`. -/
noncomputable def isoSingleFunctorHomology (Y : Plus C) (q : ℤ) [Y.IsGE q] [Y.IsLE q] :
    Y ≅ (singleFunctor C q).obj ((homologyFunctor C q).obj Y) :=
  ι.preimageIso ((DerivedCategory.isoSingleFunctorHomology (ι.obj Y) q) ≪≫
    ((singleFunctorιIso C q).app _).symm)

/-- The forward map under the inclusion is the unbounded comparison followed by the
inverse of `singleFunctorιIso`. -/
lemma isoSingleFunctorHomology_hom_hom (Y : Plus C) (q : ℤ) [Y.IsGE q] [Y.IsLE q] :
    (isoSingleFunctorHomology Y q).hom.hom =
      (DerivedCategory.isoSingleFunctorHomology (ι.obj Y) q).hom ≫
        (singleFunctorιIso C q).inv.app ((homologyFunctor C q).obj Y) :=
  ι.map_preimage _

/-- The inverse map under the inclusion is `singleFunctorιIso` followed by the inverse of the
unbounded comparison. -/
lemma isoSingleFunctorHomology_inv_hom (Y : Plus C) (q : ℤ) [Y.IsGE q] [Y.IsLE q] :
    (isoSingleFunctorHomology Y q).inv.hom =
      (singleFunctorιIso C q).hom.app ((homologyFunctor C q).obj Y) ≫
        (DerivedCategory.isoSingleFunctorHomology (ι.obj Y) q).inv :=
  ι.map_preimage _

/-- The isomorphism `DerivedCategory.Plus.isoSingleFunctorHomology` is natural. -/
@[reassoc]
lemma isoSingleFunctorHomology_hom_naturality {Y Y' : Plus C} (f : Y ⟶ Y') (q : ℤ) [Y.IsGE q]
    [Y.IsLE q] [Y'.IsGE q] [Y'.IsLE q] :
    f ≫ (isoSingleFunctorHomology Y' q).hom =
      (isoSingleFunctorHomology Y q).hom ≫
        (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  apply ι.map_injective
  have h := DerivedCategory.isoSingleFunctorHomology_hom_naturality (q := q) (ι.map f)
  have h' := (singleFunctorιIso C q).inv.naturality ((homologyFunctor C q).map f)
  simp only [ι.map_comp, ObjectProperty.ι_map, isoSingleFunctorHomology_hom_hom] at h ⊢
  -- The bounded below homology functor is the composite with the inclusion.
  dsimp only [homologyFunctor, Functor.comp_map, Functor.comp_obj, ObjectProperty.ι_map] at h' ⊢
  rw [← Category.assoc, h, Category.assoc]
  exact (congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm

/-- Splitting off the top cohomology object: if `K` is `≥ a` and `≤ b`, there is a distinguished
triangle `L ⟶ K ⟶ M ⟶ L⟦1⟧` in `D⁺(C)`, where `M` is `Hᵇ(K)` placed in degree `b`, and `L` is `≥ a`
and `≤ b - 1` with the same cohomology as `K` in degrees `< b`. It is the truncation triangle
`τ_{<b} K ⟶ K ⟶ τ_{≥b} K`. -/
theorem exists_distTriang_top (K : DerivedCategory.Plus C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    ∃ (L M : DerivedCategory.Plus C) (f : L ⟶ K) (g : K ⟶ M) (h : M ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory.Plus C) ∧ L.IsGE a ∧ L.IsLE (b - 1) ∧
        Nonempty (((Plus.singleFunctor C 0).obj ((Plus.homologyFunctor C b).obj K))⟦-b⟧ ≅ M) ∧
        ∀ q < b, Nonempty
          ((Plus.homologyFunctor C q).obj L ≅ (Plus.homologyFunctor C q).obj K) := by
  let K' := Plus.ι.obj K
  let L : DerivedCategory.Plus C :=
    ⟨(DerivedCategory.TStructure.t.truncLT b).obj K', a, inferInstance⟩
  let M : DerivedCategory.Plus C :=
    ⟨(DerivedCategory.TStructure.t.truncGE b).obj K', b, inferInstance⟩
  let f : L ⟶ K := ObjectProperty.homMk ((DerivedCategory.TStructure.t.truncLTι b).app K')
  let g : K ⟶ M := ObjectProperty.homMk ((DerivedCategory.TStructure.t.truncGEπ b).app K')
  let h : M ⟶ L⟦(1 : ℤ)⟧ := ObjectProperty.homMk
    (((DerivedCategory.TStructure.t.triangleLTGE b).obj K').mor₃ ≫
      (Plus.ι.commShiftIso (1 : ℤ)).inv.app L)
  have e : Plus.ι.mapTriangle.obj (Triangle.mk f g h) ≅
      (DerivedCategory.TStructure.t.triangleLTGE b).obj K' := by
    refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ <;>
      simp [f, g, h, K', L, M]
  refine ⟨L, M, f, g, h, (Plus.ι.map_distinguished_iff _).1 (isomorphic_distinguished _
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished b K') _ e),
    (Plus.isGE_ι_obj_iff L a).1
      (inferInstanceAs (((DerivedCategory.TStructure.t.truncLT b).obj K').IsGE a)),
    (Plus.isLE_ι_obj_iff L (b - 1)).1
      (inferInstanceAs (((DerivedCategory.TStructure.t.truncLT b).obj K').IsLE (b - 1))),
    ⟨?_⟩, fun q hq ↦ ?_⟩
  · -- `τ_{≥b} K` is concentrated in degree `b`, where its cohomology is that of `K`
    have := isIso_homologyFunctor_map_truncGEπ_app K' (le_refl b)
    have e := asIso ((DerivedCategory.homologyFunctor C b).map
      ((DerivedCategory.TStructure.t.truncGEπ b).app K'))
    exact ((Plus.singleFunctors C).shiftIso (-b) b 0 (by lia)).app _ ≪≫ Plus.ι.preimageIso
      ((DerivedCategory.singleFunctor C b).mapIso e ≪≫
        (DerivedCategory.isoSingleFunctorHomology
          ((DerivedCategory.TStructure.t.truncGE b).obj K') b).symm)
  · have := isIso_homologyFunctor_map_truncLTι_app K' hq
    have e := asIso ((DerivedCategory.homologyFunctor C q).map
      ((DerivedCategory.TStructure.t.truncLTι b).app K'))
    exact ⟨e⟩

end DerivedCategory.Plus
