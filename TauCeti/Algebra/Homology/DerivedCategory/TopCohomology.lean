/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Killing the top cohomology of a complex

Let `L` be a complex in an abelian category `C`, concentrated in degrees `≤ c`. A morphism
`f : A ⟶ Lᶜ` is the same as a morphism of complexes to `L` from `A` placed in degree `c`. When the
composite of `f` with `Lᶜ ⟶ Hᶜ(L)` is an epimorphism, the cone of this morphism has cohomology only
in degrees `≤ c - 1`. This is the inductive step of arguments by descending induction on the
cohomological degree.

## Main results

* `DerivedCategory.exists_distTriang_of_epi_comp_pOpcycles`: the distinguished triangle
  `A[-c] ⟶ L ⟶ Z ⟶ A[-c]⟦1⟧` with `Z` in degrees `≤ c - 1`.
-/

public section

universe w

open CategoryTheory Limits Pretriangulated HomologicalComplex

/-- Let `L` be a complex in degrees `≤ c`, and suppose that there is a morphism `f : A ⟶ Lᶜ` whose
composite with `Lᶜ ⟶ Hᶜ(L)` is an epimorphism. Then there is a distinguished triangle in the derived
category whose first two objects are isomorphic to `A` placed in degree `c` and to `L`, and whose
third object has cohomology in degrees `≤ c - 1`. -/
theorem DerivedCategory.exists_distTriang_of_epi_comp_pOpcycles {C : Type*} [Category* C]
    [Abelian C] [HasDerivedCategory.{w} C] (L : CochainComplex C ℤ) (c : ℤ) [L.IsStrictlyLE c]
    {A : C} (f : A ⟶ L.X c) [Epi (f ≫ L.pOpcycles c)] :
    ∃ T ∈ distTriang (DerivedCategory C), Nonempty (T.obj₁ ≅ (singleFunctor C c).obj A) ∧
      Nonempty (T.obj₂ ≅ Q.obj L) ∧ T.obj₃.IsLE (c - 1) := by
  have hd (i : ℤ) (hi : c < i) : IsZero (L.X i) := L.isZero_of_isStrictlyLE c i hi
  let φ : (single C (.up ℤ) c).obj A ⟶ L :=
    mkHomFromSingle f fun i (hi : c + 1 = i) ↦ (hd i (by lia)).eq_of_tgt _ _
  have : IsIso (L.homologyι c) :=
    L.isIso_homologyι c (c + 1) (by simp) ((hd _ (by lia)).eq_of_tgt _ _)
  have : IsIso (((single C (.up ℤ) c).obj A).iCycles c) :=
    isIso_iCycles _ c (c + 1) (by simp) ((isZero_single_obj_X _ _ _ _ (by lia)).eq_of_tgt _ _)
  have : Epi (homologyMap φ c) := by
    have h : ((single C (.up ℤ) c).obj A).homologyπ c ≫ homologyMap φ c ≫ L.homologyι c =
        ((single C (.up ℤ) c).obj A).iCycles c ≫ (singleObjXSelf (.up ℤ) c A).hom ≫
          f ≫ L.pOpcycles c := by
      rw [homologyι_naturality, homology_π_ι_assoc, p_opcyclesMap, mkHomFromSingle_f,
        Category.assoc]
    have := epi_of_epi_fac h
    exact (epi_comp_iff_of_isIso (homologyMap φ c) (L.homologyι c)).1 this
  have hφ : Epi ((homologyFunctor C c).map (Q.map φ)) :=
    ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff (Arrow.isoMk
      ((homologyFunctorFactors C c).app _) ((homologyFunctorFactors C c).app _)
      ((homologyFunctorFactors C c).hom.naturality φ).symm)).2 this
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (Q.map φ)
  refine ⟨_, hT, ⟨((singleFunctorIsoCompQ C c).app A).symm⟩, ⟨Iso.refl _⟩,
    (isLE_iff _ _).2 fun i hi ↦ ?_⟩
  refine (HomologySequence.exact₃ _ hT i (i + 1)).isZero_of_both_zeros ?_ ?_
  · rcases (show c ≤ i by lia).eq_or_lt with rfl | hi
    · exact (HomologySequence.epi_homologyMap_mor₁_iff _ hT _).1 hφ
    · exact ((L.isZero_of_isLE c i hi).of_iso ((homologyFunctorFactors C i).app L)).eq_of_src _ _
  · exact ((((singleFunctor C c).obj A).isZero_of_isLE c (i + 1) (by lia)).of_iso
      ((homologyFunctor C _).mapIso ((singleFunctorIsoCompQ C c).app A).symm)).eq_of_tgt _ _
