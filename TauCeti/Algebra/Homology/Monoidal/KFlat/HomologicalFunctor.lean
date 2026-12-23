/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
import TauCeti.Algebra.Homology.Monoidal.Preadditive

/-!
# The cohomology of derived tensor products is a homological functor

Let `C` be an abelian braided monoidal category in which K-flat complexes form a left derivability
structure, so that the derived tensor product `TauCeti.derivedTensor C` is defined. For an object
`N` of the derived category and an integer `n`, the functor `K ↦ Hⁿ(K ⊗ᴸ N)` is homological: a
distinguished triangle `K₁ ⟶ K₂ ⟶ K₃ ⟶ K₁⟦1⟧` gives an exact sequence
`Hⁿ(K₁ ⊗ᴸ N) ⟶ Hⁿ(K₂ ⊗ᴸ N) ⟶ Hⁿ(K₃ ⊗ᴸ N)`, and its rotations continue this sequence on both sides.

A distinguished triangle is isomorphic to the image of a degreewise split short exact sequence of
complexes, and tensoring such a sequence with a K-flat resolution of `N` leaves it short exact.

The cohomology of `K⟦m⟧ ⊗ᴸ N` in degree `n` is that of `K ⊗ᴸ N` in degree `n + m`.

## Main results

* `CochainComplex.derivedTensorHomologyKFlatIso`: for `P` K-flat, `Hⁿ(K ⊗ᴸ P)` is the homology of
  the total tensor product `K ⊗ P`, naturally in the complex `K`.
* `CochainComplex.derivedTensorShiftHomologyIso`: for `P` K-flat, `Hⁿ(K⟦m⟧ ⊗ᴸ P) ≅ Hⁿ⁺ᵐ(K ⊗ᴸ P)`.
* `TauCeti.isZero_homologyFunctor_derivedTensor_shift_iff`: for all `K` and `N`, the cohomology of
  `K⟦m⟧ ⊗ᴸ N` vanishes in degree `n` exactly when that of `K ⊗ᴸ N` vanishes in degree `n + m`.
* `TauCeti.isHomological_derivedTensor_flip_comp_homologyFunctor`: `K ↦ Hⁿ(K ⊗ᴸ N)` is
  homological.

## References

* The Stacks Project, More on Algebra, Tag 064M.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex Pretriangulated
open scoped MonoidalCategory ZeroObject

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory C]

namespace CochainComplex

/-- For a K-flat complex `P`, the cohomology `Hⁿ(K ⊗ᴸ P)` is the homology of the total tensor
product `K ⊗ P`, naturally in the complex `K`. -/
def derivedTensorHomologyKFlatIso (P : CochainComplex C ℤ) [P.IsKFlat] (n : ℤ) :
    DerivedCategory.Q ⋙ (TauCeti.derivedTensor C).flip.obj (DerivedCategory.Q.obj P) ⋙
        DerivedCategory.homologyFunctor C n ≅
      (MonoidalCategory.curriedTensor (CochainComplex C ℤ)).flip.obj P ⋙
        HomologicalComplex.homologyFunctor C (.up ℤ) n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (asIso (Functor.bifunctorCounit₂ (TauCeti.derivedTensorCounit C) P) :
        DerivedCategory.Q ⋙ (TauCeti.derivedTensor C).flip.obj (DerivedCategory.Q.obj P) ≅
          (MonoidalCategory.curriedTensor (CochainComplex C ℤ)).flip.obj P ⋙ DerivedCategory.Q)
      _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C n)

/-- The isomorphism `derivedTensorHomologyKFlatIso` is induced by the counit
`K ⊗ᴸ P ⟶ K ⊗ P` of the derived tensor product. -/
@[simp]
lemma derivedTensorHomologyKFlatIso_hom_app (P : CochainComplex C ℤ) [P.IsKFlat] (n : ℤ)
    (K : CochainComplex C ℤ) :
    (P.derivedTensorHomologyKFlatIso n).hom.app K =
      (DerivedCategory.homologyFunctor C n).map
          (((TauCeti.derivedTensorCounit C).app K).app P) ≫
        (DerivedCategory.homologyFunctorFactors C n).hom.app _ := by
  simp [derivedTensorHomologyKFlatIso]

/-- For a K-flat complex `P`, the cohomology of `K⟦m⟧ ⊗ᴸ P` in degree `n` is the cohomology of
`K ⊗ᴸ P` in degree `n + m`. -/
def derivedTensorShiftHomologyIso (K P : CochainComplex C ℤ) [P.IsKFlat] (m n : ℤ) :
    (DerivedCategory.homologyFunctor C n).obj (((TauCeti.derivedTensor C).obj
        (DerivedCategory.Q.obj (K⟦m⟧))).obj (DerivedCategory.Q.obj P)) ≅
      (DerivedCategory.homologyFunctor C (n + m)).obj
        (((TauCeti.derivedTensor C).obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj P)) :=
  (P.derivedTensorHomologyKFlatIso n).app (K⟦m⟧) ≪≫
    (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
      (mapBifunctorShift₁Iso K P (MonoidalCategory.curriedTensor C) m) ≪≫
        (ShiftSequence.shiftIso C m n (n + m) (add_comm _ _)).app (K ⊗ P) ≪≫
          ((P.derivedTensorHomologyKFlatIso (n + m)).app K).symm

/-- Through `derivedTensorHomologyKFlatIso`, the isomorphism `derivedTensorShiftHomologyIso` is the
one induced on homology by the isomorphism of total tensor products `K⟦m⟧ ⊗ P ≅ (K ⊗ P)⟦m⟧`. -/
@[reassoc]
lemma derivedTensorShiftHomologyIso_hom_comp (K P : CochainComplex C ℤ) [P.IsKFlat] (m n : ℤ) :
    (derivedTensorShiftHomologyIso K P m n).hom ≫
        (P.derivedTensorHomologyKFlatIso (n + m)).hom.app K =
      (P.derivedTensorHomologyKFlatIso n).hom.app (K⟦m⟧) ≫
        (HomologicalComplex.homologyFunctor C (.up ℤ) n).map
          (mapBifunctorShift₁Iso K P (MonoidalCategory.curriedTensor C) m).hom ≫
            (ShiftSequence.shiftIso C m n (n + m) (add_comm _ _)).hom.app (K ⊗ P) := by
  simp only [derivedTensorShiftHomologyIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app]
  exact congr_arg (_ ≫ _ ≫ ·) (Category.comp_id _)

end CochainComplex

namespace TauCeti

open DerivedCategory

/-- Shifting an object shifts the cohomology of its derived tensor products: `Hⁿ(K⟦m⟧ ⊗ᴸ N)`
vanishes exactly when `Hⁿ⁺ᵐ(K ⊗ᴸ N)` does. -/
lemma isZero_homologyFunctor_derivedTensor_shift_iff (K N : DerivedCategory C) (m n : ℤ) :
    IsZero ((homologyFunctor C n).obj (((derivedTensor C).obj (K⟦m⟧)).obj N)) ↔
      IsZero ((homologyFunctor C (n + m)).obj (((derivedTensor C).obj K).obj N)) := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso N
  let L := Q.objPreimage K
  let i : Q.obj L ≅ K := Q.objObjPreimageIso K
  let i' : Q.obj (L⟦m⟧) ≅ K⟦m⟧ := (Q.commShiftIso m).app L ≪≫ (shiftFunctor _ m).mapIso i
  have h {K' K'' : DerivedCategory C} (j : K' ≅ K'') (k : ℤ) := ((homologyFunctor C k).mapIso
    (((derivedTensor C).mapIso j).app (Q.obj P) ≪≫ ((derivedTensor C).obj K'').mapIso e)).isZero_iff
  exact (h i' n).symm.trans ((L.derivedTensorShiftHomologyIso P m n).isZero_iff.trans (h i _))

/-- The sequence `Hⁿ(K₁ ⊗ᴸ N) ⟶ Hⁿ(K₂ ⊗ᴸ N) ⟶ Hⁿ(K₃ ⊗ᴸ N)` of a degreewise split short exact
sequence of complexes is exact, when `N` is represented by a K-flat complex `P`. -/
private lemma exact_map_derivedTensor_flip (P : CochainComplex C ℤ) [P.IsKFlat] (n : ℤ)
    [((derivedTensor C).flip.obj (Q.obj P) ⋙ homologyFunctor C n).PreservesZeroMorphisms]
    {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) [∀ p, IsSplitMono (S.f.f p)] :
    ((S.map Q).map ((derivedTensor C).flip.obj (Q.obj P) ⋙ homologyFunctor C n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((shortExact_tensorRightShortComplex P S hS).homology_exact₂ n)
  let e := P.derivedTensorHomologyKFlatIso n
  exact (ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
    (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm).symm

instance preservesZeroMorphisms_derivedTensor_flip_comp_homologyFunctor
    (N : DerivedCategory C) (n : ℤ) :
    ((derivedTensor C).flip.obj N ⋙ homologyFunctor C n).PreservesZeroMorphisms := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso N
  have h : IsZero ((Q ⋙ (derivedTensor C).flip.obj (Q.obj P) ⋙ homologyFunctor C n).obj 0) := by
    refine IsZero.of_iso ?_ ((P.derivedTensorHomologyKFlatIso n).app 0)
    exact Functor.map_isZero (HomologicalComplex.homologyFunctor C (.up ℤ) n)
      ((MonoidalCategory.tensorRight P).map_isZero (isZero_zero _))
  have : ((derivedTensor C).flip.obj (Q.obj P) ⋙ homologyFunctor C n).PreservesZeroMorphisms :=
    preservesZeroMorphisms_of_map_zero_object
      ((((derivedTensor C).flip.obj (Q.obj P) ⋙ homologyFunctor C n).mapIso
        Q.mapZeroObject.symm).trans h.isoZero)
  exact preservesZeroMorphisms_of_iso
    (Functor.isoWhiskerRight ((derivedTensor C).flip.mapIso e) (homologyFunctor C n))

/-- **The cohomology of derived tensor products is homological.** For an object `N` of the derived
category, the functor `K ↦ Hⁿ(K ⊗ᴸ N)` sends distinguished triangles to exact sequences. -/
instance isHomological_derivedTensor_flip_comp_homologyFunctor (N : DerivedCategory C) (n : ℤ) :
    ((derivedTensor C).flip.obj N ⋙ homologyFunctor C n).IsHomological := by
  obtain ⟨P, _, ⟨e⟩⟩ := exists_isKFlat_iso N
  suffices ((derivedTensor C).flip.obj (Q.obj P) ⋙ homologyFunctor C n).IsHomological from
    IsHomological.of_iso
      (Functor.isoWhiskerRight ((derivedTensor C).flip.mapIso e) (homologyFunctor C n))
  refine .mk' _ fun T hT ↦ ?_
  -- `T` is the rotation of the image of the triangle of a mapping cone
  obtain ⟨A, B, φ, ⟨i⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang _ hT)
  let T' := (Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ)).rotate
  refine ⟨T', (triangleRotation _).counitIso.symm.app T ≪≫ (rotate _).mapIso i, ?_⟩
  let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
  have hS : S.ShortExact := shortExact_of_degreewise_shortExact _ fun m ↦
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ m).shortExact
  have (m : ℤ) : IsSplitMono (S.f.f m) :=
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ m).isSplitMono_f
  refine ShortComplex.exact_of_iso (Functor.mapShortComplex _ |>.mapIso ?_)
    (exact_map_derivedTensor_flip P n hS)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) ((Q.commShiftIso (1 : ℤ)).app A)
    (by simp [S, T']) (by simp [S, T'])

end TauCeti
