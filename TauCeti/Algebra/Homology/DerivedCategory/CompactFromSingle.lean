/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromSingle
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Coyoneda
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Triangulated.Compact.Basic

/-!
# Compactness of an object of finite projective dimension in the derived category

Let `S` be an object of projective dimension less than `d` in an abelian category with exact
coproducts. If the functors `Extⁿ(S, -)`, for `n < d`, preserve coproducts, then `S`, placed in
any degree, is compact for coproducts in the derived category.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.17, p. 121,
  for the use of a uniform cohomological bound in the compactness argument.
-/

public section

open CategoryTheory Limits Opposite Pretriangulated TauCeti

universe w v u

namespace DerivedCategory

open TStructure

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasCoproducts.{w} C] [AB4OfSize.{w} C]

variable (S : C) (d : ℕ) [HasProjectiveDimensionLT S d]

/-- Maps from `S` in degree zero only see cohomology in degrees `-d < i ≤ 0`, so surjectivity of
the comparison map can be transported along maps that are isomorphisms there. -/
private lemma surjective_iff_of_isIso_homologyFunctor_map {J : Type w}
    {X Y : J → DerivedCategory C} (φ : ∀ j, X j ⟶ Y j)
    (hφ : ∀ j, ∀ i : ℤ, -(d : ℤ) < i → i ≤ 0 → IsIso ((homologyFunctor C i).map (φ j))) :
    Function.Surjective (sigmaComparisonAddHom ((singleFunctor C 0).obj S) X) ↔
      Function.Surjective (sigmaComparisonAddHom ((singleFunctor C 0).obj S) Y) := by
  have hbij {A B : DerivedCategory C} (f : A ⟶ B)
      (hf : ∀ i : ℤ, -(d : ℤ) < i → i ≤ 0 → IsIso ((homologyFunctor C i).map f)) :
      Function.Bijective fun g : (singleFunctor C 0).obj S ⟶ A ↦ g ≫ f :=
    (CategoryTheory.isIso_iff_bijective _).1
      (isIso_coyoneda_map_of_isIso_homologyFunctor_map S d 0 f (by simpa using hf))
  have hsum : Function.Bijective fun g : (singleFunctor C 0).obj S ⟶ ∐ X ↦
      g ≫ Limits.Sigma.map φ := by
    refine hbij _ fun i h h' ↦ ?_
    have (j : J) : IsIso ((homologyFunctor C i).map (φ j)) := hφ j i h h'
    rw [(IsIso.eq_inv_comp _).2 (sigmaComparison_map_sigmaMap (homologyFunctor C i) φ)]
    infer_instance
  have hm : Function.Surjective (DirectSum.map fun j ↦
      Preadditive.rightComp ((singleFunctor C 0).obj S) (φ j)) :=
    (DirectSum.map_surjective _).2 fun j ↦ (hbij (φ j) (hφ j)).2
  have hsq := funext (sigmaComparisonAddHom_postcomp ((singleFunctor C 0).obj S) X φ)
  rw [← Function.Surjective.of_comp_iff (sigmaComparisonAddHom _ Y) hm]
  exact (Function.Surjective.of_comp_iff' hsum _).symm.trans (iff_of_eq (congrArg _ hsq.symm))

variable [HasExt.{w} C]
  (h : ∀ n < d, ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (Abelian.extFunctorObj S n))

include h in
/-- The comparison map is surjective for a family of objects of `C` placed in one degree. -/
private lemma surjective_shift_singleFunctor {J : Type w} (M : J → C) (n : ℤ) :
    Function.Surjective (sigmaComparisonAddHom ((singleFunctor C 0).obj S)
      fun j ↦ ((singleFunctor C 0).obj (M j))⟦n⟧) := by
  let F := singleFunctor C 0 ⋙ shiftFunctor (DerivedCategory C) n
  have hzero (hF : ∀ f : (singleFunctor C 0).obj S ⟶ F.obj (∐ M), f = 0) :
      Function.Surjective (sigmaComparisonAddHom ((singleFunctor C 0).obj S) fun j ↦ F.obj (M j)) :=
    fun f ↦ ⟨0, by
      rw [map_zero, eq_comm, ← cancel_mono (PreservesCoproduct.iso F M).inv, zero_comp]
      exact hF _⟩
  rcases lt_or_ge n 0 with hn | hn
  · have : t.IsLE ((singleFunctor C 0).obj S) 0 := inferInstance
    have : t.IsGE (F.obj (∐ M)) (-n) := t.isGE_shift _ 0 n (-n) (by lia)
    exact hzero fun f ↦ t.zero f 0 (-n) (by lia)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  by_cases hm : m < d
  · have := h m hm J
    let H := preadditiveCoyoneda.obj (op ((singleFunctor C 0).obj S))
    have : PreservesColimitsOfShape (Discrete J) (F ⋙ H) :=
      preservesColimitsOfShape_of_natIso (Abelian.extFunctorObjIsoPreadditiveCoyoneda S m)
    have : PreservesColimit (Discrete.functor M ⋙ F) H :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves F (colimit.isColimit _))
        (isColimitOfPreserves (F ⋙ H) (colimit.isColimit _))
    exact (preservesColimit_preadditiveCoyoneda_obj_iff _ _).1
      (preservesColimit_of_iso_diagram H (Discrete.compNatIsoDiscrete M F))
  · refine hzero fun f ↦ ?_
    obtain ⟨x, rfl⟩ := Abelian.Ext.homAddEquiv.surjective f
    rw [x.eq_zero_of_hasProjectiveDimensionLT d (by lia), map_zero]

include h in
/-- The comparison map is surjective for a family with uniformly bounded cohomology. -/
private lemma surjective_of_isGE_of_isLE {J : Type w} (k : ℕ) (a b : ℤ) (hab : a + k = b)
    (X : J → DerivedCategory C) [∀ j, (X j).IsGE a] [∀ j, (X j).IsLE b] :
    Function.Surjective (sigmaComparisonAddHom ((singleFunctor C 0).obj S) X) := by
  have heart (a : ℤ) (Y : J → DerivedCategory C) [∀ j, (Y j).IsGE a] [∀ j, (Y j).IsLE a] :
      Function.Surjective (sigmaComparisonAddHom ((singleFunctor C 0).obj S) Y) := by
    choose M hM using fun j ↦ exists_iso_singleFunctor_obj_of_isGE_of_isLE (Y j) a
    let e (j : J) : Y j ≅ ((singleFunctor C 0).obj (M j))⟦-a⟧ :=
      (hM j).some ≪≫ (((singleFunctors C).shiftIso (-a) a 0 (by lia)).app (M j)).symm
    exact (surjective_iff_of_isIso_homologyFunctor_map S d (fun j ↦ (e j).hom)
      fun _ _ _ _ ↦ inferInstance).2 (surjective_shift_singleFunctor S d h M (-a))
  induction k generalizing a X with
  | zero =>
    obtain rfl : a = b := by lia
    exact heart a X
  | succ k ih =>
    have (j : J) : t.IsLE ((t.truncLT (a + 1)).obj (X j)) a :=
      t.isLE_truncLT_obj _ _ _ (by lia)
    have (j : J) : t.IsGE ((t.truncLT (a + 1)).obj (X j)) a := inferInstance
    have (j : J) : t.IsGE ((t.truncGE (a + 1)).obj (X j)) (a + 1) := inferInstance
    have (j : J) : t.IsLE ((t.truncGE (a + 1)).obj (X j)) b := inferInstance
    have h₁ := heart a fun j ↦ (t.truncLT (a + 1)).obj (X j)
    have h₃ := ih (a + 1) (by lia) fun j ↦ (t.truncGE (a + 1)).obj (X j)
    exact sigmaComparisonAddHom_surjective_obj₂ _ (fun j ↦ (t.triangleLTGE (a + 1)).obj (X j))
      (fun j ↦ t.triangleLTGE_distinguished _ _) h₁ h₃

include h in
/-- Let `S` have projective dimension less than `d` in an abelian category with exact
coproducts. If `Extⁿ(S, -)` preserves coproducts for every `n < d`, then `S`, placed in any
degree, is compact for coproducts in the derived category. -/
theorem isCompactForCoproducts_singleFunctor_obj_of_hasProjectiveDimensionLT (m : ℤ) :
    IsCompactForCoproducts ((singleFunctor C m).obj S) := by
  have h0 : IsCompactForCoproducts ((singleFunctor C 0).obj S) := by
    refine (isCompactForCoproducts_iff_surjective _).2 fun J X _ ↦ ?_
    -- Truncate every member of the family to the degrees `1 - d` to `0`.
    let Y (j : J) := (t.truncLT 1).obj (X j)
    have (j : J) : t.IsLE (Y j) 0 := t.isLE_truncLT_obj _ _ _ (by lia)
    refine (surjective_iff_of_isIso_homologyFunctor_map S d (fun j ↦ (t.truncLTι 1).app (X j))
      fun j i _ hi ↦ isIso_homologyFunctor_map_truncLTι_app (X j) (by lia)).1 ?_
    refine (surjective_iff_of_isIso_homologyFunctor_map S d (fun j ↦ (t.truncGEπ (1 - d)).app (Y j))
      fun j i hi _ ↦ ?_).2 ?_
    · exact (isIso_truncGE_map_iff_isIso_homologyFunctor_map
        ((t.truncGEπ (1 - d)).app (Y j)) (1 - d)).1 inferInstance i (by lia)
    have (j : J) : t.IsGE ((t.truncGE (1 - d)).obj (Y j)) (1 - d) := inferInstance
    have (j : J) : t.IsLE ((t.truncGE (1 - d)).obj (Y j)) 0 := inferInstance
    have (j : J) : t.IsLE ((t.truncGE (1 - d)).obj (Y j)) 1 := t.isLE_of_le _ 0 1 (by lia)
    exact surjective_of_isGE_of_isLE S d h d (1 - d) 1 (by lia) _
  exact (isCompactForCoproducts_iff_of_iso
    (((singleFunctors C).shiftIso (-m) m 0 (by lia)).app S)).1 (h0.shift _)

end DerivedCategory
