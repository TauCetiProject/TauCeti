/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromSingle
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.CategoryTheory.Triangulated.CoproductTriangle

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

universe v u

namespace DerivedCategory

open TStructure

/-- An element of the value on a coproduct of an additive functor that preserves this
coproduct is a finite sum of elements coming from the summands. -/
private lemma exists_sum_of_preservesColimit {C : Type u} [Category.{v} C]
    (F : C ⥤ AddCommGrpCat.{v}) {J : Type v}
    (M : J → C) [HasCoproduct M] [PreservesColimit (Discrete.functor M) F] (x : F.obj (∐ M)) :
    ∃ (s : Finset J) (y : ∀ j, F.obj (M j)), x = ∑ j ∈ s, F.map (Sigma.ι M j) (y j) := by
  classical
  let φ : DirectSum J (fun j ↦ F.obj (M j)) →+ F.obj (∐ M) :=
    DirectSum.toAddMonoid fun j ↦ (F.map (Sigma.ι M j)).hom
  have hφ : AddCommGrpCat.ofHom (QuotientAddGroup.mk' φ.range) = 0 := by
    refine (isColimitOfPreserves F (coproductIsCoproduct M)).hom_ext fun ⟨j⟩ ↦ ?_
    ext y
    exact (QuotientAddGroup.eq_zero_iff _).2
      ⟨DirectSum.of (fun j ↦ F.obj (M j)) j y, DirectSum.toAddMonoid_of _ _ _⟩
  obtain ⟨y, hy⟩ : x ∈ φ.range :=
    (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hφ x)
  refine ⟨y.support, fun j ↦ y j, ?_⟩
  conv_lhs => rw [← hy, ← DirectSum.sum_support_of y]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ DirectSum.toAddMonoid_of _ _ _

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{v} C]
  [HasCoproducts.{v} C] [AB4OfSize.{v} C]

/-- Every map from `G` into the coproduct of the family `X` is a finite sum of maps through
the summands. -/
private def Factors (G : DerivedCategory C) {J : Type v} (X : J → DerivedCategory C) : Prop :=
  ∀ f : G ⟶ ∐ X, ∃ (s : Finset J) (g : ∀ j, G ⟶ X j), f = ∑ j ∈ s, g j ≫ Sigma.ι X j

/-- Finite factorization passes to the middle terms of a family of distinguished triangles. -/
private lemma factors_of_distTriang (G : DerivedCategory C) {J : Type v}
    (T : J → Triangle (DerivedCategory C)) (hT : ∀ j, T j ∈ distTriang _)
    (h₁ : Factors G fun j ↦ (T j).obj₁) (h₃ : Factors G fun j ↦ (T j).obj₃) :
    Factors G fun j ↦ (T j).obj₂ := by
  classical
  intro f
  obtain ⟨s, g, hg⟩ := h₃ (f ≫ Limits.Sigma.map fun j ↦ (T j).mor₂)
  -- Remove the components of `f` in `s`; the remainder comes from the first vertices.
  let e := ∑ j ∈ s, (f ≫ Sigma.π (fun j ↦ (T j).obj₂) j) ≫ Sigma.ι (fun j ↦ (T j).obj₂) j
  have he : (f - e) ≫ Limits.Sigma.map (fun j ↦ (T j).mor₂) = 0 := by
    have hπ (j : J) : Sigma.π (fun j ↦ (T j).obj₂) j ≫ (T j).mor₂ =
        Limits.Sigma.map (fun j ↦ (T j).mor₂) ≫ Sigma.π (fun j ↦ (T j).obj₃) j := by
      refine Sigma.hom_ext _ _ fun k ↦ ?_
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [Sigma.ι_π_of_ne_assoc _ hk, Sigma.ι_π_of_ne _ hk]
    have hgj (j : J) (hj : j ∈ s) :
        (f ≫ Limits.Sigma.map fun j ↦ (T j).mor₂) ≫ Sigma.π (fun j ↦ (T j).obj₃) j = g j := by
      rw [hg, Preadditive.sum_comp, Finset.sum_eq_single_of_mem j hj]
      · simp
      · exact fun k _ hk ↦ by simp [Sigma.ι_π_of_ne _ hk]
    rw [Preadditive.sub_comp, sub_eq_zero]
    conv_lhs => rw [hg]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← hgj j hj]
    simp only [Category.assoc, Sigma.ι_map]
    rw [reassoc_of% (hπ j)]
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ (coproductTriangle_distinguished hT) (f - e) he
  obtain ⟨t, b, hb⟩ := h₁ a
  refine ⟨t ∪ s, fun j ↦ (if j ∈ t then b j ≫ (T j).mor₁ else 0) +
    (if j ∈ s then f ≫ Sigma.π (fun j ↦ (T j).obj₂) j else 0), ?_⟩
  have hfe : f - e = ∑ j ∈ t, (b j ≫ (T j).mor₁) ≫ Sigma.ι (fun j ↦ (T j).obj₂) j := by
    rw [ha, hb]
    change (∑ j ∈ t, b j ≫ Sigma.ι (fun j ↦ (T j).obj₁) j) ≫
      Limits.Sigma.map (fun j ↦ (T j).mor₁) = _
    simp [Preadditive.sum_comp]
  rw [sub_eq_iff_eq_add] at hfe
  simp only [Preadditive.add_comp, Finset.sum_add_distrib, ite_comp, zero_comp,
    Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  exact hfe

variable (S : C) (d : ℕ) [HasProjectiveDimensionLT S d]

/-- Maps from `S` in degree zero only see cohomology in degrees `-d < i ≤ 0`, so finite
factorization can be compared along maps that are isomorphisms there. -/
private lemma factors_iff_of_isIso_homologyFunctor_map {J : Type v}
    {X Y : J → DerivedCategory C} (φ : ∀ j, X j ⟶ Y j)
    (hφ : ∀ j, ∀ i : ℤ, -(d : ℤ) < i → i ≤ 0 → IsIso ((homologyFunctor C i).map (φ j))) :
    Factors ((singleFunctor C 0).obj S) X ↔ Factors ((singleFunctor C 0).obj S) Y := by
  have hbij {A B : DerivedCategory C} (f : A ⟶ B)
      (hf : ∀ i : ℤ, -(d : ℤ) < i → i ≤ 0 → IsIso ((homologyFunctor C i).map f)) :
      Function.Bijective fun g : (singleFunctor C 0).obj S ⟶ A ↦ g ≫ f :=
    (CategoryTheory.isIso_iff_bijective _).1
      (isIso_coyoneda_map_of_isIso_homologyFunctor_map S d 0 f (by simpa using hf))
  have hsum : Function.Bijective fun g : (singleFunctor C 0).obj S ⟶ ∐ X ↦
      g ≫ Limits.Sigma.map φ := by
    refine hbij _ fun i h h' ↦ ?_
    have (j : J) : IsIso ((homologyFunctor C i).map (φ j)) := hφ j i h h'
    have hmap : sigmaComparison (homologyFunctor C i) X ≫
        (homologyFunctor C i).map (Limits.Sigma.map φ) =
        Limits.Sigma.map (fun j ↦ (homologyFunctor C i).map (φ j)) ≫
          sigmaComparison (homologyFunctor C i) Y :=
      Sigma.hom_ext _ _ fun j ↦ by
        simp [← Functor.map_comp]
    rw [(IsIso.eq_inv_comp _).2 hmap]
    infer_instance
  have hsingle (g : ∀ j, (singleFunctor C 0).obj S ⟶ X j) (s : Finset J) :
      (∑ j ∈ s, g j ≫ Sigma.ι X j) ≫ Limits.Sigma.map φ =
        ∑ j ∈ s, (g j ≫ φ j) ≫ Sigma.ι Y j := by
    simp [Preadditive.sum_comp]
  constructor
  · intro h f
    obtain ⟨f', rfl⟩ := hsum.2 f
    obtain ⟨s, g, rfl⟩ := h f'
    exact ⟨s, fun j ↦ g j ≫ φ j, hsingle g s⟩
  · intro h f
    obtain ⟨s, g, hg⟩ := h (f ≫ Limits.Sigma.map φ)
    choose g' hg' using fun j ↦ (hbij (φ j) (hφ j)).2 (g j)
    refine ⟨s, g', hsum.1 (hg.trans ?_)⟩
    simp only [← hg', hsingle]

variable [HasExt.{v} C]
  (h : ∀ n < d, ∀ J : Type v, PreservesColimitsOfShape (Discrete J) (Abelian.extFunctorObj S n))

include h in
/-- Finite factorization for a family of objects of `C` placed in one degree. -/
private lemma factors_shift_singleFunctor {J : Type v} (M : J → C) (n : ℤ) :
    Factors ((singleFunctor C 0).obj S) fun j ↦ ((singleFunctor C 0).obj (M j))⟦n⟧ := by
  intro f
  let F := singleFunctor C 0 ⋙ shiftFunctor (DerivedCategory C) n
  let c := PreservesCoproduct.iso F M
  suffices ∃ (s : Finset J) (g : ∀ j, (singleFunctor C 0).obj S ⟶ F.obj (M j)),
      f ≫ c.inv = ∑ j ∈ s, g j ≫ F.map (Sigma.ι M j) by
    obtain ⟨s, g, hg⟩ := this
    refine ⟨s, g, ?_⟩
    rw [← cancel_mono c.inv, hg, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Category.assoc]
    congr 1
    exact (ι_comp_sigmaComparison F M j).symm
  generalize f ≫ c.inv = f'
  rcases lt_or_ge n 0 with hn | hn
  · have : t.IsLE ((singleFunctor C 0).obj S) 0 := inferInstance
    have : t.IsGE (F.obj (∐ M)) (-n) := t.isGE_shift _ 0 n (-n) (by lia)
    refine ⟨∅, 0, ?_⟩
    rw [Finset.sum_empty]
    exact t.zero f' 0 (-n) (by lia)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨x, rfl⟩ := Abelian.Ext.homAddEquiv.surjective f'
  suffices ∃ (s : Finset J) (y : ∀ j, Abelian.Ext.{v} S (M j) m),
      x = ∑ j ∈ s, (y j).comp (Abelian.Ext.mk₀ (Sigma.ι M j)) (add_zero m) by
    obtain ⟨s, y, rfl⟩ := this
    refine ⟨s, fun j ↦ Abelian.Ext.homAddEquiv (y j), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Abelian.Ext.homAddEquiv_apply, Abelian.Ext.comp_hom, ShiftedHom.comp_mk₀, F]
  by_cases hm : m < d
  · have := h m hm J
    exact exists_sum_of_preservesColimit (Abelian.extFunctorObj S m) M x
  · exact ⟨∅, 0, by
      rw [Finset.sum_empty]
      exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x d (by lia)⟩

include h in
/-- Finite factorization for a family with uniformly bounded cohomology. -/
private lemma factors_of_isGE_of_isLE {J : Type v} (k : ℕ) (a b : ℤ) (hab : a + k = b)
    (X : J → DerivedCategory C) [∀ j, (X j).IsGE a] [∀ j, (X j).IsLE b] :
    Factors ((singleFunctor C 0).obj S) X := by
  have heart (a : ℤ) (Y : J → DerivedCategory C) [∀ j, (Y j).IsGE a] [∀ j, (Y j).IsLE a] :
      Factors ((singleFunctor C 0).obj S) Y := by
    choose M hM using fun j ↦ exists_iso_singleFunctor_obj_of_isGE_of_isLE (Y j) a
    let e (j : J) : Y j ≅ ((singleFunctor C 0).obj (M j))⟦-a⟧ :=
      (hM j).some ≪≫ (((singleFunctors C).shiftIso (-a) a 0 (by lia)).app (M j)).symm
    exact (factors_iff_of_isIso_homologyFunctor_map S d (fun j ↦ (e j).hom)
      fun _ _ _ _ ↦ inferInstance).2 (factors_shift_singleFunctor S d h M (-a))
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
    exact factors_of_distTriang _ (fun j ↦ (t.triangleLTGE (a + 1)).obj (X j))
      (fun j ↦ t.triangleLTGE_distinguished _ _) h₁ h₃

include h in
/-- Let `S` have projective dimension less than `d` in an abelian category with exact
coproducts. If `Extⁿ(S, -)` preserves coproducts for every `n < d`, then `S`, placed in any
degree, is compact for coproducts in the derived category. -/
theorem isCompactForCoproducts_singleFunctor_obj_of_hasProjectiveDimensionLT (m : ℤ) :
    IsCompactForCoproducts ((singleFunctor C m).obj S) := by
  have h0 : IsCompactForCoproducts ((singleFunctor C 0).obj S) := by
    refine (isCompactForCoproducts_iff_surjective _).2 fun J X _ f ↦ ?_
    suffices Factors ((singleFunctor C 0).obj S) X by
      obtain ⟨s, g, rfl⟩ := this f
      classical
      refine ⟨∑ j ∈ s, DirectSum.of _ j (g j), ?_⟩
      simp only [map_sum, sigmaComparisonAddHom_of]
    -- Truncate every member of the family to the degrees `1 - d` to `0`.
    let Y (j : J) := (t.truncLT 1).obj (X j)
    have (j : J) : t.IsLE (Y j) 0 := t.isLE_truncLT_obj _ _ _ (by lia)
    refine (factors_iff_of_isIso_homologyFunctor_map S d (fun j ↦ (t.truncLTι 1).app (X j))
      fun j i _ hi ↦ isIso_homologyFunctor_map_truncLTι_app (X j) (by lia)).1 ?_
    refine (factors_iff_of_isIso_homologyFunctor_map S d (fun j ↦ (t.truncGEπ (1 - d)).app (Y j))
      fun j i hi _ ↦ ?_).2 ?_
    · exact (isIso_truncGE_map_iff_isIso_homologyFunctor_map
        ((t.truncGEπ (1 - d)).app (Y j)) (1 - d)).1 inferInstance i (by lia)
    have (j : J) : t.IsGE ((t.truncGE (1 - d)).obj (Y j)) (1 - d) := inferInstance
    have (j : J) : t.IsLE ((t.truncGE (1 - d)).obj (Y j)) 0 := inferInstance
    have (j : J) : t.IsLE ((t.truncGE (1 - d)).obj (Y j)) 1 := t.isLE_of_le _ 0 1 (by lia)
    exact factors_of_isGE_of_isLE S d h d (1 - d) 1 (by lia) _
  exact (isCompactForCoproducts_iff_of_iso
    (((singleFunctors C).shiftIso (-m) m 0 (by lia)).app S)).1 (h0.shift _)

end DerivedCategory
