/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.CategoryTheory.Exact.Conflation.ExactStructure
public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremA
import TauCeti.CategoryTheory.FiberedCategory.Fibered.CostructuredArrow
public import TauCeti.CategoryTheory.Exact.QConstruction.Factorization

/-!
# Quillen's Additivity theorem

Let `E` be an exact category, and let `E.conflationCategory` be the category of its conflations
`X₁ ↣ X₂ ↠ X₃` with the componentwise exact structure. The subobject `X₁` and the quotient `X₃`
define a functor

`outerFunctor E : Q(E.conflationCategory) ⥤ Q(E) × Q(E)`.

The Additivity theorem says that it induces a homotopy equivalence of classifying spaces.

The proof applies Quillen's Theorem A: for every object `(M, N)` of `Q(E) × Q(E)` we show that the
category of conflations `S` with a morphism `(X₁, X₃) ⟶ (M, N)` is contractible. Quillen reaches
this through two adjunctions, one for each variable. We treat both variables at once.

* Pushing `S` out along an inflation `X₁ ↣ P` and pulling it back along a deflation `K ↠ X₃` give
  strongly cocartesian lifts, for `outerFunctor E`, of the corresponding morphisms of `Q(E) × Q(E)`.
* Every morphism of `Q(E)` is uniquely an inflation followed by a reversed deflation, and uniquely a
  reversed deflation followed by an inflation. So the pairs `(X₁, X₃) ⟶ (M, N)` which consist of a
  reversed deflation and an inflation, that is, of a deflation `M ↠ X₁` and an inflation `X₃ ↣ N`,
  form a reflective subcategory.
* The zero conflation is an initial object of this subcategory.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.outerFunctor`: the functor
  `Q(E.conflationCategory) ⥤ Q(E) × Q(E)` given by the subobject and the quotient.
* `TauCeti.ExactStructure.QConstruction.outerFunctorHomotopyEquiv`: the Additivity theorem.

## Main results

* `TauCeti.ExactStructure.QConstruction.isStronglyCocartesian_ofDeflation` and
  `TauCeti.ExactStructure.QConstruction.isStronglyCocartesian_ofInflation`: strongly cocartesian
  morphisms for `outerFunctor E`.
* `contractibleSpace_classifyingSpace_costructuredArrow_outerFunctor`:
  the hypothesis of Theorem A.

The consequences for K-groups are in
`TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Additivity`.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §3, Theorem 2.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Additivity Theorem 1.2.
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory TauCeti.ConflationClass.ConflationCategory
open scoped ZeroObject _root_.CategoryTheory.Prod

universe v u

namespace TauCeti.ExactStructure.QConstruction

section Cocartesian

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- The functor `Q(E.conflationCategory) ⥤ Q(E) × Q(E)` which sends a conflation to its subobject
and its quotient. -/
@[expose] noncomputable def outerFunctor :
    E.conflationCategory.QConstruction ⥤ E.QConstruction × E.QConstruction :=
  (map (isConflationExact_π₁_conflationCategory E)).prod'
    (map (isConflationExact_π₃_conflationCategory E))

/-- The two functors making up `outerFunctor E`. -/
theorem outerFunctor_def :
    outerFunctor E = (map (isConflationExact_π₁_conflationCategory E)).prod'
      (map (isConflationExact_π₃_conflationCategory E)) :=
  (rfl)

variable {E}

/-- On objects, `outerFunctor E` sends a conflation to its subobject and its quotient. -/
@[simp]
theorem outerFunctor_obj_mk (S : E.ConflationCategory) :
    (outerFunctor E).obj (mk _ S) = (mk E S.obj.X₁, mk E S.obj.X₃) :=
  (rfl)

/-- `outerFunctor E` acts on spans componentwise. -/
@[simp]
theorem outerFunctor_map_homMk {S T F : E.ConflationCategory} {p : F ⟶ S}
    (hp : E.conflationCategory.IsDeflation p) {i : F ⟶ T}
    (hi : E.conflationCategory.IsInflation i) :
    (outerFunctor E).map (homMk p hp i hi) =
      homMk p.hom.τ₁ ((conflationCategory_isDeflation_iff p).1 hp).1 i.hom.τ₁
          ((conflationCategory_isInflation_iff i).1 hi).1 ×ₘ
        homMk p.hom.τ₃ ((conflationCategory_isDeflation_iff p).1 hp).2.2 i.hom.τ₃
          ((conflationCategory_isInflation_iff i).1 hi).2.2 :=
  Prod.ext (map_map_homMk (isConflationExact_π₁_conflationCategory E) p hp i hi)
    (map_map_homMk (isConflationExact_π₃_conflationCategory E) p hp i hi)

/-- `outerFunctor E` acts on inflations componentwise. -/
@[simp]
theorem outerFunctor_map_ofInflation {S T : E.ConflationCategory} (i : S ⟶ T)
    (hi : E.conflationCategory.IsInflation i) :
    (outerFunctor E).map (ofInflation i hi) =
      ofInflation i.hom.τ₁ ((conflationCategory_isInflation_iff i).1 hi).1 ×ₘ
        ofInflation i.hom.τ₃ ((conflationCategory_isInflation_iff i).1 hi).2.2 :=
  Prod.ext (map_map_ofInflation (isConflationExact_π₁_conflationCategory E) i hi)
    (map_map_ofInflation (isConflationExact_π₃_conflationCategory E) i hi)

/-- `outerFunctor E` acts on reversed deflations componentwise. -/
@[simp]
theorem outerFunctor_map_ofDeflation {S T : E.ConflationCategory} (p : S ⟶ T)
    (hp : E.conflationCategory.IsDeflation p) :
    (outerFunctor E).map (ofDeflation p hp) =
      ofDeflation p.hom.τ₁ ((conflationCategory_isDeflation_iff p).1 hp).1 ×ₘ
        ofDeflation p.hom.τ₃ ((conflationCategory_isDeflation_iff p).1 hp).2.2 :=
  Prod.ext (map_map_ofDeflation (isConflationExact_π₁_conflationCategory E) p hp)
    (map_map_ofDeflation (isConflationExact_π₃_conflationCategory E) p hp)

/-- A deflation of conflations which is an isomorphism on subobjects gives a strongly cocartesian
morphism, in the opposite direction, for `outerFunctor E`. -/
theorem isStronglyCocartesian_ofDeflation {S T : E.ConflationCategory} (π : S ⟶ T)
    (hπ : E.conflationCategory.IsDeflation π) [IsIso π.hom.τ₁] :
    (outerFunctor E).IsStronglyCocartesian ((outerFunctor E).map (ofDeflation π hπ))
      (ofDeflation π hπ) := by
  refine Functor.isStronglyCocartesian_map_iff.2 fun Z g f hf ↦ ?_
  obtain ⟨Z, rfl⟩ := mk_surjective _ Z
  obtain ⟨F, a, ha, b, hb, rfl⟩ := homMk_surjective f
  rw [outerFunctor_map_homMk, outerFunctor_map_ofDeflation] at hf
  obtain ⟨c₁, hc₁, h₁, hg₁⟩ := ofDeflation_comp_eq_homMk_iff.1 (congrArg Prod.fst hf).symm
  obtain ⟨c₃, hc₃, h₃, hg₃⟩ := ofDeflation_comp_eq_homMk_iff.1 (congrArg Prod.snd hf).symm
  obtain ⟨c, ⟨rfl, rfl, hcπ⟩, huniq⟩ := existsUnique_comp_eq_of_isIso_τ₁ π a h₁ h₃
  have hc := (conflationCategory_isDeflation_iff_τ₁_τ₃ c).2 ⟨hc₁, hc₃⟩
  refine ⟨homMk c hc b hb, ⟨(outerFunctor_map_homMk hc hb).trans (Prod.ext hg₁ hg₃),
    ofDeflation_comp_eq_homMk_iff.2 ⟨c, hc, hcπ, rfl⟩⟩, fun χ ⟨hχ, hχ'⟩ ↦ ?_⟩
  obtain ⟨c', hc', h', rfl⟩ := ofDeflation_comp_eq_homMk_iff.1 hχ'
  rw [outerFunctor_map_homMk] at hχ
  exact homMk_left_inj.2 (huniq c' ⟨homMk_left_inj.1 ((congrArg Prod.fst hχ).trans hg₁.symm),
    homMk_left_inj.1 ((congrArg Prod.snd hχ).trans hg₃.symm), h'⟩)

/-- An inflation of conflations which is an isomorphism on quotients gives a strongly cocartesian
morphism for `outerFunctor E`. -/
theorem isStronglyCocartesian_ofInflation {S T : E.ConflationCategory} (ι : S ⟶ T)
    (hι : E.conflationCategory.IsInflation ι) [IsIso ι.hom.τ₃] :
    (outerFunctor E).IsStronglyCocartesian ((outerFunctor E).map (ofInflation ι hι))
      (ofInflation ι hι) := by
  refine Functor.isStronglyCocartesian_map_iff.2 fun Z g f hf ↦ ?_
  obtain ⟨Z, rfl⟩ := mk_surjective _ Z
  obtain ⟨F, a, ha, b, hb, rfl⟩ := exists_ofInflation_comp_ofDeflation f
  have hmap {T : E.ConflationCategory} {a : T ⟶ F} (ha : E.conflationCategory.IsInflation a) :
      (outerFunctor E).map (ofInflation a ha ≫ ofDeflation b hb) =
      (ofInflation a.hom.τ₁ ((conflationCategory_isInflation_iff a).1 ha).1 ≫
        ofDeflation b.hom.τ₁ ((conflationCategory_isDeflation_iff b).1 hb).1) ×ₘ
      (ofInflation a.hom.τ₃ ((conflationCategory_isInflation_iff a).1 ha).2.2 ≫
        ofDeflation b.hom.τ₃ ((conflationCategory_isDeflation_iff b).1 hb).2.2) := by
    rw [Functor.map_comp, outerFunctor_map_ofInflation, outerFunctor_map_ofDeflation]
    -- Composition in the product category is componentwise by definition.
    rfl
  rw [hmap, outerFunctor_map_ofInflation] at hf
  obtain ⟨c₁, hc₁, h₁, hg₁⟩ := ofInflation_comp_eq_iff.1 (congrArg Prod.fst hf).symm
  obtain ⟨c₃, hc₃, h₃, hg₃⟩ := ofInflation_comp_eq_iff.1 (congrArg Prod.snd hf).symm
  obtain ⟨c, ⟨rfl, rfl, hcι⟩, huniq⟩ := existsUnique_comp_eq_of_isIso_τ₃ ι a h₁ h₃
  have hc := (conflationCategory_isInflation_iff_τ₁_τ₃ c).2 ⟨hc₁, hc₃⟩
  refine ⟨ofInflation c hc ≫ ofDeflation b hb, ⟨(hmap hc).trans (Prod.ext hg₁ hg₃),
    ofInflation_comp_eq_iff.2 ⟨c, hc, hcι, rfl⟩⟩, fun χ ⟨hχ, hχ'⟩ ↦ ?_⟩
  obtain ⟨c', hc', h', rfl⟩ := ofInflation_comp_eq_iff.1 hχ'
  rw [hmap] at hχ
  exact ofInflation_comp_ofDeflation_left_inj.2 (huniq c'
    ⟨ofInflation_comp_ofDeflation_left_inj.1 ((congrArg Prod.fst hχ).trans hg₁.symm),
      ofInflation_comp_ofDeflation_left_inj.1 ((congrArg Prod.snd hχ).trans hg₃.symm), h'⟩)

end Cocartesian

section Contractible

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-- Let `S` be a conflation. Every morphism `(X₁, X₃) ⟶ (M, N)` of `Q(E) × Q(E)` out of its pair of
outer terms factors as an inflation in the first variable and a reversed deflation in the second,
which has a strongly cocartesian lift, followed by a reversed deflation in the first variable and an
inflation in the second. -/
theorem exists_isStronglyCocartesian_comp_eq (S : E.ConflationCategory) {M N : C}
    (f : (outerFunctor E).obj (mk _ S) ⟶ (mk E M, mk E N)) :
    ∃ (T : E.ConflationCategory) (φ : mk _ S ⟶ mk _ T)
      (r : (outerFunctor E).obj (mk _ T) ⟶ (mk E M, mk E N)),
      (outerFunctor E).IsStronglyCocartesian ((outerFunctor E).map φ) φ ∧
        (inflations E).prod (deflations E) ((outerFunctor E).map φ) ∧
          (deflations E).prod (inflations E) r ∧ (outerFunctor E).map φ ≫ r = f := by
  obtain ⟨P, i, hi, p, hp, h₁⟩ := exists_ofInflation_comp_ofDeflation (X := S.obj.X₁) f.1
  obtain ⟨K, q, hq, j, hj, h₃⟩ := homMk_surjective (X := S.obj.X₃) f.2
  -- Push `S` out along the inflation `i`, and pull the result back along the deflation `q`.
  have : HasPushout S.obj.f i := E.hasPushouts_inflations.hasPushout _ (E.isInflation_f S.property)
  let S' := ConflationCategory.cobaseChange S (IsPushout.of_hasPushout S.obj.f i)
  let ι : S ⟶ S' := ConflationCategory.toCobaseChange S _
  have : HasPullback S'.obj.g q :=
    E.hasPullbacks_deflations.hasPullback _ (E.isDeflation_g S'.property)
  let T := ConflationCategory.baseChange S' (IsPullback.of_hasPullback S'.obj.g q)
  let π : T ⟶ S' := ConflationCategory.fromBaseChange S' _
  have hι₃ : ι.hom.τ₃ = 𝟙 _ := homMk_hom_τ₃ _ _ _ _ _
  have hπ₁ : π.hom.τ₁ = 𝟙 _ := homMk_hom_τ₁ _ _ _ _ _
  have : IsIso ι.hom.τ₃ := hι₃ ▸ inferInstance
  have : IsIso π.hom.τ₁ := hπ₁ ▸ inferInstance
  have hι₁ : ι.hom.τ₁ = i := homMk_hom_τ₁ _ _ _ _ _
  have hπ₃ : π.hom.τ₃ = q := homMk_hom_τ₃ _ _ _ _ _
  have hι : E.conflationCategory.IsInflation ι :=
    (conflationCategory_isInflation_iff_τ₁_τ₃ ι).2 ⟨hι₁ ▸ hi, E.isInflation_of_isIso _⟩
  have hπ : E.conflationCategory.IsDeflation π :=
    (conflationCategory_isDeflation_iff_τ₁_τ₃ π).2 ⟨E.isDeflation_of_isIso _, hπ₃ ▸ hq⟩
  have h : (outerFunctor E).map (ofInflation ι hι ≫ ofDeflation π hπ) =
      ofInflation i hi ×ₘ ofDeflation q hq := by
    rw [Functor.map_comp, outerFunctor_map_ofInflation, outerFunctor_map_ofDeflation]
    simp only [hι₁, hι₃, hπ₁, hπ₃]
    exact Prod.ext ((congrArg _ (ofDeflation_id _)).trans (Category.comp_id _))
      ((congrArg (· ≫ _) (ofInflation_id _)).trans (Category.id_comp _))
  refine ⟨T, ofInflation ι hι ≫ ofDeflation π hπ, ofDeflation p hp ×ₘ ofInflation j hj, ?_,
    h ▸ ⟨inflations_ofInflation i hi, deflations_ofDeflation q hq⟩,
    ⟨deflations_ofDeflation p hp, inflations_ofInflation j hj⟩, ?_⟩
  · have := isStronglyCocartesian_ofInflation ι hι
    have := isStronglyCocartesian_ofDeflation π hπ
    rw [Functor.map_comp]
    infer_instance
  · rw [h]
    exact Prod.ext h₁ ((ofDeflation_comp_ofInflation hq hj).trans h₃)

/-- If a span followed by a reversed deflation is a reversed deflation, then its inflation leg is an
isomorphism. -/
private theorem isIso_right_of_homMk_comp_ofDeflation_eq {X Y Z M : C} {p : M ⟶ X}
    {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} {q : Z ⟶ Y} (hq : E.IsDeflation q)
    {r : Z ⟶ X} {hr : E.IsDeflation r} (h : homMk p hp i hi ≫ ofDeflation q hq = ofDeflation r hr) :
    IsIso i := by
  obtain ⟨c, hc, -, h⟩ := comp_ofDeflation_eq_ofDeflation_iff.1 h
  obtain ⟨e, -, he⟩ := homMk_eq_homMk_iff.1 ((homMk_id_right c hc (E.isInflation_id _)).trans h)
  have : IsIso (e.hom ≫ i) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom i

/-- If a span followed by an inflation is an inflation, then its deflation leg is an
isomorphism. -/
private theorem isIso_left_of_homMk_comp_ofInflation_eq {X Y Z M : C} {p : M ⟶ X}
    {hp : E.IsDeflation p} {i : M ⟶ Y} {hi : E.IsInflation i} {j : Y ⟶ Z} (hj : E.IsInflation j)
    {k : X ⟶ Z} {hk : E.IsInflation k} (h : homMk p hp i hi ≫ ofInflation j hj = ofInflation k hk) :
    IsIso p := by
  obtain ⟨c, hc, -, h⟩ := comp_ofInflation_eq_ofInflation_iff.1 h
  obtain ⟨e, he, -⟩ := homMk_eq_homMk_iff.1 ((homMk_id_left (E.isDeflation_id _) c hc).trans h)
  have : IsIso (e.hom ≫ p) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom p

/-- For a conflation `S`, a deflation `p : M ↠ X₁` onto its subobject and an inflation
`j : X₃ ↣ N` of its quotient, there is a unique Q-morphism from the zero conflation to `S` over the
Q-morphisms `0 ⟶ M` and `0 ⟶ N` of the whole subobject of `M` and of the zero subobject of `N`. -/
theorem existsUnique_outerFunctor_map_comp_eq (S : E.ConflationCategory) {M N : C}
    {p : M ⟶ S.obj.X₁} (hp : E.IsDeflation p) {j : S.obj.X₃ ⟶ N} (hj : E.IsInflation j) :
    ∃! f : mk E.conflationCategory (ConflationCategory.idZero E 0) ⟶ mk _ S,
      (outerFunctor E).map f ≫ (ofDeflation p hp ×ₘ ofInflation j hj) =
        ofDeflation (0 : M ⟶ 0) (E.isDeflation_zero M) ×ₘ
          ofInflation (0 : 0 ⟶ N) (E.isInflation_zero N) := by
  let ι : ConflationCategory.idZero E S.obj.X₁ ⟶ S :=
    ConflationClass.ConflationCategory.homMk (𝟙 _) S.obj.f 0
  have hι : E.conflationCategory.IsInflation ι :=
    E.conflationCategory.isInflation_f (ConflationCategory.conflation_idZero_zeroId E S)
  let π : ConflationCategory.idZero E S.obj.X₁ ⟶ ConflationCategory.idZero E 0 := 0
  have hπ : E.conflationCategory.IsDeflation π :=
    (conflationCategory_isDeflation_iff_τ₁_τ₃ π).2 ⟨E.isDeflation_zero _, E.isDeflation_zero _⟩
  have hπ₁ : π.hom.τ₁ = 0 := rfl
  have hι₁ : ι.hom.τ₁ = 𝟙 _ := homMk_hom_τ₁ _ _ _ _ _
  have hι₃ : ι.hom.τ₃ = 0 := homMk_hom_τ₃ _ _ _ _ _
  have hπ₃ : π.hom.τ₃ = 𝟙 _ := (isZero_zero C).eq_of_src _ _
  refine ⟨homMk π hπ ι hι, ?_, fun f hf ↦ ?_⟩
  · dsimp only
    rw [outerFunctor_map_homMk]
    simp only [hπ₁, hι₁, hι₃, hπ₃]
    exact Prod.ext ((congrArg (· ≫ _) (homMk_id_right _ _ _)).trans
      (ofDeflation_zero_comp_ofDeflation hp))
      ((congrArg (· ≫ _) (homMk_id_left _ _ _)).trans (ofInflation_zero_comp_ofInflation hj))
  · obtain ⟨F, a, ha, b, hb, rfl⟩ := homMk_surjective f
    rw [outerFunctor_map_homMk] at hf
    -- The condition says that the subobject `b` of `S` has subobject component `X₁` and quotient
    -- component `0`.
    have hb₁ : IsIso b.hom.τ₁ :=
      isIso_right_of_homMk_comp_ofDeflation_eq hp (congrArg Prod.fst hf)
    have ha₃ : IsIso a.hom.τ₃ :=
      isIso_left_of_homMk_comp_ofInflation_eq hj (congrArg Prod.snd hf)
    have hF₃ : IsZero F.obj.X₃ := (isZero_zero C).of_iso (asIso a.hom.τ₃)
    obtain ⟨c, ⟨hc₁, -, hcb⟩, -⟩ := existsUnique_comp_eq_of_isIso_τ₁ b ι
      (c₁ := inv b.hom.τ₁) (c₃ := 0) (by simp [hι₁]) (by simp [hι₃])
    have : IsIso c.hom.τ₁ := hc₁ ▸ inferInstance
    have : IsIso c.hom.τ₃ := (isZero_zero C).isIso hF₃ _
    have : IsIso c := (isIso_iff c).2 ⟨inferInstance,
      E.isIso₂_of_conflation_of_isIso₁₃ c.hom (ConflationCategory.idZero E _).property F.property,
      inferInstance⟩
    refine homMk_eq_homMk_iff.2 ⟨(asIso c).symm, ?_, ?_⟩
    · exact ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ ((isZero_zero C).eq_of_tgt _ _)
        ((isZero_zero C).eq_of_tgt _ _) ((isZero_zero C).eq_of_tgt _ _))
    · simp [← hcb]

variable (E) in
/-- The class of the morphisms of `Q(E) × Q(E)` which are a reversed deflation in the first variable
and an inflation in the second. For every object `Z` of `Q(E) × Q(E)`, the arrows
`(X₁, X₃) ⟶ Z` in this class, out of the pair of outer terms of a conflation, form a reflective
subcategory of `CostructuredArrow (outerFunctor E) Z`. -/
private theorem isRightAdjoint_ι_costructuredArrow_outerFunctor
    (Z : E.QConstruction × E.QConstruction) :
    (ObjectProperty.ι fun X : CostructuredArrow (outerFunctor E) Z ↦
      (deflations E).prod (inflations E) X.hom).IsRightAdjoint := by
  refine Functor.isRightAdjoint_ι_costructuredArrow (L := (inflations E).prod (deflations E))
    (fun S f ↦ ?_) fun T U V l r u w hl hr h ↦ ?_
  · obtain ⟨T, φ, r, h⟩ :=
      exists_isStronglyCocartesian_comp_eq (M := Z.1.obj) (N := Z.2.obj) S.obj f
    exact ⟨mk _ T, φ, r, h⟩
  · obtain ⟨d₁, h₁, h₁'⟩ := existsUnique_lift_inflations_deflations (X := T.1.obj) (X' := U.1.obj)
      (Y := V.1.obj) hl.1 hr.1 (congrArg Prod.fst h)
    obtain ⟨d₂, h₂, h₂'⟩ := existsUnique_lift_deflations_inflations (X := T.2.obj) (X' := U.2.obj)
      (Y := V.2.obj) hl.2 hr.2 (congrArg Prod.snd h)
    exact ⟨(d₁, d₂), ⟨Prod.ext h₁.1 h₂.1, Prod.ext h₁.2 h₂.2⟩, fun d hd ↦ Prod.ext
      (h₁' _ ⟨congrArg Prod.fst hd.1, congrArg Prod.fst hd.2⟩)
      (h₂' _ ⟨congrArg Prod.snd hd.1, congrArg Prod.snd hd.2⟩)⟩

variable (E) in
/-- The reflective subcategory of `isRightAdjoint_ι_costructuredArrow_outerFunctor` has an initial
object: the zero conflation. -/
private theorem hasInitial_costructuredArrow_outerFunctor (Z : E.QConstruction × E.QConstruction) :
    HasInitial (ObjectProperty.FullSubcategory fun X : CostructuredArrow (outerFunctor E) Z ↦
      (deflations E).prod (inflations E) X.hom) := by
  let I : ObjectProperty.FullSubcategory fun X : CostructuredArrow (outerFunctor E) Z ↦
      (deflations E).prod (inflations E) X.hom :=
    ⟨CostructuredArrow.mk (Y := mk E.conflationCategory (ConflationCategory.idZero E 0))
      (ofDeflation (0 : Z.1.obj ⟶ 0) (E.isDeflation_zero _) ×ₘ
        ofInflation (0 : 0 ⟶ Z.2.obj) (E.isInflation_zero _)),
      deflations_ofDeflation _ _, inflations_ofInflation _ _⟩
  have key (X : ObjectProperty.FullSubcategory fun X : CostructuredArrow (outerFunctor E) Z ↦
      (deflations E).prod (inflations E) X.hom) :
      ∃! f : I.obj.left ⟶ X.obj.left, (outerFunctor E).map f ≫ X.obj.hom = I.obj.hom := by
    obtain ⟨p, hp, h₁⟩ := deflations_iff (X := X.obj.left.obj.obj.X₁) (Y := Z.1.obj) |>.1
      X.property.1
    obtain ⟨j, hj, h₃⟩ := inflations_iff (X := X.obj.left.obj.obj.X₃) (Y := Z.2.obj) |>.1
      X.property.2
    obtain ⟨f, hf, huniq⟩ :=
      existsUnique_outerFunctor_map_comp_eq (M := Z.1.obj) (N := Z.2.obj) X.obj.left.obj hp hj
    have h : ofDeflation p hp ×ₘ ofInflation j hj = X.obj.hom := Prod.ext h₁ h₃
    exact ⟨f, (congrArg _ h.symm).trans hf, fun g hg ↦ huniq g ((congrArg _ h).trans hg)⟩
  exact (IsInitial.ofUniqueHom
    (fun X ↦ ObjectProperty.homMk (CostructuredArrow.homMk _ (key X).choose_spec.1)) fun X m ↦
      ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ ((key X).choose_spec.2 _
        (CostructuredArrow.w m.hom)))).hasInitial

variable (E) in
/-- For every object `(M, N)` of `Q(E) × Q(E)`, the category of conflations `X₁ ↣ X₂ ↠ X₃` with a
morphism `(X₁, X₃) ⟶ (M, N)` of `Q(E) × Q(E)` has a contractible classifying space. -/
theorem contractibleSpace_classifyingSpace_costructuredArrow_outerFunctor
    (Z : E.QConstruction × E.QConstruction) :
    ContractibleSpace (classifyingSpace (CostructuredArrow (outerFunctor E) Z)) := by
  have := isRightAdjoint_ι_costructuredArrow_outerFunctor E Z
  have := hasInitial_costructuredArrow_outerFunctor E Z
  exact (Adjunction.ofIsRightAdjoint
    (ObjectProperty.ι fun X : CostructuredArrow (outerFunctor E) Z ↦
      (deflations E).prod (inflations E) X.hom)).classifyingSpaceHomotopyEquiv.contractibleSpace

end Contractible

section Additivity

-- Theorem A is stated for categories whose objects lie in `Type (max u v)`.
variable {C : Type (max u v)} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] (E : ExactStructure C)

/-- **Quillen's Additivity theorem.** The functor `Q(E.conflationCategory) ⥤ Q(E) × Q(E)` which
sends a conflation to its subobject and its quotient induces a homotopy equivalence of classifying
spaces. -/
noncomputable def outerFunctorHomotopyEquiv :
    ContinuousMap.HomotopyEquiv E.conflationCategory.classifyingSpaceQ
      (classifyingSpace (E.QConstruction × E.QConstruction)) :=
  Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow.{max u v, u} (outerFunctor E)
    (contractibleSpace_classifyingSpace_costructuredArrow_outerFunctor E)

/-- The homotopy equivalence of the Additivity theorem is the map induced by the pair of the
subobject and quotient functors. -/
@[simp]
theorem outerFunctorHomotopyEquiv_toFun :
    (outerFunctorHomotopyEquiv E).toFun = (outerFunctor E).classifyingSpaceMap.hom :=
  Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow_toFun.{max u v, u} (outerFunctor E) _

end Additivity

end TauCeti.ExactStructure.QConstruction
