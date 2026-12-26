/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.CategoryTheory.Exact.QConstruction.Additivity
public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Product
import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.DirectSum
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Additivity of K-groups

By Quillen's Additivity theorem, the subobject and the quotient of a conflation identify the
K-groups of the exact category of conflations of `E` with `K_n(E) × K_n(E)`. So the map of K-groups
induced by an exact functor to conflations is determined by its subobject and quotient components.
For a pointwise conflation `F₁ ⟶ F₂ ⟶ F₃` of exact functors, comparison with the split conflation
`F₁ ⟶ F₁ ⊞ F₃ ⟶ F₃` gives `K_n(F₂) = K_n(F₁) * K_n(F₃)`, in multiplicative notation.

Two consequences follow by induction. For a finite filtration of a functor by admissible
subfunctors, starting at zero and with exact quotients, `K_n` of the functor is the product of the
`K_n` of the quotients. For a bounded admissibly exact sequence of exact functors, the alternating
product of the induced maps is trivial.

The K-groups of `TauCeti.ExactStructure.KGroup` need the objects of the category to form a type in
`Type (max u v)`, where the morphisms are in `Type v`. All the statements on functors are also given
for the K-groups `TauCeti.ExactStructure.SmallKGroup` of essentially small exact categories, in
arbitrary universes.

## Main definitions

* `TauCeti.ExactStructure.KGroup.conflationCategoryEquiv`: the isomorphism
  `K_n(E.conflationCategory) ≃* K_n(E) × K_n(E)`.

## Main results

* `TauCeti.ExactStructure.QConstruction.homotopic_classifyingSpaceMap_map_X₂`: for a pointwise
  conflation `F₁ ⟶ F₂ ⟶ F₃`, the functors `F₂` and `F₁ ⊞ F₃` induce homotopic maps of classifying
  spaces.
* `TauCeti.ExactStructure.KGroup.map_X₂_eq_mul`: `K_n(F₂) = K_n(F₁) * K_n(F₃)`.
* `TauCeti.ExactStructure.KGroup.map_last_eq_prod`: finite admissible filtrations.
* `TauCeti.ExactStructure.KGroup.alternatingProd_map_eq` and
  `TauCeti.ExactStructure.KGroup.alternatingProd_map_eq_one`: bounded admissibly exact sequences.
* `TauCeti.ExactStructure.SmallKGroup.map_X₂_eq_mul`,
  `TauCeti.ExactStructure.SmallKGroup.map_last_eq_prod`,
  `TauCeti.ExactStructure.SmallKGroup.alternatingProd_map_eq` and
  `TauCeti.ExactStructure.SmallKGroup.alternatingProd_map_eq_one`: the same statements for
  essentially small exact categories.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §3, Theorem 2 and its corollaries.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Theorem 1.2, Corollary 1.2.1 and Extension Theorem 1.3.
-/

public section

open CategoryTheory Limits TauCeti.ConflationClass.ConflationCategory

universe w v v' u u'

namespace TauCeti.ExactStructure

/-! ### Telescoping products -/

/-- If each `z (i + 1)` is `z i * g i` and `z 0 = 1`, then the last `z` is the product of the
`g i`. -/
private theorem eq_prod_ofFn_of_succ_eq_mul {G : Type*} [Monoid G] {m : ℕ} (z : Fin (m + 1) → G)
    (g : Fin m → G) (h₀ : z 0 = 1) (h : ∀ i, z i.succ = z i.castSucc * g i) :
    z (Fin.last m) = (List.ofFn g).prod := by
  have key (i : Fin (m + 1)) : z i = Fin.partialProd g i := by
    induction i using Fin.induction with
    | zero => simpa using h₀
    | succ i ih => rw [h, ih, Fin.partialProd_succ]
  rw [key, Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp)]

open scoped IsMulCommutative in
/-- If each `f i` is `z i * z (i + 1)` and the last `z` is `1`, then the alternating product of the
`f i` is `z 0`. -/
private theorem alternatingProd_ofFn_of_eq_mul_succ {G : Type*} [Group G] [IsMulCommutative G]
    {m : ℕ} (z : Fin (m + 1) → G) (f : Fin m → G) (h₀ : z (Fin.last m) = 1)
    (h : ∀ i, f i = z i.castSucc * z i.succ) : (List.ofFn f).alternatingProd = z 0 := by
  induction m with
  | zero => simpa using h₀.symm
  | succ m ih =>
    have := ih (z ∘ Fin.succ) (f ∘ Fin.succ) h₀ fun i ↦ h i.succ
    rw [List.ofFn_succ, List.alternatingProd_cons]
    exact (congrArg₂ (· / ·) (h 0) this).trans (mul_div_cancel_right _ _)

/-! ### The split conflation of two functors -/

section Split

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {B : Type u'} [Category.{v'} B]

/-- The split conflation `F₁ ⟶ F₁ ⊞ F₃ ⟶ F₃` of functors, formed pointwise. -/
private noncomputable abbrev splitComplex (F₁ F₃ : B ⥤ C) : ShortComplex (B ⥤ C) :=
  .mk _ _ (pointwiseBinaryBicone F₁ F₃).inl_snd

/-- The short complex `splitComplex F₁ F₃` is a conflation at every object. -/
private theorem conflation_splitComplex (E : ExactStructure C) (F₁ F₃ : B ⥤ C) (X : B) :
    E.Conflation ((splitComplex F₁ F₃).map ((evaluation B C).obj X)) :=
  E.conflation_biprodShortComplex (F₁.obj X) (F₃.obj X)

end Split

/-! ### Exactness of the functors in a filtration or a resolution -/

section Exactness

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B]
  {E : ExactStructure C} {E' : ExactStructure B} {m : ℕ}

/-- The functors of an admissible filtration which starts at zero and has exact quotients are
exact. -/
private theorem isConflationExact_of_filtration (F : Fin (m + 1) → B ⥤ C) (G : Fin m → B ⥤ C)
    [∀ i, (F i).Additive] [∀ i, (G i).Additive] (ι : ∀ i, F i.castSucc ⟶ F i.succ)
    (π : ∀ i, F i.succ ⟶ G i) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (h₀ : ∀ X, IsZero ((F 0).obj X)) (hG : ∀ i, E'.IsConflationExact E (G i))
    (i : Fin (m + 1)) : E'.IsConflationExact E (F i) := by
  induction i using Fin.induction with
  | zero => exact isConflationExact_of_isZero h₀
  | succ i ih => exact isConflationExact_X₂_of_X₁_of_X₃ (.mk (ι i) (π i) (w i)) (hS i) ih (hG i)

/-- The kernels of a resolution by exact functors which ends at zero are exact. -/
private theorem isConflationExact_of_resolution (Z : Fin (m + 1) → B ⥤ C) (F : Fin m → B ⥤ C)
    [∀ i, (Z i).Additive] [∀ i, (F i).Additive] (ι : ∀ i, Z i.castSucc ⟶ F i)
    (π : ∀ i, F i ⟶ Z i.succ) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (hm : ∀ X, IsZero ((Z (Fin.last m)).obj X)) (hF : ∀ i, E'.IsConflationExact E (F i))
    (i : Fin (m + 1)) : E'.IsConflationExact E (Z i) := by
  induction i using Fin.reverseInduction with
  | last => exact isConflationExact_of_isZero hm
  | cast i ih => exact isConflationExact_X₁_of_X₂_of_X₃ (.mk (ι i) (π i) (w i)) (hS i) (hF i) ih

end Exactness

/-! ### Exact categories with objects in `Type (max u v)` -/

section KGroup

variable {C : Type (max u v)} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {B : Type (max u v)} [Category.{v} B] [Preadditive B] [HasZeroObject B]
  [HasBinaryBiproducts B] {E : ExactStructure C} {E' : ExactStructure B}

variable (E) in
/-- The subobject and quotient functors induce a weak homotopy equivalence from `BQ` of the category
of conflations to `B(Q(E) × Q(E))`. -/
theorem QConstruction.isWeakHomotopyEquivalence_classifyingSpaceMap_outerFunctor :
    (outerFunctor E).classifyingSpaceMap.hom.IsWeakHomotopyEquivalence :=
  outerFunctorHomotopyEquiv_toFun E ▸ (outerFunctorHomotopyEquiv E).isWeakHomotopyEquivalence

variable (E) in
/-- **Additivity for K-groups.** The subobject and quotient functors identify the K-groups of the
exact category of conflations of `E` with the products `K_n(E) × K_n(E)`. -/
noncomputable def KGroup.conflationCategoryEquiv (n : ℕ) :
    E.conflationCategory.KGroup n ≃* E.KGroup n × E.KGroup n :=
  .ofBijective ((KGroup.map (isConflationExact_π₁_conflationCategory E) n).prod
      (KGroup.map (isConflationExact_π₃_conflationCategory E) n)) <| by
    rw [KGroup.map_def, KGroup.map_def]
    exact Functor.classifyingSpaceHomotopyGroupHom_prod_bijective
      (QConstruction.isWeakHomotopyEquivalence_classifyingSpaceMap_outerFunctor E) _ _

/-- The two components of `KGroup.conflationCategoryEquiv` are the maps induced by the subobject and
quotient functors. -/
theorem KGroup.conflationCategoryEquiv_apply (n : ℕ) (x : E.conflationCategory.KGroup n) :
    KGroup.conflationCategoryEquiv E n x =
      (KGroup.map (isConflationExact_π₁_conflationCategory E) n x,
        KGroup.map (isConflationExact_π₃_conflationCategory E) n x) :=
  (rfl)

/-- The subobject functor recovers the first component of
`(KGroup.conflationCategoryEquiv E n).symm`. -/
@[simp]
theorem KGroup.map_π₁_conflationCategoryEquiv_symm (n : ℕ) (y : E.KGroup n × E.KGroup n) :
    KGroup.map (isConflationExact_π₁_conflationCategory E) n
      ((KGroup.conflationCategoryEquiv E n).symm y) = y.1 :=
  congrArg Prod.fst ((KGroup.conflationCategoryEquiv_apply n _).symm.trans
    ((KGroup.conflationCategoryEquiv E n).apply_symm_apply y))

/-- The quotient functor recovers the second component of
`(KGroup.conflationCategoryEquiv E n).symm`. -/
@[simp]
theorem KGroup.map_π₃_conflationCategoryEquiv_symm (n : ℕ) (y : E.KGroup n × E.KGroup n) :
    KGroup.map (isConflationExact_π₃_conflationCategory E) n
      ((KGroup.conflationCategoryEquiv E n).symm y) = y.2 :=
  congrArg Prod.snd ((KGroup.conflationCategoryEquiv_apply n _).symm.trans
    ((KGroup.conflationCategoryEquiv E n).apply_symm_apply y))

variable (S : ShortComplex (B ⥤ C)) (hS : ∀ X, E.Conflation (S.map ((evaluation B C).obj X)))
  [S.X₁.Additive] [S.X₂.Additive] [S.X₃.Additive]

include hS in
/-- **Additivity for exact functors.** For a pointwise conflation `F₁ ⟶ F₂ ⟶ F₃` of exact functors,
the functors `F₂` and `F₁ ⊞ F₃` induce homotopic maps `BQ(E') ⟶ BQ(E)`. -/
theorem QConstruction.homotopic_classifyingSpaceMap_map_X₂ (h₁ : E'.IsConflationExact E S.X₁)
    (h₂ : E'.IsConflationExact E S.X₂) (h₃ : E'.IsConflationExact E S.X₃) :
    (map h₂).classifyingSpaceMap.hom.Homotopic (map (h₁.biprod h₃)).classifyingSpaceMap.hom := by
  have hL := ConflationCategory.isConflationExact_lift S hS h₁ h₃
  have : (splitComplex S.X₁ S.X₃).X₂.Additive := inferInstanceAs
    (pointwiseBinaryBicone S.X₁ S.X₃).pt.Additive
  have hT := ConflationCategory.isConflationExact_lift (splitComplex S.X₁ S.X₃)
    (conflation_splitComplex E S.X₁ S.X₃) h₁ h₃
  have hπ := isConflationExact_π₂_conflationCategory E
  -- The functors to conflations given by `S` and by the split conflation have the same subobject
  -- and quotient components by definition (`lift_comp_π₁`, `lift_comp_π₃`), so they induce
  -- homotopic maps by the Additivity theorem.
  have key : (map hL).classifyingSpaceMap.hom.Homotopic (map hT).classifyingSpaceMap.hom := by
    refine (outerFunctorHomotopyEquiv E).comp_homotopic_comp_iff.1 ?_
    have h : map hL ⋙ outerFunctor E = map hT ⋙ outerFunctor E :=
      congrArg₂ Functor.prod' ((map_comp hL (isConflationExact_π₁_conflationCategory E)).symm.trans
        (map_comp hT (isConflationExact_π₁_conflationCategory E)))
        ((map_comp hL (isConflationExact_π₃_conflationCategory E)).symm.trans
          (map_comp hT (isConflationExact_π₃_conflationCategory E)))
    rw [outerFunctorHomotopyEquiv_toFun, ← TopCat.hom_comp, ← TopCat.hom_comp,
      ← Functor.classifyingSpaceMap_comp, ← Functor.classifyingSpaceMap_comp, h]
  have hcomp {F : B ⥤ E.ConflationCategory} [F.Additive]
      (hF : E'.IsConflationExact E.conflationCategory F) :
      (map (hF.comp hπ)).classifyingSpaceMap.hom =
        (map hπ).classifyingSpaceMap.hom.comp (map hF).classifyingSpaceMap.hom := by
    rw [map_comp hF hπ, Functor.classifyingSpaceMap_comp, TopCat.hom_comp]
  -- The total objects of the two functors are `F₂` and the pointwise direct sum.
  refine .trans (hcomp hL ▸ hcomp hT ▸ (ContinuousMap.Homotopic.refl _).comp key) ?_
  exact homotopic_classifyingSpaceMap_map_of_iso (hT.comp hπ) _
    (biprod.uniqueUpToIso _ _ (pointwiseBinaryBicone.isBilimit S.X₁ S.X₃))

include hS in
/-- **Additivity for exact functors, on K-groups.** For a pointwise conflation `F₁ ⟶ F₂ ⟶ F₃` of
exact functors, `K_n(F₂)` is the product of `K_n(F₁)` and `K_n(F₃)`. -/
theorem KGroup.map_X₂_eq_mul (h₁ : E'.IsConflationExact E S.X₁)
    (h₂ : E'.IsConflationExact E S.X₂) (h₃ : E'.IsConflationExact E S.X₃) (n : ℕ)
    (x : E'.KGroup n) : KGroup.map h₂ n x = KGroup.map h₁ n x * KGroup.map h₃ n x := by
  have hL := ConflationCategory.isConflationExact_lift S hS h₁ h₃
  have : (splitComplex S.X₁ S.X₃).X₂.Additive := inferInstanceAs
    (pointwiseBinaryBicone S.X₁ S.X₃).pt.Additive
  have hT := ConflationCategory.isConflationExact_lift (splitComplex S.X₁ S.X₃)
    (conflation_splitComplex E S.X₁ S.X₃) h₁ h₃
  have hπ := isConflationExact_π₂_conflationCategory E
  have key : KGroup.map hL n x = KGroup.map hT n x := by
    apply (KGroup.conflationCategoryEquiv E n).injective
    simp only [KGroup.conflationCategoryEquiv_apply, ← MonoidHom.comp_apply, ← KGroup.map_comp]
    -- Both functors have the components `F₁` and `F₃` by definition (`lift_comp_π₁` and
    -- `lift_comp_π₃`).
    rfl
  calc KGroup.map h₂ n x = KGroup.map hπ n (KGroup.map hL n x) :=
        DFunLike.congr_fun (KGroup.map_comp hL hπ n) x
    _ = KGroup.map (hT.comp hπ) n x := by
        rw [key, KGroup.map_comp hT hπ, MonoidHom.comp_apply]
    _ = KGroup.map (h₁.biprod h₃) n x :=
        DFunLike.congr_fun (KGroup.map_eq_of_iso _ _
          (biprod.uniqueUpToIso _ _ (pointwiseBinaryBicone.isBilimit S.X₁ S.X₃)) n) x
    _ = _ := KGroup.map_biprod h₁ h₃ n x

/-- On K-groups, the total object functor of the category of conflations is the product of the
subobject and quotient functors. -/
theorem KGroup.map_π₂_conflationCategory (n : ℕ) (x : E.conflationCategory.KGroup n) :
    KGroup.map (isConflationExact_π₂_conflationCategory E) n x =
      KGroup.map (isConflationExact_π₁_conflationCategory E) n x *
        KGroup.map (isConflationExact_π₃_conflationCategory E) n x :=
  KGroup.map_X₂_eq_mul (.mk _ _ (π₁Toπ₂_comp_π₂Toπ₃ E.toConflationClass)) (fun X ↦ X.property)
    _ _ _ n x

/-- The inverse of `KGroup.conflationCategoryEquiv` is induced by the split-sequence functor
`(X, Z) ↦ (X ⟶ X ⊞ Z ⟶ Z)`. -/
theorem KGroup.conflationCategoryEquiv_symm_apply (n : ℕ) (y : E.KGroup n × E.KGroup n) :
    (KGroup.conflationCategoryEquiv E n).symm y =
      KGroup.map (ConflationCategory.isConflationExact_biprodShortComplexFunctor E) n
        ((KGroup.prodEquiv E E n).symm y) := by
  have hT := ConflationCategory.isConflationExact_biprodShortComplexFunctor E
  rw [MulEquiv.symm_apply_eq, KGroup.conflationCategoryEquiv_apply]
  -- The subobject and quotient components of the split-sequence functor are the two projections by
  -- definition.
  exact Prod.ext
    ((KGroup.map_fst_prodEquiv_symm E E n y).symm.trans
      (DFunLike.congr_fun (KGroup.map_comp hT (isConflationExact_π₁_conflationCategory E) n) _))
    ((KGroup.map_snd_prodEquiv_symm E E n y).symm.trans
      (DFunLike.congr_fun (KGroup.map_comp hT (isConflationExact_π₃_conflationCategory E) n) _))

variable {m : ℕ}

/-- **Additivity for finite filtrations.** Let `0 = F 0 ⟶ F 1 ⟶ ⋯ ⟶ F m` be an admissible filtration
of additive functors, with exact quotients `G i` of `F i ⟶ F (i + 1)`. Then `K_n(F m)` is the
product of the `K_n(G i)`. -/
theorem KGroup.map_last_eq_prod (F : Fin (m + 1) → B ⥤ C) (G : Fin m → B ⥤ C)
    [∀ i, (F i).Additive] [∀ i, (G i).Additive] (ι : ∀ i, F i.castSucc ⟶ F i.succ)
    (π : ∀ i, F i.succ ⟶ G i) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (h₀ : ∀ X, IsZero ((F 0).obj X)) (hG : ∀ i, E'.IsConflationExact E (G i))
    (hF : E'.IsConflationExact E (F (Fin.last m))) (n : ℕ) (x : E'.KGroup n) :
    KGroup.map hF n x = (List.ofFn fun i ↦ KGroup.map (hG i) n x).prod :=
  have hF' := isConflationExact_of_filtration F G ι π w hS h₀ hG
  eq_prod_ofFn_of_succ_eq_mul (fun i ↦ KGroup.map (hF' i) n x) _
    (DFunLike.congr_fun (KGroup.map_eq_one_of_isZero (hF' 0) h₀ n) x)
    fun i ↦ KGroup.map_X₂_eq_mul (.mk (ι i) (π i) (w i)) (hS i) _ _ _ n x

/-- **Additivity for bounded resolutions.** Let `Z 0 ⟶ F 0 ⟶ F 1 ⟶ ⋯ ⟶ F (m - 1) ⟶ 0` be an
admissibly exact sequence of functors: it is spliced from pointwise conflations
`Z i ⟶ F i ⟶ Z (i + 1)`, and `Z m = 0`. If the `F i` are exact, then `K_n(Z 0)` is the alternating
product of the `K_n(F i)`. -/
theorem KGroup.alternatingProd_map_eq (Z : Fin (m + 1) → B ⥤ C) (F : Fin m → B ⥤ C)
    [∀ i, (Z i).Additive] [∀ i, (F i).Additive] (ι : ∀ i, Z i.castSucc ⟶ F i)
    (π : ∀ i, F i ⟶ Z i.succ) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (hm : ∀ X, IsZero ((Z (Fin.last m)).obj X)) (hF : ∀ i, E'.IsConflationExact E (F i))
    (hZ : E'.IsConflationExact E (Z 0)) (n : ℕ) (x : E'.KGroup n) :
    (List.ofFn fun i ↦ KGroup.map (hF i) n x).alternatingProd = KGroup.map hZ n x :=
  have hZ' := isConflationExact_of_resolution Z F ι π w hS hm hF
  alternatingProd_ofFn_of_eq_mul_succ (fun i ↦ KGroup.map (hZ' i) n x) _
    (DFunLike.congr_fun (KGroup.map_eq_one_of_isZero (hZ' _) hm n) x)
    fun i ↦ KGroup.map_X₂_eq_mul (.mk (ι i) (π i) (w i)) (hS i) _ _ _ n x

/-- **Additivity for bounded exact sequences.** Let `0 ⟶ F 0 ⟶ F 1 ⟶ ⋯ ⟶ F (m - 1) ⟶ 0` be an
admissibly exact sequence of exact functors: it is spliced from pointwise conflations
`Z i ⟶ F i ⟶ Z (i + 1)`, with `Z 0 = 0` and `Z m = 0`. Then the alternating product of the
`K_n(F i)` is trivial. -/
theorem KGroup.alternatingProd_map_eq_one (Z : Fin (m + 1) → B ⥤ C) (F : Fin m → B ⥤ C)
    [∀ i, (Z i).Additive] [∀ i, (F i).Additive] (ι : ∀ i, Z i.castSucc ⟶ F i)
    (π : ∀ i, F i ⟶ Z i.succ) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (h₀ : ∀ X, IsZero ((Z 0).obj X)) (hm : ∀ X, IsZero ((Z (Fin.last m)).obj X))
    (hF : ∀ i, E'.IsConflationExact E (F i)) (n : ℕ) (x : E'.KGroup n) :
    (List.ofFn fun i ↦ KGroup.map (hF i) n x).alternatingProd = 1 :=
  have hZ : E'.IsConflationExact E (Z 0) := isConflationExact_of_isZero h₀
  (KGroup.alternatingProd_map_eq Z F ι π w hS hm hF hZ n x).trans
    (DFunLike.congr_fun (KGroup.map_eq_one_of_isZero hZ h₀ n) x)

end KGroup

/-! ### Essentially small exact categories -/

namespace SmallKGroup

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C] {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B]
  [HasBinaryBiproducts B] [EssentiallySmall.{w} B] {E : ExactStructure C} {E' : ExactStructure B}

/-- **Additivity for exact functors, on K-groups.** For a pointwise conflation `F₁ ⟶ F₂ ⟶ F₃` of
exact functors between essentially small exact categories, `K_n(F₂)` is the product of `K_n(F₁)` and
`K_n(F₃)`. -/
theorem map_X₂_eq_mul (S : ShortComplex (B ⥤ C))
    (hS : ∀ X, E.Conflation (S.map ((evaluation B C).obj X))) [S.X₁.Additive] [S.X₂.Additive]
    [S.X₃.Additive] (h₁ : E'.IsConflationExact E S.X₁) (h₂ : E'.IsConflationExact E S.X₂)
    (h₃ : E'.IsConflationExact E S.X₃) (n : ℕ) (x : E'.SmallKGroup n) :
    map.{w} h₂ n x = map h₁ n x * map h₃ n x := by
  let e := (SmallExactModel.ofEssentiallySmall.{w} E').exactEquiv
  let f := (SmallExactModel.ofEssentiallySmall.{w} E).exactEquiv
  -- Transport `S` to the small models.
  let T := (S.map ((Functor.whiskeringLeft _ _ _).obj e.equiv.inverse)).map
    ((Functor.whiskeringRight _ _ _).obj f.equiv.functor)
  have : T.X₁.Additive := inferInstanceAs (e.equiv.inverse ⋙ S.X₁ ⋙ f.equiv.functor).Additive
  have : T.X₂.Additive := inferInstanceAs (e.equiv.inverse ⋙ S.X₂ ⋙ f.equiv.functor).Additive
  have : T.X₃.Additive := inferInstanceAs (e.equiv.inverse ⋙ S.X₃ ⋙ f.equiv.functor).Additive
  simp only [map_def, ExactEquiv.kGroupMap_def]
  exact KGroup.map_X₂_eq_mul T (fun X ↦ f.isConflationExact.map_conflation (hS _)) _ _ _ n x

variable {m : ℕ}

/-- **Additivity for finite filtrations**, for essentially small exact categories: if
`0 = F 0 ⟶ F 1 ⟶ ⋯ ⟶ F m` is an admissible filtration of additive functors, with exact quotients
`G i` of `F i ⟶ F (i + 1)`, then `K_n(F m)` is the product of the `K_n(G i)`. -/
theorem map_last_eq_prod (F : Fin (m + 1) → B ⥤ C) (G : Fin m → B ⥤ C)
    [∀ i, (F i).Additive] [∀ i, (G i).Additive] (ι : ∀ i, F i.castSucc ⟶ F i.succ)
    (π : ∀ i, F i.succ ⟶ G i) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (h₀ : ∀ X, IsZero ((F 0).obj X)) (hG : ∀ i, E'.IsConflationExact E (G i))
    (hF : E'.IsConflationExact E (F (Fin.last m))) (n : ℕ) (x : E'.SmallKGroup n) :
    map.{w} hF n x = (List.ofFn fun i ↦ map (hG i) n x).prod :=
  have hF' := isConflationExact_of_filtration F G ι π w hS h₀ hG
  eq_prod_ofFn_of_succ_eq_mul (fun i ↦ map (hF' i) n x) _
    (DFunLike.congr_fun (map_eq_one_of_isZero (hF' 0) h₀ n) x)
    fun i ↦ map_X₂_eq_mul (.mk (ι i) (π i) (w i)) (hS i) _ _ _ n x

/-- **Additivity for bounded resolutions**, for essentially small exact categories: if
`Z 0 ⟶ F 0 ⟶ F 1 ⟶ ⋯ ⟶ F (m - 1) ⟶ 0` is spliced from pointwise conflations
`Z i ⟶ F i ⟶ Z (i + 1)` with `Z m = 0`, and the `F i` are exact, then `K_n(Z 0)` is the alternating
product of the `K_n(F i)`. -/
theorem alternatingProd_map_eq (Z : Fin (m + 1) → B ⥤ C) (F : Fin m → B ⥤ C)
    [∀ i, (Z i).Additive] [∀ i, (F i).Additive] (ι : ∀ i, Z i.castSucc ⟶ F i)
    (π : ∀ i, F i ⟶ Z i.succ) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (hm : ∀ X, IsZero ((Z (Fin.last m)).obj X)) (hF : ∀ i, E'.IsConflationExact E (F i))
    (hZ : E'.IsConflationExact E (Z 0)) (n : ℕ) (x : E'.SmallKGroup n) :
    (List.ofFn fun i ↦ map.{w} (hF i) n x).alternatingProd = map hZ n x :=
  have hZ' := isConflationExact_of_resolution Z F ι π w hS hm hF
  alternatingProd_ofFn_of_eq_mul_succ (fun i ↦ map (hZ' i) n x) _
    (DFunLike.congr_fun (map_eq_one_of_isZero (hZ' _) hm n) x)
    fun i ↦ map_X₂_eq_mul (.mk (ι i) (π i) (w i)) (hS i) _ _ _ n x

/-- **Additivity for bounded exact sequences**, for essentially small exact categories: if
`0 ⟶ F 0 ⟶ F 1 ⟶ ⋯ ⟶ F (m - 1) ⟶ 0` is spliced from pointwise conflations
`Z i ⟶ F i ⟶ Z (i + 1)` with `Z 0 = 0` and `Z m = 0`, and the `F i` are exact, then the alternating
product of the `K_n(F i)` is trivial. -/
theorem alternatingProd_map_eq_one (Z : Fin (m + 1) → B ⥤ C) (F : Fin m → B ⥤ C)
    [∀ i, (Z i).Additive] [∀ i, (F i).Additive] (ι : ∀ i, Z i.castSucc ⟶ F i)
    (π : ∀ i, F i ⟶ Z i.succ) (w : ∀ i, ι i ≫ π i = 0)
    (hS : ∀ i X, E.Conflation ((ShortComplex.mk (ι i) (π i) (w i)).map ((evaluation B C).obj X)))
    (h₀ : ∀ X, IsZero ((Z 0).obj X)) (hm : ∀ X, IsZero ((Z (Fin.last m)).obj X))
    (hF : ∀ i, E'.IsConflationExact E (F i)) (n : ℕ) (x : E'.SmallKGroup n) :
    (List.ofFn fun i ↦ map.{w} (hF i) n x).alternatingProd = 1 :=
  have hZ : E'.IsConflationExact E (Z 0) := isConflationExact_of_isZero h₀
  (alternatingProd_map_eq Z F ι π w hS hm hF hZ n x).trans
    (DFunLike.congr_fun (map_eq_one_of_isZero hZ h₀ n) x)

end SmallKGroup

end TauCeti.ExactStructure
