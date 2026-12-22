/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Set.Finite.Basic

/-!
# Orthogonal decompositions of preadditive categories

Let `C` be a preadditive category and let `F t : A t ⥤ C` be a family of functors, for `t` in a
type `T` that may be infinite. The family is an **orthogonal decomposition** of `C`
(`CategoryTheory.IsOrthogonalDecomposition`) if every `F t` is fully faithful, there are no nonzero
morphisms from objects in the image of `F s` to objects in the image of `F t` for `s ≠ t`, and every
object of `C` is the direct sum of objects `F t (Y t)`, one for each `t`, of which only finitely
many are nonzero.

If `C` has finite biproducts, then `C` is equivalent to the category of families of objects
`X t : A t` for which only finitely many `F t (X t)` are nonzero
(`CategoryTheory.IsOrthogonalDecomposition.equivalence`). Two cases are of interest.

* The `F t` are the inclusions of full subcategories. Then `C` is the direct sum of these
  subcategories, as for the blocks of a category of modules.
* All `A t` are one category `A`. Then `C` is the category of finitely supported `T`-graded objects
  of `A`.

## Main definitions

* `CategoryTheory.IsOrthogonalDecomposition`: orthogonal decompositions.
* `CategoryTheory.finiteSupport`: the families `X` for which only finitely many `F t (X t)` are
  nonzero.
* `CategoryTheory.finiteSupportSum`: the functor `X ↦ ⨁ F t (X t)` on these families.
* `CategoryTheory.IsOrthogonalDecomposition.equivalence`: the equivalence of categories.
-/

public section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

section Bicone

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {J : Type w} {f : J → C}

/-- A bicone in a preadditive category is a biproduct if a finite sum of the idempotents `πⱼ ≫ ιⱼ`
is the identity. The index type may be infinite. -/
def Limits.isBilimitOfSumEqId (b : Bicone f) (S : Finset J)
    (h : ∑ j ∈ S, b.π j ≫ b.ι j = 𝟙 b.pt) : b.IsBilimit := by
  classical
  -- outside `S` the summands vanish
  have hzero {j : J} (hj : j ∉ S) : 𝟙 (f j) = 0 := by
    have h1 : b.ι j ≫ (∑ i ∈ S, b.π i ≫ b.ι i) = 0 := by
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [← Category.assoc, bicone_ι_π_ne b (ne_of_mem_of_not_mem hi hj).symm, zero_comp]
    rw [← bicone_ι_π_self b j, ← Category.comp_id (b.ι j), ← h, h1, zero_comp]
  exact
  { isLimit :=
      { lift := fun s ↦ ∑ j ∈ S, s.π.app ⟨j⟩ ≫ b.ι j
        fac := by
          rintro s ⟨j⟩
          change (∑ i ∈ S, s.π.app ⟨i⟩ ≫ b.ι i) ≫ b.π j = s.π.app ⟨j⟩
          rw [Preadditive.sum_comp, Finset.sum_eq_single j]
          · rw [Category.assoc, bicone_ι_π_self b]
            exact Category.comp_id _
          · intro i _ hij
            rw [Category.assoc, bicone_ι_π_ne b hij, comp_zero]
          · intro hj
            rw [Category.assoc, bicone_ι_π_self b, hzero hj, comp_zero]
        uniq := fun s m hm ↦ by
          have hm (j : J) : m ≫ b.π j = s.π.app ⟨j⟩ := hm ⟨j⟩
          rw [← Category.comp_id m]
          refine (congrArg (m ≫ ·) h.symm).trans ?_
          rw [Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Category.assoc, hm] }
    isColimit :=
      { desc := fun s ↦ ∑ j ∈ S, b.π j ≫ s.ι.app ⟨j⟩
        fac := by
          rintro s ⟨j⟩
          change b.ι j ≫ (∑ i ∈ S, b.π i ≫ s.ι.app ⟨i⟩) = s.ι.app ⟨j⟩
          rw [Preadditive.comp_sum, Finset.sum_eq_single j]
          · rw [← Category.assoc, bicone_ι_π_self b]
            exact Category.id_comp _
          · intro i _ hij
            rw [← Category.assoc, bicone_ι_π_ne b hij.symm, zero_comp]
          · intro hj
            rw [← Category.assoc, bicone_ι_π_self b, hzero hj, zero_comp]
        uniq := fun s m hm ↦ by
          have hm (j : J) : b.ι j ≫ m = s.ι.app ⟨j⟩ := hm ⟨j⟩
          rw [← Category.id_comp m]
          refine (congrArg (· ≫ m) h.symm).trans ?_
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Category.assoc, hm] } }

/-- In a preadditive category with finite biproducts, a family with only finitely many nonzero
members has a biproduct. -/
theorem Limits.hasBiproduct_of_finite_setOf_not_isZero [HasFiniteBiproducts C]
    (hf : {j | ¬ IsZero (f j)}.Finite) : HasBiproduct f := by
  classical
  let S := hf.toFinset
  let g : S → C := fun j ↦ f j
  have hS {j : J} (hj : j ∉ S) : 𝟙 (f j) = 0 :=
    IsZero.eq_zero_of_src (by simpa [S] using hj) _
  let b : Bicone f :=
    { pt := ⨁ g
      π := fun j ↦ if hj : j ∈ S then biproduct.π g ⟨j, hj⟩ else 0
      ι := fun j ↦ if hj : j ∈ S then biproduct.ι g ⟨j, hj⟩ else 0
      ι_π := fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          by_cases hi : i ∈ S
          · simp [hi, g]
          · simp [hi, hS hi]
        · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, hij, dite_true,
            dite_false, zero_comp, comp_zero]
          exact biproduct.ι_π_ne g fun h ↦ hij (congrArg Subtype.val h) }
  refine HasBiproduct.mk ⟨b, isBilimitOfSumEqId b S ?_⟩
  rw [← Finset.sum_attach]
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (biproduct.total (f := g))
  simp [b, j.property]

end Bicone

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {T : Type w} {A : T → Type u₂}
  [∀ t, Category.{v₂} (A t)] (F : ∀ t, A t ⥤ C)

/-- An **orthogonal decomposition** of a preadditive category `C`: a family of fully faithful
functors `F t : A t ⥤ C` such that there are no nonzero morphisms from the image of `F s` to the
image of `F t` for `s ≠ t`, and such that every object `X` of `C` is the direct sum of objects
`F t (Y t)`, one for each `t`, of which only finitely many are nonzero. The direct sum is given by
maps `F t (Y t) ⟶ X ⟶ F t (Y t)`. -/
structure IsOrthogonalDecomposition : Prop where
  full (t : T) : (F t).Full
  faithful (t : T) : (F t).Faithful
  hom_eq_zero {s t : T} (hst : s ≠ t) {X : A s} {Y : A t} (f : (F s).obj X ⟶ (F t).obj Y) : f = 0
  exists_sum_eq_id (X : C) : ∃ (Y : ∀ t, A t) (i : ∀ t, (F t).obj (Y t) ⟶ X)
    (p : ∀ t, X ⟶ (F t).obj (Y t)) (S : Finset T),
      (∀ t, i t ≫ p t = 𝟙 _) ∧ ∑ t ∈ S, p t ≫ i t = 𝟙 X

/-- The families of objects `X t` for which only finitely many `F t (X t)` are nonzero. -/
@[expose]
def finiteSupport : ObjectProperty (∀ t, A t) := fun X ↦ {t | ¬ IsZero ((F t).obj (X t))}.Finite

omit [Preadditive C] in
theorem finiteSupport_iff {X : ∀ t, A t} :
    finiteSupport F X ↔ {t | ¬ IsZero ((F t).obj (X t))}.Finite := Iff.rfl

variable [HasFiniteBiproducts C]

instance hasBiproduct_of_finiteSupport (X : (finiteSupport F).FullSubcategory) :
    HasBiproduct fun t ↦ (F t).obj (X.obj t) :=
  hasBiproduct_of_finite_setOf_not_isZero X.property

/-- The functor `X ↦ ⨁ F t (X t)` on the families with only finitely many nonzero `F t (X t)`. -/
@[expose, simps]
noncomputable def finiteSupportSum : (finiteSupport F).FullSubcategory ⥤ C where
  obj X := ⨁ fun t ↦ (F t).obj (X.obj t)
  map f := biproduct.map fun t ↦ (F t).map (f.hom t)

namespace IsOrthogonalDecomposition

variable {F} (h : IsOrthogonalDecomposition F)
include h

omit [HasFiniteBiproducts C] in
/-- A morphism between sums is determined by its diagonal components. -/
private theorem eq_map {X Y : ∀ t, A t} [HasBiproduct fun t ↦ (F t).obj (X t)]
    [HasBiproduct fun t ↦ (F t).obj (Y t)]
    (g : (⨁ fun t ↦ (F t).obj (X t)) ⟶ ⨁ fun t ↦ (F t).obj (Y t)) :
    g = biproduct.map fun t ↦ biproduct.ι (fun t ↦ (F t).obj (X t)) t ≫ g ≫
      biproduct.π (fun t ↦ (F t).obj (Y t)) t := by
  classical
  refine biproduct.hom_ext _ _ fun t ↦ biproduct.hom_ext' _ _ fun s ↦ ?_
  rw [biproduct.map_π]
  by_cases hst : s = t
  · subst hst
    rw [biproduct.ι_π_self_assoc]
  · rw [biproduct.ι_π_ne_assoc _ hst, zero_comp]
    exact h.hom_eq_zero hst _

theorem faithful_finiteSupportSum : (finiteSupportSum F).Faithful where
  map_injective {X Y f g} hfg := by
    refine ObjectProperty.hom_ext _ (funext fun t ↦ ?_)
    have := h.faithful t
    refine (F t).map_injective ?_
    have hfg : (biproduct.map fun t ↦ (F t).map (f.hom t)) =
      biproduct.map fun t ↦ (F t).map (g.hom t) := hfg
    have := congrArg (fun u ↦ biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ u ≫
      biproduct.π (fun t ↦ (F t).obj (Y.obj t)) t) hfg
    simpa using this

theorem full_finiteSupportSum : (finiteSupportSum F).Full where
  map_surjective {X Y} g := by
    have := h.full
    refine ⟨ObjectProperty.homMk fun t ↦ (F t).preimage
      (biproduct.ι (fun t ↦ (F t).obj (X.obj t)) t ≫ g ≫
        biproduct.π (fun t ↦ (F t).obj (Y.obj t)) t), ?_⟩
    refine Eq.trans ?_ (h.eq_map g).symm
    simp only [finiteSupportSum_map, ObjectProperty.homMk_hom, Functor.map_preimage]
    rfl

theorem essSurj_finiteSupportSum : (finiteSupportSum F).EssSurj where
  mem_essImage X := by
    classical
    obtain ⟨Y, i, p, S, hip, hS⟩ := h.exists_sum_eq_id X
    let b : Bicone fun t ↦ (F t).obj (Y t) :=
      { pt := X
        π := p
        ι := i
        ι_π := fun s t ↦ by
          by_cases hst : s = t
          · subst hst
            simpa using hip s
          · simpa [hst] using h.hom_eq_zero hst _ }
    have hY : finiteSupport F Y := by
      refine S.finite_toSet.subset fun t ht ↦ ?_
      by_contra htS
      refine ht ((IsZero.iff_id_eq_zero _).mpr ?_)
      rw [← hip t, ← Category.comp_id (i t), ← hS, Preadditive.comp_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [← Category.assoc, h.hom_eq_zero (ne_of_mem_of_not_mem hs htS).symm (i t ≫ p s), zero_comp,
        zero_comp]
    have := hasBiproduct_of_finiteSupport F ⟨Y, hY⟩
    exact ⟨⟨Y, hY⟩, ⟨biproduct.uniqueUpToIso _ (isBilimitOfSumEqId b S hS) |>.symm⟩⟩

/-- **A category with an orthogonal decomposition is equivalent to the category of finitely
supported families**, by `X ↦ ⨁ F t (X t)`. -/
noncomputable def equivalence : (finiteSupport F).FullSubcategory ≌ C :=
  have := h.faithful_finiteSupportSum
  have := h.full_finiteSupportSum
  have := h.essSurj_finiteSupportSum
  have : (finiteSupportSum F).IsEquivalence := {}
  (finiteSupportSum F).asEquivalence

@[simp]
theorem equivalence_functor : h.equivalence.functor = finiteSupportSum F := (rfl)

end IsOrthogonalDecomposition

end CategoryTheory
