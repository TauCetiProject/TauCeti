/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Categorical equivalences restricted to full subcategories

A map `f : X ⟶ Y` of simplicial sets sending the vertices satisfying `P` to vertices satisfying
`Q` restricts to a map of full enhanced subcategories
`SSet.fullEnhancedSubcategory.map f : X.fullEnhancedSubcategory P ⟶ Y.fullEnhancedSubcategory Q`.

The main result is that a categorical equivalence `f : X ⟶ Y` of quasicategories restricts to a
categorical equivalence from the full subcategory of `X` on the vertices sent into `P` to the full
subcategory of `Y` on `P`, as soon as `P` is replete, that is closed under equivalences of `Y`.
Its input is that the inclusion of a full subcategory `A ⊆ Y` reflects invertible `2`-morphisms of
the bicategory of quasicategories: a homotopy between two maps `K ⟶ A`, through equivalences of
`Y`, consists of edges between vertices of `A`, so it is a homotopy in `A`, through equivalences
of `A`.

This restriction is what identifies precomposition along a composite of localizations with a
composite of restricted precompositions, since the maps inverting a larger set of edges span a
replete full subcategory of the maps inverting a smaller one.

## Main declarations

* `SSet.fullEnhancedSubcategory.map`: the restriction of a map to full enhanced subcategories.
* `SSet.QCat.nonempty_iso_of_comp_fullEnhancedSubcategory_ι`: the inclusion of a full
  subcategory reflects invertible `2`-morphisms.
* `SSet.QCat.IsCategoricalEquivalence.fullEnhancedSubcategory_map`: a categorical equivalence
  restricts to a categorical equivalence of replete full subcategories and their preimages.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.11.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

variable {X Y : SSet.{u}}

/-- The restriction of a map `f : X ⟶ Y` to the full enhanced subcategories on `P` and `Q`, when
`f` sends every vertex satisfying `P` to a vertex satisfying `Q`. -/
noncomputable def fullEnhancedSubcategory.map {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (f : X ⟶ Y) (h : ∀ x, P x → Q (f.app _ x)) :
    (X.fullEnhancedSubcategory P : SSet) ⟶ Y.fullEnhancedSubcategory Q :=
  Subcomplex.lift ((X.fullEnhancedSubcategory P).ι ≫ f)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦
      h _ ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property))

/-- The restriction of `f` to full enhanced subcategories is `f` on their simplices. -/
@[reassoc (attr := simp)]
lemma fullEnhancedSubcategory.map_ι {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (f : X ⟶ Y) (h : ∀ x, P x → Q (f.app _ x)) :
    map f h ≫ (Y.fullEnhancedSubcategory Q).ι = (X.fullEnhancedSubcategory P).ι ≫ f :=
  Subcomplex.lift_ι _ _

namespace QCat

/-- **A full subcategory inclusion reflects invertible `2`-morphisms.** Two maps `u v : K ⟶ A`
into a full enhanced subcategory `A` of a quasicategory `X` are isomorphic in the bicategory of
quasicategories as soon as their composites with the inclusion `A ⟶ X` are. -/
lemma nonempty_iso_of_comp_fullEnhancedSubcategory_ι {K : QCat.{u}} [Quasicategory X]
    {P : X _⦋0⦌ → Prop} {u v : K ⟶ ⟨X.fullEnhancedSubcategory P, inferInstance⟩}
    (e : u ≫ ObjectProperty.homMk (Y := (⟨X, inferInstance⟩ : QCat.{u}))
        (X.fullEnhancedSubcategory P).ι ≅
      v ≫ ObjectProperty.homMk (X.fullEnhancedSubcategory P).ι) :
    Nonempty (u ≅ v) := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  -- The homotopy `H` from `u` to `v` in `X` takes its vertices in the image of `u` or of `v`,
  -- hence lies in the full subcategory.
  let H := ihomEdgeEquiv _ _ α
  have hH : Subcomplex.range H.h ≤ X.fullEnhancedSubcategory P := by
    rw [range_le_fullEnhancedSubcategory_iff]
    rintro ⟨k, i⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases j
    · have h₀ := congr($(H.h₀).app _ k)
      exact (congrArg P h₀).mpr ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        (u.hom.app _ k).property)
    · have h₁ := congr($(H.h₁).app _ k)
      exact (congrArg P h₁).mpr ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        (v.hom.app _ k).property)
  let H' : Homotopy u.hom v.hom := Homotopy.mk' (Subcomplex.lift H.h hH)
    (by rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι]
        exact H.h₀)
    (by rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι]
        exact H.h₁)
  -- Its components are those of `α`, hence equivalences of `X`, hence of the full subcategory.
  refine nonempty_iso_of_isEquivalence (α := (ihomEdgeEquiv _ _).symm H')
    ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun k ↦ ?_)
  rw [← Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt α).1 hα k)
  have hα' : α = (ihomEdgeEquiv _ _).symm H := ((ihomEdgeEquiv _ _).symm_apply_apply α).symm
  rw [hα', ihomEdgeEquiv_symm_map_evalAt_edge, Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge,
    ← yonedaEquiv_comp, Category.assoc]
  simp [H']

namespace IsCategoricalEquivalence

variable [Quasicategory X] [Quasicategory Y]

/-- **Restriction of a categorical equivalence to full subcategories.** Let `f : X ⟶ Y` be a
categorical equivalence of quasicategories and `P` a predicate on the vertices of `Y` that is
replete, that is transported along equivalences of `Y`. Then `f` restricts to a categorical
equivalence from the full subcategory of `X` on the vertices `x` with `P (f x)` to the full
subcategory of `Y` on `P`. -/
theorem fullEnhancedSubcategory_map {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence (X := ⟨X, inferInstance⟩) (Y := ⟨Y, inferInstance⟩)
      (ObjectProperty.homMk f))
    (P : Y _⦋0⦌ → Prop)
    (hP : ∀ ⦃y₀ y₁ : Y _⦋0⦌⦄ (e : Edge y₀ y₁), e.IsEquivalence → P y₀ → P y₁) :
    IsCategoricalEquivalence
      (X := ⟨X.fullEnhancedSubcategory fun x ↦ P (f.app _ x), inferInstance⟩)
      (Y := ⟨Y.fullEnhancedSubcategory P, inferInstance⟩)
      (ObjectProperty.homMk (fullEnhancedSubcategory.map f fun _ h ↦ h)) := by
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hf
  let g := e.inv
  let η : 𝟙 _ ≅ ObjectProperty.homMk f ≫ g := he ▸ e.unit
  let ε : g ≫ ObjectProperty.homMk f ≅ 𝟙 _ := he ▸ e.counit
  -- The quasi-inverse `g` sends `P` into the preimage of `P`, since `f (g y)` is equivalent
  -- to `y` by the counit `ε`.
  have hg (y : Y _⦋0⦌) (hy : P y) : P (f.app _ (g.hom.app _ y)) := by
    obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso ε.symm
    have h := hP (α.map (evalAt y Y)) (hα.map _)
    simp only [evalAt_app_ihomObj₀Equiv_symm] at h
    exact h hy
  let A : QCat.{u} := ⟨X.fullEnhancedSubcategory fun x ↦ P (f.app _ x), inferInstance⟩
  let B : QCat.{u} := ⟨Y.fullEnhancedSubcategory P, inferInstance⟩
  let ιA : A ⟶ ⟨X, inferInstance⟩ := ObjectProperty.homMk (Subcomplex.ι _)
  let ιB : B ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk (Subcomplex.ι _)
  let f' : A ⟶ B := ObjectProperty.homMk (fullEnhancedSubcategory.map f fun _ h ↦ h)
  let g' : B ⟶ A := ObjectProperty.homMk (fullEnhancedSubcategory.map g.hom hg)
  -- The unit and counit restrict along the inclusions, which reflect invertible `2`-morphisms.
  -- The `1`-morphisms of the bicategory of quasicategories compose as maps of simplicial sets.
  have hA : 𝟙 A ≫ ιA = ιA ≫ 𝟙 _ := by ext1; rfl
  have hA' : (f' ≫ g') ≫ ιA = ιA ≫ ObjectProperty.homMk f ≫ g := by
    ext1
    exact (by simp [f', g', ιA] : (f'.hom ≫ g'.hom) ≫ ιA.hom = ιA.hom ≫ f ≫ g.hom)
  have hB : (g' ≫ f') ≫ ιB = ιB ≫ g ≫ ObjectProperty.homMk f := by
    ext1
    exact (by simp [f', g', ιB] : (g'.hom ≫ f'.hom) ≫ ιB.hom = ιB.hom ≫ g.hom ≫ f)
  have hB' : 𝟙 B ≫ ιB = ιB ≫ 𝟙 _ := by ext1; rfl
  obtain ⟨η'⟩ := nonempty_iso_of_comp_fullEnhancedSubcategory_ι
    (eqToIso hA ≪≫ Bicategory.whiskerLeftIso ιA η ≪≫ eqToIso hA'.symm)
  obtain ⟨ε'⟩ := nonempty_iso_of_comp_fullEnhancedSubcategory_ι
    (eqToIso hB ≪≫ Bicategory.whiskerLeftIso ιB ε ≪≫ eqToIso hB'.symm)
  exact (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit η' ε', rfl⟩

end IsCategoricalEquivalence

end QCat

end SSet
