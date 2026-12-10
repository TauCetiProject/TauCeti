/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import TauCeti.Algebra.Category.Grp.Adjunctions

/-!
# The relation locus of maps of functors

Let `f₁, …, fₖ : W ⟶ Y` be maps of functors `C ⥤ Type w` and `c₁, …, cₖ` integers. The
*relation locus* `CategoryTheory.Subfunctor.relationLocus s c f ⊆ W` consists of the points
`x ∈ W(A)` with `∑ᵢ cᵢ [fᵢ(x)] = 0` in the free abelian group on `Y(A)`; it is the largest
subfunctor on whose free abelian functor `∑ᵢ cᵢ ℤ[fᵢ] : ℤ[W] ⟶ ℤ[Y]` vanishes.

## Main definitions and results

* `CategoryTheory.Subfunctor.whiskerRight_ι_free_comp_app_freeMk`: the inclusion
  `ℤ[U] ⟶ ℤ[Y]` of a subfunctor sends the generator of a point to the generator of the same point.
* `CategoryTheory.Subfunctor.relationLocus`: the subfunctor of `W` where `∑ᵢ cᵢ [fᵢ(x)] = 0`,
  with `CategoryTheory.Subfunctor.relationLocus_obj_def` and
  `CategoryTheory.Subfunctor.mem_relationLocus_iff`.
* `CategoryTheory.Subfunctor.le_relationLocus_iff`: a subfunctor `S` lies in the relation locus
  exactly when `∑ᵢ cᵢ ℤ[fᵢ]` vanishes on `ℤ[S]`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean` (declarations `New.Variety.relationLocus`
  and `New.Variety.relationLocus_sum_eq_zero`); Apache 2.0, Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/50218 (closed): the relation locus is adapted
  from it.
-/

public section

universe w v u u'

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C]

/-- Precomposing `φ : ℤ[Y] ⟶ N` with the inclusion `ℤ[U] ⟶ ℤ[Y]` evaluates `φ` on the generator
of the underlying point of `Y`. Not a `simp` lemma: `simp` first splits the composite by
`NatTrans.comp_app`. -/
lemma whiskerRight_ι_free_comp_app_freeMk {Y : C ⥤ Type w} (U : Subfunctor Y)
    {N : C ⥤ AddCommGrpCat.{w}} (φ : Y ⋙ AddCommGrpCat.free ⟶ N) {d : C} (x : U.obj d) :
    (Functor.whiskerRight U.ι AddCommGrpCat.free ≫ φ).app d (AddCommGrpCat.freeMk x) =
      φ.app d (AddCommGrpCat.freeMk x.val) := by
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply]
  rw [AddCommGrpCat.free_map_apply]
  -- `U.ι.app d x` is `x.val` once the morphism of types is unfolded
  simp only [Subfunctor.ι_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

variable {W Y : C ⥤ Type w} {ι : Type u'}

/-- The *relation locus* of maps `fᵢ : W ⟶ Y` and integers `cᵢ` (`i ∈ s`): the subfunctor of `W`
of the points `x ∈ W(A)` with `∑ᵢ cᵢ [fᵢ(x)] = 0` in the free abelian group on `Y(A)`. -/
def relationLocus (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) : Subfunctor W where
  obj A := {x | ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0}
  map {A B} g x hx := by
    have := congrArg (AddCommGrpCat.free.map (Y.map g)) hx
    simp only [map_sum, map_zsmul, map_zero, AddCommGrpCat.free_map_apply] at this
    simpa [NatTrans.naturality_apply] using this

/-- The value of the relation locus at `A` is the set of points `x ∈ W(A)` with
`∑ᵢ cᵢ [fᵢ(x)] = 0`. -/
lemma relationLocus_obj_def (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) (A : C) :
    (relationLocus s c f).obj A =
      {x | ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0} :=
  Set.ext fun _ ↦ Iff.rfl

/-- A point `x ∈ W(A)` lies in the relation locus exactly when `∑ᵢ cᵢ [fᵢ(x)] = 0`. -/
@[simp]
lemma mem_relationLocus_iff (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) {A : C}
    (x : W.obj A) :
    x ∈ (relationLocus s c f).obj A ↔ ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0 :=
  Iff.rfl

/-- A subfunctor `S ⊆ W` lies in the relation locus exactly when `∑ᵢ cᵢ ℤ[fᵢ]` vanishes on
`ℤ[S]`. -/
theorem le_relationLocus_iff (S : Subfunctor W) (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    S ≤ relationLocus s c f ↔ Functor.whiskerRight S.ι AddCommGrpCat.free ≫
      ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 := by
  refine ⟨fun h ↦ AddCommGrpCat.free_natTrans_ext fun A x ↦ ?_, fun h A x hx ↦ ?_⟩
  · rw [whiskerRight_ι_free_comp_app_freeMk,
      AddCommGrpCat.sum_zsmul_whiskerRight_free_app_freeMk]
    exact h A x.property
  · have := congrArg (fun g ↦ g.app A (AddCommGrpCat.freeMk (⟨x, hx⟩ : S.toFunctor.obj A))) h
    simpa only [whiskerRight_ι_free_comp_app_freeMk,
      AddCommGrpCat.sum_zsmul_whiskerRight_free_app_freeMk, NatTrans.app_zero,
      AddCommGrpCat.zero_apply, mem_relationLocus_iff] using this

/-- The map `∑ᵢ cᵢ ℤ[fᵢ] : ℤ[W] ⟶ ℤ[Y]` vanishes on `ℤ[relationLocus s c f]`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_relationLocus_ι_comp_sum (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free ≫
      ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 :=
  (le_relationLocus_iff _ s c f).mp le_rfl

end CategoryTheory.Subfunctor
