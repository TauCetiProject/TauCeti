/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense

/-!
# Relations between pull-backs on functor cohomology

Let `f₁, …, fₖ : W ⟶ Y` be maps of functors `C ⥤ Type w` and `c₁, …, cₖ` integers. The
*relation locus* `TauCeti.relationLocus s c f ⊆ W` consists of the points `x ∈ W(A)` with
`∑ᵢ cᵢ [fᵢ(x)] = 0` in the free abelian group on `Y(A)`; it is the largest subfunctor on whose
free abelian functor `∑ᵢ cᵢ ℤ[fᵢ] : ℤ[W] ⟶ ℤ[Y]` vanishes. Consequently, if pulling back along
the inclusion of the relation locus is injective on `Extⁿ(-, F)` (for instance if the relation
locus is dense for `F`), then `∑ᵢ cᵢ fᵢ^* x = 0` for every `x ∈ Extⁿ(ℤ[Y], F)`.

## Main definitions and results

* `TauCeti.relationLocus`: the subfunctor of `W` where `∑ᵢ cᵢ [fᵢ(x)] = 0`.
* `TauCeti.le_relationLocus_iff`: a subfunctor `S` lies in the relation locus exactly when
  `∑ᵢ cᵢ ℤ[fᵢ]` vanishes on `ℤ[S]`.
* `TauCeti.sum_zsmul_precomp_eq_zero_of_injective`: if pulling back along the inclusion of the
  relation locus is injective on `Extⁿ(-, F)`, then `∑ᵢ cᵢ fᵢ^* x = 0` on `Extⁿ(ℤ[Y], F)`.
* `TauCeti.sum_zsmul_precomp_eq_zero_of_isExtEquivFor`,
  `TauCeti.sum_zsmul_precomp_eq_zero_of_isDenseFor`: the same conclusion when the inclusion is an
  equivalence for `F`, or when the relation locus is dense for `F`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean` (declarations `New.Variety.relationLocus`,
  `New.Variety.relationLocus_sum_eq_zero` and `New.Variety.H.sum_map_eq_zero_of_relationLocus`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/50218 (closed): the relation locus and the
  vanishing statement are adapted from it.
-/

public section

open CategoryTheory Abelian

universe t w v u u'

namespace TauCeti

section

variable {C : Type u} [Category.{v} C] {W Y : C ⥤ Type w} {ι : Type u'}

/-- Evaluating `∑ᵢ cᵢ ℤ[fᵢ] : ℤ[W] ⟶ ℤ[Y]` on the generator of a point `x ∈ W(A)` gives
`∑ᵢ cᵢ [fᵢ(x)]`. -/
lemma sum_zsmul_whiskerRight_free_app_freeMk (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y))
    {A : C} (x : W.obj A) :
    (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free).app A
        (AddCommGrpCat.freeMk x) =
      ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) := by
  -- Evaluation at `[x]` is additive in the morphism.
  let e := (AddMonoidHom.eval (AddCommGrpCat.freeMk x)).comp
    (AddCommGrpCat.homAddEquiv (M := (W ⋙ AddCommGrpCat.free).obj A)
      (N := (Y ⋙ AddCommGrpCat.free).obj A)).toAddMonoidHom
  have he (g) : e g = g (AddCommGrpCat.freeMk x) := rfl
  rw [NatTrans.app_sum, ← he, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NatTrans.app_zsmul, map_zsmul, he, Functor.whiskerRight_app, AddCommGrpCat.free_map_apply]

/-- The *relation locus* of maps `fᵢ : W ⟶ Y` and integers `cᵢ` (`i ∈ s`): the subfunctor of `W`
of the points `x ∈ W(A)` with `∑ᵢ cᵢ [fᵢ(x)] = 0` in the free abelian group on `Y(A)`. -/
def relationLocus (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) : Subfunctor W where
  obj A := {x | ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0}
  map {A B} g x hx := by
    have := congrArg (AddCommGrpCat.free.map (Y.map g)) hx
    simp only [map_sum, map_zsmul, map_zero, AddCommGrpCat.free_map_apply] at this
    simpa [NatTrans.naturality_apply] using this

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
  · rw [Subfunctor.whiskerRight_ι_free_comp_app_freeMk, sum_zsmul_whiskerRight_free_app_freeMk]
    exact h A x.property
  · have := congrArg (fun g ↦ g.app A (AddCommGrpCat.freeMk (⟨x, hx⟩ : S.toFunctor.obj A))) h
    simpa only [Subfunctor.whiskerRight_ι_free_comp_app_freeMk,
      sum_zsmul_whiskerRight_free_app_freeMk, NatTrans.app_zero, AddCommGrpCat.zero_apply,
      mem_relationLocus_iff] using this

/-- The map `∑ᵢ cᵢ ℤ[fᵢ] : ℤ[W] ⟶ ℤ[Y]` vanishes on `ℤ[relationLocus s c f]`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_relationLocus_ι_comp_sum (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free ≫
      ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 :=
  (le_relationLocus_iff _ s c f).mp le_rfl

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {F : C ⥤ AddCommGrpCat.{w}}

/-- **Relations.** Let `fᵢ : W ⟶ Y` be maps and `cᵢ` integers. If pulling back along the
inclusion of the relation locus `W_c = relationLocus s c f` into `W` is injective on
`Extⁿ(-, F)`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every `x ∈ Extⁿ(ℤ[Y], F)`. -/
theorem sum_zsmul_precomp_eq_zero_of_injective (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y))
    {n : ℕ} (h : Function.Injective ((Ext.mk₀
      (Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free)).precomp F (zero_add n)))
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 := by
  -- The left side is the pull-back along `φ = ∑ᵢ cᵢ ℤ[fᵢ]`, and `φ` vanishes on `ℤ[W_c]`.
  have hφ : Ext.mk₀ (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free) =
      ∑ i ∈ s, c i • Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free) := by
    simp only [← Ext.addEquiv₀_symm_apply, map_sum, map_zsmul]
  have hx : ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x =
      (Ext.mk₀ (∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F
        (zero_add n) x := by
    simp [hφ, Ext.precomp]
  apply h
  rw [hx, map_zero, ← Function.comp_apply (f := (Ext.mk₀ _).precomp F _), ← Ext.precomp_mk₀_comp]
  simp

/-- **Relations for an equivalence.** If the inclusion of the relation locus
`W_c = relationLocus s c f` into `W` is an equivalence for `F`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every
`x ∈ Extⁿ(ℤ[Y], F)`. -/
theorem sum_zsmul_precomp_eq_zero_of_isExtEquivFor (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y))
    (h : IsExtEquivFor.{t} F (Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free))
    {n : ℕ} (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 :=
  sum_zsmul_precomp_eq_zero_of_injective s c f (h.bijective n).injective x

end

/-- **Relations on a dense locus.** If the relation locus `W_c = relationLocus s c f` is dense in
`W` for `F`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every `x ∈ Extⁿ(ℤ[Y], F)`. The universe `max u v w` is
the one in which `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor` holds. -/
theorem sum_zsmul_precomp_eq_zero_of_isDenseFor {C : Type u} [Category.{v} C] {ι : Type u'}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] {W Y : C ⥤ Type (max u v w)}
    {F : C ⥤ AddCommGrpCat.{max u v w}} (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y))
    (h : (relationLocus s c f).IsDenseFor.{t} F) {n : ℕ}
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 :=
  sum_zsmul_precomp_eq_zero_of_isExtEquivFor s c f h.isExtEquivFor x

end TauCeti
