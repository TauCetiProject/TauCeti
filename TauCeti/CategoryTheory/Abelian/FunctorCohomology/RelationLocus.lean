/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
public import TauCeti.CategoryTheory.Subfunctor.RelationLocus

/-!
# Relations between pull-backs on functor cohomology

Let `f₁, …, fₖ : W ⟶ Y` be maps of functors `C ⥤ Type w` and `c₁, …, cₖ` integers, and let
`W_c = CategoryTheory.Subfunctor.relationLocus s c f ⊆ W` be their relation locus, the largest
subfunctor on whose free abelian functor `∑ᵢ cᵢ ℤ[fᵢ] : ℤ[W] ⟶ ℤ[Y]` vanishes. If pulling back
along the inclusion `W_c ⊆ W` is injective on `Extⁿ(-, F)`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every
`x ∈ Extⁿ(ℤ[Y], F)`. This holds for instance when the relation locus is dense for `F`, provided
the functors are valued in `Type (max u v w)` for `C : Type u` with `Category.{v} C`, the
universe in which `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor` is proved.

## Main results

* `CategoryTheory.Subfunctor.relationLocus_sum_zsmul_precomp_eq_zero_of_injective`: if pulling
  back along the inclusion of the relation locus is injective on `Extⁿ(-, F)`, then
  `∑ᵢ cᵢ fᵢ^* x = 0` on `Extⁿ(ℤ[Y], F)`.
* `CategoryTheory.Subfunctor.relationLocus_sum_zsmul_precomp_eq_zero_of_isExtEquivFor`: the same
  conclusion when the inclusion is an equivalence for `F`.
* `CategoryTheory.Subfunctor.IsDenseFor.sum_zsmul_precomp_eq_zero`: the same conclusion when the
  relation locus is dense for `F`, for functors `W Y : C ⥤ Type (max u v w)` and
  `F : C ⥤ AddCommGrpCat.{max u v w}`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean` (declaration
  `New.Variety.H.sum_map_eq_zero_of_relationLocus`); Apache 2.0, Copyright 2026 Anthropic, PBC.
  The relation locus itself is in `TauCeti.CategoryTheory.Subfunctor.RelationLocus`.
* https://github.com/TauCetiProject/TauCeti/pull/50218 (closed): the vanishing statement is
  adapted from it.
-/

public section

open CategoryTheory Abelian

universe t w v u u'

namespace CategoryTheory.Subfunctor

section

variable {C : Type u} [Category.{v} C] {W Y : C ⥤ Type w} {ι : Type u'}

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] {F : C ⥤ AddCommGrpCat.{w}}

/-- **Relations.** Let `fᵢ : W ⟶ Y` be maps and `cᵢ` integers. If pulling back along the
inclusion of the relation locus `W_c = relationLocus s c f` into `W` is injective on
`Extⁿ(-, F)`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every `x ∈ Extⁿ(ℤ[Y], F)`. -/
theorem relationLocus_sum_zsmul_precomp_eq_zero_of_injective (s : Finset ι) (c : ι → ℤ)
    (f : ι → (W ⟶ Y)) {n : ℕ} (h : Function.Injective ((Ext.mk₀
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
    -- Fixing `x`, precomposition `α ↦ α.comp x` is the additive map `Ext.postcomp x`.
    have hpost (α : Ext.{t} (W ⋙ AddCommGrpCat.free) (Y ⋙ AddCommGrpCat.free) 0) :
        α.precomp F (zero_add n) x = Ext.postcomp x (W ⋙ AddCommGrpCat.free) (zero_add n) α :=
      (AddMonoidHom.flip_apply _ _ _).symm
    rw [hφ, hpost, map_sum]
    simp only [hpost, map_zsmul]
  apply h
  rw [hx, map_zero, ← Function.comp_apply (f := (Ext.mk₀ _).precomp F _), ← Ext.precomp_mk₀_comp]
  simp

/-- **Relations for an equivalence.** If the inclusion of the relation locus
`W_c = relationLocus s c f` into `W` is an equivalence for `F`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every
`x ∈ Extⁿ(ℤ[Y], F)`. -/
theorem relationLocus_sum_zsmul_precomp_eq_zero_of_isExtEquivFor (s : Finset ι) (c : ι → ℤ)
    (f : ι → (W ⟶ Y))
    (h : IsExtEquivFor.{t} F (Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free))
    {n : ℕ} (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 :=
  relationLocus_sum_zsmul_precomp_eq_zero_of_injective s c f (h.bijective n).injective x

end

/-- **Relations on a dense locus.** If the relation locus `W_c = relationLocus s c f` is dense in
`W` for `F`, then `∑ᵢ cᵢ fᵢ^* x = 0` for every `x ∈ Extⁿ(ℤ[Y], F)`. The universe `max u v w` is
the one in which `CategoryTheory.Subfunctor.IsDenseFor.isExtEquivFor` holds. -/
theorem IsDenseFor.sum_zsmul_precomp_eq_zero {C : Type u} [Category.{v} C] {ι : Type u'}
    [HasExt.{t} (C ⥤ AddCommGrpCat.{max u v w})] {W Y : C ⥤ Type (max u v w)}
    {F : C ⥤ AddCommGrpCat.{max u v w}} {s : Finset ι} {c : ι → ℤ} {f : ι → (W ⟶ Y)}
    (h : (relationLocus s c f).IsDenseFor.{t} F) {n : ℕ}
    (x : Ext.{t} (Y ⋙ AddCommGrpCat.free) F n) :
    ∑ i ∈ s, c i •
      (Ext.mk₀ (Functor.whiskerRight (f i) AddCommGrpCat.free)).precomp F (zero_add n) x = 0 :=
  relationLocus_sum_zsmul_precomp_eq_zero_of_isExtEquivFor s c f h.isExtEquivFor x

end CategoryTheory.Subfunctor
