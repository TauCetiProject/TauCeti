/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Reconstructing short exact sequences from an Ext comparison

For an exact functor `F` between abelian categories, surjectivity on `Ext¹(X, Y)` reconstructs
every short exact sequence with endpoints `F(Y)` and `F(X)` as the image of a short exact
sequence with endpoints `Y` and `X`. The comparison is an isomorphism on the middle terms and the
identity on both endpoints, so it preserves the given inclusion and projection.

This converts descent of extension classes into descent of actual extensions, as needed
when reconstructing modules from a formal neighbourhood and its open complement.
No fullness, faithfulness, or preservation of projective objects is required of `F`.

The same holds for a single short exact sequence whose class is in the image of `Ext¹(X, Y)`. If `F`
is full, that is the case exactly when its middle term is in the essential image of `F`.

## Main results

* `CategoryTheory.Functor.exists_shortExact_map_of_extClass_mem_range`: the reconstruction for one
  short exact sequence.
* `CategoryTheory.Functor.exists_shortExact_map_of_mapExt_one_surjective`: the reconstruction for
  every short exact sequence, if `F` is surjective on `Ext¹(X, Y)`.
* `CategoryTheory.Functor.extClass_mem_range_mapExtAddHom_iff`: the image of `Ext¹(X, Y)` under a
  full `F`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Section 3.4,
  classification of extensions by `Ext¹`.
* [The Stacks Project, Proposition 15.91.16](https://stacks.math.columbia.edu/tag/05ER),
  the step reconstructing an extension from the degree-one comparison of Lemma 15.91.8.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v u' v' w w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A short exact sequence with endpoints `F(Y)` and `F(X)` whose extension class is the image of a
class in `Ext¹(X, Y)` is the image of a short exact sequence with endpoints `Y` and `X`. The
isomorphism respects both the inclusion and the projection. -/
theorem exists_shortExact_map_of_extClass_mem_range {X Y : C}
    {E : D} {i : F.obj Y ⟶ E} {p : E ⟶ F.obj X} {hip : i ≫ p = 0}
    (hT : (ShortComplex.mk i p hip).ShortExact)
    (h : hT.extClass ∈ (F.mapExtAddHom.{w, w'} X Y 1).range) :
    ∃ (E₀ : C) (i₀ : Y ⟶ E₀) (p₀ : E₀ ⟶ X) (hi₀p₀ : i₀ ≫ p₀ = 0)
      (_ : (ShortComplex.mk i₀ p₀ hi₀p₀).ShortExact) (e : F.obj E₀ ≅ E),
      F.map i₀ ≫ e.hom = i ∧ e.hom ≫ p = F.map p₀ := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨E₀, i₀, p₀, hi₀p₀, hS, hSα⟩ := α.exists_extClass_eq
  have hext : (hS.map_of_exact F).extClass = hT.extClass := by
    rw [← Ext.mapExactFunctor_extClass F hS, hSα]
    exact hα
  obtain ⟨e, he₁, he₃⟩ :=
    ((hS.map_of_exact F).exists_iso_iff_extClass_comp_eq hT (Iso.refl _) (Iso.refl _)).mpr
      (by simpa using hext)
  refine ⟨E₀, i₀, p₀, hi₀p₀, hS, ShortComplex.π₂.mapIso e, ?_, ?_⟩
  · simpa [he₁] using e.hom.comm₁₂.symm
  · simpa [he₃] using e.hom.comm₂₃

/-- Surjectivity on degree-one extensions reconstructs a prescribed short exact sequence
as the image of one with the prescribed endpoints. The resulting isomorphism respects
both the inclusion and the projection. -/
theorem exists_shortExact_map_of_mapExt_one_surjective (X Y : C)
    (hsurj : Function.Surjective (F.mapExtAddHom.{w, w'} X Y 1))
    {E : D} (i : F.obj Y ⟶ E) (p : E ⟶ F.obj X) (hip : i ≫ p = 0)
    (hT : (ShortComplex.mk i p hip).ShortExact) :
    ∃ (E₀ : C) (i₀ : Y ⟶ E₀) (p₀ : E₀ ⟶ X) (hi₀p₀ : i₀ ≫ p₀ = 0)
      (_ : (ShortComplex.mk i₀ p₀ hi₀p₀).ShortExact) (e : F.obj E₀ ≅ E),
      F.map i₀ ≫ e.hom = i ∧ e.hom ≫ p = F.map p₀ :=
  F.exists_shortExact_map_of_extClass_mem_range hT (hsurj _)

/-- For an exact full functor `F`, the class of an extension of `F(X)` by `F(Y)` is the image of a
class in `Ext¹(X, Y)` exactly when the middle term is in the essential image of `F`. -/
theorem extClass_mem_range_mapExtAddHom_iff [F.Full] {X Y : C}
    {E : D} {i : F.obj Y ⟶ E} {p : E ⟶ F.obj X} {hip : i ≫ p = 0}
    (hT : (ShortComplex.mk i p hip).ShortExact) :
    hT.extClass ∈ (F.mapExtAddHom.{w, w'} X Y 1).range ↔ F.essImage E := by
  refine ⟨fun h ↦ ?_, fun ⟨E₀, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨E₀, -, -, -, -, e, -, -⟩ := F.exists_shortExact_map_of_extClass_mem_range hT h
    exact ⟨E₀, ⟨e⟩⟩
  have := hT.mono_f
  have := hT.epi_g
  -- Lift `p` to `p₀ : E₀ ⟶ X`. The extension `ker p₀ ⟶ E₀ ⟶ coim p₀` maps to the given one, by
  -- `a` on the kernels and by the isomorphism `F m` on the quotients.
  obtain ⟨p₀, hp₀⟩ := F.map_surjective (e.hom ≫ p)
  let m := Abelian.factorThruCoimage p₀
  have hm : F.map (Abelian.coimage.π p₀) ≫ F.map m = e.hom ≫ p := by
    rw [← F.map_comp, Abelian.coimage.fac, hp₀]
  have : Epi (F.map m) := epi_of_epi_fac hm
  have : IsIso (F.map m) := isIso_of_mono_of_epi _
  have hS : (ShortComplex.mk (kernel.ι p₀) (Abelian.coimage.π p₀)
      (cokernel.condition _)).ShortExact := TauCeti.cokernelSequence_shortExact _
  obtain ⟨a, ha⟩ : ∃ a, a ≫ i = F.map (kernel.ι p₀) ≫ e.hom :=
    ⟨hT.exact.lift _ (by simp [← hp₀, ← F.map_comp]), hT.exact.lift_f _ _⟩
  have h := (hS.map_of_exact F).extClass_naturality hT ⟨a, e.hom, F.map m, ha, hm.symm⟩
  dsimp only at h
  -- Push it out along a lift of `a`, and pull it back along a lift of the inverse of `F m`.
  obtain ⟨a₀, rfl⟩ := F.map_surjective a
  obtain ⟨c₀, hc₀⟩ := F.map_surjective (CategoryTheory.inv (F.map m))
  refine ⟨(Ext.mk₀ c₀).comp (hS.extClass.comp (Ext.mk₀ a₀) (add_zero 1)) (zero_add 1), ?_⟩
  rw [mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, h, hc₀]
  simp

end CategoryTheory.Functor
