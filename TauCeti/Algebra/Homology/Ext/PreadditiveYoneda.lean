/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exactness of Hom under Ext vanishing

Vanishing of the first Ext group makes the corresponding Hom sequence short exact,
with its natural left action of the endomorphism ring or its opposite.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {T : C}

/-- Applying `Hom(-, T)` to a short exact sequence is exact if the last term
has no extensions by `T`. The maps are linear over the endomorphism ring of `T`. -/
theorem CategoryTheory.ShortComplex.ShortExact.map_preadditiveYonedaObj_of_subsingleton_ext
    {S : ShortComplex C} (hS : S.ShortExact) (h : Subsingleton (Ext.{w} S.X₃ T 1)) :
    (S.op.map (preadditiveYonedaObj T)).ShortExact := by
  have := hS.op.mono_f
  refine ShortComplex.ShortExact.mk'
    (hS.op.exact.map_of_mono_of_preservesKernel (preadditiveYonedaObj T) this inferInstance)
    (inferInstanceAs (Mono ((preadditiveYonedaObj T).map S.op.f)))
    ((ModuleCat.epi_iff_surjective _).2 ?_)
  -- The Yoneda map is precomposition by definition, so surjectivity is the extension property.
  exact fun f ↦ hS.exists_f_comp_eq_of_ext_eq_zero (fun x ↦ h.elim x 0) f

/-- Applying `Hom(T, -)` to a short exact sequence is exact if the first term
has no extensions from `T`. The maps are linear over the opposite endomorphism ring. -/
theorem CategoryTheory.ShortComplex.ShortExact.map_preadditiveCoyonedaObj_of_subsingleton_ext
    {S : ShortComplex C} (hS : S.ShortExact) (h : Subsingleton (Ext.{w} T S.X₁ 1)) :
    (S.map (preadditiveCoyonedaObj T)).ShortExact := by
  have : Epi ((preadditiveCoyonedaObj T).map S.g) := by
    -- The coyoneda map is postcomposition by definition, so surjectivity means lifting.
    exact (ModuleCat.epi_iff_surjective _).2 fun f ↦
      (hS.mk₀_comp_extClass_eq_zero_iff f).1 (h.elim _ 0)
  exact hS.map_of_epi (preadditiveCoyonedaObj T)
