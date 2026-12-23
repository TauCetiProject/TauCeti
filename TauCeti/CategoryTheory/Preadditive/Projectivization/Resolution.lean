/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Projectivization.Basic
public import TauCeti.CategoryTheory.ObjectProperty.HasFiniteResolution.ExtOrthogonal
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.AdditiveClosure

/-!
# Projectivizing a finite coresolution

For a self-orthogonal object `T`, applying `Hom(-, T)` to a finite coresolution by
objects of `add T` gives a resolution by finite projective left modules over `End T`.
At each step the remaining coresolution gives the Ext vanishing needed for surjectivity.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty Opposite TauCeti

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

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
  intro f
  -- Yoneda stores morphisms as elements of a bundled module. Read the map as precomposition.
  obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₁ hS T (Ext.mk₀ (show S.X₁ ⟶ T from f))
    (n₁ := 1) rfl (h.elim _ _)
  refine ⟨Ext.addEquiv₀ g, ?_⟩
  change S.f ≫ Ext.addEquiv₀ g = _
  apply (Ext.mk₀_bijective _ _).1
  simpa only [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply] using hg

/-- A length-`n` coresolution by summands of finite sums of a self-orthogonal object
`T` gives a length-`n` finite projective resolution of `Hom(X, T)` over `End T`. -/
theorem CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength.preadditiveYonedaObj
    {n : ℕ} {X : Cᵒᵖ} (hX : (additiveClosure T).op.hasFiniteResolutionOfLength n X)
    (hT : ∀ i : ℕ, Subsingleton (Ext.{w} T T (i + 1))) :
    (finiteProjectiveModules (End T)).hasFiniteResolutionOfLength n
      ((CategoryTheory.preadditiveYonedaObj T).obj X) := by
  induction hX with
  | zero Y hY =>
    exact .zero _ (finiteProjectiveModules_preadditiveYonedaObj_obj (X := Y.unop) hY)
  | succ S n hS h₂ h₁ ih =>
    have h :=
      positiveExtLeftOrthogonal_positiveExtRightOrthogonal_of_hasFiniteCoresolutionOfLength.{w}
      (additiveClosure T) (M := S.X₁.unop) h₁
    have ht := additiveClosure_le_positiveExtRightOrthogonal_iff.2 hT T (additiveClosure_self T)
    have hv : Subsingleton (Ext.{w} S.X₁.unop T 1) :=
      subsingleton_of_forall_eq 0 (extLeftOrthogonal_iff.1 (positiveExtLeftOrthogonal_iff.1 h 0) ht)
    exact .succ (S.map (CategoryTheory.preadditiveYonedaObj T)) n
      (hS.unop.map_preadditiveYonedaObj_of_subsingleton_ext hv)
      (finiteProjectiveModules_preadditiveYonedaObj_obj (X := S.X₂.unop) h₂) ih
