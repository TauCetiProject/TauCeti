/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.DirectSum.Exact
import TauCeti.GroupTheory.Index.Exact
import TauCeti.Logic.Function.Basic

/-!
# Finite Leray–Hirsch property for total `Ext` groups

Given an exact functor `Φ : C ⥤ D` between abelian categories, objects `L : C` and `F : D`, and a
family of classes `θ : I → TotalExt (Φ.obj L) F`, the *Leray–Hirsch map*
`lerayHirsch Φ θ N : (⨁ _ : I, TotalExt N L) →+ TotalExt (Φ.obj N) F` sends `of _ i w` to
`TotalExt.comp (TotalExt.map Φ w) (θ i)`. An object `N : C` satisfies `IsFiniteLerayHirsch Φ θ N`
if `lerayHirsch Φ θ N` is bijective and `TotalExt N L` is finite.

Using the exact triangle on `TotalExt` (`TotalExt.exact_triangle`), we establish, for the
bijectivity of `lerayHirsch` and for `IsFiniteLerayHirsch`, two-out-of-three closure on short exact
sequences (hence `ObjectProperty.IsClosedClass`), invariance under
`TotalExt`-equivalences, and stability under retracts compatible with `lerayHirsch`.

## Main results

* `CategoryTheory.Abelian.TotalExt.lerayHirsch`, `lerayHirsch_of`, `lerayHirsch_comp`,
  `lerayHirsch_comp_mk₀`, `lerayHirsch_comp_extClass`: the Leray–Hirsch map and its naturality
  under `TotalExt.comp`, degree-`0` morphisms, and connecting extension classes.
* `CategoryTheory.Abelian.TotalExt.bijective_lerayHirsch_of_shortExact_left`,
  `bijective_lerayHirsch_of_shortExact_mid`, `bijective_lerayHirsch_of_shortExact_right`,
  `isClosedClass_bijective_lerayHirsch` and `bijective_lerayHirsch_iff_of_bijective`:
  two-out-of-three, closed-class stability and invariance for the bijectivity of `lerayHirsch`
  alone, without finiteness, as needed when `θ` is indexed by an infinite basis.
* `CategoryTheory.Abelian.TotalExt.IsFiniteLerayHirsch`, `isFiniteLerayHirsch_iff`: bijectivity of
  `lerayHirsch` together with finiteness of `TotalExt N L`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_shortExact_left`,
  `isFiniteLerayHirsch_of_shortExact_mid`, `isFiniteLerayHirsch_of_shortExact_right`, and
  `isClosedClass_isFiniteLerayHirsch`: two-out-of-three and closed-class stability on short exact
  sequences.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_iff_of_bijective`: invariance under
  morphisms inducing bijections on `TotalExt`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_sum_retract`,
  `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_retract`: stability under finite-sum
  and single-term retracts compatible with `lerayHirsch`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/Duality/LineIntegration.lean`
(`New.Variety.ComparedTheory.IsFiniteLerayHirsch`,
`New.Variety.ComparedTheory.isClosedClass_isFiniteLerayHirsch`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_shortExact`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_isCohomEquiv`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_retract`). The closure of bijectivity alone
(`isClosedClass_bijective_lerayHirsch`) corresponds to
`New.Variety.isClosedClass_isLerayHirschBasis` in `src/Lib/Cohomology/LerayHirsch.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0, descended from `grh-lean`).
-/

public section

open CategoryTheory Limits DirectSum

universe w w' v u v' u' uI uJ

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]

section LerayHirsch

variable {I : Type uI} {L : C} {F : D} (θ : I → TotalExt.{w'} (Φ.obj L) F)

/-- The Leray–Hirsch map `⨁ _ : I, TotalExt N L →+ TotalExt (Φ.obj N) F` sending `of _ i w` to
`comp (map Φ w) (θ i)`. -/
noncomputable def lerayHirsch (N : C) :
    (⨁ _ : I, TotalExt.{w} N L) →+ TotalExt.{w'} (Φ.obj N) F :=
  letI := Classical.decEq I
  DirectSum.toAddMonoid fun i ↦ (TotalExt.comp.flip (θ i)).comp (TotalExt.map Φ)

/-- Evaluation of `lerayHirsch Φ θ N` on a summand generator `DirectSum.of _ i x`. -/
@[simp]
theorem lerayHirsch_of [DecidableEq I] (N : C) (i : I) (x : TotalExt.{w} N L) :
    lerayHirsch Φ θ N (DirectSum.of _ i x) = TotalExt.comp (TotalExt.map Φ x) (θ i) := by
  have hdec : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  subst hdec
  simp [lerayHirsch]

/-- Naturality of `lerayHirsch` under precomposition with `u : TotalExt N' N`. -/
theorem lerayHirsch_comp {N N' : C} (u : TotalExt.{w} N' N) (w : ⨁ _ : I, TotalExt.{w} N L) :
    lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ TotalExt.comp u) w) =
      TotalExt.comp (TotalExt.map Φ u) (lerayHirsch Φ θ N w) := by
  classical
  induction w using DirectSum.induction_on with
  | zero => simp
  | of i x => simp [TotalExt.map_comp, TotalExt.comp_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

/-- Naturality of `lerayHirsch` under precomposition with a degree-`0` morphism `f : N' ⟶ N`. -/
theorem lerayHirsch_comp_mk₀ {N N' : C} (f : N' ⟶ N) :
    (lerayHirsch Φ θ N').comp (DirectSum.map fun _ ↦ TotalExt.comp (TotalExt.mk₀ f)) =
      (TotalExt.comp (TotalExt.mk₀ (Φ.map f))).comp (lerayHirsch Φ θ N) :=
  AddMonoidHom.ext fun w ↦ by rw [← TotalExt.map_mk₀]; exact lerayHirsch_comp Φ θ _ w

/-- Naturality of `lerayHirsch` under precomposition with the extension class of a short exact
sequence `hS`. -/
theorem lerayHirsch_comp_extClass {S : ShortComplex C} (hS : S.ShortExact) :
    (lerayHirsch Φ θ S.X₃).comp
        (DirectSum.map fun _ ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass)) =
      (TotalExt.comp (DirectSum.of _ 1 (hS.map_of_exact Φ).extClass)).comp
        (lerayHirsch Φ θ S.X₁) :=
  AddMonoidHom.ext fun w ↦ by rw [← map_of_extClass Φ hS]; exact lerayHirsch_comp Φ θ _ w

/-- Two-out-of-three on a short exact sequence: if `lerayHirsch Φ θ` is bijective at `X₂` and `X₃`,
it is bijective at `X₁`. -/
theorem bijective_lerayHirsch_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : Function.Bijective (lerayHirsch Φ θ S.X₂))
    (h₃ : Function.Bijective (lerayHirsch Φ θ S.X₃)) :
    Function.Bijective (lerayHirsch Φ θ S.X₁) := by
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g] at e₁' e₂' e₃'
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
    (f₂ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
    (f₃ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
    (f₄ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
    (g₁ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
    (g₂ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
    (g₃ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
      (hS.map_of_exact Φ).extClass))
    (g₄ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
    (i₁ := lerayHirsch Φ θ S.X₃) (i₂ := lerayHirsch Φ θ S.X₂) (i₃ := lerayHirsch Φ θ S.X₁)
    (i₄ := lerayHirsch Φ θ S.X₃) (i₅ := lerayHirsch Φ θ S.X₂)
    (hc₁ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm) (hc₂ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
    (hc₃ := (lerayHirsch_comp_extClass Φ θ hS).symm)
    (hc₄ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm)
    (hf₁ := DirectSum.exact_map_iff.mpr fun _ ↦ e₁)
    (hf₂ := DirectSum.exact_map_iff.mpr fun _ ↦ e₂)
    (hf₃ := DirectSum.exact_map_iff.mpr fun _ ↦ e₃) (hg₁ := e₁') (hg₂ := e₂') (hg₃ := e₃')
    h₃.2 h₂ h₃ h₂.1

/-- Two-out-of-three on a short exact sequence: if `lerayHirsch Φ θ` is bijective at `X₁` and `X₃`,
it is bijective at `X₂`. -/
theorem bijective_lerayHirsch_of_shortExact_mid {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : Function.Bijective (lerayHirsch Φ θ S.X₁))
    (h₃ : Function.Bijective (lerayHirsch Φ θ S.X₃)) :
    Function.Bijective (lerayHirsch Φ θ S.X₂) := by
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g] at e₁' e₂' e₃'
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
    (f₂ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
    (f₃ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
    (f₄ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
    (g₁ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
      (hS.map_of_exact Φ).extClass))
    (g₂ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
    (g₃ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
    (g₄ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
      (hS.map_of_exact Φ).extClass))
    (i₁ := lerayHirsch Φ θ S.X₁) (i₂ := lerayHirsch Φ θ S.X₃) (i₃ := lerayHirsch Φ θ S.X₂)
    (i₄ := lerayHirsch Φ θ S.X₁) (i₅ := lerayHirsch Φ θ S.X₃)
    (hc₁ := (lerayHirsch_comp_extClass Φ θ hS).symm)
    (hc₂ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm)
    (hc₃ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
    (hc₄ := (lerayHirsch_comp_extClass Φ θ hS).symm)
    (hf₁ := DirectSum.exact_map_iff.mpr fun _ ↦ e₃)
    (hf₂ := DirectSum.exact_map_iff.mpr fun _ ↦ e₁)
    (hf₃ := DirectSum.exact_map_iff.mpr fun _ ↦ e₂) (hg₁ := e₃') (hg₂ := e₁') (hg₃ := e₂')
    h₁.2 h₃ h₁ h₃.1

/-- Two-out-of-three on a short exact sequence: if `lerayHirsch Φ θ` is bijective at `X₁` and `X₂`,
it is bijective at `X₃`. -/
theorem bijective_lerayHirsch_of_shortExact_right {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : Function.Bijective (lerayHirsch Φ θ S.X₁))
    (h₂ : Function.Bijective (lerayHirsch Φ θ S.X₂)) :
    Function.Bijective (lerayHirsch Φ θ S.X₃) := by
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
    ShortComplex.map_f, ShortComplex.map_g] at e₁' e₂' e₃'
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
    (f₂ := DirectSum.map fun _ : I ↦ TotalExt.comp (DirectSum.of _ 1 hS.extClass))
    (f₃ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.g))
    (f₄ := DirectSum.map fun _ : I ↦ TotalExt.comp (TotalExt.mk₀ S.f))
    (g₁ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
    (g₂ := TotalExt.comp (DirectSum.of (Ext (S.map Φ).X₃ (S.map Φ).X₁) 1
      (hS.map_of_exact Φ).extClass))
    (g₃ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.g)))
    (g₄ := TotalExt.comp (TotalExt.mk₀ (Φ.map S.f)))
    (i₁ := lerayHirsch Φ θ S.X₂) (i₂ := lerayHirsch Φ θ S.X₁) (i₃ := lerayHirsch Φ θ S.X₃)
    (i₄ := lerayHirsch Φ θ S.X₂) (i₅ := lerayHirsch Φ θ S.X₁)
    (hc₁ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
    (hc₂ := (lerayHirsch_comp_extClass Φ θ hS).symm)
    (hc₃ := (lerayHirsch_comp_mk₀ Φ θ S.g).symm) (hc₄ := (lerayHirsch_comp_mk₀ Φ θ S.f).symm)
    (hf₁ := DirectSum.exact_map_iff.mpr fun _ ↦ e₂)
    (hf₂ := DirectSum.exact_map_iff.mpr fun _ ↦ e₃)
    (hf₃ := DirectSum.exact_map_iff.mpr fun _ ↦ e₁) (hg₁ := e₂') (hg₂ := e₃') (hg₃ := e₁')
    h₂.2 h₁ h₂ h₁.1

/-- The objects at which `lerayHirsch Φ θ` is bijective form a closed class. Unlike
`isClosedClass_isFiniteLerayHirsch`, this asks for no finiteness, so it applies to classes `θ`
indexed by an infinite basis. -/
instance isClosedClass_bijective_lerayHirsch :
    ObjectProperty.IsClosedClass fun N ↦ Function.Bijective (lerayHirsch Φ θ N) where
  prop_of_isZero {X} hX := by
    have := TotalExt.subsingleton_of_isZero_left (Y := L) hX
    have := TotalExt.subsingleton_of_isZero_left (Y := F) (Φ.map_isZero hX)
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  prop_X₂_iff_prop_X₃ hS h₁ :=
    ⟨bijective_lerayHirsch_of_shortExact_right Φ θ hS h₁,
      bijective_lerayHirsch_of_shortExact_mid Φ θ hS h₁⟩

/-- Invariance of the bijectivity of `lerayHirsch Φ θ` under a class `u : TotalExt N' N` inducing
bijections on `TotalExt (-, L)` and `TotalExt (Φ -, F)`. -/
theorem bijective_lerayHirsch_iff_of_bijective {N N' : C} (u : TotalExt.{w} N' N)
    (huL : Function.Bijective (TotalExt.comp (Z := L) u))
    (huF : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.map Φ u))) :
    Function.Bijective (lerayHirsch Φ θ N) ↔ Function.Bijective (lerayHirsch Φ θ N') := by
  have hcomm : lerayHirsch Φ θ N' ∘ (DirectSum.map fun _ : I ↦ TotalExt.comp u) =
      TotalExt.comp (TotalExt.map Φ u) ∘ lerayHirsch Φ θ N :=
    funext (lerayHirsch_comp Φ θ u)
  have hmap : Function.Bijective (DirectSum.map fun _ : I ↦ TotalExt.comp (Z := L) u) :=
    ⟨(DirectSum.map_injective _).mpr fun _ ↦ huL.1, (DirectSum.map_surjective _).mpr fun _ ↦ huL.2⟩
  exact ⟨fun hbij ↦ (Function.Bijective.of_comp_iff _ hmap).mp (hcomm.symm ▸ huF.comp hbij),
    fun hbij ↦ (huF.of_comp_iff' _).mp (hcomm ▸ hbij.comp hmap)⟩

/-- `N` satisfies the finite Leray–Hirsch property for `(Φ, θ)` when `lerayHirsch Φ θ N` is
bijective and `TotalExt N L` is finite. -/
def IsFiniteLerayHirsch (N : C) : Prop :=
  Function.Bijective (lerayHirsch Φ θ N) ∧ Finite (TotalExt.{w} N L)

/-- Unfolding characterization of `IsFiniteLerayHirsch`. -/
theorem isFiniteLerayHirsch_iff (N : C) :
    IsFiniteLerayHirsch Φ θ N ↔
      Function.Bijective (lerayHirsch Φ θ N) ∧ Finite (TotalExt.{w} N L) :=
  Iff.rfl

/-- Two-out-of-three on a short exact sequence: if `IsFiniteLerayHirsch` holds for `X₂` and `X₃`,
it holds for `X₁`. -/
theorem isFiniteLerayHirsch_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : IsFiniteLerayHirsch Φ θ S.X₂) (h₃ : IsFiniteLerayHirsch Φ θ S.X₃) :
    IsFiniteLerayHirsch Φ θ S.X₁ :=
  have := h₂.2
  have := h₃.2
  ⟨bijective_lerayHirsch_of_shortExact_left Φ θ hS h₂.1 h₃.1,
    (TotalExt.exact_triangle hS L).2.1.finite⟩

/-- Two-out-of-three on a short exact sequence: if `IsFiniteLerayHirsch` holds for `X₁` and `X₃`,
it holds for `X₂`. -/
theorem isFiniteLerayHirsch_of_shortExact_mid {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsFiniteLerayHirsch Φ θ S.X₁) (h₃ : IsFiniteLerayHirsch Φ θ S.X₃) :
    IsFiniteLerayHirsch Φ θ S.X₂ :=
  have := h₁.2
  have := h₃.2
  ⟨bijective_lerayHirsch_of_shortExact_mid Φ θ hS h₁.1 h₃.1,
    (TotalExt.exact_triangle hS L).1.finite⟩

/-- Two-out-of-three on a short exact sequence: if `IsFiniteLerayHirsch` holds for `X₁` and `X₂`,
it holds for `X₃`. -/
theorem isFiniteLerayHirsch_of_shortExact_right {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsFiniteLerayHirsch Φ θ S.X₁) (h₂ : IsFiniteLerayHirsch Φ θ S.X₂) :
    IsFiniteLerayHirsch Φ θ S.X₃ :=
  have := h₁.2
  have := h₂.2
  ⟨bijective_lerayHirsch_of_shortExact_right Φ θ hS h₁.1 h₂.1,
    (TotalExt.exact_triangle hS L).2.2.finite⟩

/-- The objects satisfying `IsFiniteLerayHirsch Φ θ` form a closed class. -/
instance isClosedClass_isFiniteLerayHirsch :
    ObjectProperty.IsClosedClass (IsFiniteLerayHirsch Φ θ) where
  prop_of_isZero {X} hX := by
    have := TotalExt.subsingleton_of_isZero_left (Y := L) hX
    exact ⟨ObjectProperty.prop_of_isZero (fun N ↦ Function.Bijective (lerayHirsch Φ θ N)) hX,
      inferInstance⟩
  prop_X₂_iff_prop_X₃ hS h₁ :=
    ⟨isFiniteLerayHirsch_of_shortExact_right Φ θ hS h₁,
      isFiniteLerayHirsch_of_shortExact_mid Φ θ hS h₁⟩

/-- Invariance of `IsFiniteLerayHirsch` under a class `u : TotalExt N' N` inducing bijections on
`TotalExt (-, L)` and `TotalExt (Φ -, F)`. -/
theorem isFiniteLerayHirsch_iff_of_bijective {N N' : C} (u : TotalExt.{w} N' N)
    (huL : Function.Bijective (TotalExt.comp (Z := L) u))
    (huF : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.map Φ u))) :
    IsFiniteLerayHirsch Φ θ N ↔ IsFiniteLerayHirsch Φ θ N' := by
  rw [isFiniteLerayHirsch_iff, isFiniteLerayHirsch_iff,
    bijective_lerayHirsch_iff_of_bijective Φ θ u huL huF]
  exact and_congr_right fun _ ↦ (Equiv.ofBijective _ huL).finite_iff

/-- Stability of `IsFiniteLerayHirsch` under finite-sum retractions on `TotalExt`: if the identity
on `TotalExt N L` and `TotalExt (Φ.obj N) F` factors as finite sums `∑ j ∈ t, r j ∘ s j` and
`∑ j ∈ t, r' j ∘ s' j` through `N'` compatible with `lerayHirsch`, then
`IsFiniteLerayHirsch Φ θ N'` implies `IsFiniteLerayHirsch Φ θ N`. -/
theorem isFiniteLerayHirsch_of_sum_retract {J : Type uJ} (t : Finset J) {N N' : C}
    (r : J → TotalExt.{w} N' L →+ TotalExt.{w} N L)
    (s : J → TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : J → TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w'} (Φ.obj N) F)
    (s' : J → TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, ∑ j ∈ t, r j (s j x) = x) (hrs' : ∀ y, ∑ j ∈ t, r' j (s' j y) = y)
    (hr : ∀ j ∈ t, ∀ w, r' j (lerayHirsch Φ θ N' w) =
      lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ r j) w))
    (hs : ∀ j ∈ t, ∀ w, s' j (lerayHirsch Φ θ N w) =
      lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s j) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N := by
  obtain ⟨hN'bij, hN'fin⟩ := (isFiniteLerayHirsch_iff Φ θ N').mp hN'
  let a : (⨁ _ : I, TotalExt.{w} N L) → (t → ⨁ _ : I, TotalExt.{w} N' L) :=
    fun w j ↦ DirectSum.map (fun _ ↦ s j.val) w
  let c : (t → ⨁ _ : I, TotalExt.{w} N' L) → (⨁ _ : I, TotalExt.{w} N L) :=
    fun f ↦ ∑ j : t, DirectSum.map (fun _ ↦ r j.val) (f j)
  let b : TotalExt.{w'} (Φ.obj N) F → (t → TotalExt.{w'} (Φ.obj N') F) :=
    fun y j ↦ s' j.val y
  let d : (t → TotalExt.{w'} (Φ.obj N') F) → TotalExt.{w'} (Φ.obj N) F :=
    fun g ↦ ∑ j : t, r' j.val (g j)
  refine (isFiniteLerayHirsch_iff Φ θ N).mpr ⟨Function.bijective_of_retract
    (a := a) (b := b) (c := c) (d := d) (Φ' := fun f j ↦ lerayHirsch Φ θ N' (f j))
    (Function.Bijective.piMap fun _ ↦ hN'bij)
    (fun w ↦ funext fun j ↦ (hs j.val j.property w).symm)
    (fun f ↦ by simp [c, d, map_sum, Finset.sum_congr rfl fun j _ ↦ hr j.val j.property (f j)])
    (fun w ↦ by
      classical
      induction w using DirectSum.induction_on with
      | zero => simp [a, c]
      | of i x =>
        simp only [a, c, DirectSum.map_of, ← map_sum]
        rw [Finset.sum_coe_sort t (fun j ↦ r j (s j x)), hrs]
      | add w₁ w₂ h₁ h₂ =>
        simpa [a, c, map_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) h₁ h₂)
    (fun y ↦ by
      simp only [b, d]
      rw [Finset.sum_coe_sort t (fun j ↦ r' j (s' j y)), hrs']), ?_⟩
  exact Finite.of_injective (fun x (j : t) ↦ s j.val x) fun x₁ x₂ hx ↦ by
    have h := congrArg (fun f : t → TotalExt.{w} N' L ↦ ∑ j : t, r j.val (f j)) hx
    rw [Finset.sum_coe_sort t (fun j ↦ r j (s j x₁)),
      Finset.sum_coe_sort t (fun j ↦ r j (s j x₂)), hrs, hrs] at h
    exact h

/-- Stability of `IsFiniteLerayHirsch` under retracts on `TotalExt` compatible with
`lerayHirsch`. -/
theorem isFiniteLerayHirsch_of_retract {N N' : C}
    (r : TotalExt.{w} N' L →+ TotalExt.{w} N L) (s : TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w'} (Φ.obj N) F)
    (s' : TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, r (s x) = x) (hrs' : ∀ y, r' (s' y) = y)
    (hr : ∀ w, r' (lerayHirsch Φ θ N' w) = lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ r) w))
    (hs : ∀ w, s' (lerayHirsch Φ θ N w) = lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N :=
  isFiniteLerayHirsch_of_sum_retract Φ θ {()} (fun _ ↦ r) (fun _ ↦ s) (fun _ ↦ r') (fun _ ↦ s')
    (by simpa using hrs) (by simpa using hrs') (fun _ _ ↦ hr) (fun _ _ ↦ hs) hN'

end LerayHirsch

end CategoryTheory.Abelian.TotalExt
