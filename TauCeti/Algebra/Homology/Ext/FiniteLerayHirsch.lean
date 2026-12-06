/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import Mathlib.Basic.Finite.Prod

/-!
# Finite Leray–Hirsch property for total `Ext` groups

Given an exact functor `Φ : C ⥤ D` between abelian categories, objects `L : C` and `F : D`, and a
family of classes `θ : I → TotalExt (Φ.obj L) F`, the *Leray–Hirsch map*
`lerayHirsch Φ θ N : (⨁ i : I, TotalExt N L) →+ TotalExt (Φ.obj N) F` sends `of i w` to
`TotalExt.comp (TotalExt.map Φ w) (θ i)`. An object `N : C` satisfies `IsFiniteLerayHirsch Φ θ N`
if `lerayHirsch Φ θ N` is bijective and `TotalExt N L` is finite.

Using the exact triangle on `TotalExt` (`TotalExt.exact_triangle`), we establish two-out-of-three
closure on short exact sequences (hence `ObjectProperty.IsClosedClass`), invariance under
`TotalExt`-equivalences, and stability under retracts compatible with `lerayHirsch`.

## Main results

* `CategoryTheory.Abelian.TotalExt.bijective_of_exact_triangle`: two-out-of-three bijectivity for
  a morphism of exact triangles of abelian groups.
* `CategoryTheory.Abelian.TotalExt.finite_of_exact`: finiteness of the middle group in an exact
  sequence of abelian groups with finite outer groups.
* `CategoryTheory.Abelian.TotalExt.exact_directSum_map`: exactness of `DirectSum.map` on a
  pointwise exact pair of additive homomorphisms.
* `CategoryTheory.Abelian.TotalExt.lerayHirsch` and `lerayHirsch_comp`: the Leray–Hirsch map and
  its naturality in `TotalExt N' N`.
* `CategoryTheory.Abelian.TotalExt.IsFiniteLerayHirsch`: bijectivity of `lerayHirsch` together with
  finiteness of `TotalExt N L`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_shortExact_left`,
  `isFiniteLerayHirsch_of_shortExact_mid`, `isFiniteLerayHirsch_of_shortExact_right`, and
  `isClosedClass_isFiniteLerayHirsch`: two-out-of-three and closed-class stability on short exact
  sequences.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_iff_of_bijective`: invariance under
  morphisms inducing bijections on `TotalExt`.
* `CategoryTheory.Abelian.TotalExt.isFiniteLerayHirsch_of_retract`: stability under retracts
  compatible with `lerayHirsch`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicComparison/Duality/LineIntegration.lean`
(`New.Variety.ComparedTheory.IsFiniteLerayHirsch`,
`New.Variety.ComparedTheory.isClosedClass_isFiniteLerayHirsch`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_shortExact`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_iff_of_isCohomEquiv`,
`New.Variety.ComparedTheory.isFiniteLerayHirsch_of_retract`).
-/

public section

open CategoryTheory Limits DirectSum

universe w w' v u v' u' uI

namespace CategoryTheory.Abelian.TotalExt

section Exactness

/-- **Four-lemma on an exact triangle**: for a morphism `(a, b, c)` between exact triangles of
abelian groups, if `b` and `c` are bijective then `a` is bijective. -/
theorem bijective_of_exact_triangle {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
    [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {h₁ : C₁ →+ A₁}
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂} {h₂ : C₂ →+ A₂}
    (he₁ : Function.Exact f₁ g₁) (he₂ : Function.Exact g₁ h₁) (he₃ : Function.Exact h₁ f₁)
    (he₁' : Function.Exact f₂ g₂) (he₂' : Function.Exact g₂ h₂) (he₃' : Function.Exact h₂ f₂)
    {a : A₁ →+ A₂} {b : B₁ →+ B₂} {c : C₁ →+ C₂}
    (hfb : ∀ x, f₂ (a x) = b (f₁ x)) (hgc : ∀ x, g₂ (b x) = c (g₁ x))
    (hha : ∀ x, h₂ (c x) = a (h₁ x)) (hb : Function.Bijective b) (hc : Function.Bijective c) :
    Function.Bijective a := by
  refine ⟨(injective_iff_map_eq_zero a).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hfx : f₁ x = 0 := hb.injective (by rw [← hfb, hx, map_zero, map_zero])
    obtain ⟨z, rfl⟩ := (he₃ x).mp hfx
    have hcz : h₂ (c z) = 0 := by rw [hha, hx]
    obtain ⟨w, hw⟩ := (he₂' (c z)).mp hcz
    obtain ⟨w₁, rfl⟩ := hb.surjective w
    have hgz : g₁ w₁ = z := hc.injective (by rw [← hgc, hw])
    rw [← hgz]
    exact (he₂ (g₁ w₁)).mpr ⟨w₁, rfl⟩
  · obtain ⟨w₁, hw₁⟩ := hb.surjective (f₂ y)
    have hgw : g₁ w₁ = 0 := hc.injective (by
      rw [← hgc, hw₁, map_zero]
      exact (he₁' (f₂ y)).mpr ⟨y, rfl⟩)
    obtain ⟨x₁, rfl⟩ := (he₁ w₁).mp hgw
    have hfy : f₂ (y - a x₁) = 0 := by rw [map_sub, hfb, hw₁, sub_self]
    obtain ⟨z₂, hz₂⟩ := (he₃' (y - a x₁)).mp hfy
    obtain ⟨z₁, rfl⟩ := hc.surjective z₂
    refine ⟨x₁ + h₁ z₁, ?_⟩
    rw [map_add, ← hha, hz₂, add_sub_cancel]

/-- In an exact sequence `A → B → C` of abelian groups, if `A` and `C` are finite then `B` is
finite. -/
theorem finite_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A →+ B} {g : B →+ C} (h : Function.Exact f g) [Finite A] [Finite C] : Finite B := by
  have hs : ∀ c : Set.range g, ∃ b : B, g b = c.val := fun c ↦ c.property
  choose s hs using hs
  refine Finite.of_surjective (fun p : A × Set.range g ↦ f p.fst + s p.snd) fun b ↦ ?_
  have hsub : g (b - s ⟨g b, b, rfl⟩) = 0 := by rw [map_sub, hs, sub_self]
  obtain ⟨a, ha⟩ := (h _).mp hsub
  exact ⟨(a, ⟨g b, b, rfl⟩), by dsimp only; rw [ha, sub_add_cancel]⟩

end Exactness

section LerayHirsch

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  {I : Type uI} [DecidableEq I] {L : C} {F : D} (θ : I → TotalExt.{w'} (Φ.obj L) F)

/-- The Leray–Hirsch map `⨁ i, TotalExt N L →+ TotalExt (Φ.obj N) F` sending `of i w` to
`comp (map Φ w) (θ i)`. -/
noncomputable def lerayHirsch (N : C) :
    (⨁ _ : I, TotalExt.{w} N L) →+ TotalExt.{w'} (Φ.obj N) F :=
  DirectSum.toAddMonoid fun i ↦ (TotalExt.comp.flip (θ i)).comp (TotalExt.map Φ)

/-- Naturality of `lerayHirsch` under precomposition with `u : TotalExt N' N`. -/
theorem lerayHirsch_comp {N N' : C} (u : TotalExt.{w} N' N) (w : ⨁ _ : I, TotalExt.{w} N L) :
    lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ TotalExt.comp u) w) =
      TotalExt.comp (TotalExt.map Φ u) (lerayHirsch Φ θ N w) := by
  induction w using DirectSum.induction_on with
  | zero => simp
  | of i x => simp [lerayHirsch, TotalExt.map_comp, TotalExt.comp_assoc]
  | add w₁ w₂ h₁ h₂ => simp [h₁, h₂]

/-- `N` satisfies the finite Leray–Hirsch property for `(Φ, θ)` when `lerayHirsch Φ θ N` is
bijective and `TotalExt N L` is finite. -/
def IsFiniteLerayHirsch (N : C) : Prop :=
  Function.Bijective (lerayHirsch Φ θ N) ∧ Finite (TotalExt.{w} N L)

/-- Exactness of `DirectSum.map` on a pointwise exact pair of additive homomorphisms. -/
theorem exact_directSum_map {I A B C' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C']
    {f : A →+ B} {g : B →+ C'} (h : Function.Exact f g) :
    Function.Exact (DirectSum.map fun _ : I ↦ f) (DirectSum.map fun _ : I ↦ g) := by
  classical
  have happly : ∀ (y : ⨁ _ : I, B) (i : I), (DirectSum.map fun _ : I ↦ g) y i = g (y i) := by
    intro y i
    induction y using DirectSum.induction_on with
    | zero => simp
    | of j b =>
      rw [DirectSum.map_of]
      by_cases hij : j = i
      · subst hij; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij),
          map_zero]
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
  refine Function.Exact.of_comp_of_mem_range (funext fun x ↦ ?_) fun y hy ↦ ?_
  · induction x using DirectSum.induction_on with
    | zero => simp
    | of i a =>
      simp only [Function.comp_apply, DirectSum.map_of, Pi.zero_apply]
      rw [(h (f a)).mpr ⟨a, rfl⟩, map_zero]
    | add x₁ x₂ h₁ h₂ => simp_all
  · rw [← DirectSum.sum_support_of y]
    refine (DirectSum.map fun _ : I ↦ f).range.sum_mem fun i _ ↦ ?_
    have hgi : g (y i) = 0 := by rw [← happly y i, hy]; rfl
    obtain ⟨a, ha⟩ := (h (y i)).mp hgi
    exact ⟨DirectSum.of _ i a, by rw [DirectSum.map_of, ha]⟩

/-- Two-out-of-three on a short exact sequence: if `IsFiniteLerayHirsch` holds for `X₂` and `X₃`,
it holds for `X₁`. -/
theorem isFiniteLerayHirsch_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (h₂ : IsFiniteLerayHirsch Φ θ S.X₂) (h₃ : IsFiniteLerayHirsch Φ θ S.X₃) :
    IsFiniteLerayHirsch Φ θ S.X₁ := by
  obtain ⟨h₂bij, h₂fin⟩ := h₂
  obtain ⟨h₃bij, h₃fin⟩ := h₃
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  have hext : TotalExt.map Φ (of _ 1 hS.extClass) = of _ 1 (hS.map_of_exact Φ).extClass := by
    rw [TotalExt.map_of, Ext.mapExactFunctor_extClass]
    rfl
  refine ⟨bijective_of_exact_triangle (exact_directSum_map e₃) (exact_directSum_map e₁)
    (exact_directSum_map e₂) e₃' e₁' e₂'
    (fun w ↦ by rw [← hext]; exact (lerayHirsch_comp Φ θ (of _ 1 hS.extClass) w).symm)
    (fun w ↦ by
      rw [ShortComplex.map_g, ← TotalExt.map_mk₀]
      exact (lerayHirsch_comp Φ θ (TotalExt.mk₀ S.g) w).symm)
    (fun w ↦ by
      rw [ShortComplex.map_f, ← TotalExt.map_mk₀]
      exact (lerayHirsch_comp Φ θ (TotalExt.mk₀ S.f) w).symm)
    h₃bij h₂bij, finite_of_exact e₂⟩

/-- Two-out-of-three on a short exact sequence: if `IsFiniteLerayHirsch` holds for `X₁` and `X₃`,
it holds for `X₂`. -/
theorem isFiniteLerayHirsch_of_shortExact_mid {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsFiniteLerayHirsch Φ θ S.X₁) (h₃ : IsFiniteLerayHirsch Φ θ S.X₃) :
    IsFiniteLerayHirsch Φ θ S.X₂ := by
  obtain ⟨h₁bij, h₁fin⟩ := h₁
  obtain ⟨h₃bij, h₃fin⟩ := h₃
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  have hext : TotalExt.map Φ (of _ 1 hS.extClass) = of _ 1 (hS.map_of_exact Φ).extClass := by
    rw [TotalExt.map_of, Ext.mapExactFunctor_extClass]
    rfl
  refine ⟨bijective_of_exact_triangle (exact_directSum_map e₂) (exact_directSum_map e₃)
    (exact_directSum_map e₁) e₂' e₃' e₁'
    (fun w ↦ by
      rw [ShortComplex.map_f, ← TotalExt.map_mk₀]
      exact (lerayHirsch_comp Φ θ (TotalExt.mk₀ S.f) w).symm)
    (fun w ↦ by rw [← hext]; exact (lerayHirsch_comp Φ θ (of _ 1 hS.extClass) w).symm)
    (fun w ↦ by
      rw [ShortComplex.map_g, ← TotalExt.map_mk₀]
      exact (lerayHirsch_comp Φ θ (TotalExt.mk₀ S.g) w).symm)
    h₁bij h₃bij, finite_of_exact e₁⟩

/-- Two-out-of-three on a short exact sequence: if `IsFiniteLerayHirsch` holds for `X₁` and `X₂`,
it holds for `X₃`. -/
theorem isFiniteLerayHirsch_of_shortExact_right {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsFiniteLerayHirsch Φ θ S.X₁) (h₂ : IsFiniteLerayHirsch Φ θ S.X₂) :
    IsFiniteLerayHirsch Φ θ S.X₃ := by
  obtain ⟨h₁bij, h₁fin⟩ := h₁
  obtain ⟨h₂bij, h₂fin⟩ := h₂
  obtain ⟨e₁, e₂, e₃⟩ := TotalExt.exact_triangle hS L
  obtain ⟨e₁', e₂', e₃'⟩ := TotalExt.exact_triangle (hS.map_of_exact Φ) F
  have hext : TotalExt.map Φ (of _ 1 hS.extClass) = of _ 1 (hS.map_of_exact Φ).extClass := by
    rw [TotalExt.map_of, Ext.mapExactFunctor_extClass]
    rfl
  refine ⟨bijective_of_exact_triangle (exact_directSum_map e₁) (exact_directSum_map e₂)
    (exact_directSum_map e₃) e₁' e₂' e₃'
    (fun w ↦ by
      rw [ShortComplex.map_g, ← TotalExt.map_mk₀]
      exact (lerayHirsch_comp Φ θ (TotalExt.mk₀ S.g) w).symm)
    (fun w ↦ by
      rw [ShortComplex.map_f, ← TotalExt.map_mk₀]
      exact (lerayHirsch_comp Φ θ (TotalExt.mk₀ S.f) w).symm)
    (fun w ↦ by rw [← hext]; exact (lerayHirsch_comp Φ θ (of _ 1 hS.extClass) w).symm)
    h₂bij h₁bij, finite_of_exact e₃⟩

/-- The objects satisfying `IsFiniteLerayHirsch Φ θ` form a closed class. -/
theorem isClosedClass_isFiniteLerayHirsch :
    ObjectProperty.IsClosedClass (IsFiniteLerayHirsch Φ θ) where
  prop_of_isZero {X} hX := by
    have hL : Subsingleton (TotalExt.{w} X L) :=
      subsingleton_of_forall_eq 0 fun x ↦ by
        rw [← TotalExt.mk₀_id_comp x, hX.eq_zero_of_src (𝟙 X)]
        simp [TotalExt.mk₀]
    have hF : Subsingleton (TotalExt.{w'} (Φ.obj X) F) :=
      subsingleton_of_forall_eq 0 fun x ↦ by
        rw [← TotalExt.mk₀_id_comp x, (Φ.map_isZero hX).eq_zero_of_src (𝟙 _)]
        simp [TotalExt.mk₀]
    exact ⟨⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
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
  have hcomm : lerayHirsch Φ θ N' ∘ (DirectSum.map fun _ : I ↦ TotalExt.comp u) =
      TotalExt.comp (TotalExt.map Φ u) ∘ lerayHirsch Φ θ N :=
    funext (lerayHirsch_comp Φ θ u)
  let eL := AddEquiv.ofBijective _ huL
  have hmap : Function.Bijective (DirectSum.map fun _ : I ↦ TotalExt.comp (Z := L) u) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨DirectSum.map fun _ ↦ eL.symm.toAddMonoidHom, fun w ↦ ?_, fun w ↦ ?_⟩
    · induction w using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        rw [DirectSum.map_of, DirectSum.map_of]
        exact congrArg (DirectSum.of _ i) (eL.symm_apply_apply x)
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    · induction w using DirectSum.induction_on with
      | zero => simp
      | of i x =>
        rw [DirectSum.map_of, DirectSum.map_of]
        exact congrArg (DirectSum.of _ i) (eL.apply_symm_apply x)
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  constructor
  · rintro ⟨hbij, hfin⟩
    have := hfin
    exact ⟨(Function.Bijective.of_comp_iff _ hmap).mp (hcomm.symm ▸ huF.comp hbij),
      Finite.of_equiv _ eL.toEquiv⟩
  · rintro ⟨hbij, hfin⟩
    have := hfin
    exact ⟨(huF.of_comp_iff' _).mp (hcomm ▸ hbij.comp hmap),
      Finite.of_equiv _ eL.symm.toEquiv⟩

/-- Stability of `IsFiniteLerayHirsch` under retracts on `TotalExt` compatible with
`lerayHirsch`. -/
theorem isFiniteLerayHirsch_of_retract {N N' : C}
    (r : TotalExt.{w} N' L →+ TotalExt.{w} N L) (s : TotalExt.{w} N L →+ TotalExt.{w} N' L)
    (r' : TotalExt.{w'} (Φ.obj N') F →+ TotalExt.{w'} (Φ.obj N) F)
    (s' : TotalExt.{w'} (Φ.obj N) F →+ TotalExt.{w'} (Φ.obj N') F)
    (hrs : ∀ x, r (s x) = x) (hrs' : ∀ y, r' (s' y) = y)
    (hr : ∀ w, r' (lerayHirsch Φ θ N' w) = lerayHirsch Φ θ N (DirectSum.map (fun _ ↦ r) w))
    (hs : ∀ w, s' (lerayHirsch Φ θ N w) = lerayHirsch Φ θ N' (DirectSum.map (fun _ ↦ s) w))
    (hN' : IsFiniteLerayHirsch Φ θ N') : IsFiniteLerayHirsch Φ θ N := by
  obtain ⟨hN'bij, hN'fin⟩ := hN'
  refine ⟨⟨fun w₁ w₂ hw ↦ ?_, fun y ↦ ?_⟩,
    Finite.of_injective s (Function.LeftInverse.injective hrs)⟩
  · have hsinj : Function.Injective (DirectSum.map fun _ : I ↦ s) :=
      Function.LeftInverse.injective (g := DirectSum.map fun _ : I ↦ r) fun w ↦ by
        induction w using DirectSum.induction_on with
        | zero => simp
        | of i x => rw [DirectSum.map_of, DirectSum.map_of, hrs]
        | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    exact hsinj (hN'bij.injective (by rw [← hs, ← hs, hw]))
  · obtain ⟨w, hw⟩ := hN'bij.surjective (s' y)
    exact ⟨DirectSum.map (fun _ ↦ r) w, by rw [← hr, hw, hrs']⟩

end LerayHirsch

end CategoryTheory.Abelian.TotalExt
