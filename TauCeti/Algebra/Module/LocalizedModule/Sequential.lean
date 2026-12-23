/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.SmulSequence

/-!
# Sequential colimits computing module localization

For a sequence `a` in a multiplicative submonoid `S` of `R`, the module localization at `S`
receives a cocone from `M → M → ⋯` with transitions given by scalar multiplication by `a n`.
The map at stage `n` divides by the product of the first `n` terms. The cocone is colimiting
if, starting at each stage, every denominator in `S` divides a finite product of subsequent
terms. In particular, when `M = R`, `ModuleCat.shortExact_telescopeShortComplex` gives a
length-one free resolution of the localized ring over `R`.

The cocone legs are assembled using Mathlib's `CategoryTheory.NatTrans.ofSequence`.
The colimit proof applies `TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero`.
-/

public section

open CategoryTheory Limits Finset IsLocalizedModule

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {M N : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {S : Submonoid R}
  (f : M →ₗ[R] N) [IsLocalizedModule S f] (a : ℕ → S)

/-- The natural transformation to the chosen localized module, with each leg dividing by the
product of the scalars up to that stage. -/
noncomputable def localizationSequentialCoconeLegs :
    (ModuleCat.of R M).smulSequence (fun n ↦ (a n : R)) ⟶
      (Functor.const ℕ).obj (ModuleCat.of R N) :=
  NatTrans.ofSequence (fun n ↦ ModuleCat.ofHom
    { toFun := fun x ↦ mk' f x (∏ k ∈ Finset.range n, a k)
      map_add' := fun x y ↦ mk'_add f x y _
      map_smul' := fun r x ↦ mk'_smul f r x _ }) fun n ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, prod_range_succ]
    exact mk'_cancel_right f x (∏ k ∈ Finset.range n, a k) (a n)

/-- The localization cocone on the sequence with transition scalars `a n`. Its point is the
chosen localized module `N`. -/
@[expose, implicit_reducible]
noncomputable def localizationSequentialCocone :
    Cocone ((ModuleCat.of R M).smulSequence fun n ↦ (a n : R)) where
  pt := ModuleCat.of R N
  ι := localizationSequentialCoconeLegs f a

/-- The point of the sequential localization cocone is the chosen localized module. -/
@[simp]
theorem localizationSequentialCocone_pt :
    (f.localizationSequentialCocone a).pt = ModuleCat.of R N := (rfl)

/-- The map from the `n`-th stage sends `x` to `x` divided by the product of the first `n`
scalars. -/
@[simp↓]
theorem localizationSequentialCocone_ι_app (n : ℕ) (x : M) :
    (f.localizationSequentialCocone a).ι.app n x = mk' f x (∏ k ∈ Finset.range n, a k) := by
  unfold localizationSequentialCocone localizationSequentialCoconeLegs
  rw [NatTrans.ofSequence_app, ModuleCat.ofHom_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- For the localization `L` of the ring `R` at `S`, the map from the `n`-th stage sends `x` to the
fraction with numerator `x` whose denominator is the product of the first `n` scalars. -/
theorem localizationSequentialCocone_algebraLinearMap_ι_app {L : Type u} [CommRing L] [Algebra R L]
    [IsLocalization S L] (n : ℕ) (x : R) :
    ((Algebra.linearMap R L).localizationSequentialCocone a).ι.app n x =
      IsLocalization.mk' L x (∏ k ∈ Finset.range n, a k) := by
  rw [localizationSequentialCocone_ι_app, IsLocalization.mk'_eq_mk']

/-- The first leg of the sequential localization cocone is the localization map. -/
@[simp↓]
theorem localizationSequentialCocone_ι_app_zero :
    (f.localizationSequentialCocone a).ι.app 0 = ModuleCat.ofHom f := by
  apply ConcreteCategory.hom_ext
  intro x
  simpa only [localizationSequentialCocone_ι_app, prod_range_zero, mk'_one] using
    (ModuleCat.ofHom_apply f x).symm

/-- The localization cocone is colimiting when every denominator divides a finite product of
terms starting at each index. Divisibility is in the coefficient ring. -/
noncomputable def localizationSequentialCoconeIsColimit
    (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R)) :
    IsColimit (f.localizationSequentialCocone a) := by
  refine TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ ?_ ?_
  · refine fun (y : N) ↦ ?_
    obtain ⟨⟨x, s⟩, hs : s • y = f x⟩ := IsLocalizedModule.surj S f y
    obtain ⟨n, -, r, hr⟩ := h 0 s
    have hprod : (↑(∏ k ∈ Finset.range n, a k) : R) = r * (s : R) := by
      simpa only [Submonoid.coe_finsetProd, Nat.Ico_zero_eq_range, mul_comm r (s : R)] using hr
    have hfrac : mk' f (r • x) (∏ k ∈ Finset.range n, a k) = y := by
      rw [mk'_eq_iff]
      simpa only [map_smul, Submonoid.smul_def, hprod, mul_smul] using congrArg (r • ·) hs.symm
    exact ⟨n, r • x, (localizationSequentialCocone_ι_app f a n _).trans hfrac⟩
  · intro i x hx
    obtain ⟨s, hs⟩ := (mk'_eq_zero' f _).mp
      ((localizationSequentialCocone_ι_app f a i x).symm.trans hx)
    obtain ⟨j, hij, r, hr⟩ := h i s
    refine ⟨j, hij, ?_⟩
    have hprod : (∏ k ∈ Ico i j, (a k : R)) = r * (s : R) := hr.trans (mul_comm _ _)
    simpa only [ModuleCat.smulSequence_map_apply, hprod, mul_smul, Submonoid.smul_def, smul_zero]
      using congrArg (r • ·) hs

end LinearMap
