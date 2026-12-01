/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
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

/-- The localization cocone on the sequence with transition scalars `a n`.
Its point is definitionally the chosen localized module `N`. -/
noncomputable abbrev localizationSequentialCocone :
    Cocone ((ModuleCat.of R M).smulSequence fun n ↦ (a n : R)) where
  pt := ModuleCat.of R N
  ι := NatTrans.ofSequence (fun n ↦ ModuleCat.ofHom
    { toFun := fun x ↦ mk' f x (∏ k ∈ Finset.range n, a k)
      map_add' := fun x y ↦ mk'_add f x y _
      map_smul' := fun r x ↦ mk'_smul f r x _ }) fun n ↦ by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, prod_range_succ]
    exact mk'_cancel_right f x (∏ k ∈ Finset.range n, a k) (a n)

/-- The map from the `n`-th stage sends `x` to `x` divided by the product of the first `n`
scalars. -/
theorem localizationSequentialCocone_ι_app (n : ℕ) (x : M) :
    (f.localizationSequentialCocone a).ι.app n x = mk' f x (∏ k ∈ Finset.range n, a k) := by
  simp only [localizationSequentialCocone, NatTrans.ofSequence_app, ModuleCat.hom_ofHom]
  rfl

/-- The first leg of the sequential localization cocone is the localization map. -/
@[simp↓]
theorem localizationSequentialCocone_ι_app_zero :
    (f.localizationSequentialCocone a).ι.app 0 = ModuleCat.ofHom f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  change (f.localizationSequentialCocone a).ι.app 0 x = f x
  rw [localizationSequentialCocone_ι_app, prod_range_zero, mk'_one]

/-- The localization cocone is colimiting when every denominator divides a finite product of
terms starting at each index. Divisibility is in the coefficient ring. -/
noncomputable def localizationSequentialCoconeIsColimit
    (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R)) :
    IsColimit (f.localizationSequentialCocone a) := by
  refine TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ ?_ ?_
  · intro y
    obtain ⟨⟨x, s⟩, hs : s • y = f x⟩ := IsLocalizedModule.surj S f y
    obtain ⟨n, -, r, hr⟩ := h 0 s
    have hprod : (↑(∏ k ∈ Finset.range n, a k) : R) = r * (s : R) := by
      simpa only [Submonoid.coe_finsetProd, Nat.Ico_zero_eq_range, mul_comm r (s : R)] using hr
    refine ⟨n, r • x, ?_⟩
    rw [localizationSequentialCocone_ι_app, mk'_eq_iff]
    simpa only [map_smul, Submonoid.smul_def, hprod, mul_smul] using congrArg (r • ·) hs.symm
  · intro i x hx
    rw [localizationSequentialCocone_ι_app, mk'_eq_zero'] at hx
    obtain ⟨s, hs⟩ := hx
    obtain ⟨j, hij, r, hr⟩ := h i s
    refine ⟨j, hij, ?_⟩
    have hprod : (∏ k ∈ Ico i j, (a k : R)) = r * (s : R) := hr.trans (mul_comm _ _)
    simpa only [ModuleCat.smulSequence_map_apply, hprod, mul_smul, Submonoid.smul_def, smul_zero]
      using congrArg (r • ·) hs

end LinearMap
