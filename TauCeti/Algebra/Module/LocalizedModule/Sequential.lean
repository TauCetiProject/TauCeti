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
-/

public section

open CategoryTheory Limits Finset

universe u v

namespace IsLocalizedModule

variable {R : Type u} [CommRing R] {M N : Type v}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {S : Submonoid R}
  (f : M →ₗ[R] N) [IsLocalizedModule S f] (a : ℕ → S)

/-- The localization cocone on the sequence with transition scalars `a n`.
Its point is definitionally the chosen localized module `N`. -/
noncomputable abbrev sequentialCocone :
    Cocone ((ModuleCat.of R M).smulSequence fun n ↦ (a n : R)) where
  pt := ModuleCat.of R N
  ι := NatTrans.ofSequence (fun n ↦ ModuleCat.ofHom
    { toFun := fun x ↦ mk' f x (∏ k ∈ range n, a k)
      map_add' := fun x y ↦ mk'_add f x y _
      map_smul' := fun r x ↦ mk'_smul f r x _ }) fun n ↦ by
    ext x
    have h := mk'_cancel_right f x (∏ k ∈ range n, a k) (a n)
    simpa [ModuleCat.hom_comp, prod_range_succ, Submonoid.smul_def] using h

/-- The map from the `n`-th stage sends `x` to `x` divided by the product of the first `n`
scalars. -/
theorem sequentialCocone_ι_app (n : ℕ) (x : M) :
    (sequentialCocone f a).ι.app n x = mk' f x (∏ k ∈ range n, a k) := (rfl)

/-- The localization cocone is colimiting when every denominator divides a finite product of
terms starting at each index. Divisibility is in the coefficient ring. -/
noncomputable def sequentialCoconeIsColimit
    (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R)) :
    IsColimit (sequentialCocone f a) := by
  refine TauCeti.ModuleCat.isColimitOfJointlySurjectiveOfMapEqZero _ ?_ ?_
  · intro y
    obtain ⟨⟨x, s⟩, hs : mk' f x s = y⟩ := mk'_surjective S f y
    obtain ⟨n, -, r, hr⟩ := h 0 s
    rw [Nat.Ico_zero_eq_range, ← Submonoid.coe_finsetProd] at hr
    refine ⟨n, r • x, ?_⟩
    have hsy : f x = (s : R) • y := mk'_eq_iff.mp hs
    rw [sequentialCocone_ι_app, mk'_eq_iff, Submonoid.smul_def, map_smul, hsy, ← mul_smul,
      mul_comm r (s : R), ← hr]
  · intro i x hx
    rw [sequentialCocone_ι_app, mk'_eq_zero'] at hx
    obtain ⟨s, hs⟩ := hx
    obtain ⟨j, hij, r, hr⟩ := h i s
    refine ⟨j, hij, ?_⟩
    rw [ModuleCat.smulSequence_map_apply, hr, mul_smul, smul_comm (s : R),
      ← Submonoid.smul_def, hs, smul_zero]

end IsLocalizedModule
