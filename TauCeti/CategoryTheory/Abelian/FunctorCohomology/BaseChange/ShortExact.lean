/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange

/-!
# Closure of flat base change under short exact sequences and biproducts

In functor cohomology (`TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange`), a functor
`N : C ⥤ AddCommGrpCat` has flat base change (`CategoryTheory.Functor.HasFlatBaseChange`) when
`extBaseChange M N Φ n : M ⊗[R] Extⁿ(N, Φ) →ₗ[R] Extⁿ(N, M ⊗[R] Φ)` is bijective in every degree
for every commutative ring `R`, flat `R`-module `M`, and `Φ : C ⥤ ModuleCat R`.

This file proves the closed-class permanence properties needed for dévissage and Čech descent:

* Zero functors (`bijective_extBaseChange_of_isZero`, `HasFlatBaseChange.of_isZero`,
  `hasFlatBaseChange_zero`).
* Two-out-of-three on short exact sequences (`bijective_extBaseChange_of_shortExact_right`,
  `bijective_extBaseChange_of_shortExact_mid`, `bijective_extBaseChange_of_shortExact_left`,
  `HasFlatBaseChange.of_shortExact_right`, `HasFlatBaseChange.of_shortExact_mid`,
  `HasFlatBaseChange.of_shortExact_left`, `HasFlatBaseChange.iff_of_shortExact`), derived from the
  general `ExtWithAction` five-lemma results in
  `TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction`.
* Binary biproducts (`HasFlatBaseChange.biprod`).

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `grh/src/Lib/PadicComparison/Descent/TestCovers.lean`
  (`New.Variety.HasFlatBaseChange.isClosedClass`).
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory TensorProduct TauCeti.Abelian
open scoped ZeroObject

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- For a zero functor `N`, `extBaseChange` is bijective in every degree for every `R`-module `M`
(no flatness of `M` is needed). -/
theorem bijective_extBaseChange_of_isZero {R : Type w} [CommRing R] {N : C ⥤ AddCommGrpCat.{w}}
    (hN : IsZero N) (M : Type w) [AddCommGroup M] [Module R M] (Φ : C ⥤ ModuleCat.{w} R) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M N Φ n) := by
  have : Subsingleton (ExtWithAction (moduleScalarAction Φ) N n) :=
    TauCeti.subsingleton_ext_of_isZero_left.{t} hN _ n
  have : Subsingleton
      (ExtWithAction (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))) N n) :=
    TauCeti.subsingleton_ext_of_isZero_left.{t} hN _ n
  exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Any zero functor has flat base change. -/
theorem HasFlatBaseChange.of_isZero {N : C ⥤ AddCommGrpCat.{w}} (hN : IsZero N) :
    HasFlatBaseChange.{t} N :=
  (hasFlatBaseChange_iff.{t} N).mpr fun _ _ M _ _ _ Φ n ↦
    bijective_extBaseChange_of_isZero.{t} hN M Φ n

/-- The zero functor `0 : C ⥤ AddCommGrpCat` has flat base change. -/
theorem hasFlatBaseChange_zero : HasFlatBaseChange.{t} (0 : C ⥤ AddCommGrpCat.{w}) :=
  HasFlatBaseChange.of_isZero.{t} (isZero_zero _)

section ShortExact

variable {R : Type w} [CommRing R] (M : Type w) [AddCommGroup M] [Module R M] [Module.Flat R M]
  (Φ : C ⥤ ModuleCat.{w} R)

/-- Two-out-of-three (right term) for `extBaseChange` on a short exact sequence `S`. -/
theorem bijective_extBaseChange_of_shortExact_right {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₁ Φ n))
    (h₂ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₂ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₃ Φ n) :=
  ExtWithAction.bijective_of_shortExact_right M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₁ h₂ n

/-- Two-out-of-three (middle term) for `extBaseChange` on a short exact sequence `S`. -/
theorem bijective_extBaseChange_of_shortExact_mid {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₁ Φ n))
    (h₃ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₃ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₂ Φ n) :=
  ExtWithAction.bijective_of_shortExact_mid M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₁ h₃ n

/-- Two-out-of-three (left term) for `extBaseChange` on a short exact sequence `S`. -/
theorem bijective_extBaseChange_of_shortExact_left {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₂ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₂ Φ n))
    (h₃ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₃ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₁ Φ n) :=
  ExtWithAction.bijective_of_shortExact_left M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₂ h₃ n

end ShortExact

/-- In a short exact sequence `S`, if `S.X₁` and `S.X₂` have flat base change, so does `S.X₃`. -/
theorem HasFlatBaseChange.of_shortExact_right {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : HasFlatBaseChange.{t} S.X₁) (h₂ : HasFlatBaseChange.{t} S.X₂) :
    HasFlatBaseChange.{t} S.X₃ :=
  (hasFlatBaseChange_iff.{t} S.X₃).mpr fun R _ M _ _ _ Φ n ↦
    bijective_extBaseChange_of_shortExact_right.{t} M Φ hS
      (h₁.bijective R M Φ) (h₂.bijective R M Φ) n

/-- In a short exact sequence `S`, if `S.X₁` and `S.X₃` have flat base change, so does `S.X₂`. -/
theorem HasFlatBaseChange.of_shortExact_mid {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : HasFlatBaseChange.{t} S.X₁) (h₃ : HasFlatBaseChange.{t} S.X₃) :
    HasFlatBaseChange.{t} S.X₂ :=
  (hasFlatBaseChange_iff.{t} S.X₂).mpr fun R _ M _ _ _ Φ n ↦
    bijective_extBaseChange_of_shortExact_mid.{t} M Φ hS
      (h₁.bijective R M Φ) (h₃.bijective R M Φ) n

/-- In a short exact sequence `S`, if `S.X₂` and `S.X₃` have flat base change, so does `S.X₁`. -/
theorem HasFlatBaseChange.of_shortExact_left {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₂ : HasFlatBaseChange.{t} S.X₂) (h₃ : HasFlatBaseChange.{t} S.X₃) :
    HasFlatBaseChange.{t} S.X₁ :=
  (hasFlatBaseChange_iff.{t} S.X₁).mpr fun R _ M _ _ _ Φ n ↦
    bijective_extBaseChange_of_shortExact_left.{t} M Φ hS
      (h₂.bijective R M Φ) (h₃.bijective R M Φ) n

/-- In a short exact sequence `S` where `S.X₁` has flat base change, `S.X₂` has flat base change if
and only if `S.X₃` does. -/
theorem HasFlatBaseChange.iff_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : HasFlatBaseChange.{t} S.X₁) :
    HasFlatBaseChange.{t} S.X₂ ↔ HasFlatBaseChange.{t} S.X₃ :=
  ⟨HasFlatBaseChange.of_shortExact_right.{t} hS h₁,
    HasFlatBaseChange.of_shortExact_mid.{t} hS h₁⟩

/-- Flat base change is closed under binary biproducts. -/
theorem HasFlatBaseChange.biprod {N₁ N₂ : C ⥤ AddCommGrpCat.{w}}
    (h₁ : HasFlatBaseChange.{t} N₁) (h₂ : HasFlatBaseChange.{t} N₂) :
    HasFlatBaseChange.{t} (N₁ ⊞ N₂) :=
  HasFlatBaseChange.of_shortExact_mid.{t}
    (ShortComplex.Splitting.ofHasBinaryBiproduct N₁ N₂).shortExact h₁ h₂

end CategoryTheory.Functor
