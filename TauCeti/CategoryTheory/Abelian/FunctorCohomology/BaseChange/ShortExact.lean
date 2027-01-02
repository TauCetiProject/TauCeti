/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Function.BijectiveUpTo
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-!
# Closure of flat base change under short exact sequences

In functor cohomology (TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange), a functor
N : C ⥤ AddCommGrpCat has flat base change (CategoryTheory.Functor.HasFlatBaseChange) when
extBaseChange M N Φ n : M ⊗[R] Extⁿ(N, Φ) →ₗ[R] Extⁿ(N, M ⊗[R] Φ) is bijective in every degree
for every commutative ring R, flat R-module M, and Φ : C ⥤ ModuleCat R.

This file proves the closed-class permanence properties needed for dévissage and Čech descent:

* Zero functors (bijective_extBaseChange_of_isZero).
* Two-out-of-three on short exact sequences (bijective_extBaseChange_X₃_of_shortExact,
  bijective_extBaseChange_X₂_of_shortExact, bijective_extBaseChange_X₁_of_shortExact,
  HasFlatBaseChange.X₃_of_shortExact, HasFlatBaseChange.X₂_of_shortExact,
  HasFlatBaseChange.X₁_of_shortExact), derived from the general ExtWithAction five-lemma
  results in TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction.
* The CategoryTheory.ObjectProperty.IsClosedClass instance
  (isClosedClass_hasFlatBaseChange), from which `IsClosedUnderExtensions`, and hence
  `ObjectProperty.prop_biprod`, follows automatically.
* Finite coproducts (HasFlatBaseChange.of_isColimit_cofan).

## References

* Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean, commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC),
  grh/src/Lib/PadicComparison/Descent/TestCovers.lean
  (New.Variety.HasFlatBaseChange.isClosedClass).
-/

public section

open CategoryTheory Abelian Limits MonoidalCategory TensorProduct TauCeti.Abelian

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- For a zero functor N, extBaseChange is bijective in every degree for every R-module M
(no flatness of M is needed). -/
theorem bijective_extBaseChange_of_isZero {R : Type w} [CommRing R] {N : C ⥤ AddCommGrpCat.{w}}
    (hN : IsZero N) (M : Type w) [AddCommGroup M] [Module R M] (Φ : C ⥤ ModuleCat.{w} R) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M N Φ n) := by
  have := TauCeti.subsingleton_ext_of_isZero_left.{t} hN (Φ ⋙ forget₂ _ _) n
  have : Subsingleton (ExtWithAction (moduleScalarAction Φ) N n) :=
    (ExtWithAction.toExt (moduleScalarAction Φ)).toEquiv.subsingleton
  have := TauCeti.subsingleton_ext_of_isZero_left.{t} hN
    ((Φ ⋙ tensorLeft (ModuleCat.of R M)) ⋙ forget₂ _ _) n
  have : Subsingleton
      (ExtWithAction (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))) N n) :=
    (ExtWithAction.toExt
      (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))).toEquiv.subsingleton
  exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

section ShortExact

variable {R : Type w} [CommRing R] (M : Type w) [AddCommGroup M] [Module R M] [Module.Flat R M]
  (Φ : C ⥤ ModuleCat.{w} R)

/-- Two-out-of-three (right term) for extBaseChange on a short exact sequence S. -/
theorem bijective_extBaseChange_X₃_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₁ Φ n))
    (h₂ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₂ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₃ Φ n) :=
  ExtWithAction.bijective_X₃_of_shortExact M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₁ h₂ n

/-- Two-out-of-three (middle term) for extBaseChange on a short exact sequence S. -/
theorem bijective_extBaseChange_X₂_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₁ Φ n))
    (h₃ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₃ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₂ Φ n) :=
  ExtWithAction.bijective_X₂_of_shortExact M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₁ h₃ n

/-- Two-out-of-three (left term) for extBaseChange on a short exact sequence S. -/
theorem bijective_extBaseChange_X₁_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₂ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₂ Φ n))
    (h₃ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₃ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₁ Φ n) :=
  ExtWithAction.bijective_X₁_of_shortExact M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₂ h₃ n

/-- Stepwise four-lemma for `extBaseChange` on a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in
`C ⥤ AddCommGrpCat`: `r + 1` conditions of `BijectiveUpTo` on `X₂` and `r` on `X₁` yield `r + 1`
conditions on `X₃`, derived from `ExtWithAction.bijectiveUpTo_X₃_of_shortExact`. -/
theorem bijectiveUpTo_extBaseChange_X₃_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) {r : ℕ}
    (h₂ : TauCeti.BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₂ Φ n : _ → _)) (r + 1))
    (h₁ : TauCeti.BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₁ Φ n : _ → _)) r) :
    TauCeti.BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₃ Φ n : _ → _)) (r + 1) :=
  ExtWithAction.bijectiveUpTo_X₃_of_shortExact M (moduleScalarAction Φ)
    (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M)))
    (fun P k ↦ (extBaseChange.{t} M P Φ k).toAddMonoidHom)
    (fun α h ↦ congrArg LinearMap.toAddMonoidHom
      (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h)) hS h₂ h₁

end ShortExact

/-- In a short exact sequence S, if S.X₁ and S.X₂ have flat base change, so does S.X₃. -/
theorem HasFlatBaseChange.X₃_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : HasFlatBaseChange.{t} S.X₁) (h₂ : HasFlatBaseChange.{t} S.X₂) :
    HasFlatBaseChange.{t} S.X₃ :=
  (hasFlatBaseChange_iff.{t} S.X₃).mpr fun R _ M _ _ _ Φ n ↦
    bijective_extBaseChange_X₃_of_shortExact.{t} M Φ hS
      (h₁.bijective R M Φ) (h₂.bijective R M Φ) n

/-- In a short exact sequence S, if S.X₁ and S.X₃ have flat base change, so does S.X₂. -/
theorem HasFlatBaseChange.X₂_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : HasFlatBaseChange.{t} S.X₁) (h₃ : HasFlatBaseChange.{t} S.X₃) :
    HasFlatBaseChange.{t} S.X₂ :=
  (hasFlatBaseChange_iff.{t} S.X₂).mpr fun R _ M _ _ _ Φ n ↦
    bijective_extBaseChange_X₂_of_shortExact.{t} M Φ hS
      (h₁.bijective R M Φ) (h₃.bijective R M Φ) n

/-- In a short exact sequence S, if S.X₂ and S.X₃ have flat base change, so does S.X₁. -/
theorem HasFlatBaseChange.X₁_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₂ : HasFlatBaseChange.{t} S.X₂) (h₃ : HasFlatBaseChange.{t} S.X₃) :
    HasFlatBaseChange.{t} S.X₁ :=
  (hasFlatBaseChange_iff.{t} S.X₁).mpr fun R _ M _ _ _ Φ n ↦
    bijective_extBaseChange_X₁_of_shortExact.{t} M Φ hS
      (h₂.bijective R M Φ) (h₃.bijective R M Φ) n

/-- Functors with flat base change form a closed class in C ⥤ AddCommGrpCat. -/
instance isClosedClass_hasFlatBaseChange :
    ObjectProperty.IsClosedClass fun N : C ⥤ AddCommGrpCat.{w} ↦ HasFlatBaseChange.{t} N where
  prop_of_isZero hN :=
    (hasFlatBaseChange_iff.{t} _).mpr fun _ _ M _ _ _ Φ n ↦
      bijective_extBaseChange_of_isZero.{t} hN M Φ n
  prop_X₂_iff_prop_X₃ hS h₁ :=
    ⟨HasFlatBaseChange.X₃_of_shortExact.{t} hS h₁,
      HasFlatBaseChange.X₂_of_shortExact.{t} hS h₁⟩

/-- A finite coproduct of functors with flat base change has flat base change. -/
theorem HasFlatBaseChange.of_isColimit_cofan {J : Type*} [Finite J]
    {N : J → C ⥤ AddCommGrpCat.{w}} {c : Cofan N} (hc : IsColimit c)
    (h : ∀ j, HasFlatBaseChange.{t} (N j)) : HasFlatBaseChange.{t} c.pt :=
  have : HasFiniteBiproducts (C ⥤ AddCommGrpCat.{w}) := .of_hasFiniteProducts
  have := ObjectProperty.isClosedUnderFiniteCoproducts_of_isClosedUnderExtensions
    (fun N : C ⥤ AddCommGrpCat.{w} ↦ HasFlatBaseChange.{t} N)
  ObjectProperty.prop_of_isColimit_cofan (P := fun N ↦ HasFlatBaseChange.{t} N) hc h

end CategoryTheory.Functor
