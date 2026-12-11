/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Function.BijectiveUpTo
import TauCeti.Algebra.Exact.LongSequence
import TauCeti.Algebra.Homology.Ext.Basic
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
conditions on `X₃`, derived from `TauCeti.LongExactSeq.IsHom.four_lemma`. -/
theorem bijectiveUpTo_extBaseChange_X₃_of_shortExact {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) {r : ℕ}
    (h₂ : TauCeti.BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₂ Φ n : _ → _)) (r + 1))
    (h₁ : TauCeti.BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₁ Φ n : _ → _)) r) :
    TauCeti.BijectiveUpTo (fun n ↦ (extBaseChange.{t} M S.X₃ Φ n : _ → _)) (r + 1) := by
  have := hS.epi_g
  let ρ := moduleScalarAction Φ
  let σ := moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))
  let L : TauCeti.LongExactSeq :=
    { A := fun n ↦ M ⊗[R] ExtWithAction.{t} ρ S.X₃ n
      B := fun n ↦ M ⊗[R] ExtWithAction.{t} ρ S.X₂ n
      C := fun n ↦ M ⊗[R] ExtWithAction.{t} ρ S.X₁ n
      f := fun n ↦ (ExtWithAction.precompLinearMap ρ (Ext.mk₀ S.g) (zero_add n)).lTensor M
      g := fun n ↦ (ExtWithAction.precompLinearMap ρ (Ext.mk₀ S.f) (zero_add n)).lTensor M
      δ := fun n ↦ (ExtWithAction.precompLinearMap ρ hS.extClass (add_comm 1 n)).lTensor M
      exact_f_g := fun n ↦ Module.Flat.lTensor_exact M
        (ExtWithAction.exact_precompLinearMap_mk₀_g_f ρ hS n)
      exact_g_delta := fun n ↦ Module.Flat.lTensor_exact M
        (ExtWithAction.exact_precompLinearMap_mk₀_f_extClass ρ hS n)
      exact_delta_f := fun n ↦ Module.Flat.lTensor_exact M
        (ExtWithAction.exact_precompLinearMap_extClass_mk₀_g ρ hS n)
      injective_f := Module.Flat.lTensor_preserves_injective_linearMap _
        (fun x y h ↦ (ExtWithAction.toExt ρ).injective (Ext.precomp_mk₀_injective_of_epi _ S.g
          (by simpa [ExtWithAction.toExt_precompLinearMap]
            using congrArg (ExtWithAction.toExt ρ) h))) }
  let L' : TauCeti.LongExactSeq :=
    { A := fun n ↦ ExtWithAction.{t} σ S.X₃ n
      B := fun n ↦ ExtWithAction.{t} σ S.X₂ n
      C := fun n ↦ ExtWithAction.{t} σ S.X₁ n
      f := fun n ↦ ExtWithAction.precompLinearMap σ (Ext.mk₀ S.g) (zero_add n)
      g := fun n ↦ ExtWithAction.precompLinearMap σ (Ext.mk₀ S.f) (zero_add n)
      δ := fun n ↦ ExtWithAction.precompLinearMap σ hS.extClass (add_comm 1 n)
      exact_f_g := fun n ↦ ExtWithAction.exact_precompLinearMap_mk₀_g_f σ hS n
      exact_g_delta := fun n ↦ ExtWithAction.exact_precompLinearMap_mk₀_f_extClass σ hS n
      exact_delta_f := fun n ↦ ExtWithAction.exact_precompLinearMap_extClass_mk₀_g σ hS n
      injective_f := fun x y h ↦ (ExtWithAction.toExt σ).injective
        (Ext.precomp_mk₀_injective_of_epi _ S.g
        (by simpa [ExtWithAction.toExt_precompLinearMap]
          using congrArg (ExtWithAction.toExt σ) h)) }
  have hhom : TauCeti.LongExactSeq.IsHom L L'
      (fun n ↦ (extBaseChange.{t} M S.X₃ Φ n).toAddMonoidHom)
      (fun n ↦ (extBaseChange.{t} M S.X₂ Φ n).toAddMonoidHom)
      (fun n ↦ (extBaseChange.{t} M S.X₁ Φ n).toAddMonoidHom) :=
    { comm_f_apply := fun n x ↦ LinearMap.congr_fun
        (extBaseChange_comp_lTensor_precompLinearMap.{t} M (Ext.mk₀ S.g) (zero_add n)) x
      comm_g_apply := fun n x ↦ LinearMap.congr_fun
        (extBaseChange_comp_lTensor_precompLinearMap.{t} M (Ext.mk₀ S.f) (zero_add n)) x
      comm_delta_apply := fun n x ↦ LinearMap.congr_fun
        (extBaseChange_comp_lTensor_precompLinearMap.{t} M hS.extClass (add_comm 1 n)) x }
  exact hhom.four_lemma (r := r + 1) h₂ h₁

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

end CategoryTheory.Functor
