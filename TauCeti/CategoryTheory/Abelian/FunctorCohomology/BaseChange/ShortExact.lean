/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
import Mathlib.Algebra.FiveLemma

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
  `HasFlatBaseChange.of_shortExact_left`, `HasFlatBaseChange.iff_of_shortExact`), via the five
  lemma on the contravariant long exact sequences of `Ext`-groups.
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
  have hsub (Ψ : C ⥤ ModuleCat.{w} R) :
      Subsingleton (ExtWithAction (moduleScalarAction Ψ) N n) := by
    have hzero : (Ext.mk₀ (𝟙 N) : Ext N N 0) = 0 := by rw [hN.eq_zero_of_src (𝟙 N), Ext.mk₀_zero]
    refine ⟨fun x y ↦ (ExtWithAction.toExt _).injective ?_⟩
    have h0 (z : ExtWithAction (moduleScalarAction Ψ) N n) : ExtWithAction.toExt _ z = 0 := by
      rw [← Ext.mk₀_id_comp (ExtWithAction.toExt _ z), hzero, Ext.zero_comp]
    rw [h0 x, h0 y]
  have := hsub Φ
  have := hsub (Φ ⋙ tensorLeft (ModuleCat.of R M))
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

open ExtWithAction Module.Flat

variable {R : Type w} [CommRing R] (M : Type w) [AddCommGroup M] [Module R M] [Module.Flat R M]
  (Φ : C ⥤ ModuleCat.{w} R)

/-- Two-out-of-three (right term) for `extBaseChange` on a short exact sequence `S`. -/
theorem bijective_extBaseChange_of_shortExact_right {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₁ Φ n))
    (h₂ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₂ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₃ Φ n) := by
  have := hS.epi_g
  let ρ := moduleScalarAction Φ
  let σ := moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))
  have hc {P P' : C ⥤ AddCommGrpCat.{w}} {m k k' : ℕ} (α : Ext P P' m) (h : m + k = k') :=
    (extBaseChange_comp_lTensor_precompLinearMap.{t} M (Φ := Φ) α h).symm
  cases n with
  | zero =>
    have hinj (Ψ : C ⥤ ModuleCat.{w} R) :
        Function.Injective (precompLinearMap (moduleScalarAction Ψ) (Ext.mk₀ S.g) (zero_add 0)) :=
      fun _ _ hxy ↦ (toExt _).injective <| Ext.precomp_mk₀_injective_of_epi (Ψ ⋙ forget₂ _ _) S.g
        (by simpa [Ext.precomp] using congrArg (toExt _) hxy)
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
      (hc₁ := hc (Ext.mk₀ S.g) (zero_add 0)) (hc₂ := hc (Ext.mk₀ S.f) (zero_add 0))
      (hf₁ := lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS 0))
      (hg₁ := exact_precompLinearMap_mk₀_g_f σ hS 0) (hi₂ := h₂ 0) (hi₃ := (h₁ 0).injective)
      (hf₀ := lTensor_preserves_injective_linearMap _ (hinj Φ)) (hg₀ := hinj _)
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (hc₁ := hc (Ext.mk₀ S.f) (zero_add n)) (hc₂ := hc hS.extClass (add_comm 1 n))
      (hc₃ := hc (Ext.mk₀ S.g) (zero_add (n + 1))) (hc₄ := hc (Ext.mk₀ S.f) (zero_add (n + 1)))
      (hf₁ := lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS n))
      (hf₂ := lTensor_exact M (exact_precompLinearMap_extClass_mk₀_g ρ hS n))
      (hf₃ := lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS (n + 1)))
      (hg₁ := exact_precompLinearMap_mk₀_f_extClass σ hS n)
      (hg₂ := exact_precompLinearMap_extClass_mk₀_g σ hS n)
      (hg₃ := exact_precompLinearMap_mk₀_g_f σ hS (n + 1))
      (hi₁ := (h₂ n).surjective) (hi₂ := h₁ n) (hi₄ := h₂ (n + 1)) (hi₅ := (h₁ (n + 1)).injective)

/-- Two-out-of-three (middle term) for `extBaseChange` on a short exact sequence `S`. -/
theorem bijective_extBaseChange_of_shortExact_mid {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₁ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₁ Φ n))
    (h₃ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₃ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₂ Φ n) := by
  have := hS.epi_g
  let ρ := moduleScalarAction Φ
  let σ := moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))
  have hc {P P' : C ⥤ AddCommGrpCat.{w}} {m k k' : ℕ} (α : Ext P P' m) (h : m + k = k') :=
    (extBaseChange_comp_lTensor_precompLinearMap.{t} M (Φ := Φ) α h).symm
  cases n with
  | zero =>
    have hinj (Ψ : C ⥤ ModuleCat.{w} R) :
        Function.Injective (precompLinearMap (moduleScalarAction Ψ) (Ext.mk₀ S.g) (zero_add 0)) :=
      fun _ _ hxy ↦ (toExt _).injective <| Ext.precomp_mk₀_injective_of_epi (Ψ ⋙ forget₂ _ _) S.g
        (by simpa [Ext.precomp] using congrArg (toExt _) hxy)
    have hf₀ := lTensor_preserves_injective_linearMap (M := M) _ (hinj Φ)
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (f₁ := (0 : Unit →ₗ[R] _)) (g₁ := (0 : Unit →ₗ[R] _)) (i₁ := LinearMap.id)
      (hc₁ := by ext; simp) (hc₂ := hc (Ext.mk₀ S.g) (zero_add 0))
      (hc₃ := hc (Ext.mk₀ S.f) (zero_add 0)) (hc₄ := hc hS.extClass (add_comm 1 0))
      (hf₁ := fun x ↦ ⟨fun hx ↦ ⟨(), (hf₀ (by simpa using hx)).symm⟩, by rintro ⟨_, rfl⟩; simp⟩)
      (hf₂ := lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS 0))
      (hf₃ := lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS 0))
      (hg₁ := fun x ↦ ⟨fun hx ↦ ⟨(), (hinj _ (by simpa using hx)).symm⟩, by rintro ⟨_, rfl⟩; simp⟩)
      (hg₂ := exact_precompLinearMap_mk₀_g_f σ hS 0)
      (hg₃ := exact_precompLinearMap_mk₀_f_extClass σ hS 0)
      (hi₁ := Function.surjective_id) (hi₂ := h₃ 0) (hi₄ := h₁ 0) (hi₅ := (h₃ 1).injective)
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (hc₁ := hc hS.extClass (add_comm 1 n)) (hc₂ := hc (Ext.mk₀ S.g) (zero_add (n + 1)))
      (hc₃ := hc (Ext.mk₀ S.f) (zero_add (n + 1))) (hc₄ := hc hS.extClass (add_comm 1 (n + 1)))
      (hf₁ := lTensor_exact M (exact_precompLinearMap_extClass_mk₀_g ρ hS n))
      (hf₂ := lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS (n + 1)))
      (hf₃ := lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS (n + 1)))
      (hg₁ := exact_precompLinearMap_extClass_mk₀_g σ hS n)
      (hg₂ := exact_precompLinearMap_mk₀_g_f σ hS (n + 1))
      (hg₃ := exact_precompLinearMap_mk₀_f_extClass σ hS (n + 1))
      (hi₁ := (h₁ n).surjective) (hi₂ := h₃ (n + 1)) (hi₄ := h₁ (n + 1))
      (hi₅ := (h₃ (n + 2)).injective)

/-- Two-out-of-three (left term) for `extBaseChange` on a short exact sequence `S`. -/
theorem bijective_extBaseChange_of_shortExact_left {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (h₂ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₂ Φ n))
    (h₃ : ∀ n, Function.Bijective (extBaseChange.{t} M S.X₃ Φ n)) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M S.X₁ Φ n) := by
  let ρ := moduleScalarAction Φ
  let σ := moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of R M))
  have hc {P P' : C ⥤ AddCommGrpCat.{w}} {m k k' : ℕ} (α : Ext P P' m) (h : m + k = k') :=
    (extBaseChange_comp_lTensor_precompLinearMap.{t} M (Φ := Φ) α h).symm
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (hc₁ := hc (Ext.mk₀ S.g) (zero_add n)) (hc₂ := hc (Ext.mk₀ S.f) (zero_add n))
    (hc₃ := hc hS.extClass (add_comm 1 n)) (hc₄ := hc (Ext.mk₀ S.g) (zero_add (n + 1)))
    (hf₁ := lTensor_exact M (exact_precompLinearMap_mk₀_g_f ρ hS n))
    (hf₂ := lTensor_exact M (exact_precompLinearMap_mk₀_f_extClass ρ hS n))
    (hf₃ := lTensor_exact M (exact_precompLinearMap_extClass_mk₀_g ρ hS n))
    (hg₁ := exact_precompLinearMap_mk₀_g_f σ hS n)
    (hg₂ := exact_precompLinearMap_mk₀_f_extClass σ hS n)
    (hg₃ := exact_precompLinearMap_extClass_mk₀_g σ hS n)
    (hi₁ := (h₃ n).surjective) (hi₂ := h₂ n) (hi₄ := h₃ (n + 1)) (hi₅ := (h₂ (n + 1)).injective)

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

/-- In a short exact sequence `S` where `S.X₁` has flat base change, `S.X₂` and `S.X₃`
simultaneously have flat base change. -/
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
    ({ r := biprod.fst, s := biprod.inr, f_r := by simp, s_g := by simp, id := by simp } :
      ShortComplex.Splitting (ShortComplex.mk biprod.inl biprod.snd (by simp))).shortExact h₁ h₂

end CategoryTheory.Functor
