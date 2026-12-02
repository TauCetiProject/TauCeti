/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.FiniteLength
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Injective
import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.ShortExact
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Matlis duality and the vanishing of `Ext`

Let `R` be a commutative Artinian ring, `E` an injective `R`-module such that `Hom_R(R ⧸ 𝔪, E)`
has length one for every maximal ideal `𝔪`, and `A` an `R`-algebra that is finitely generated as
an `R`-module. For `A`-modules `X` and `Y` of finite length over `R`, the Matlis duals satisfy
`Extⁿ_{Aᵐᵒᵖ}(D Y, D X) = 0` exactly when `Extⁿ_A(X, Y) = 0`
(`ModuleCat.subsingleton_ext_matlisDualObj_iff`), and likewise for right modules
(`ModuleCat.subsingleton_ext_matlisDualOpObj_iff`).

The proof is by dimension shifting, not by comparing resolutions. For right modules, choose
`0 → K → P → X → 0` with `P` finitely generated free. Its dual `0 → D X → D P → D K → 0` is short
exact with `D P` injective. In degree zero the claim is that `D` is bijective on morphisms. In
degree one, `Ext¹(X, Y) = 0` says that every map `K → Y` extends to `P`, and `Ext¹(D Y, D X) = 0`
says that every map `D Y → D K` lifts to `D P`; dualizing matches the two conditions. In higher
degrees, `Extⁿ⁺²(X, Y) ≅ Extⁿ⁺¹(K, Y)` and `Extⁿ⁺²(D Y, D X) ≅ Extⁿ⁺¹(D Y, D K)`, and induction
applies to `K`. The statement for left modules follows by biduality.
-/

public section

open CategoryTheory CategoryTheory.Abelian TauCeti
open scoped ModuleCat.Algebra

universe u v w

section Criteria

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- `Ext¹(S.X₃, Y)` vanishes exactly when every map `S.X₁ → Y` extends along `S.f`, for `S` short
exact with projective middle term. -/
private theorem subsingleton_ext_one_iff_forall_exists_f_comp {S : ShortComplex C}
    (hS : S.ShortExact) [Projective S.X₂] (Y : C) :
    Subsingleton (Ext.{w} S.X₃ Y 1) ↔ ∀ g : S.X₁ ⟶ Y, ∃ h : S.X₂ ⟶ Y, S.f ≫ h = g := by
  have hcomm : (Ext.mk₀ S.f).precomp Y (add_zero 0) ∘ Ext.mk₀ = Ext.mk₀ ∘ (S.f ≫ ·) :=
    funext fun g ↦ Ext.mk₀_comp_mk₀ S.f g
  rw [Ext.one_subsingleton_iff_of_projective _ S hS ‹_›,
    ← Function.Surjective.of_comp_iff _ (Ext.mk₀_bijective _ _).surjective, hcomm,
    Function.Surjective.of_comp_iff' (Ext.mk₀_bijective _ _)]
  rfl

/-- `Ext¹(Z, S.X₁)` vanishes exactly when every map `Z → S.X₃` lifts along `S.g`, for `S` short
exact with injective middle term. -/
private theorem subsingleton_ext_one_iff_forall_exists_comp_g {S : ShortComplex C}
    (hS : S.ShortExact) [Injective S.X₂] (Z : C) :
    Subsingleton (Ext.{w} Z S.X₁ 1) ↔ ∀ g : Z ⟶ S.X₃, ∃ h : Z ⟶ S.X₂, h ≫ S.g = g := by
  refine ⟨fun hZ g ↦ ?_, fun hZ ↦ subsingleton_of_forall_eq 0 fun y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ Z hS (Ext.mk₀ g) (zero_add 1)
      (hZ.elim _ _)
    rw [← Ext.mk₀_homEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
    exact ⟨_, (Ext.mk₀_bijective _ _).1 hx⟩
  · obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ Z hS y (Ext.eq_zero_of_injective _)
      (zero_add 1)
    obtain ⟨h, hh⟩ := hZ (Ext.homEquiv₀ x)
    rw [← Ext.mk₀_homEquiv₀_apply x, ← hh, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero]

/-- Dimension shifting in the second variable: `Extⁿ⁺²(Z, S.X₁) ≅ Extⁿ⁺¹(Z, S.X₃)` for `S` short
exact with injective middle term. -/
private theorem subsingleton_ext_X₁_iff_of_injective {S : ShortComplex C} (hS : S.ShortExact)
    [Injective S.X₂] (Z : C) (n : ℕ) :
    Subsingleton (Ext.{w} Z S.X₁ (n + 2)) ↔ Subsingleton (Ext.{w} Z S.X₃ (n + 1)) :=
  (Equiv.ofBijective _ (hS.extClass_postcomp_bijective Z rfl
    (Ext.subsingleton_of_injective _ _ _)
    (Ext.subsingleton_of_injective _ _ _))).subsingleton_congr.symm

/-- Dimension shifting in the first variable: `Extⁿ⁺²(S.X₃, Y) ≅ Extⁿ⁺¹(S.X₁, Y)` for `S` short
exact with projective middle term. -/
private theorem subsingleton_ext_X₃_iff_of_projective {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Subsingleton (Ext.{w} S.X₃ Y (n + 2)) ↔ Subsingleton (Ext.{w} S.X₁ Y (n + 1)) :=
  (Equiv.ofBijective _ (precomp_extClass_bijective hS Y n)).subsingleton_congr.symm

end Criteria

namespace ModuleCat

attribute [local instance] moduleOfAlgebra isScalarTower_moduleOfAlgebra

variable {R : Type u} [CommRing R] {E : Type u} [AddCommGroup E] [Module R E]
  [Module.Injective R E] {A : Type u} [Ring A] [Algebra R A]
  (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1)

include hE in
/-- Degree one: `Ext¹(D Y, D X)` vanishes exactly when `Ext¹(X, Y)` does. -/
private theorem subsingleton_ext_one_matlisDualOpObj_iff {S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ)}
    (hS : S.ShortExact) [Projective S.X₂] [Injective (matlisDualOpObj R E S.X₂)]
    {Y : ModuleCat.{u} Aᵐᵒᵖ} (hY : IsFiniteLength R Y) :
    Subsingleton (Ext (matlisDualOpObj R E Y) (matlisDualOpObj R E S.X₃) 1) ↔
      Subsingleton (Ext S.X₃ Y 1) := by
  have hT := hS.matlisDualOp R E
  have : Injective (S.op.map (matlisDualOp R E)).X₂ := ‹Injective (matlisDualOpObj R E S.X₂)›
  have h₁ := bijective_matlisDualOpMap hE hY (N := S.X₁)
  have h₂ := bijective_matlisDualOpMap hE hY (N := S.X₂)
  refine (subsingleton_ext_one_iff_forall_exists_comp_g hT (matlisDualOpObj R E Y)).trans
    (Iff.trans ⟨fun H g ↦ ?_, fun H g' ↦ ?_⟩
      (subsingleton_ext_one_iff_forall_exists_f_comp hS Y).symm)
  · obtain ⟨h', hh'⟩ := H (matlisDualOpMap R E g)
    obtain ⟨h, rfl⟩ := h₂.2 h'
    change matlisDualOpMap R E h ≫ matlisDualOpMap R E S.f = _ at hh'
    exact ⟨h, h₁.1 (by simpa [matlisDualOpMap_comp] using hh')⟩
  · obtain ⟨g, rfl⟩ := h₁.2 g'
    obtain ⟨h, rfl⟩ := H g
    exact ⟨matlisDualOpMap R E h, (matlisDualOpMap_comp R E S.f h).symm⟩

variable [IsArtinianRing R] [Module.Finite R A]

/-- A right module of finite length over `R` is the cokernel of an injective map from a module of
finitely generated module into a finitely generated free module. -/
private theorem exists_shortExact_of_isFiniteLength {X : ModuleCat.{u} Aᵐᵒᵖ}
    (hX : IsFiniteLength R X) :
    ∃ S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ), S.ShortExact ∧ S.X₃ = X ∧
      Module.Projective Aᵐᵒᵖ S.X₂ ∧ Module.Finite Aᵐᵒᵖ S.X₁ := by
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
  have : Module.Finite R X :=
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hX).1
    inferInstance
  have : Module.Finite Aᵐᵒᵖ X := Module.Finite.of_restrictScalars_finite R Aᵐᵒᵖ X
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' Aᵐᵒᵖ X
  let S : ShortComplex (ModuleCat.{u} Aᵐᵒᵖ) := ShortComplex.mk
    (ofHom (LinearMap.ker p).subtype) (ofHom p) (by ext; simp)
  refine ⟨S, { exact := ?_, mono_f := ?_, epi_g := ?_ }, rfl,
    inferInstanceAs (Module.Projective Aᵐᵒᵖ (Fin k → Aᵐᵒᵖ)),
    inferInstanceAs (Module.Finite Aᵐᵒᵖ (LinearMap.ker p))⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2
      (LinearMap.exact_subtype_ker_map p)
  · exact (mono_iff_injective _).2 (Submodule.injective_subtype _)
  · exact (epi_iff_surjective _).2 hp

include hE in
/-- **Matlis duality preserves the vanishing of `Ext`** between right modules: for right
`A`-modules `X` and `Y` of finite length over `R`, `Extⁿ_A(D Y, D X) = 0` exactly when
`Extⁿ_{Aᵐᵒᵖ}(X, Y) = 0`. -/
theorem subsingleton_ext_matlisDualOpObj_iff {X Y : ModuleCat.{u} Aᵐᵒᵖ} (hX : IsFiniteLength R X)
    (hY : IsFiniteLength R Y) (n : ℕ) :
    Subsingleton (Ext (matlisDualOpObj R E Y) (matlisDualOpObj R E X) n) ↔
      Subsingleton (Ext X Y n) := by
  cases n with
  | zero =>
    rw [Ext.homEquiv₀.subsingleton_congr, Ext.homEquiv₀.subsingleton_congr]
    exact (Equiv.ofBijective _ (bijective_matlisDualOpMap hE hY)).subsingleton_congr.symm
  | succ n =>
  induction n generalizing X with
  | zero =>
    obtain ⟨S, hS, rfl, hP, -⟩ := exists_shortExact_of_isFiniteLength hX
    have : Projective S.X₂ := (IsProjective.iff_projective _).1 hP
    have : Injective (matlisDualOpObj R E S.X₂) := injective_matlisDualOpObj_of_projective R E _
    exact subsingleton_ext_one_matlisDualOpObj_iff hE hS hY
  | succ n ih =>
    obtain ⟨S, hS, rfl, hP, hX₁⟩ := exists_shortExact_of_isFiniteLength hX
    have : Projective S.X₂ := (IsProjective.iff_projective _).1 hP
    have : Injective (matlisDualOpObj R E S.X₂) := injective_matlisDualOpObj_of_projective R E _
    have hT := hS.matlisDualOp R E
    have : Injective (S.op.map (matlisDualOp R E)).X₂ := ‹Injective (matlisDualOpObj R E S.X₂)›
    exact (subsingleton_ext_X₁_iff_of_injective hT _ n).trans
      ((ih (isFiniteLength_of_finite_trans R Aᵐᵒᵖ S.X₁)).trans
        (subsingleton_ext_X₃_iff_of_projective hS Y n).symm)

include hE in
/-- **Matlis duality preserves the vanishing of `Ext`**: for left `A`-modules `X` and `Y` of
finite length over `R`, `Extⁿ_{Aᵐᵒᵖ}(D Y, D X) = 0` exactly when `Extⁿ_A(X, Y) = 0`. -/
theorem subsingleton_ext_matlisDualObj_iff {X Y : ModuleCat.{u} A} (hX : IsFiniteLength R X)
    (hY : IsFiniteLength R Y) (n : ℕ) :
    Subsingleton (Ext (matlisDualObj R E Y) (matlisDualObj R E X) n) ↔
      Subsingleton (Ext X Y n) := by
  rw [← subsingleton_ext_matlisDualOpObj_iff hE (isFiniteLength_matlisDualObj hE hY)
    (isFiniteLength_matlisDualObj hE hX)]
  exact (extAddEquivOfIso (matlisDualEvalIso hE X hX) (matlisDualEvalIso hE Y hY)
    n).toEquiv.subsingleton_congr.symm

end ModuleCat
