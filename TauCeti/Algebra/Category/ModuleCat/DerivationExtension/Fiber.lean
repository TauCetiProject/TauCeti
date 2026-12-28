/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Derivation
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Character
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Linear

/-!
# Derivation extensions on the fiber of a parameter module

Let `Z` be the center of a topological algebra `A`, and `D` a continuous `Z`-linear family of
continuous derivations parametrized by a `Z`-module `Ω`. For a discrete module `M` with strict
central character `χ`, the operator `D ξ a` on `M` depends only on the class of `ξ` modulo the
closure of `(ker χ) • Ω` (see `CentralCharacter.Derivation`).

`DerivationExtension.fiberExtClass` descends the center-linear class map `extClassHom` to the
parameter fiber. Its naturality in `M` is the fiber analogue of
`DerivationExtension.outerExtClass_naturality` in `DerivationExtension.Outer`. The classes live
in the category of all discrete modules: the extension need not have strict character `χ`.
No topology on `Ext` is used.

The infinitesimal motion of `χ` along a derivation `δ` is the map `χ ∘ δ` on `Z`. The self-extension
`E_δ(M)` keeps the strict character `χ` exactly when this map acts by zero on `M`
(`DerivationExtension.centralCharacterModules_derivationExtension_iff`), and this holds if the
class of `E_δ(M)` in `Ext¹(M, M)` vanishes
(`DerivationExtension.restrictCenter_smul_eq_zero_of_extClass_eq_zero`).

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, for the map from differentials to self-extensions.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

universe u w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
  [ContinuousConstSMul R A] {Ω : Type*} [TopologicalSpace Ω] {χ : Subalgebra.center R A →ₐ[R] R}

namespace DerivationExtension

-- Use the same center action as `extClassHom` to compare the bundled maps directly.
attribute [local instance] instLinearCenterDiscreteModules

open continuousDerivationLieAlgebra (continuous)

variable [AddCommGroup Ω] [Module (Subalgebra.center R A) Ω]
  [ContinuousAdd Ω] [ContinuousConstSMul (Subalgebra.center R A) Ω]
  {M N : (discreteModules.{max u w} A).FullSubcategory} (hM : centralCharacterModules χ M.obj)
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A)

/-- The extension class map on the parameter fiber at the central character of `M`. -/
noncomputable def fiberExtClass :
    (Ω ⧸ (RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure) →ₗ[Subalgebra.center R A]
      Ext.{max u w} M M 1 :=
  (RingHom.ker (χ : Subalgebra.center R A →+* R) •
    (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure.liftQ
    (extClassHom R M ∘ₗ D.toLinearMap) (by
      intro ξ hξ
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hξ
      have h := discreteCentralCharacterModules.derivation_apply_smul_eq_zero_of_mem_closure
        ((discreteCentralCharacterModules_iff χ M.obj).mpr ⟨M.property, hM⟩) D hξ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, extClassHom_apply]
      rw [extClass_eq_of_smul_eq (continuous (D ξ)) (δ' := 0) continuous_zero M
        (by simpa using h), extClass_zero])

/-- Precomposing the fiber class map with the quotient projection recovers the family of
extension classes on the original parameter module. -/
@[simp]
theorem fiberExtClass_comp_mkQ :
    (fiberExtClass.{u, w} hM D).comp (RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure.mkQ =
        extClassHom.{u, w} R M ∘ₗ D.toLinearMap := by
  rw [fiberExtClass, Submodule.liftQ_mkQ]

/-- On a representative the fiber class is the class of its derivation extension. -/
@[simp]
theorem fiberExtClass_mk (ξ : Ω) :
    fiberExtClass hM D (Submodule.Quotient.mk ξ) = extClass (continuous (D ξ)) M := by
  rw [fiberExtClass, Submodule.liftQ_apply, LinearMap.comp_apply, extClassHom_apply]

/-- Pushforward and pullback of the fiber class agree for any homomorphism between
modules of the same strict character. -/
theorem fiberExtClass_naturality (hN : centralCharacterModules χ N.obj) (f : M ⟶ N)
    (x : Ω ⧸ (RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure) :
    (fiberExtClass hM D x).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (fiberExtClass hN D x) (zero_add 1) := by
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simpa only [fiberExtClass_mk] using extClass_naturality (continuous (D ξ)) f

include hM in
omit [SeparatelyContinuousMul A] [ContinuousConstSMul R A] in
/-- **Splitting and the motion of the character.** Let `M` be a discrete module with strict central
character `χ`. If the class of the self-extension `E_δ(M)` in `Ext¹(M, M)` vanishes, then the
infinitesimal motion `χ ∘ δ` of the character acts by zero on `M`. -/
theorem restrictCenter_smul_eq_zero_of_extClass_eq_zero {δ : derivationLieAlgebra R A}
    (hδ : Continuous (δ : Module.End R A)) (h : extClass hδ M = 0) (z : Subalgebra.center R A)
    (m : M.obj) :
    algebraMap R A (χ (derivationLieAlgebra.restrictCenter R A δ z)) • m = 0 := by
  obtain ⟨s, hs⟩ := (extClass_eq_zero_iff hδ M).1 h
  let : Module R M.obj := .compHom M.obj (algebraMap R A)
  have : IsScalarTower R A M.obj := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [algebraMap_smul]
  exact restrictCenter_smul_eq_zero_of_section δ χ
    (by simpa using (centralCharacterModules_iff χ M.obj).1 hM) hs z m

omit [TopologicalSpace A] [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
  [ContinuousConstSMul R A] in
/-- **When the self-extension keeps the central character.** Let `M` be a module with strict central
character `χ`. The self-extension `E_δ(M)` has the strict central character `χ` exactly when the
infinitesimal motion `χ ∘ δ` of the character acts by zero on `M`. -/
theorem centralCharacterModules_derivationExtension_iff {δ : derivationLieAlgebra R A}
    {M : ModuleCat.{w} A} (hM : centralCharacterModules χ M) :
    centralCharacterModules χ (ModuleCat.of A (DerivationExtension δ M)) ↔
      ∀ (z : Subalgebra.center R A) (m : M),
        algebraMap R A (χ (derivationLieAlgebra.restrictCenter R A δ z)) • m = 0 := by
  let : Module R M := .compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ ↦ rfl
  have hx (r : R) (x : DerivationExtension δ M) :
      algebraMap R A r • x = ⟨r • x.fst, r • x.snd⟩ := by
    ext <;> simp
  rw [centralCharacterModules_iff]
  simp only [hx, algebraMap_smul]
  exact center_smul_eq_iff δ χ (by simpa using (centralCharacterModules_iff χ M).1 hM)

end DerivationExtension

end TauCeti
