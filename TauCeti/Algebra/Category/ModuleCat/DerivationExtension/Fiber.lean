/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Outer
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Annihilator

/-!
# Derivation extensions on the fiber of a parameter module

Let `Z` be the center of a topological algebra `A`, and `D` a continuous `Z`-linear family of
continuous derivations parametrized by a `Z`-module `Ω`. For a discrete module `M` with strict
central character `χ`, the operator `D ξ a` on `M` depends only on the class of `ξ` modulo the
closure of `(ker χ) • Ω`. Indeed, evaluation at `a` is continuous for the pointwise topology
on derivations, and the annihilator of `M` is closed. When `Ω` is a module of continuous
differentials, two global lifts of a cotangent vector give the same off-diagonal action for
this fixed family `D` if their difference lies in the closure of `(ker χ) • Ω`.

`DerivationExtension.congr` compares the actual extensions by the identity on both coordinates.
`DerivationExtension.fiberExtClass` descends the center-linear class map `extClassHom` to the
parameter fiber, naturally in `M`. The classes still live in the category of all discrete modules:
the extension need not have strict character `χ`. No topology on `Ext` is used.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, for the map from differentials to self-extensions.
* `DerivationExtension.fiberExtClass_naturality` follows the quotient argument of
  `DerivationExtension.outerExtClass_naturality`, now for the closed character-kernel span.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [SeparatelyContinuousMul A]
  [ContinuousConstSMul R A] {Ω : Type*} [TopologicalSpace Ω] {χ : Subalgebra.center R A →ₐ[R] R}

namespace discreteCentralCharacterModules

variable {M : ModuleCat.{v} A} (hM : discreteCentralCharacterModules χ M)

include hM

variable [AddCommMonoid Ω] [Module (Subalgebra.center R A) Ω]
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A) in
/-- Parameters in the closed span of multiples by the character kernel give operators
annihilating the module, even when the algebraic span is not closed. -/
theorem derivation_apply_smul_eq_zero_of_mem_closure {ξ : Ω}
    (hξ : ξ ∈ closure ↑(RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)))
    (a : A) (m : M) : ((D ξ : derivationLieAlgebra R A) : Module.End R A) a • m = 0 := by
  obtain ⟨hd, hc⟩ := (discreteCentralCharacterModules_iff χ M).mp hM
  let F : Ω →L[Subalgebra.center R A] A :=
    { toFun x := ((D x : derivationLieAlgebra R A) : Module.End R A) a
      map_add' x y := by simp only [map_add, AddMemClass.coe_add, LinearMap.add_apply]
      map_smul' z x := by
        rw [map_smul, continuousDerivationLieAlgebra.coe_center_smul,
          derivationLieAlgebra.center_smul_apply, RingHom.id_apply, Subalgebra.smul_def,
          smul_eq_mul]
      cont := continuousDerivationLieAlgebra.continuous_iff.mp D.continuous a }
  have hz := (centralCharacterModules_iff_ker_smul_eq_zero χ M).mp hc
  have hker : RingHom.ker (χ : _ →+* R) ≤ Module.annihilator (Subalgebra.center R A) M :=
    fun z h => Module.mem_annihilator.mpr fun n => (Subalgebra.smul_def z n).trans (hz z h n)
  exact Module.mem_annihilator.mp (F.apply_mem_annihilator_of_mem_closure_smul_top hker
    (M.isClosed_annihilator_of_discreteModules hd) hξ) m

variable [AddCommGroup Ω] [Module (Subalgebra.center R A) Ω]
  (D : Ω →L[Subalgebra.center R A] continuousDerivationLieAlgebra R A)

/-- Two global parameters with the same value in the fiber at `χ` give exactly the same
off-diagonal action on every discrete module of strict character `χ`. -/
theorem derivation_apply_smul_eq_of_sub_mem_closure {ξ η : Ω}
    (hξη : ξ - η ∈ closure ↑(RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)))
    (a : A) (m : M) :
    ((D ξ : derivationLieAlgebra R A) : Module.End R A) a • m =
      ((D η : derivationLieAlgebra R A) : Module.End R A) a • m := by
  simpa only [map_sub, AddSubgroupClass.coe_sub, LinearMap.sub_apply, sub_smul, sub_eq_zero] using
    derivation_apply_smul_eq_zero_of_mem_closure hM D hξη a m

end discreteCentralCharacterModules

namespace DerivationExtension

-- Use the same center action as `extClassHom` to compare the bundled maps directly.
attribute [local instance]
  instLinearSubtypeMemSubalgebraCenterFullSubcategoryModuleCatDiscreteModules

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
    (fiberExtClass hM D).comp (RingHom.ker (χ : Subalgebra.center R A →+* R) •
      (⊤ : Submodule (Subalgebra.center R A) Ω)).topologicalClosure.mkQ =
        extClassHom R M ∘ₗ D.toLinearMap := by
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

end DerivationExtension

end TauCeti
