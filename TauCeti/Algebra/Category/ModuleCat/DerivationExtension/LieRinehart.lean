/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Fiber
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Outer

/-!
# Self-extensions attached to a morphism to the outer derivations

Let `A` be a topological algebra with center `Z`, and let `θ : T → OutDer_cont(A)` be a morphism of
Lie–Rinehart algebras over a homomorphism `σ : C → Z`. For a discrete `A`-module `M`, the map `θ`
followed by the extension class map of outer derivations is a map

`T → Ext¹(M, M)`,

semilinear over `σ` and natural in `M`. It sends `x` to the class of the self-extension `E_D(M)`,
for any continuous derivation `D` which represents `θ x`.

As `θ` is compatible with the anchors, `D (σ f) = σ (x f)` for `f` in `C`, where `x f` is the action
of `x` on `f`. So the first-order motion of a character `χ` of `Z` along `D`, restricted to `C`, is
the derivation `f ↦ χ (σ (x f))`. If `Z` acts on `M` by `χ` and the class of `x` vanishes, then this
derivation acts by zero on `M`.

## Main definitions

* `LieRinehartAlgebra.Hom.selfExtClass`: the semilinear map `T → Ext¹(M, M)`.

## Main results

* `LieRinehartAlgebra.Hom.selfExtClass_eq_extClass`: the class of `x` in terms of a derivation which
  represents `θ x`.
* `LieRinehartAlgebra.Hom.selfExtClass_naturality`: naturality in the module.
* `LieRinehartAlgebra.Hom.snd_characterDeformation_of_mkQ_eq`: the first-order motion of a central
  character along `θ x`.
* `LieRinehartAlgebra.Hom.apply_lie_smul_eq_zero_of_selfExtClass_eq_zero`: if the class of `x`
  vanishes, then the motion of the central character of `M` along `θ x` acts by zero on `M`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, formula (7.2), for the case of the differentials of the critical center.
-/

public section

namespace LieRinehartAlgebra.Hom

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.DerivationExtension

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ModuleCat.Algebra.instLinear instLinearCenterDiscreteModules

universe u w

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalAddGroup A] [SeparatelyContinuousMul A] [ContinuousConstSMul R A]
  {C T : Type*} [CommRing C] [Algebra R C] [LieRing T] [Module C T] [LieRingModule T C]
  [LieAlgebra R T] {σ : C →ₐ[R] Subalgebra.center R A}
  (θ : LieRinehartAlgebra.Hom σ T (ContinuousOuterDerivation R A))

/-! ### The action on the center -/

section Center

variable {θ} {x : T} {D : continuousDerivationLieAlgebra R A}
  (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation R A) = θ x)

include hD

/-- A continuous derivation of `A` which represents `θ x` acts on the central elements `σ f` through
the action of `x` on `f`. -/
theorem restrictCenter_of_mkQ_eq (f : C) :
    derivationLieAlgebra.restrictCenter R A D (σ f) = σ ⁅x, f⁆ := by
  rw [← ContinuousOuterDerivation.restrictCenter_mkQ, hD, θ.apply_lie,
    ContinuousOuterDerivation.lie_center_apply]

/-- **The first-order motion of a central character along `θ x`**: for every derivation `D` which
represents `θ x`, the motion of the character `χ` along `D` is `f ↦ χ (σ (x f))` on `C`. -/
theorem snd_characterDeformation_of_mkQ_eq (χ : Subalgebra.center R A →ₐ[R] R) (f : C) :
    TrivSqZeroExt.snd (derivationLieAlgebra.characterDeformation (D : derivationLieAlgebra R A) χ
      (σ f)) = χ (σ ⁅x, f⁆) := by
  rw [derivationLieAlgebra.snd_characterDeformation, restrictCenter_of_mkQ_eq hD]

end Center

/-! ### The extension classes -/

/-- **The self-extensions attached to a morphism to the outer derivations**: the map, semilinear
over `σ`, which sends `x` to the class in `Ext¹(M, M)` of the outer derivation `θ x`. -/
noncomputable def selfExtClass (M : (discreteModules.{max u w} A).FullSubcategory) :
    T →ₛₗ[σ.toRingHom] Ext.{max u w} M M 1 :=
  LinearMap.comp (σ₁₂ := σ.toRingHom) (σ₂₃ := RingHom.id _) (outerExtClass R M) θ.toLinearMap'

variable {M N : (discreteModules.{max u w} A).FullSubcategory}

/-- The class attached to `x` is the extension class of the outer derivation `θ x`. -/
theorem selfExtClass_apply (x : T) : θ.selfExtClass M x = outerExtClass R M (θ x) :=
  (rfl)

/-- The class attached to `x` is the class of the self-extension of `M` attached to any continuous
derivation which represents `θ x`. -/
theorem selfExtClass_eq_extClass {x : T} {D : continuousDerivationLieAlgebra R A}
    (hD : (LieIdeal.mkQ _ D : ContinuousOuterDerivation R A) = θ x) :
    θ.selfExtClass M x = extClass (continuousDerivationLieAlgebra.continuous D) M := by
  rw [selfExtClass_apply, ← hD]
  -- `LieIdeal.mkQ` is the quotient map `Submodule.Quotient.mk` of `outerExtClass_mk`.
  exact outerExtClass_mk M D

/-- **Naturality in the module**: for a map `f : M ⟶ N` of discrete modules, pushforward along `f`
of the class attached to `x` for `M` equals pullback along `f` of the class for `N`. -/
theorem selfExtClass_naturality (f : M ⟶ N) (x : T) :
    (θ.selfExtClass M x).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (θ.selfExtClass N x) (zero_add 1) :=
  outerExtClass_naturality f _

/-- **The motion of the central character obstructs the splitting.** Let the center of `A` act on
the discrete module `M` by the character `χ`. If the class attached to `x` vanishes, then the motion
`f ↦ χ (σ (x f))` of the character along `θ x` acts by zero on `M`. -/
theorem apply_lie_smul_eq_zero_of_selfExtClass_eq_zero {χ : Subalgebra.center R A →ₐ[R] R}
    (hM : centralCharacterModules χ M.obj) {x : T} (hx : θ.selfExtClass M x = 0) (f : C)
    (m : M.obj) : algebraMap R A (χ (σ ⁅x, f⁆)) • m = 0 := by
  obtain ⟨D, hD⟩ := LieIdeal.surjective_mkQ _ (θ x)
  rw [θ.selfExtClass_eq_extClass hD] at hx
  rw [← restrictCenter_of_mkQ_eq hD]
  exact restrictCenter_smul_eq_zero_of_extClass_eq_zero hM _ hx _ m

end LieRinehartAlgebra.Hom
