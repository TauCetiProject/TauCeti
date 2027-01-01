/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Functional
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Extension of scalars of the dual of a finite projective module

Let `f : A →+* B` be a homomorphism of commutative rings and `M` a finite projective `A`-module.
Extension of scalars along `f` commutes with taking linear duals: the map
`B ⊗_A M^∨ → (B ⊗_A M)^∨` sending `b ⊗ g` to the linear form `b' ⊗ m ↦ b * b' * f (g m)` is an
isomorphism (`ModuleCat.extendScalarsDualIso`). It is
`TauCeti.Module.Dual.baseChangeEvaluationEquiv` for the algebra structure of `B` defined by `f`,
stated for `ModuleCat.extendScalars` so that `f` may be any ring homomorphism, for instance one
that is not the structure map of an algebra already in scope. On `1 ⊗ g` it is the extension of
scalars `ModuleCat.extendScalarsFunctional f g` of the linear form `g`, and it is compatible with a
change of the ring `B`.

## Main declarations

* `ModuleCat.extendScalarsDualIso f M`: the isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨`.
* `ModuleCat.extendScalarsDualIso_hom_tmul_tmul`: its value on pure tensors.
* `ModuleCat.extendScalarsDualIso_hom_mapRingHom`: compatibility with the change of the ring
  `B ⊗_A - → C ⊗_A -` along `σ : B →+* C`.
-/

public section

universe u

open CategoryTheory
open scoped ChangeOfRings

namespace ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (M : ModuleCat.{u} A)
  [Module.Finite A M] [Module.Projective A M]

/-- **Extension of scalars commutes with duals** of finite projective modules: the isomorphism
`B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` sending `b ⊗ g` to `b' ⊗ m ↦ b * b' * f (g m)`. -/
noncomputable def extendScalarsDualIso :
    (extendScalars f).obj (of A (Module.Dual A M)) ≅
      of B (Module.Dual B ((extendScalars f).obj M)) :=
  -- For the algebra structure defined by `f`, `B ⊗_A M` is the extension of scalars along `f` by
  -- definition of `ModuleCat.extendScalars`.
  let := f.toAlgebra
  (TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := A) (A := B) (M := M)).toModuleIso

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` pairs `b ⊗ g` and `b' ⊗ m` to `b * b' * f (g m)`. -/
@[simp]
theorem extendScalarsDualIso_hom_tmul_tmul (b b' : B) (g : Module.Dual A M) (m : M) :
    (extendScalarsDualIso f M).hom (b ⊗ₜ[A,f] g) (b' ⊗ₜ[A,f] m) = b * b' * f (g m) := by
  let := f.toAlgebra
  exact (congrArg (· (b' ⊗ₜ[A] m))
    (TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply (R := A) (A := B) (M := M) _)).trans
    (TauCeti.Module.Dual.baseChangeEvaluation_tmul (R := A) (A := B) (M := M) b b' g m)

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` pairs `1 ⊗ g` and `1 ⊗ m` to `f (g m)`. -/
@[simp]
theorem extendScalarsDualIso_hom_oneTmul_oneTmul (g : Module.Dual A M) (m : M) :
    (extendScalarsDualIso f M).hom (ExtendScalars.oneTmul f (of A (Module.Dual A M)) g)
        (ExtendScalars.oneTmul f M m) = f (g m) := by
  rw [ExtendScalars.oneTmul_apply, ExtendScalars.oneTmul_apply]
  exact (extendScalarsDualIso_hom_tmul_tmul f M 1 1 g m).trans (by rw [one_mul, one_mul])

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` sends `1 ⊗ g` to the extension of scalars
`b ⊗ m ↦ b * f (g m)` of the linear form `g`. -/
theorem extendScalarsDualIso_hom_oneTmul (g : Module.Dual A M) :
    (extendScalarsDualIso f M).hom (ExtendScalars.oneTmul f (of A (Module.Dual A M)) g) =
      extendScalarsFunctional f g := by
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f M) fun m ↦ ?_
  rw [extendScalarsFunctional_oneTmul, extendScalarsDualIso_hom_oneTmul_oneTmul]

variable {C : Type u} [CommRing C] {f' : A →+* C}

/-- The isomorphism `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨` is compatible with a change of the ring: for
`σ : B →+* C` with `σ ∘ f = f'`, pairing the images of `u` and `v` under `B ⊗_A - → C ⊗_A -`
gives the image under `σ` of the pairing of `u` and `v`. -/
theorem extendScalarsDualIso_hom_mapRingHom (σ : B →+* C) (h : σ.comp f = f')
    (u : (extendScalars f).obj (of A (Module.Dual A M))) (v : (extendScalars f).obj M) :
    (extendScalarsDualIso f' M).hom (ExtendScalars.mapRingHom _ σ h u)
        (ExtendScalars.mapRingHom M σ h v) =
      σ ((extendScalarsDualIso f M).hom u v) := by
  -- Both sides are `σ`-semilinear in `v`, and then in `u`, so it suffices to compare them on
  -- `1 ⊗ m` and `1 ⊗ g`.
  suffices hv : ∀ u, ((extendScalarsDualIso f' M).hom (ExtendScalars.mapRingHom _ σ h u) :
      Module.Dual C _).comp (ExtendScalars.mapRingHom M σ h) =
        σ.toSemilinearMap.comp ((extendScalarsDualIso f M).hom u) from
    LinearMap.congr_fun (hv u) v
  intro u
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f M) fun m ↦ ?_
  suffices hu : (extendScalarsDualIso f' M).hom.hom.flip (ExtendScalars.oneTmul f' M m) ∘ₛₗ
      ExtendScalars.mapRingHom _ σ h =
        σ.toSemilinearMap ∘ₛₗ
          (extendScalarsDualIso f M).hom.hom.flip (ExtendScalars.oneTmul f M m) by
    simp only [LinearMap.comp_apply, ExtendScalars.mapRingHom_oneTmul]
    exact LinearMap.congr_fun hu u
  refine LinearMap.ext_on_range (ExtendScalars.span_range_oneTmul f _) fun g ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ExtendScalars.mapRingHom_oneTmul]
  simp only [LinearMap.flip_apply, RingHom.coe_toSemilinearMap]
  exact (extendScalarsDualIso_hom_oneTmul_oneTmul f' M g m).trans
    ((congrArg (· (g m)) h.symm).trans
      (congrArg σ (extendScalarsDualIso_hom_oneTmul_oneTmul f M g m).symm))

end ModuleCat
