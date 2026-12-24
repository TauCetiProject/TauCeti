/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Character
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Outer
public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.Outer

/-!
# Self-extensions of modules attached to differentials of the center

Let `π : A → B` be a surjective homomorphism of associative algebras whose kernel consists of
multiples of a central regular element `h`, let `Z` be the center of `B`, and let `M` be a discrete
`B`-module. The map `θ : Ω[Z⁄R] → OutDer_cont(B)` (`AlgHom.cotangentToOuterDerivation`) followed by
the extension class map of outer derivations is a `Z`-linear map

`Ω[Z⁄R] → Ext¹(M, M)`,

natural in `M`. It sends `dz` to the class of the self-extension `E_δ(M)`, where `δ` is the
derivation `π a ↦ π ((x * a - a * x) / h)` given by any lift `x` of `z`.

If `χ` is a character of `Z` and the derivation `D` represents `θ α`, then the first-order
deformation of `χ` attached to `D` moves `χ` in the direction of the Hamiltonian derivation of `α`.

## Main definitions

* `AlgHom.cotangentExtClass`: the `Z`-linear map `Ω[Z⁄R] → Ext¹(M, M)`.

## Main results

* `AlgHom.cotangentExtClass_d_subalgebraComap`: the value at `dz` in terms of a lift of `z`.
* `AlgHom.cotangentExtClass_naturality`: naturality in the module.
* `AlgHom.snd_characterDeformation_of_mkQ_eq_cotangentToOuterDerivation`: the first-order motion of
  a central character along `θ α`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4, formula (7.2), for this map at the critical level.
-/

public section

namespace AlgHom

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.DerivationExtension

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ModuleCat.Algebra.instLinear instLinearCenterDiscreteModules

universe u w

variable {R A : Type*} {B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B) (h : A) (hπ : Function.Surjective π) (hcentral : h ∈ Subalgebra.center R A)
  (hregular : IsLeftRegular h) (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
  [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousConstSMul R B]
  [SeparatelyContinuousMul B]
  (hcont : ∀ x, Continuous
    (centerDividedDerivation π h hπ hcentral hregular hkernel x : Module.End R B))

/-- **The extension classes attached to differentials of the center**: the linear map over the
center sending `α` to the class in `Ext¹(M, M)` of the outer derivation
`AlgHom.cotangentToOuterDerivation` of `α`. -/
noncomputable def cotangentExtClass (M : (discreteModules.{max u w} B).FullSubcategory) :
    (centerPoissonBracket π h hπ hcentral hregular hkernel).Cotangent →ₗ[Subalgebra.center R B]
      Ext.{max u w} M M 1 where
  toFun α := outerExtClass R M (cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont α)
  map_add' α β := by rw [map_add, map_add]
  map_smul' z α := by
    rw [LieRinehartAlgebra.Hom.map_smul_apply, map_smul, RingHom.id_apply, AlgHom.id_apply]

/-- The class attached to `α` is the extension class of the outer derivation attached to `α`. -/
theorem cotangentExtClass_apply (M : (discreteModules.{max u w} B).FullSubcategory)
    (α : (centerPoissonBracket π h hπ hcentral hregular hkernel).Cotangent) :
    cotangentExtClass π h hπ hcentral hregular hkernel hcont M α =
      outerExtClass R M (cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont α) :=
  (rfl)

/-- For a lift `x` of a central element `z`, the class attached to `dz` is the class of the
self-extension of `M` given by the divided commutators with `x`. -/
@[simp]
theorem cotangentExtClass_d_subalgebraComap (M : (discreteModules.{max u w} B).FullSubcategory)
    (x : (Subalgebra.center R B).comap π) :
    cotangentExtClass π h hπ hcentral hregular hkernel hcont M
        ((centerPoissonBracket π h hπ hcentral hregular hkernel).d
          (π.subalgebraComap (Subalgebra.center R B) x)) =
      extClass (hcont x) M := by
  rw [cotangentExtClass_apply, cotangentToOuterDerivation_d,
    centerToOuterDerivation_subalgebraComap]
  -- `LieIdeal.mkQ` is the quotient map `Submodule.Quotient.mk` of `outerExtClass_mk`.
  refine (outerExtClass_mk M
    (centerContinuousDividedDerivation π h hπ hcentral hregular hkernel hcont x)).trans ?_
  simp only [coe_centerContinuousDividedDerivation]

/-- **Naturality in the module**: for a map `f : M ⟶ N` of discrete modules, pushforward along `f`
of the class attached to `α` for `M` equals pullback along `f` of the class for `N`. -/
theorem cotangentExtClass_naturality {M N : (discreteModules.{max u w} B).FullSubcategory}
    (f : M ⟶ N) (α : (centerPoissonBracket π h hπ hcentral hregular hkernel).Cotangent) :
    (cotangentExtClass π h hπ hcentral hregular hkernel hcont M α).comp (Ext.mk₀ f) (add_zero 1) =
      (Ext.mk₀ f).comp (cotangentExtClass π h hπ hcentral hregular hkernel hcont N α)
        (zero_add 1) :=
  outerExtClass_naturality f _

/-- **The first-order motion of a central character along `θ α`** is evaluation of the character on
the Hamiltonian derivation of `α`, for every derivation `D` representing `θ α`. -/
theorem snd_characterDeformation_of_mkQ_eq_cotangentToOuterDerivation
    {D : continuousDerivationLieAlgebra R B}
    {α : (centerPoissonBracket π h hπ hcentral hregular hkernel).Cotangent}
    (hD : LieIdeal.mkQ _ D =
      cotangentToOuterDerivation π h hπ hcentral hregular hkernel hcont α)
    (χ : Subalgebra.center R B →ₐ[R] R) (z : Subalgebra.center R B) :
    TrivSqZeroExt.snd (derivationLieAlgebra.characterDeformation
        (D : derivationLieAlgebra R B) χ z) = χ ⁅α, z⁆ := by
  rw [derivationLieAlgebra.snd_characterDeformation, ← ContinuousOuterDerivation.restrictCenter_mkQ,
    hD, restrictCenter_cotangentToOuterDerivation, LieRinehartAlgebra.anchor_apply]

end AlgHom
