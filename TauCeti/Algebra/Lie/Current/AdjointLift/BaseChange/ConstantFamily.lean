/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.ConstantFamily.Basic
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Sugawara

/-!
# Loops of `SLₙ` and the self-extensions along differentials on `PGL₂`-opers

Let `Û` be the completed enveloping algebra of `𝔰𝔩ₙ((t))` at the critical level, over a field `K` of
characteristic zero, and let `D_ξ` be the derivation of `Û` given by a continuous differential `ξ`
on `PGL₂`-opers. For a finite-dimensional commutative `K`-algebra `S`, let `E_ξ(N)` be the
self-extension of a module `N` over `S ⊗[K] Û` along `S ⊗ D_ξ`.

Let `s : S ⟶ R` be a morphism of finite-dimensional commutative `K`-algebras and let `e : R` have
square zero, for example the inclusion of `S` in its dual numbers and `ε`. The constant family
`R ⊗[S] N`, restricted along the first-order automorphism `1 + e (R ⊗ D_ξ)`, receives the natural
map `(u, v) ↦ e ⊗ u + 1 ⊗ v` from `E_ξ(N)`
(`CommAlgCat.extensionToConstantFamilyRestriction`). For the dual numbers it is an isomorphism, by
`CommAlgCat.extensionIsoConstantFamilyRestriction`.

The loops of `SLₙ` with coefficients in `S` act on both sides by twisting, and act on `R ⊗[K] Û`
through their images with coefficients in `R`. The elements `b (g, ξ)` of
`TauCeti.CurrentAlgebra.baseChangeLoopOperCorrection` make both functors of `N` equivariant. This
file shows that the natural map is equivariant.

## Main definitions

* `TauCeti.CurrentAlgebra.leftLinearExtensionOperSpecialLinear` and
  `TauCeti.CurrentAlgebra.constantFamilyRestrictionLeftLinearOperSpecialLinear`: the equivariant
  structures `TauCeti.DerivationExtension.leftLinearExtension` and
  `CommAlgCat.constantFamilyRestrictionLeftLinear` for the elements `b (g, ξ)`.

## Main results

* `TauCeti.CurrentAlgebra.leftLinearExtensionOperSpecialLinear_eq`: the equivariant structure on the
  self-extensions is the general one, for the elements `b (g, ξ)`.
* `TauCeti.CurrentAlgebra.isLeftLinear_extensionToConstantFamilyRestriction_specialLinear`: the
  natural map is equivariant for these structures.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the outer
  derivations obtained by deforming the level.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

open scoped LaurentSeries TensorProduct
open CategoryTheory CommAlgCat LieAlgebra TauCeti.LaurentCoordinateAlgebra TauCeti.SpecialLinear

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w u

variable {K : Type w} [Field K] [CharZero K] {n : ℕ} {R S : CommAlgCat.{u} K}
  [Module.Finite K R] [Module.Finite K S]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K _)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)

/-- **The self-extensions along `D_ξ` are equivariant for loops of `SLₙ`.** The functor sending a
module `N` over `S ⊗[K] Û` to its self-extension `E_ξ(N)` commutes coherently with the twists by the
loops of `SLₙ` with coefficients in `S`. This is `TauCeti.DerivationExtension.leftLinearExtension`
for the elements `b (g, ξ)`. -/
@[instance_reducible]
noncomputable def leftLinearExtensionOperSpecialLinear (ξ : CompletedDifferential Unit K) :
    letI := (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
      a).restrictScalarsMonoidalLeftAction.{u}
    ((DerivationExtension.functor (derivationLieAlgebra.baseChange S
      (D₀ ξ : derivationLieAlgebra K Û)) : ModuleCat.{u} (S ⊗[K] Û) ⥤ _) ⋙
        ShortComplex.π₂).LeftLinear (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  DerivationExtension.leftLinearExtension
    (isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_specialLinear
      h ξ)

/-- The equivariant structure on the self-extensions along `D_ξ` is the general one, for the
elements `b (g, ξ)`. -/
theorem leftLinearExtensionOperSpecialLinear_eq (ξ : CompletedDifferential Unit K) :
    letI := (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
      a).restrictScalarsMonoidalLeftAction.{u}
    leftLinearExtensionOperSpecialLinear.{w, u} (S := S) (hΦ := hΦ) (hΦs := hΦs) h ξ =
      DerivationExtension.leftLinearExtension
        (isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_specialLinear
          h ξ) :=
  (rfl)

/-- **The constant families restricted along `1 + e (R ⊗ D_ξ)` are equivariant for loops of `SLₙ`.**
Let `e : R` have square zero. The functor sending a module `N` over `S ⊗[K] Û` to the constant
family `R ⊗[S] N`, restricted along `1 + e (R ⊗ D_ξ)`, commutes coherently with the twists by the
loops of `SLₙ` with coefficients in `S`. This is `CommAlgCat.constantFamilyRestrictionLeftLinear`
for the elements `b (g, ξ)`. -/
@[instance_reducible]
noncomputable def constantFamilyRestrictionLeftLinearOperSpecialLinear {e : R} (he : e * e = 0)
    (s : S ⟶ R) (ξ : CompletedDifferential Unit K) :
    letI := (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
      a).restrictScalarsMonoidalLeftAction.{u}
    (constantFamilyRestriction he (D₀ ξ : derivationLieAlgebra K Û) s).LeftLinear
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  constantFamilyRestrictionLeftLinear he
    (aR := (baseChangeLoopCompletedEnvelopingRingAut R hΦ hΦs a).comp
      (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom s.hom)))
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    (fun _ ↦ baseChangeLoopCompletedEnvelopingRingAut_algebraMap _)
    (map_baseChangeLoopCompletedEnvelopingRingAut s.hom)
    (isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_specialLinear
      h ξ)

/-- **The comparison of `E_ξ(N)` with the restricted constant family is equivariant for loops of
`SLₙ`.** Let `e : R` have square zero. For the equivariant structures given by the elements
`b (g, ξ)`, the natural map `(u, v) ↦ e ⊗ u + 1 ⊗ v` from `E_ξ(N)` to the constant family
`R ⊗[S] N`, restricted along `1 + e (R ⊗ D_ξ)`, commutes with the twists by the loops of `SLₙ` with
coefficients in `S`. -/
theorem isLeftLinear_extensionToConstantFamilyRestriction_specialLinear {e : R} (he : e * e = 0)
    (s : S ⟶ R) (ξ : CompletedDifferential Unit K) :
    letI := (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
      a).restrictScalarsMonoidalLeftAction.{u}
    letI := leftLinearExtensionOperSpecialLinear (S := S) (hΦ := hΦ) (hΦs := hΦs) h ξ
    letI := constantFamilyRestrictionLeftLinearOperSpecialLinear (hΦ := hΦ) (hΦs := hΦs) h he s ξ
    NatTrans.IsLeftLinear (extensionToConstantFamilyRestriction he
      (D₀ ξ : derivationLieAlgebra K Û) s)
        (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  isLeftLinear_extensionToConstantFamilyRestriction he _ _ _ _

end TauCeti.CurrentAlgebra
