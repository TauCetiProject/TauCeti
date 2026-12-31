/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.InnerTwist
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Sugawara.FirstOrder
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Family

/-!
# Infinitesimal loops on the affine character fibers

Let `G` be an affine group over a field `K`, with Lie algebra `𝔤`, let `Û` be the completed
enveloping algebra attached to an invariant symmetric form on `𝔤` and a level, with center `Z`, and
let `S` be a finite-dimensional commutative `K`-algebra. For a character `χ : Z → S`, let `C(χ)` be
the category of modules over `S ⊗[K] Û` which are discrete over `Û` and on which `Z` acts through
`χ`.

Let `f` be a scalar of `S` of square zero. The infinitesimal loop `1 + f z`, for
`z ∈ S ⊗[K] 𝔤((t))`, acts on `S ⊗[K] Û` by `1 + f [ι(z), -]`, where `ι(z)` is the image of `z` in
`S ⊗[K] Û`. This action fixes the image of `Z`, by
`TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center`. So the
infinitesimal loops act on `C(χ)` by twisting, for every group `G`. This file shows that
multiplication by `1 + f ι(z)` is an isomorphism `θ : T_g M ≅ M`, for `g = 1 + f z` and `M` in
`C(χ)`, and that these isomorphisms add the currents `z` when loops are multiplied. If all loops
with coefficients in `S` fix `Z`, so that they act on `C(χ)`, there are the same isomorphisms for
the action of all loops.

## Main definitions

* `TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop`: the
  twisting action of the infinitesimal loops on `C(χ)`.
* `TauCeti.CurrentAlgebra.firstOrderLoopFiberTwistIso`: the isomorphism `θ` for this action.
* `TauCeti.CurrentAlgebra.loopActionFiberTwistIso`: the isomorphism `θ` for the action of all loops.

## Main results

* `TauCeti.CurrentAlgebra.firstOrderLoopFiberTwistIso_one` and
  `TauCeti.CurrentAlgebra.firstOrderLoopFiberTwistIso_mul_hom_app`: compatibility of `θ` with the
  unitor and the associator of the action.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3.6, for the action of the loop group on the
  affine Kac–Moody algebra, and §10.1, for the categories of modules with a fixed central character.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open TauCeti.UniversalEnvelopingAlgebra TauCeti.derivationLieAlgebra
open LieAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe v

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]
  {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
  {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))} {hΦs : Φ.IsSymm} {a : K}
  {f : S} (hf : f * f = 0)

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
-- The generators `ι(z)` of `S ⊗[K] Û`.
local notation "ιS" => LinearMap.baseChange S (LinearMap.comp
  (AlgHom.toLinearMap (toCompletedEnveloping Φ hΦ hΦs a))
    (envelopingι (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs) a))
-- The infinitesimal loops `1 + f z`, and the actions of them and of all loops on `S ⊗[K] Û`.
local notation "γ" => baseChangeFirstOrderLoopHom f hf hΦ
local notation "ργ" => baseChangeFirstOrderLoopCompletedEnvelopingRingAut S hΦ hΦs a hf
local notation "ρ" => baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a

variable (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S)

/-- **The twisting action of infinitesimal loops on a character fiber.** The loops `1 + f z`, for
`z ∈ S ⊗[K] 𝔤((t))`, act on the category `C(χ)` of modules over `S ⊗[K] Û` which are discrete over
`Û` and have the strict central character `χ`. -/
abbrev relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop :
    MonoidalLeftAction (Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
      (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory :=
  (ργ).relativeDiscreteCentralCharacterMonoidalLeftAction.{v} χ
    (isCoefficientwiseContinuous_baseChangeFirstOrderLoopCompletedEnvelopingRingAut_symm hf)
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_algebraMap hf)
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center hf)

section FirstOrderLoop

/-- **Twists by infinitesimal loops are isomorphic to the identity on character fibers.** For the
loop `g = 1 + f z`, multiplication by `1 + f ι(z)` is an isomorphism `T_g M ≅ M`, natural in the
object `M` of the fiber of `χ`. -/
def firstOrderLoopFiberTwistIso (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    actionLeft (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory c ≅ 𝟭 _ :=
  firstOrderFiberTwistIso _ _ _ hf χ c (ιS c.as.toAdd)
    (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as)

/-- The isomorphism `T_g M ≅ M` for `g = 1 + f z` is the one for the element `ι(z)`. -/
theorem firstOrderLoopFiberTwistIso_def
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤))) :
    firstOrderLoopFiberTwistIso.{v} hf χ c = firstOrderFiberTwistIso (a := ργ)
      (isCoefficientwiseContinuous_baseChangeFirstOrderLoopCompletedEnvelopingRingAut_symm hf)
      (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_algebraMap hf)
      (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center hf) hf χ c
      (ιS c.as.toAdd)
      (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv hf c.as) :=
  (rfl)

variable {χ}

/-- The isomorphism `T_g M ≅ M` for `g = 1 + f z` multiplies the elements of `M` by
`1 + f ι(z)`. -/
theorem firstOrderLoopFiberTwistIso_hom_app_hom_hom_twistElem
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) (x : M.obj) :
    ((firstOrderLoopFiberTwistIso hf χ c).hom.app M).hom.hom ((ργ).twistElem c x) =
      (1 + f • ιS c.as.toAdd) • x :=
  firstOrderFiberTwistIso_hom_app_hom_hom_twistElem _ _ _ hf _ M x

/-- The inverse isomorphism `M ≅ T_g M` for `g = 1 + f z` multiplies the elements of `M` by
`1 - f ι(z)`. -/
theorem firstOrderLoopFiberTwistIso_inv_app_hom_hom_apply
    (c : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) (x : M.obj) :
    ((firstOrderLoopFiberTwistIso hf χ c).inv.app M).hom.hom x =
      (ργ).twistElem c ((1 - f • ιS c.as.toAdd) • x) :=
  firstOrderFiberTwistIso_inv_app_hom_hom_apply _ _ _ hf _ M x

variable (χ) in
/-- For the trivial loop, the isomorphism `T_1 M ≅ M` is the unitor of the action. -/
@[simp]
theorem firstOrderLoopFiberTwistIso_one :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    firstOrderLoopFiberTwistIso.{v} hf χ (𝟙_ _) = actionUnitNatIso _ _ := by
  have H (y : S ⊗[K] Û) (hy₀ : y = 0) (hy) : firstOrderFiberTwistIso.{v} (a := ργ)
      (isCoefficientwiseContinuous_baseChangeFirstOrderLoopCompletedEnvelopingRingAut_symm hf)
      (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_algebraMap hf)
      (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center hf) hf χ
      (𝟙_ (Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))) y hy =
        letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
        actionUnitNatIso _ _ := by
    subst hy₀
    exact firstOrderFiberTwistIso_zero _ _ _ hf χ
  exact H _ (map_zero _) _

/-- **The product of infinitesimal loops adds the currents.** The isomorphism `T_(g * g') M ≅ M` is
the composite `T_(g * g') M ≅ T_g T_g' M ≅ T_g M ≅ M`. -/
theorem firstOrderLoopFiberTwistIso_mul_hom_app
    (c c' : Discrete (Multiplicative (S ⊗[K] currentAlgebra K 𝔤)))
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
    (firstOrderLoopFiberTwistIso hf χ (c ⊗ c')).hom.app M =
      (αₗ c c' M).hom ≫ c ⊴ₗ (firstOrderLoopFiberTwistIso hf χ c').hom.app M ≫
        (firstOrderLoopFiberTwistIso hf χ c).hom.app M := by
  have hy := baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv
    (hΦ := hΦ) (hΦs := hΦs) (a := a) hf
  have H (y : S ⊗[K] Û) (hy₀ : y = ιS c.as.toAdd + ιS c'.as.toAdd) (hy') :
      (firstOrderFiberTwistIso.{v} (a := ργ)
        (isCoefficientwiseContinuous_baseChangeFirstOrderLoopCompletedEnvelopingRingAut_symm hf)
        (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_algebraMap hf)
        (baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center hf) hf χ (c ⊗ c') y
        hy').hom.app M =
      letI := relativeDiscreteCentralCharacterMonoidalLeftActionFirstOrderLoop.{v} hf χ
      (αₗ c c' M).hom ≫ c ⊴ₗ (firstOrderLoopFiberTwistIso hf χ c').hom.app M ≫
        (firstOrderLoopFiberTwistIso hf χ c).hom.app M := by
    subst hy₀
    exact firstOrderFiberTwistIso_add_hom_app _ _ _ hf (hy c.as) (hy c'.as) M
  exact H _ (map_add _ _ _) _

end FirstOrderLoop

section LoopAction

variable (hz : ∀ (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ)
  (w : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)),
  baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g
    (1 ⊗ₜ (w : CompletedEnveloping Φ hΦ hΦs a)) = 1 ⊗ₜ (w : CompletedEnveloping Φ hΦ hΦs a))
  (z : Multiplicative (S ⊗[K] currentAlgebra K (Module.Dual K (Bialgebra.CotangentSpace K H))))

/-- **The action of all loops at an infinitesimal loop.** Suppose that the loops with coefficients
in `S` fix the center of `Û`, so that they act on the fiber of `χ` by twisting. For the
infinitesimal loop `g = 1 + f z`, multiplication by `1 + f ι(z)` is an isomorphism `T_g M ≅ M`,
natural in the object `M` of the fiber. -/
def loopActionFiberTwistIso :
    letI := relativeDiscreteCentralCharacterMonoidalLeftActionLoop.{v} χ hz
    actionLeft (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory
      (Discrete.mk (γ z)) ≅ 𝟭 _ :=
  firstOrderFiberTwistIso _ _ _ hf χ (Discrete.mk (γ z)) (ιS z.toAdd)
    (baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z)

/-- The isomorphism `T_g M ≅ M` for the action of all loops at `g = 1 + f z` is the one for the
element `ι(z)`. -/
theorem loopActionFiberTwistIso_def :
    loopActionFiberTwistIso.{v} hf χ hz z = firstOrderFiberTwistIso (a := ρ)
      isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
      baseChangeLoopCompletedEnvelopingRingAut_algebraMap hz hf χ (Discrete.mk (γ z)) (ιS z.toAdd)
      (baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z) :=
  (rfl)

variable {χ}

/-- The isomorphism `T_g M ≅ M` for the action of all loops at `g = 1 + f z` multiplies the elements
of `M` by `1 + f ι(z)`. -/
theorem loopActionFiberTwistIso_hom_app_hom_hom_twistElem
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) (x : M.obj) :
    ((loopActionFiberTwistIso hf χ hz z).hom.app M).hom.hom
        ((ρ).twistElem (Discrete.mk (γ z)) x) = (1 + f • ιS z.toAdd) • x :=
  firstOrderFiberTwistIso_hom_app_hom_hom_twistElem _ _ _ hf _ M x

/-- The inverse isomorphism `M ≅ T_g M` for the action of all loops at `g = 1 + f z` multiplies the
elements of `M` by `1 - f ι(z)`. -/
theorem loopActionFiberTwistIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory) (x : M.obj) :
    ((loopActionFiberTwistIso hf χ hz z).inv.app M).hom.hom x =
      (ρ).twistElem (Discrete.mk (γ z)) ((1 - f • ιS z.toAdd) • x) :=
  firstOrderFiberTwistIso_inv_app_hom_hom_apply _ _ _ hf _ M x

end LoopAction

end TauCeti.CurrentAlgebra
