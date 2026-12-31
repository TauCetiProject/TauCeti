/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.FirstOrderPoint
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.AdjointLift.FirstOrder
public import TauCeti.Algebra.Lie.Current.MaurerCartan.FirstOrder
import TauCeti.Algebra.Central.TensorProduct

/-!
# First-order loops with coefficients in an algebra

Let `G` be an affine group over a commutative ring `R` with commutative coordinate Hopf algebra `H`
and finite projective cotangent space, let `𝔤` be its Lie algebra, and let `S` be a commutative
`R`-algebra. For a scalar `e` of `S` of square zero, such as `ε`, `η` or `ε η` in `S = R[ε, η]`, and
a current `x` over `S`, this file defines the loop `1 + e x ∈ G(S((t)))` and computes its action:

* on the currents over `S`, `Ad (1 + e x) u = u + e ⁅x, u⁆`, and `dlog (1 + e x) = e x′`;
* on `S ⊗[R] Û`, for `S` a finite projective `R`-module, `Û` the completed enveloping algebra of
  the residue central extension of an invariant symmetric form `Φ`, and `x` the current given by
  `z ∈ S ⊗[R] 𝔤((t))`: the loop acts by `1 + e [ι(z), -]`, the first-order automorphism of an
  inner derivation.

These loops preserve every invariant form, and they are natural in `S`. The first-order loops
`TauCeti.CurrentAlgebra.firstOrderLoop` over `R` become loops of this kind over `S`
(`TauCeti.CurrentAlgebra.mapValue_firstOrderLoop`).

## Main definitions

* `TauCeti.CurrentAlgebra.baseChangeFirstOrderLoop`: the loop `1 + e x`.
* `TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopHom`: the group homomorphism `z ↦ 1 + e z`, from
  `S ⊗[R] 𝔤((t))` to the loops preserving `Φ`.
* `TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopCompletedEnvelopingRingAut`: the action of the
  loops `1 + e z` on `S ⊗[R] Û`.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeLoopAdjoint_baseChangeFirstOrderLoop` and
  `TauCeti.CurrentAlgebra.baseChangeLoopLogDeriv_baseChangeFirstOrderLoop`: the adjoint action and
  the logarithmic derivative.
* `TauCeti.CurrentAlgebra.baseChangeFirstOrderLoop_mem_adjointFormStabilizer`: first-order loops
  preserve every invariant form.
* `TauCeti.CurrentAlgebra.mapValue_baseChangeFirstOrderLoop`: naturality in the coefficients.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut_baseChangeFirstOrderLoopHom`: the
  action on `S ⊗[R] Û`.
* `TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center`: these
  loops fix the center of `Û`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open TauCeti.LieAlgebra.ExtendScalars (cancelBaseChange)
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)
open WithConv

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {R H S : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [CommRing S] [Algebra R S] (e : S) (he : e * e = 0)

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra S (S ⊗[R] 𝔤)
local notation "κ" => cancelBaseChange R S S⸨X⸩ 𝔤

/-- **The first-order loop with coefficients in `S`**: the loop `1 + e x` of a current `x` over
`S`, for a scalar `e` of `S` of square zero. -/
def baseChangeFirstOrderLoop
    (x : currentAlgebra S (S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))) :
    WithConv (H →ₐ[R] S⸨X⸩) :=
  Derivation.firstOrderPoint (algebraMap S S⸨X⸩ e) (by rw [← map_mul, he, map_zero])
    (Derivation.tangentScalarExtensionEquiv (κ x))

/-- The first-order loop of a current is the first-order point of the corresponding tangent
vector. -/
theorem baseChangeFirstOrderLoop_def (x : C) : baseChangeFirstOrderLoop e he x =
    Derivation.firstOrderPoint (algebraMap S S⸨X⸩ e) (by rw [← map_mul, he, map_zero])
      (Derivation.tangentScalarExtensionEquiv (κ x)) :=
  (rfl)

/-- The loop `1 + e 0` is the identity. -/
@[simp]
theorem baseChangeFirstOrderLoop_zero : baseChangeFirstOrderLoop e he (0 : C) = 1 := by
  rw [baseChangeFirstOrderLoop, map_zero, map_zero, Derivation.firstOrderPoint_zero]

/-- Currents add as first-order loops multiply. -/
@[simp]
theorem baseChangeFirstOrderLoop_add (x y : C) : baseChangeFirstOrderLoop e he (x + y) =
    baseChangeFirstOrderLoop e he x * baseChangeFirstOrderLoop e he y := by
  simp only [baseChangeFirstOrderLoop, map_add, Derivation.firstOrderPoint_add]

/-- The first-order loop of `-x` is the inverse of that of `x`. -/
@[simp]
theorem baseChangeFirstOrderLoop_neg (x : C) :
    baseChangeFirstOrderLoop e he (-x) = (baseChangeFirstOrderLoop e he x)⁻¹ := by
  simp only [baseChangeFirstOrderLoop, map_neg, Derivation.firstOrderPoint_neg]

/-- **The adjoint action of a first-order loop**: `Ad (1 + e x) u = u + e ⁅x, u⁆`. -/
@[simp]
theorem baseChangeLoopAdjoint_baseChangeFirstOrderLoop (x u : C) :
    baseChangeLoopAdjoint R H S (baseChangeFirstOrderLoop e he x) u = u + e • ⁅x, u⁆ := by
  apply (κ).injective
  simp only [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeLoopAdjoint,
    baseChangeFirstOrderLoop, Derivation.adjointLieAut_firstOrderPoint, map_add, LieEquiv.map_lie,
    ← algebraMap_smul S⸨X⸩ e ⁅x, u⁆, map_smul]

/-- **The logarithmic derivative of a first-order loop**: `dlog (1 + e x) = e x′`. -/
@[simp]
theorem baseChangeLoopLogDeriv_baseChangeFirstOrderLoop (x : C) :
    baseChangeLoopLogDeriv R H S (baseChangeFirstOrderLoop e he x) =
      e • vectorFieldDerivation S (S ⊗[R] 𝔤) 1 x := by
  apply (κ).injective
  have h : relativeLaurentSeriesDerivation R S (algebraMap S S⸨X⸩ e) = 0 := by
    rw [relativeLaurentSeriesDerivation_apply, HahnSeries.algebraMap_apply, HahnSeries.C_apply,
      LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
    simp
  rw [← map_smul, ← algebraMap_smul S⸨X⸩ e x]
  simp only [LieEquiv.coe_toLieHom, cancelBaseChange_baseChangeLoopLogDeriv,
    cancelBaseChange_vectorFieldDerivation_one, baseChangeFirstOrderLoop, map_smul]
  exact Derivation.scalarExtensionLogDeriv_firstOrderPoint _ _ _ (by rw [h, mul_zero]) _

/-- **First-order loops preserve every invariant form.** -/
theorem baseChangeFirstOrderLoop_mem_adjointFormStabilizer {Φ : LinearMap.BilinForm R 𝔤}
    (hΦ : Φ.lieInvariant 𝔤) (x : C) :
    baseChangeFirstOrderLoop e he x ∈ Derivation.adjointFormStabilizer S⸨X⸩ Φ :=
  Derivation.firstOrderPoint_mem_adjointFormStabilizer _ _ hΦ _

/-! ### Change of coefficients -/

/-- **First-order loops are natural in the coefficients**: a map `φ : S → T` of `R`-algebras carries
the loop `1 + e z` to `1 + φ(e) φ(z)`, for the current over `S` given by `z ∈ S ⊗[R] 𝔤((t))`. -/
theorem mapValue_baseChangeFirstOrderLoop {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T)
    (z : S ⊗[R] currentAlgebra R 𝔤) :
    AlgHom.mapValue (HahnSeries.mapAlgHom φ)
        (baseChangeFirstOrderLoop e he (baseChangeHom R S 𝔤 z)) =
      baseChangeFirstOrderLoop (φ e) (by rw [← map_mul, he, map_zero])
        (baseChangeHom R T 𝔤 (φ.toLinearMap.rTensor _ z)) := by
  have h : HahnSeries.mapAlgHom φ (algebraMap S S⸨X⸩ e) = algebraMap T T⸨X⸩ (φ e) := by
    simp [HahnSeries.algebraMap_apply]
  simp only [baseChangeFirstOrderLoop, Derivation.mapValue_firstOrderPoint,
    Derivation.mapValue_tangentScalarExtensionEquiv, h, cancelBaseChange_baseChangeHom_rTensor]

/-- The first-order loop of a current over `R`, seen over `S`, is the first-order loop of its
coefficient extension. -/
theorem mapValue_firstOrderLoop (r : R) (hr : r * r = 0) (u : currentAlgebra R 𝔤) :
    AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId R S)) (firstOrderLoop r hr u) =
      baseChangeFirstOrderLoop (algebraMap R S r) (by rw [← map_mul, hr, map_zero])
        (baseChangeHom R S 𝔤 (1 ⊗ₜ u)) := by
  have h : HahnSeries.mapAlgHom (Algebra.ofId R S) (algebraMap R R⸨X⸩ r) =
      algebraMap S S⸨X⸩ (algebraMap R S r) := by
    simp [HahnSeries.algebraMap_apply]
  simp only [baseChangeFirstOrderLoop, firstOrderLoop_def, Derivation.mapValue_firstOrderPoint,
    Derivation.mapValue_tangentScalarExtensionEquiv, h, cancelBaseChange_baseChangeHom_one_tmul]

/-! ### The action on the completed enveloping algebra -/

variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H)))

/-- **The first-order loops as a group homomorphism**: the elements `z` of `S ⊗[R] 𝔤((t))`, under
addition, map to the loops `1 + e z` in the group of loops preserving the invariant form `Φ`. -/
def baseChangeFirstOrderLoopHom :
    Multiplicative (S ⊗[R] currentAlgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))) →*
      Derivation.adjointFormStabilizer S⸨X⸩ Φ where
  toFun z := ⟨baseChangeFirstOrderLoop e he (baseChangeHom R S 𝔤 z.toAdd),
    baseChangeFirstOrderLoop_mem_adjointFormStabilizer e he hΦ _⟩
  map_one' := Subtype.ext <| by simp
  map_mul' z w := Subtype.ext <| by simp

/-- The loop attached to `z` is `1 + e z`. -/
@[simp]
theorem coe_baseChangeFirstOrderLoopHom (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) :
    (baseChangeFirstOrderLoopHom e he hΦ z : WithConv (H →ₐ[R] S⸨X⸩)) =
      baseChangeFirstOrderLoop e he (baseChangeHom R S 𝔤 z.toAdd) :=
  (rfl)

/-- The homomorphism of first-order loops is natural in the coefficients. -/
theorem adjointFormStabilizerMap_baseChangeFirstOrderLoopHom {T : Type*} [CommRing T] [Algebra R T]
    (φ : S →ₐ[R] T) (z : S ⊗[R] currentAlgebra R 𝔤) :
    Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ)
        (baseChangeFirstOrderLoopHom e he hΦ (.ofAdd z)) =
      baseChangeFirstOrderLoopHom (φ e) (by rw [← map_mul, he, map_zero]) hΦ
        (.ofAdd (φ.toLinearMap.rTensor _ z)) :=
  Subtype.ext <| by
    rw [Derivation.coe_adjointFormStabilizerMap, coe_baseChangeFirstOrderLoopHom,
      coe_baseChangeFirstOrderLoopHom, toAdd_ofAdd, toAdd_ofAdd, mapValue_baseChangeFirstOrderLoop]

variable [Module.Finite R S] [Module.Projective R S] (hΦs : Φ.IsSymm) (a : R)

/-- **The infinitesimal action of loops on `S ⊗[R] Û` is inner.** For `z ∈ S ⊗[R] 𝔤((t))`, the loop
`1 + e z` acts on `S ⊗[R] Û` by the automorphism `1 + e [ι(z), -]`. -/
theorem baseChangeLoopCompletedEnvelopingAut_baseChangeFirstOrderLoopHom
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (baseChangeFirstOrderLoopHom e he hΦ z) =
      derivationLieAlgebra.firstOrderAlgEquiv e he (innerDerivation S
        (((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
          envelopingι (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) a).baseChange S z.toAdd)) := by
  refine AlgEquiv.ext fun y ↦ (completedEnvelopingBaseChangeEquiv S Φ hΦ hΦs a).injective ?_
  simp only [completedEnvelopingBaseChangeEquiv_apply,
    completedEnvelopingBaseChangeHom_baseChangeLoopCompletedEnvelopingAut]
  rw [MaurerCartanAction.completedEnvelopingAut_eq_firstOrderAlgEquiv _ _ _ _ he
    (x := baseChangeHom R S 𝔤 z.toAdd) (by simp) (by simp)]
  simp only [derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation,
    LieAlgebra.ad_apply, Ring.lie_def, map_add, map_smul, map_sub, map_mul,
    completedEnvelopingBaseChangeHom_baseChange_envelopingι]

/-- The action of the loop `1 + e z` on `S ⊗[R] Û` by ring automorphisms is `1 + e [ι(z), -]`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) (y : S ⊗[R] CompletedEnveloping Φ hΦ hΦs a) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a (baseChangeFirstOrderLoopHom e he hΦ z) y =
      derivationLieAlgebra.firstOrderAlgEquiv e he (innerDerivation S
        (((toCompletedEnveloping Φ hΦ hΦs a).toLinearMap ∘ₗ
          envelopingι (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) a).baseChange S z.toAdd)) y := by
  rw [baseChangeLoopCompletedEnvelopingRingAut_apply,
    baseChangeLoopCompletedEnvelopingAut_baseChangeFirstOrderLoopHom]

section RingAut

variable {hΦ hΦs a} {f : S} (hf : f * f = 0)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ιS" => LinearMap.baseChange S (LinearMap.comp
  (AlgHom.toLinearMap (toCompletedEnveloping Φ hΦ hΦs a))
    (envelopingι (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) a))
local notation "γ" => baseChangeFirstOrderLoopHom f hf hΦ
local notation "ρ" => baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a

variable (S hΦ hΦs a) in
/-- The action of the infinitesimal loops `1 + f z` on `S ⊗[R] Û`: the restriction of the loop
action `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut` along
`TauCeti.CurrentAlgebra.baseChangeFirstOrderLoopHom`. -/
def baseChangeFirstOrderLoopCompletedEnvelopingRingAut :
    Multiplicative (S ⊗[R] currentAlgebra R 𝔤) →* RingAut (S ⊗[R] Û) :=
  (ρ).comp γ

local notation "ργ" => baseChangeFirstOrderLoopCompletedEnvelopingRingAut S hΦ hΦs a hf

/-- The element `z` acts on `S ⊗[R] Û` as the loop `1 + f z`. -/
@[simp]
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_apply
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) : ργ z = (ρ) (γ z) :=
  (rfl)

/-- The infinitesimal loop `1 + f z` acts on `S ⊗[R] Û` by `1 + f • ad (ι z)`. -/
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) (x : S ⊗[R] Û) :
    ργ z x = derivationLieAlgebra.firstOrderAlgEquiv f hf
      (innerDerivation S (ιS z.toAdd)) x :=
  baseChangeLoopCompletedEnvelopingRingAut_baseChangeFirstOrderLoopHom f hf hΦ hΦs a z x

/-- Infinitesimal loops fix the coefficients `S`. -/
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_algebraMap
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) (s : S) :
    ργ z (algebraMap S (S ⊗[R] Û) s) = algebraMap S (S ⊗[R] Û) s := by
  rw [baseChangeFirstOrderLoopCompletedEnvelopingRingAut_apply]
  exact baseChangeLoopCompletedEnvelopingRingAut_algebraMap _ s

/-- The inverses of the actions of infinitesimal loops on `S ⊗[R] Û` are coefficientwise
continuous. -/
theorem isCoefficientwiseContinuous_baseChangeFirstOrderLoopCompletedEnvelopingRingAut_symm
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) :
    IsCoefficientwiseContinuous fun x : Û ↦ (ργ z).symm ((1 : S) ⊗ₜ[R] x) := by
  rw [baseChangeFirstOrderLoopCompletedEnvelopingRingAut_apply]
  exact isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm _

/-- **Infinitesimal loops fix the center of `Û`**, for every group and every level. -/
theorem baseChangeFirstOrderLoopCompletedEnvelopingRingAut_one_tmul_center
    (z : Multiplicative (S ⊗[R] currentAlgebra R 𝔤)) (w : Subalgebra.center R Û) :
    ργ z ((1 : S) ⊗ₜ[R] (w : Û)) = 1 ⊗ₜ[R] (w : Û) := by
  have hw : (1 : S) ⊗ₜ[R] (w : Û) ∈ Subalgebra.center S (S ⊗[R] Û) :=
    Algebra.TensorProduct.tmul_mem_center_baseChange 1 w.property
  rw [baseChangeFirstOrderLoopCompletedEnvelopingRingAut_eq_firstOrderAlgEquiv]
  simp [Ring.lie_def, Subalgebra.mem_center_iff.1 hw]

end RingAut

end TauCeti.CurrentAlgebra
