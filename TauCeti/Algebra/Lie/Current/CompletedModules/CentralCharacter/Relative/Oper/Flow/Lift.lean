/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.FlowGroupoid
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.LoopEquivariance
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Mixed

/-!
# The coherent lift of the critical categories along first-order flows of opers

Let `K` be a field of characteristic zero, `Û` the completed enveloping algebra for `SL₂` at the
critical level and `Z` its center. Let `S` be a finite-dimensional commutative `K`-algebra and
`e ∈ S` a scalar of square zero. A continuous differential `ξ` on the space of `PGL₂`-opers gives a
derivation `D_ξ` of `Û`, by the lifts of the Segal--Sugawara modes, and restriction of scalars along
`1 + e D_ξ` carries modules with the central character of an oper `p` over `S` to modules with the
central character of the flow of `p` along `ξ`, for the scalar `e`
(`TauCeti.CurrentAlgebra.firstOrderCharacter_operCentralCharacter_eq_operFlow`).

The derivation `D_ξ` is additive in `ξ`, and so are its corrections `b (g, ξ)` for the loops `g` of
`SL₂`. So these functors are a coherent system, equivariant for loops, over the groupoid of flows
(`TauCeti.ProjectiveGeneralLinear.OperFlowGroupoid`), whose arrows are the differentials. The
derivations are attached to differentials and not only to gauge transformations, and every scalar
`e` of square zero in every `S` is allowed. The related system of
`TauCeti.CurrentAlgebra.infinitesimalOperLift` is over the gauge transformations between opers over
`K[ε]` which are the identity modulo `ε`, and uses differentials with constant coefficients.

## Main definitions

* `TauCeti.CurrentAlgebra.SugawaraOperFlowGroupoid a he`: the groupoid of flows for the multiple
  `-(6 / (a dim L))` of the Poisson bracket for which the Sugawara homomorphism is a Poisson map.
* `TauCeti.CurrentAlgebra.operFlowCocycle`: the first-order cocycle of the derivations `D_ξ`.
* `TauCeti.CurrentAlgebra.operFlowLift`: the coherent equivariant lift given by it.

## Main results

* `TauCeti.CurrentAlgebra.firstOrderCharacter_isomonodromyOperCharacter`: the derivation `D_ξ` moves
  the central character along the flow of `ξ`.
* `TauCeti.CurrentAlgebra.firstOrderCharacter_lie_isomonodromyOperCharacter` and
  `TauCeti.CurrentAlgebra.firstOrderCharacter_completedKoszulBracket`: the derivations `⁅D_ξ, D_η⁆`
  and `D_⟦ξ, η⟧` move the central character along the commutator path of the flows of `ξ` and `η`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006 ([arXiv:math/0508382](https://arxiv.org/abs/math/0508382)), §7.4, for the action
  of the Lie algebroid of the isomonodromy groupoid of opers by outer derivations.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Derivation
open TauCeti TauCeti.derivationLieAlgebra TauCeti.HopfAlgebra TauCeti.LaurentCoordinateAlgebra
  TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The Lie bracket of derivations is the commutator of endomorphisms.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe w v u

variable {K : Type u} [Field K] {S : Type v} [CommRing S] [Algebra K S] [Invertible (2 : S)]

/-- **The groupoid of first-order flows of opers at the critical level** for `SL₂`, for a scalar
`e` of square zero: the flows are those for the multiple `-(6 / (a dim L))` of the Poisson bracket
on the functions on opers, for which the Sugawara homomorphism is a Poisson map. -/
abbrev SugawaraOperFlowGroupoid (a : K) {e : S} (he : e * e = 0) : Type v :=
  OperFlowGroupoid (-(6 / (a * Module.finrank K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))) he

variable [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))
  (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))
  {e : S} (he : e * e = 0)

/-- The central character `χ_p : Z → S` of an oper `p` over `S`, as a function on the objects of the
groupoid of flows. -/
-- Written with the functor to the isomonodromy groupoid, so that pulling back the family of
-- critical categories over that groupoid gives these characters.
abbrev operFlowCharacter (p : SugawaraOperFlowGroupoid a he) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S :=
  isomonodromyOperCharacter hΦ hΦs h ((OperFlowGroupoid.toIsomonodromyGroupoid _ he).obj p)

/-- The character of an object of the groupoid of flows is that of its coordinate. -/
theorem operFlowCharacter_eq (p : SugawaraOperFlowGroupoid a he) :
    operFlowCharacter hΦ hΦs h he p =
      specialLinearTwoOperCharacter h ((OperFlowGroupoid.objEquiv _ he).symm p) :=
  -- The functor to the isomonodromy groupoid sends `p` to the oper with its coordinate, by
  -- definition.
  isomonodromyOperCharacter_objEquiv hΦ hΦs h _

variable [Invertible (2 : K)]

/-- **The derivation `D_ξ` moves the central character along the flow of `ξ`**: if the flow of `ξ`
for the scalar `e` carries the oper `x` to the oper `y`, then `χ_y = χ_x + e (χ_x ∘ D_ξ)`. -/
theorem firstOrderCharacter_isomonodromyOperCharacter (ξ : CompletedDifferential Unit K)
    {x y : S⸨X⸩} (hxy : operFlow (-(6 / (a * Module.finrank K
      (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))) e ξ x = y) :
    (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a)
      (completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) ξ)).firstOrderCharacter e he
          (isomonodromyOperCharacter hΦ hΦs h (IsomonodromyGroupoid.objEquiv _ _ x)) =
      isomonodromyOperCharacter hΦ hΦs h (IsomonodromyGroupoid.objEquiv _ _ y) := by
  subst hxy
  rw [isomonodromyOperCharacter_objEquiv, isomonodromyOperCharacter_objEquiv]
  exact firstOrderCharacter_operCentralCharacter_eq_operFlow h _ he
    (sugawaraOuterDerivationHom_ofCompletedDifferential hΦ hΦs h ξ).symm x

local notation "c" => -(6 / (a * Module.finrank K
  (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)
local notation "⟦" ξ ", " η "⟧" => PoissonBracket.completedKoszulBracket
  (c • completedOperPoisson K) (continuous_smul_completedOperPoisson K c) ξ η
local notation "χ_" => isomonodromyOperCharacter hΦ hΦs h

/-- **The derivation `⁅D_ξ, D_η⁆` moves the central character along the commutator path**: for the
scalar `e f` it carries the character of `p` to that of the endpoint of the four flows. -/
theorem firstOrderCharacter_lie_isomonodromyOperCharacter {f : S} (hf : f * f = 0)
    (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩) :
    (restrictCenter K Û ⁅(D₀ ξ : derivationLieAlgebra K Û), (D₀ η : derivationLieAlgebra K Û)⁆
      ).firstOrderCharacter (e * f) (by rw [mul_mul_mul_comm, he, zero_mul])
        (χ_ (IsomonodromyGroupoid.objEquiv _ _ p)) =
      χ_ (IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p))))) := by
  rw [isomonodromyOperCharacter_objEquiv, isomonodromyOperCharacter_objEquiv]
  exact firstOrderCharacter_lie_operCentralCharacter h _ he hf
    (sugawaraOuterDerivationHom_ofCompletedDifferential hΦ hΦs h ξ).symm
    (sugawaraOuterDerivationHom_ofCompletedDifferential hΦ hΦs h η).symm p

/-- The derivation `D_⟦ξ, η⟧` moves the central character along the commutator path of `ξ` and `η`,
as `⁅D_ξ, D_η⁆` does. -/
theorem firstOrderCharacter_completedKoszulBracket {f : S} (hf : f * f = 0)
    (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩) :
    (restrictCenter K Û (D₀ ⟦ξ, η⟧)).firstOrderCharacter (e * f)
        (by rw [mul_mul_mul_comm, he, zero_mul]) (χ_ (IsomonodromyGroupoid.objEquiv _ _ p)) =
      χ_ (IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p))))) :=
  firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h _ _
    (operFlow_commutator ξ η p he hf _).symm

variable [Module.Finite K S]

attribute [local instance] specialLinearTwoLoopAction

/-- **The first-order cocycle of the flows of opers**, for the Lie algebra of `SL₂`: the derivation
`D_ξ` of `Û` for each differential `ξ`, with the corrections `b (g, ξ)` for the loops `g` of `SL₂`
with coefficients in `S`. -/
-- Exposed so that transport along the arrow of `ξ` is by definition restriction of scalars along
-- `1 + e D_ξ`.
@[expose] def operFlowCocycle :
    FirstOrderCocycle (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a) e he
      (operFlowCharacter hΦ hΦs h he) where
  derivation f := completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
    (tendsto_sugawaraOperLift hΦ hΦs h) (OperFlowGroupoid.differential f)
  correction f := baseChangeLoopOperCorrection S h (OperFlowGroupoid.differential f)
  continuous_derivation f := continuousDerivationLieAlgebra.continuous _
  isInnerCorrection f :=
    isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_specialLinear h _
  firstOrderCharacter_eq f :=
    firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h he _
      (OperFlowGroupoid.operFlow_differential f)
  derivation_comp f g := by simp
  correction_comp f g := by
    rw [OperFlowGroupoid.differential_comp]
    exact funext fun _ ↦ baseChangeLoopOperCorrection_add ..

variable {he} in
/-- The derivation of an arrow `ξ` in the cocycle is `D_ξ`. -/
@[simp]
theorem operFlowCocycle_derivation {p q : SugawaraOperFlowGroupoid a he} (f : p ⟶ q) :
    (operFlowCocycle hΦ hΦs h he).derivation f =
      completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) (OperFlowGroupoid.differential f) :=
  rfl

variable {he} in
/-- The corrections of an arrow `ξ` in the cocycle are the elements `b (g, ξ)`. -/
@[simp]
theorem operFlowCocycle_correction {p q : SugawaraOperFlowGroupoid a he} (f : p ⟶ q) :
    (operFlowCocycle hΦ hΦs h he).correction f =
      baseChangeLoopOperCorrection S h (OperFlowGroupoid.differential f) :=
  rfl

/-- **The coherent lift of the critical categories along the flows of opers**: the equivalences
`C(p) ≌ C(q)` given by restriction of scalars along `1 + e D_ξ`, for the differentials `ξ` whose
flow carries `p` to `q`, with their composition isomorphisms, equivariant for the twists by loops of
`SL₂` with coefficients in `S`. -/
-- An abbreviation, so that the results on `FirstOrderCocycle.lift` apply to it, for instance that
-- it is linear over `S`.
abbrev operFlowLift :
    EquivariantGroupoidLift (SugawaraOperFlowGroupoid a he) fun p ↦
      MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer S⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{w}
          (operFlowCharacter hΦ hΦs h he p)).FullSubcategory :=
  (operFlowCocycle hΦ hΦs h he).lift
    isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center

variable {he} in
/-- Restriction of scalars along `1 + e D_ξ` is equivariant for the loops of `SL₂` with coefficients
in `S`, through the corrections `b (g, ξ)`. -/
-- An abbreviation, as `FirstOrderCocycle.leftLinearTransport`.
abbrev leftLinearOperFlowCocycleTransport {p q : SugawaraOperFlowGroupoid a he} (f : p ⟶ q) :
    ((operFlowCocycle hΦ hΦs h he).transport.{w} f).functor.LeftLinear
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) :=
  (operFlowCocycle hΦ hΦs h he).leftLinearTransport
    isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center f

end TauCeti.CurrentAlgebra
