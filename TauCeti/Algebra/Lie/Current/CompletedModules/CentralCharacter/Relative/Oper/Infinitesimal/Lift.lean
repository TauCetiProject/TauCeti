/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Lift
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Sugawara
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.OperFamily
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.FirstOrder.Basic
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.SpecialLinear

/-!
# The coherent lift of the critical categories along infinitesimal arrows of opers

Let `K` be a field of characteristic zero and `Û` the completed enveloping algebra at the critical
level, with center `Z`. The Laurent series `p` over the dual numbers `K[ε]` are the coordinates of
the `PGL₂`-opers over `K[ε]`, with central characters `χ_p : Z → K[ε]` and critical categories
`C(p)`: the modules over `K[ε] ⊗ Û` which are discrete over `Û` and on which `Z` acts through `χ_p`.
The *infinitesimal arrows* `f : p ⟶ q` are the gauge transformations between opers over `K[ε]` which
are the identity modulo `ε` (`TauCeti.ProjectiveGeneralLinear.InfinitesimalOperGroupoid`). They are
determined by labels `v_f ∈ K⸨X⸩`, which are additive for composition.

An infinitesimal arrow determines an outer derivation of `Û` only through the values at `p` of
differentials on the space of opers, and a derivation representing it only up to inner derivations
(`TauCeti.CurrentAlgebra.IsInfinitesimalArrowLift`). This file makes a choice which is additive on
the nose: the differential `ξ_f` with *constant coefficients* whose value at every oper is the
multiple `-(a dim L / 6) v_f` of the label, and the derivation `D_f` of `Û` attached to it by the
lifts of the Segal--Sugawara modes. Since `ξ_f` is linear in the label, `D_{f ≫ g} = D_f + D_g`.
For `SL₂`, the elements `b (g, ξ_f)` of `K[ε] ⊗ Û` which measure how a loop `g` moves `D_f` are
additive as well. So restriction of scalars along `1 + ε D_f` defines a coherent system of
`K[ε]`-linear equivalences `C(p) ≌ C(q)`, equivariant for the loops of `SL₂` with coefficients in
`K[ε]`. No conjecture is assumed. The arrows which are not the identity modulo `ε` are not covered.

## Main definitions

* `TauCeti.CurrentAlgebra.infinitesimalArrowDifferential`,
  `TauCeti.CurrentAlgebra.infinitesimalArrowDerivation`: the differential `ξ_f` and the derivation
  `D_f` of an infinitesimal arrow.
* `TauCeti.CurrentAlgebra.infinitesimalOperCocycle`: the first-order cocycle of the `D_f` and the
  corrections `b (g, ξ_f)`, for `SL₂`.
* `TauCeti.CurrentAlgebra.infinitesimalOperLift`: the coherent equivariant lift.

## Main results

* `TauCeti.CurrentAlgebra.isInfinitesimalArrowLift_infinitesimalArrowDerivation`: the derivation
  `D_f` lies over `f`.
* `TauCeti.CurrentAlgebra.infinitesimalArrowDerivation_comp`: the equation `D_{f ≫ g} = D_f + D_g`.
* `TauCeti.CurrentAlgebra.infinitesimalOperLiftTransportIso`: transport in the lift along `f` is
  restriction of scalars along `1 + ε D_f`, equivariantly and compatibly with composition
  (`TauCeti.CurrentAlgebra.infinitesimalOperLiftTransportIso_transportComp_hom_app`).
* `TauCeti.CurrentAlgebra.exists_infinitesimalOperCocycle_transport_iso`: for any other derivation
  `D` over `f`, restriction of scalars along `1 + ε D` is isomorphic to this transport, by
  multiplication by `1 + ε ⊗ b` for some `b` in `Û`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the action of the Lie algebroid of the isomonodromy groupoid of opers
  by outer derivations.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §10.1 and §10.3, for the conjectural
  equivalences between the categories attached to gauge equivalent opers.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TrivSqZeroExt
open TauCeti TauCeti.derivationLieAlgebra TauCeti.HopfAlgebra TauCeti.LaurentCoordinateAlgebra
  TauCeti.ProjectiveGeneralLinear
open scoped DualNumber LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The Lie bracket of derivations is the commutator of endomorphisms.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

universe w u

section Derivation

variable {K : Type u} {L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  [Invertible (2 : K)]

variable (L a) in
/-- **The differential `ξ_f` of an infinitesimal arrow of opers**: the differential on the space of
opers with constant coefficients whose value at every oper is the multiple `-(a dim L / 6) v` of the
label `v` of `f`. -/
def infinitesimalArrowDifferential {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    CompletedDifferential Unit K :=
  CompletedDifferential.const fun _ ↦
    (-(6 / (a * Module.finrank K L)))⁻¹ • InfinitesimalOperGroupoid.label f

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
variable (L a) in
/-- The differential of an infinitesimal arrow is the one with constant coefficients
`-(a dim L / 6) v`, for the label `v` of the arrow. -/
theorem infinitesimalArrowDifferential_def {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    infinitesimalArrowDifferential L a f = CompletedDifferential.const fun _ ↦
      (-(6 / (a * Module.finrank K L)))⁻¹ • InfinitesimalOperGroupoid.label f :=
  (rfl)

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- The differential of an identity is zero. -/
@[simp]
theorem infinitesimalArrowDifferential_id (p : InfinitesimalOperGroupoid K K) :
    infinitesimalArrowDifferential L a (𝟙 p) = 0 := by
  rw [infinitesimalArrowDifferential, InfinitesimalOperGroupoid.label_id, smul_zero]
  exact map_zero _

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- The differentials of infinitesimal arrows are additive for composition. -/
@[simp]
theorem infinitesimalArrowDifferential_comp {p q r : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) (g : q ⟶ r) :
    infinitesimalArrowDifferential L a (f ≫ g) =
      infinitesimalArrowDifferential L a f + infinitesimalArrowDifferential L a g := by
  rw [infinitesimalArrowDifferential, InfinitesimalOperGroupoid.label_comp, smul_add]
  exact map_add _ _ _

omit [CharZero K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- The differential of an inverse is the negative. -/
@[simp]
theorem infinitesimalArrowDifferential_inv {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    infinitesimalArrowDifferential L a (CategoryTheory.inv f) =
      -infinitesimalArrowDifferential L a f :=
  eq_neg_of_add_eq_zero_right <| by
    rw [← infinitesimalArrowDifferential_comp, IsIso.hom_inv_id, infinitesimalArrowDifferential_id]

variable (h : (2 * a) • Φ = killingForm K L)

omit [FiniteDimensional K L] in
include h in
/-- The label of an infinitesimal arrow is the multiple `-(6 / (a dim L))` of the value of its
differential at any oper over `K`. -/
theorem smul_valueAt_infinitesimalArrowDifferential [Nontrivial L]
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q)
    {r : Unit → K⸨X⸩} (hr : ∃ N, IsPoleBound r N) :
    -(6 / (a * Module.finrank K L)) • (infinitesimalArrowDifferential L a f).valueAt r hr () =
      InfinitesimalOperGroupoid.label f := by
  rw [infinitesimalArrowDifferential, CompletedDifferential.valueAt_const]
  ext n
  rw [HahnSeries.coeff_smul, HahnSeries.map_coeff, HahnSeries.coeff_smul, Algebra.ofId_apply,
    Algebra.algebraMap_self_apply, smul_inv_smul₀ (neg_six_div_mul_finrank_ne_zero h)]

variable (hΦ hΦs)

/-- **The derivation `D_f` of an infinitesimal arrow of opers**: the continuous derivation of `Û`
attached to the differential `ξ_f` by the lifts of the normalized Sugawara modes. -/
def infinitesimalArrowDerivation {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    continuousDerivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a) :=
  completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
    (tendsto_sugawaraOperLift hΦ hΦs h) (infinitesimalArrowDifferential L a f)

omit [CharZero K] in
/-- The derivation `D_f` is the one attached to the differential `ξ_f` by the lifts of the
normalized Sugawara modes. -/
theorem infinitesimalArrowDerivation_def {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    infinitesimalArrowDerivation hΦ hΦs h f =
      completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
        (tendsto_sugawaraOperLift hΦ hΦs h) (infinitesimalArrowDifferential L a f) :=
  (rfl)

omit [CharZero K] in
/-- The derivation of an identity is zero. -/
@[simp]
theorem infinitesimalArrowDerivation_id (p : InfinitesimalOperGroupoid K K) :
    infinitesimalArrowDerivation hΦ hΦs h (𝟙 p) = 0 := by
  rw [infinitesimalArrowDerivation_def, infinitesimalArrowDifferential_id, map_zero]

omit [CharZero K] in
/-- **The derivations of infinitesimal arrows are additive for composition**:
`D_{f ≫ g} = D_f + D_g`. -/
@[simp]
theorem infinitesimalArrowDerivation_comp {p q r : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) (g : q ⟶ r) :
    infinitesimalArrowDerivation hΦ hΦs h (f ≫ g) =
      infinitesimalArrowDerivation hΦ hΦs h f + infinitesimalArrowDerivation hΦ hΦs h g := by
  simp only [infinitesimalArrowDerivation_def, infinitesimalArrowDifferential_comp, map_add]

omit [CharZero K] in
/-- The derivation of an inverse is the negative. -/
@[simp]
theorem infinitesimalArrowDerivation_inv {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    infinitesimalArrowDerivation hΦ hΦs h (CategoryTheory.inv f) =
      -infinitesimalArrowDerivation hΦ hΦs h f := by
  rw [infinitesimalArrowDerivation_def, infinitesimalArrowDifferential_inv, map_neg,
    infinitesimalArrowDerivation_def]

/-- The derivation `D_f` lies over the arrow `f`. -/
theorem isInfinitesimalArrowLift_infinitesimalArrowDerivation [Nontrivial L] {p p' : K[ε]⸨X⸩}
    (f : InfinitesimalOperGroupoid.objEquiv K K p ⟶ InfinitesimalOperGroupoid.objEquiv K K p') :
    IsInfinitesimalArrowLift hΦ hΦs h (p := p) (p' := p') f.hom
      (infinitesimalArrowDerivation hΦ hΦs h f) := by
  refine (isInfinitesimalArrowLift_iff h).2 ⟨infinitesimalArrowDifferential L a f,
    (sugawaraOuterDerivationHom_ofCompletedDifferential hΦ hΦs h _).symm, ?_⟩
  rw [smul_valueAt_infinitesimalArrowDifferential h]
  exact (InfinitesimalOperGroupoid.gauge_hom_eq_infinitesimalOperLoop_label f).trans <|
    congrArg (fun r ↦ (infinitesimalOperLoop K r (InfinitesimalOperGroupoid.label f)).val)
      (InfinitesimalOperGroupoid.reduction_objEquiv p)

variable [Nontrivial L] (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))

variable {hΦ hΦs} in
/-- A derivation over an infinitesimal arrow carries the central character of the source to that of
the target, for the characters as functions on the groupoid of infinitesimal arrows. -/
theorem IsInfinitesimalArrowLift.firstOrderCharacter_objEquiv_symm {p p' : K[ε]⸨X⸩}
    {f : InfinitesimalOperGroupoid.objEquiv K K p ⟶ InfinitesimalOperGroupoid.objEquiv K K p'}
    {D : continuousDerivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}
    (hD : IsInfinitesimalArrowLift hΦ hΦs h (p := p) (p' := p') f.hom D) :
    (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a) D).firstOrderCharacter ε
        DualNumber.eps_mul_eps (operCentralCharacter h hs ((InfinitesimalOperGroupoid.objEquiv
          K K).symm (InfinitesimalOperGroupoid.objEquiv K K p))) =
      operCentralCharacter h hs ((InfinitesimalOperGroupoid.objEquiv K K).symm
        (InfinitesimalOperGroupoid.objEquiv K K p')) := by
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hD.firstOrderCharacter_eq h hs

/-- The derivation `D_f` carries the central character of the source of `f` to that of the target:
`χ_q = χ_p + ε (χ_p ∘ D_f)`. -/
theorem firstOrderCharacter_infinitesimalArrowDerivation {p q : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) :
    (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a)
      (infinitesimalArrowDerivation hΦ hΦs h f)).firstOrderCharacter ε DualNumber.eps_mul_eps
        (operCentralCharacter h hs ((InfinitesimalOperGroupoid.objEquiv K K).symm p)) =
      operCentralCharacter h hs ((InfinitesimalOperGroupoid.objEquiv K K).symm q) := by
  obtain ⟨p, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective p
  obtain ⟨q, rfl⟩ := (InfinitesimalOperGroupoid.objEquiv K K).surjective q
  exact (isInfinitesimalArrowLift_infinitesimalArrowDerivation hΦ hΦs h
    f).firstOrderCharacter_objEquiv_symm h hs

end Derivation

section SpecialLinear

open TauCeti.SpecialLinear

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))
  (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))

/-- The central character `χ_p : Z → K[ε]` of an oper `p` over the dual numbers, as a function on
the objects of the groupoid of infinitesimal arrows. -/
abbrev infinitesimalOperCharacter (p : InfinitesimalOperGroupoid K K) :
    Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K[ε] :=
  specialLinearTwoOperCharacter h ((InfinitesimalOperGroupoid.objEquiv K K).symm p)

/-- The twisting action of the loops of `SL₂` with coefficients in `K[ε]` on the critical category
`C(p)` of an oper `p` over `K[ε]`. -/
abbrev infinitesimalOperLoopAction (p : InfinitesimalOperGroupoid K K) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{w}
        (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory :=
  relativeDiscreteCentralCharacterMonoidalLeftActionLoop.{w} (infinitesimalOperCharacter hΦ hΦs h p)
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center

attribute [local instance] infinitesimalOperLoopAction

variable [Invertible (2 : K)]

/-- **The first-order cocycle of the infinitesimal arrows of opers**, for the Lie algebra of `SL₂`:
the derivations `D_f` of `Û`, with the corrections `b (g, ξ_f)` for the loops `g` of `SL₂` with
coefficients in `K[ε]`. -/
def infinitesimalOperCocycle :
    FirstOrderCocycle (baseChangeLoopCompletedEnvelopingRingAut K[ε] hΦ hΦs a) ε
      DualNumber.eps_mul_eps (infinitesimalOperCharacter hΦ hΦs h) where
  derivation f := infinitesimalArrowDerivation hΦ hΦs h f
  correction f := baseChangeLoopOperCorrection K[ε] h (infinitesimalArrowDifferential _ a f)
  continuous_derivation f := continuousDerivationLieAlgebra.continuous _
  isInnerCorrection f :=
    isInnerCorrection_baseChange_completedLevelDividedDerivation_sugawaraOperLift_specialLinear h _
  firstOrderCharacter_eq f := firstOrderCharacter_infinitesimalArrowDerivation hΦ hΦs h _ f
  derivation_comp f g :=
    (congrArg Subtype.val (infinitesimalArrowDerivation_comp hΦ hΦs h f g)).trans
      (AddMemClass.coe_add _ _ _)
  correction_comp f g := funext fun c ↦ by
    rw [infinitesimalArrowDifferential_comp, baseChangeLoopOperCorrection_add,
      Pi.add_apply]

/-- The derivation of `f` in the cocycle is `D_f`. -/
@[simp]
theorem infinitesimalOperCocycle_derivation {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    (infinitesimalOperCocycle hΦ hΦs h).derivation f = infinitesimalArrowDerivation hΦ hΦs h f :=
  (rfl)

/-- The corrections of `f` in the cocycle are the elements `b (g, ξ_f)`. -/
@[simp]
theorem infinitesimalOperCocycle_correction {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    (infinitesimalOperCocycle hΦ hΦs h).correction f =
      baseChangeLoopOperCorrection K[ε] h (infinitesimalArrowDifferential
        (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))) a f) :=
  (rfl)

/-- **The coherent lift of the critical categories along infinitesimal arrows of opers**: the
equivalences `C(p) ≌ C(q)` given by restriction of scalars along `1 + ε D_f`, for the infinitesimal
arrows `f : p ⟶ q`, with their associative and unital composition isomorphisms, equivariant for the
twists by loops of `SL₂` with coefficients in `K[ε]`. -/
-- Exposed so that the lemmas on `FirstOrderCocycle.lift` can be stated for it.
@[expose] def infinitesimalOperLift :
    EquivariantGroupoidLift (InfinitesimalOperGroupoid K K) fun p ↦
      MonoidalLeftAction.pseudofunctor (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)
        (relativeDiscreteCentralCharacterModules.{w}
          (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory :=
  (infinitesimalOperCocycle hΦ hΦs h).lift
    isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center

/-- The coherent lift along infinitesimal arrows is the lift of the cocycle
`TauCeti.CurrentAlgebra.infinitesimalOperCocycle`. -/
theorem infinitesimalOperLift_eq_lift :
    infinitesimalOperLift.{w} hΦ hΦs h = (infinitesimalOperCocycle hΦ hΦs h).lift
      isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
      baseChangeLoopCompletedEnvelopingRingAut_algebraMap
      baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center :=
  rfl

/-- The coherent lift along infinitesimal arrows is linear over `K[ε]`. -/
instance isLinear_infinitesimalOperLift :
    (infinitesimalOperLift.{w} hΦ hΦs h).IsLinear K[ε] :=
  (infinitesimalOperCocycle hΦ hΦs h).isLinear_lift _ _ _

/-- Restriction of scalars along `1 + ε D_f` is equivariant for the loops of `SL₂` with coefficients
in `K[ε]`, through the corrections `b (g, ξ_f)`. -/
-- An abbreviation, as `FirstOrderCocycle.leftLinearTransport`.
abbrev leftLinearInfinitesimalOperCocycleTransport {p q : InfinitesimalOperGroupoid K K}
    (f : p ⟶ q) :
    ((infinitesimalOperCocycle hΦ hΦs h).transport.{w} f).functor.LeftLinear
      (Discrete (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)) :=
  (infinitesimalOperCocycle hΦ hΦs h).leftLinearTransport
    isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
    baseChangeLoopCompletedEnvelopingRingAut_algebraMap
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center f

attribute [local instance] leftLinearInfinitesimalOperCocycleTransport

/-- **Transport in the coherent lift along `f`** is restriction of scalars along `1 + ε D_f`. -/
def infinitesimalOperLiftTransportIso {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    (infinitesimalOperLift.{w} hΦ hΦs h).actionTransport f ≅
      ((infinitesimalOperCocycle hΦ hΦs h).transport.{w} f).functor :=
  (infinitesimalOperCocycle hΦ hΦs h).liftActionTransportIso _ _ _ f

/-- The identification of transport in the lift with restriction of scalars along `1 + ε D_f` is
equivariant. -/
instance isLeftLinear_infinitesimalOperLiftTransportIso_hom
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    NatTrans.IsLeftLinear (infinitesimalOperLiftTransportIso.{w} hΦ hΦs h f).hom
      (Discrete (Derivation.adjointFormStabilizer K[ε]⸨X⸩ Φ)) :=
  (infinitesimalOperCocycle hΦ hΦs h).isLeftLinear_liftActionTransportIso_hom _ _ _ f

/-- The identification of transport in the lift with restriction of scalars along `1 + ε D_f` is
the one for the lift of a first-order cocycle. -/
theorem infinitesimalOperLiftTransportIso_eq_liftActionTransportIso
    {p q : InfinitesimalOperGroupoid K K} (f : p ⟶ q) :
    infinitesimalOperLiftTransportIso.{w} hΦ hΦs h f =
      (infinitesimalOperCocycle hΦ hΦs h).liftActionTransportIso
        isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
        baseChangeLoopCompletedEnvelopingRingAut_algebraMap
        baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center f :=
  (rfl)

/-- The identification of transport in the lift with restriction of scalars along `1 + ε D_f` is
compatible with identities. -/
@[reassoc]
theorem infinitesimalOperLiftTransportIso_hom_app_comp_transportId
    (p : InfinitesimalOperGroupoid K K)
    (M : (relativeDiscreteCentralCharacterModules.{w}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    (infinitesimalOperLiftTransportIso.{w} hΦ hΦs h (𝟙 p)).hom.app M ≫
        ((infinitesimalOperCocycle hΦ hΦs h).transportId p).hom.app M =
      ((infinitesimalOperLift.{w} hΦ hΦs h).actionTransportId p).hom.app M := by
  rw [infinitesimalOperLiftTransportIso_eq_liftActionTransportIso]
  exact (infinitesimalOperCocycle hΦ hΦs h).liftActionTransportIso_hom_app_comp_transportId _ _ _
    p M

/-- The identification of transport in the lift with restriction of scalars along `1 + ε D_f` is
compatible with composition. -/
@[reassoc]
theorem infinitesimalOperLiftTransportIso_transportComp_hom_app
    {p q r : InfinitesimalOperGroupoid K K} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{w}
      (infinitesimalOperCharacter hΦ hΦs h p)).FullSubcategory) :
    ((infinitesimalOperLift.{w} hΦ hΦs h).actionTransportComp f g fg hfg).hom.app M ≫
        (infinitesimalOperLiftTransportIso.{w} hΦ hΦs h fg).hom.app M =
      ((infinitesimalOperLift.{w} hΦ hΦs h).actionTransport g).map
          ((infinitesimalOperLiftTransportIso.{w} hΦ hΦs h f).hom.app M) ≫
        (infinitesimalOperLiftTransportIso.{w} hΦ hΦs h g).hom.app
            (((infinitesimalOperCocycle hΦ hΦs h).transport.{w} f).functor.obj M) ≫
          ((infinitesimalOperCocycle hΦ hΦs h).transportComp f g fg hfg).hom.app M := by
  simp only [infinitesimalOperLiftTransportIso_eq_liftActionTransportIso]
  exact (infinitesimalOperCocycle hΦ hΦs h).liftActionTransportIso_transportComp_hom_app _ _ _
    f g fg hfg M

/-- **Transport along any derivation over `f` is isomorphic to the transport of the cocycle along
`f`.** Let `D` be a continuous derivation over the arrow `f`, in the sense of
`TauCeti.CurrentAlgebra.IsInfinitesimalArrowLift`. There is an element `b` of `Û` such that
multiplication by `1 + ε ⊗ b` is an isomorphism from `T(D_f)` to restriction of scalars along
`1 + ε D`. The isomorphism is not claimed to be equivariant for the loops of `SL₂`. -/
theorem exists_infinitesimalOperCocycle_transport_iso {p p' : K[ε]⸨X⸩}
    (f : InfinitesimalOperGroupoid.objEquiv K K p ⟶ InfinitesimalOperGroupoid.objEquiv K K p')
    {D : continuousDerivationLieAlgebra K (CompletedEnveloping Φ hΦ hΦs a)}
    (hD : IsInfinitesimalArrowLift hΦ hΦs h (p := p) (p' := p') f.hom D) :
    ∃ (b : CompletedEnveloping Φ hΦ hΦs a)
      (i : ((infinitesimalOperCocycle hΦ hΦs h).transport.{w} f).functor ≅
        (firstOrderTransport.{w} ε DualNumber.eps_mul_eps
          (mem_continuousDerivationLieAlgebra.1 D.property)
          (hD.firstOrderCharacter_objEquiv_symm h _)).functor),
      ∀ (M : (relativeDiscreteCentralCharacterModules.{w} (infinitesimalOperCharacter hΦ hΦs h
          (InfinitesimalOperGroupoid.objEquiv K K p))).FullSubcategory) (m : M.obj),
        (i.hom.app M).hom.hom m =
          (1 + ε ⊗ₜ[K] b : K[ε] ⊗[K] CompletedEnveloping Φ hΦ hΦs a) • m := by
  -- The characters are those of `p` and `p'` only up to a propositional equality.
  have key {χ χ' : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K[ε]}
      (hp : specialLinearTwoOperCharacter h p = χ) (hp' : specialLinearTwoOperCharacter h p' = χ')
      (h₁ : (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a)
        (infinitesimalArrowDerivation hΦ hΦs h f)).firstOrderCharacter ε
          DualNumber.eps_mul_eps χ = χ')
      (h₂ : (restrictCenter K (CompletedEnveloping Φ hΦ hΦs a) D).firstOrderCharacter ε
        DualNumber.eps_mul_eps χ = χ') :
      ∃ (b : CompletedEnveloping Φ hΦ hΦs a)
        (i : (firstOrderTransport.{w} ε DualNumber.eps_mul_eps (mem_continuousDerivationLieAlgebra.1
            (infinitesimalArrowDerivation hΦ hΦs h f).property) h₁).functor ≅
          (firstOrderTransport.{w} ε DualNumber.eps_mul_eps
            (mem_continuousDerivationLieAlgebra.1 D.property) h₂).functor),
        ∀ (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (m : M.obj),
          (i.hom.app M).hom.hom m =
            (1 + ε ⊗ₜ[K] b : K[ε] ⊗[K] CompletedEnveloping Φ hΦ hΦs a) • m := by
    subst hp hp'
    exact (isInfinitesimalArrowLift_infinitesimalArrowDerivation hΦ hΦs h f).exists_transport_iso
      h _ hD
  -- The transport of the cocycle along `f` is by definition `firstOrderTransport` for its
  -- derivation, which is `D_f` by `infinitesimalOperCocycle_derivation`.
  exact key (by rw [infinitesimalOperCharacter, Equiv.symm_apply_apply])
    (by rw [infinitesimalOperCharacter, Equiv.symm_apply_apply]) _ _

end SpecialLinear

end TauCeti.CurrentAlgebra
