/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Mixed.Lift
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.Oper.Flow.Comparison

/-!
# The mixed second-order comparison for lifts of the critical categories of opers

Let `K` be a field of characteristic zero, `S` a finite-dimensional commutative `K`-algebra and `M`
a lift of the critical categories `C(p)` for `SL₂` over all gauge transformations between
`PGL₂`-opers over `S`, for example the value over a local Artinian algebra of a relative lift. Let
`e` and `f` be scalars of square zero in `S`, for example `e = ε` and `f = η` in
`S = K[ε, η]/(ε², η²)`. A first-order comparison for `M` at `e` identifies the transport of `M`
along the gauge transformation of the flow of a differential `ξ`, for the scalar `e`, with
restriction of scalars along `1 + e D_ξ`
(`TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison`).

This file derives the second-order comparison from first-order comparisons at `e` and at `f`. Follow
the gauge transformations of the flows of `ξ` for `e`, of `η` for `f`, and then of `-ξ` and `-η`.
Transport of `M` along the composite is identified with the mixed transport `T(ξ, η)`, the
successive restriction of scalars along `X, Y, X⁻¹, Y⁻¹` for `X = 1 + e D_ξ` and `Y = 1 + f D_η`,
which is restriction along `1 + e f ⁅D_ξ, D_η⁆`. The identification is equivariant for the loops of
`SL₂` with coefficients in `S`.

The composite gauge transformation is also that of the flow of the bracket `⟦ξ, η⟧` for the scalar
`e f`. So a first-order comparison at `e f` identifies transport of `M` along it with restriction
along `1 + e f D_⟦ξ, η⟧`, and the lift `M` gives an equivariant isomorphism `T(⟦ξ, η⟧) ≅ T(ξ, η)`.
On the other hand `⁅D_ξ, D_η⁆ = D_⟦ξ, η⟧ + ad (w ξ η)` for elements `w ξ η` of `Û`, which are
determined up to the center, and multiplication by `1 + e f ⊗ w ξ η` is an isomorphism between the
same functors. Fix such elements. Three first-order comparisons are *compatible with the bracket*
through `w` if for all `ξ`, `η` and `p` the isomorphism given by the lift is the one for `w ξ η`.
This is a condition on the comparisons and on `w`: adding central elements `z ξ η` to `w` multiplies
the second isomorphism by the central automorphism `1 + e f χ_p(z ξ η)`, for the character `χ_p` of
`p`. It is not claimed that a lift with such comparisons exists.

## Main definitions

All of them are in the namespace `TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison`.

* `commutatorTransportIso`: transport of the lift along the commutator path is mixed transport.
* `bracketTransportIso`: the isomorphism `T(⟦ξ, η⟧) ≅ T(ξ, η)` given by the lift.
* `IsBracketCompatible`: the compatibility with the bracket, through given elements `w ξ η`.

## Main results

* `isLeftLinear_commutatorTransportIso_hom` and `isLeftLinear_bracketTransportIso_hom`, in the same
  namespace: these isomorphisms are equivariant.
* `isBracketCompatible_iff`, in the same namespace: the compatibility says that the isomorphism
  given by the lift is multiplication by `1 + e f ⊗ w ξ η`.
* `isBracketCompatible_add_center_iff`, in the same namespace: if it holds for `w`, it holds for
  `w + z`, with `z` central, exactly when the scalars `e f χ_p(z ξ η)` act as zero.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006 ([arXiv:math/0508382](https://arxiv.org/abs/math/0508382)), §4.2–4.3 and 7.4, for
  the Lie algebroid of the isomonodromy groupoid of opers and its action by outer derivations.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §10.1 and §10.3, for the conjectural
  equivalences between the categories attached to gauge equivalent opers.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Derivation
open TauCeti.Deformation TauCeti.derivationLieAlgebra TauCeti.LaurentCoordinateAlgebra
  TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
open scoped LaurentSeries TensorProduct ModuleCat.Algebra

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra
-- The Lie bracket of derivations is the commutator of endomorphisms.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison

universe w v u

variable {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  {h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {S : Type v} [CommRing S] [Algebra K S] [Module.Finite K S]
  {M : IsomonodromyOperLift.{w} hΦ hΦs h S} [Invertible (2 : K)] [Invertible (2 : S)] {e f : S}
  {he : e * e = 0} {hf : f * f = 0}

local notation "c" => -(6 / (a * Module.finrank K
  (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))))
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)
attribute [local instance] specialLinearTwoLoopAction

local notation "⟦" ξ ", " η "⟧" => PoissonBracket.completedKoszulBracket
  (c • completedOperPoisson K) (continuous_smul_completedOperPoisson K c) ξ η
local notation "χ_" => isomonodromyOperCharacter hΦ hΦs h

variable (φ : FlowComparison M he) (ψ : FlowComparison M hf) (ξ η : CompletedDifferential Unit K)
  (p : S⸨X⸩)

omit [Module.Finite K S] in
variable (hΦ hΦs h) in
/-- **The derivation `⁅D_ξ, D_η⁆` moves the central character along the commutator path**: for the
scalar `e f` it carries the character of `p` to that of the endpoint of the four flows. -/
theorem firstOrderCharacter_lie_isomonodromyOperCharacter (he : e * e = 0) (hf : f * f = 0)
    (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩) :
    (restrictCenter K Û ⁅(D₀ ξ : derivationLieAlgebra K Û), (D₀ η : derivationLieAlgebra K Û)⁆
      ).firstOrderCharacter (e * f) (by rw [mul_mul_mul_comm, he, zero_mul])
        (χ_ (IsomonodromyGroupoid.objEquiv _ _ p)) =
      χ_ (IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p))))) := by
  rw [isomonodromyOperCharacter, isomonodromyOperCharacter, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact firstOrderCharacter_lie_operCentralCharacter h _ he hf
    (sugawaraOuterDerivationHom_ofCompletedDifferential hΦ hΦs h ξ).symm
    (sugawaraOuterDerivationHom_ofCompletedDifferential hΦ hΦs h η).symm p

/-- **Transport of the lift along the commutator path is mixed transport.** Let `g` be the composite
of the gauge transformations of the flows of `ξ`, `η`, `-ξ` and `-η`, for the scalars `e` and `f` in
turn. First-order comparisons at `e` and at `f` identify the transport of the lift along `g` with
the mixed transport `T(ξ, η)`. -/
def commutatorTransportIso
    (g : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation K S) (operTangent K) p ⟶
      IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p)))))
    (hg : cotangentOperArrow c ξ p he ≫ cotangentOperArrow c η _ hf ≫
      cotangentOperArrow c (-ξ) _ he ≫ cotangentOperArrow c (-η) _ hf = g) :
    M.actionTransport g ≅ mixedTransportOperSpecialLinear.{w} h he ξ hf η
      (firstOrderCharacter_lie_isomonodromyOperCharacter hΦ hΦs h he hf ξ η p) :=
  actionTransportIsoMixedTransport he hf _ (φ.arrowTransportIso ξ rfl) (ψ.arrowTransportIso η rfl)
    (φ.arrowTransportIso ξ (operFlow_operFlow_neg _ _ _ he))
    (ψ.arrowTransportIso η (operFlow_operFlow_neg _ _ _ hf)) g
    ((operFlowArrow_comp_comp_inv_comp_inv _ he hf ξ η p).trans hg)

/-- The identification of transport along the commutator path is the general one of
`TauCeti.derivationLieAlgebra.actionTransportIsoMixedTransport`, for the identifications of
transport along the four flows. -/
theorem commutatorTransportIso_eq
    (g : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation K S) (operTangent K) p ⟶
      IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p)))))
    (hg : cotangentOperArrow c ξ p he ≫ cotangentOperArrow c η _ hf ≫
      cotangentOperArrow c (-ξ) _ he ≫ cotangentOperArrow c (-η) _ hf = g) :
    commutatorTransportIso φ ψ ξ η p g hg =
      actionTransportIsoMixedTransport he hf _ (φ.arrowTransportIso ξ rfl)
        (ψ.arrowTransportIso η rfl) (φ.arrowTransportIso ξ (operFlow_operFlow_neg _ _ _ he))
        (ψ.arrowTransportIso η (operFlow_operFlow_neg _ _ _ hf)) g
        ((operFlowArrow_comp_comp_inv_comp_inv _ he hf ξ η p).trans hg) :=
  (rfl)

/-- The identification of transport along the commutator path with mixed transport is equivariant
for the loops of `SL₂` with coefficients in `S`. -/
theorem isLeftLinear_commutatorTransportIso_hom
    (g : IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation K S) (operTangent K) p ⟶
      IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p)))))
    (hg : cotangentOperArrow c ξ p he ≫ cotangentOperArrow c η _ hf ≫
      cotangentOperArrow c (-ξ) _ he ≫ cotangentOperArrow c (-η) _ hf = g) :
    letI := leftLinearMixedTransportOperSpecialLinear.{w} h he ξ hf η
      (firstOrderCharacter_lie_isomonodromyOperCharacter hΦ hΦs h he hf ξ η p)
    NatTrans.IsLeftLinear (commutatorTransportIso φ ψ ξ η p g hg).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) := by
  have h₁ := φ.isLeftLinear_arrowTransportIso_hom ξ (x := p) rfl
  have h₂ := ψ.isLeftLinear_arrowTransportIso_hom η (x := operFlow c e ξ p) rfl
  have h₃ := φ.isLeftLinear_arrowTransportIso_hom ξ
    (operFlow_operFlow_neg c ξ (operFlow c f η (operFlow c e ξ p)) he)
  have h₄ := ψ.isLeftLinear_arrowTransportIso_hom η
    (operFlow_operFlow_neg c η (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p))) hf)
  rw [leftLinearFirstOrderTransportOperSpecialLinear_eq] at h₁ h₂ h₃ h₄
  rw [leftLinearMixedTransportOperSpecialLinear_eq, commutatorTransportIso_eq]
  exact isLeftLinear_actionTransportIsoMixedTransport_hom he hf _ _ _ _ _ g _ _ _ h₁ h₂ h₃ h₄

/-! ### The bracket -/

section Bracket

variable {hef : e * f * (e * f) = 0} (ω : FlowComparison M hef)

variable (hΦ hΦs h) in
omit [Module.Finite K S] in
/-- The derivation `D_⟦ξ, η⟧` moves the central character along the commutator path of `ξ` and `η`,
as `⁅D_ξ, D_η⁆` does. -/
theorem firstOrderCharacter_completedKoszulBracket (he : e * e = 0) (hf : f * f = 0)
    (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩) :
    (restrictCenter K Û (D₀ ⟦ξ, η⟧)).firstOrderCharacter (e * f)
        (by rw [mul_mul_mul_comm, he, zero_mul]) (χ_ (IsomonodromyGroupoid.objEquiv _ _ p)) =
      χ_ (IsomonodromyGroupoid.objEquiv _ _
        (operFlow c f (-η) (operFlow c e (-ξ) (operFlow c f η (operFlow c e ξ p))))) :=
  firstOrderCharacter_isomonodromyOperCharacter hΦ hΦs h _ _
    (operFlow_commutator ξ η p he hf _).symm

/-- **The compositor of the bracket given by a lift.** The gauge transformation of the flow of
`⟦ξ, η⟧` for the scalar `e f` is that of the commutator path of `ξ` and `η`. So first-order
comparisons at `e`, `f` and `e f` give an isomorphism from the transport `T(⟦ξ, η⟧)`, restriction of
scalars along `1 + e f D_⟦ξ, η⟧`, to the mixed transport `T(ξ, η)`. -/
def bracketTransportIso :
    (firstOrderTransportOperSpecialLinear.{w} h hef ⟦ξ, η⟧
        (firstOrderCharacter_completedKoszulBracket hΦ hΦs h he hf ξ η p)).functor ≅
      mixedTransportOperSpecialLinear.{w} h he ξ hf η
        (firstOrderCharacter_lie_isomonodromyOperCharacter hΦ hΦs h he hf ξ η p) :=
  (ω.arrowTransportIso ⟦ξ, η⟧ (operFlow_commutator ξ η p he hf _).symm).symm ≪≫
    commutatorTransportIso φ ψ ξ η p _ (operFlowArrow_completedKoszulBracket he hf
      (continuous_smul_completedOperPoisson K c) ξ η p).symm

/-- The compositor of the bracket is the inverse of the identification of transport along the flow
of `⟦ξ, η⟧`, followed by the identification of transport along the commutator path. -/
theorem bracketTransportIso_eq : bracketTransportIso φ ψ ξ η p ω =
    (ω.arrowTransportIso ⟦ξ, η⟧ (operFlow_commutator ξ η p he hf _).symm).symm ≪≫
      commutatorTransportIso φ ψ ξ η p _ (operFlowArrow_completedKoszulBracket he hf
        (continuous_smul_completedOperPoisson K c) ξ η p).symm :=
  (rfl)

/-- The compositor of the bracket given by a lift is equivariant for the loops of `SL₂` with
coefficients in `S`. -/
theorem isLeftLinear_bracketTransportIso_hom :
    letI := leftLinearFirstOrderTransportOperSpecialLinear.{w} h hef ⟦ξ, η⟧
      (firstOrderCharacter_completedKoszulBracket hΦ hΦs h he hf ξ η p)
    letI := leftLinearMixedTransportOperSpecialLinear.{w} h he ξ hf η
      (firstOrderCharacter_lie_isomonodromyOperCharacter hΦ hΦs h he hf ξ η p)
    NatTrans.IsLeftLinear (bracketTransportIso φ ψ ξ η p ω).hom
      (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ)) := by
  let := leftLinearFirstOrderTransportOperSpecialLinear.{w} h hef ⟦ξ, η⟧
    (firstOrderCharacter_completedKoszulBracket hΦ hΦs h he hf ξ η p)
  let := leftLinearMixedTransportOperSpecialLinear.{w} h he ξ hf η
    (firstOrderCharacter_lie_isomonodromyOperCharacter hΦ hΦs h he hf ξ η p)
  have := ω.isLeftLinear_arrowTransportIso_hom ⟦ξ, η⟧ (operFlow_commutator ξ η p he hf _).symm
  have := isLeftLinear_commutatorTransportIso_hom φ ψ ξ η p _
    (operFlowArrow_completedKoszulBracket he hf
      (continuous_smul_completedOperPoisson K c) ξ η p).symm
  rw [bracketTransportIso_eq, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- **Compatibility of first-order comparisons with the bracket.** Let `w ξ η` be elements of `Û`
with `⁅D_ξ, D_η⁆ = D_⟦ξ, η⟧ + ad (w ξ η)`. Comparisons `φ`, `ψ` and `ω` for the same lift at the
scalars `e`, `f` and `e f` are compatible with the bracket through `w` if for all `ξ`, `η` and `p`
the compositor `T(⟦ξ, η⟧) ≅ T(ξ, η)` which they give is the isomorphism
`TauCeti.derivationLieAlgebra.mixedTransportIsoOfLieEq` for `w ξ η`. The elements `w ξ η` do not
depend on the oper `p`. Such elements exist
(`TauCeti.CurrentAlgebra.exists_lie_completedLevelDividedDerivation_sugawaraOperLift_eq_add`), and
are determined up to the center. The condition depends on them and not only on the derivations
`ad (w ξ η)`, see `isBracketCompatible_add_center_iff`. -/
def IsBracketCompatible (w : CompletedDifferential Unit K → CompletedDifferential Unit K → Û)
    (hw : ∀ ξ η : CompletedDifferential Unit K,
      ⁅(D₀ ξ : derivationLieAlgebra K Û), (D₀ η : derivationLieAlgebra K Û)⁆ =
        D₀ ⟦ξ, η⟧ + innerDerivation K (w ξ η)) : Prop :=
  ∀ (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩),
    bracketTransportIso φ ψ ξ η p ω = mixedTransportIsoOfLieEq he hf (w ξ η) (hw ξ η)
      (continuousDerivationLieAlgebra.continuous (D₀ ⟦ξ, η⟧))

variable {φ ψ ω}

-- The elements of `N` are also elements of `T(ξ, η) N`. The statement says this through
-- `mixedTransportElem`, since checking it by unfolding the transport is too slow.
/-- Comparisons are compatible with the bracket through `w` exactly when the compositor
`T(⟦ξ, η⟧) ≅ T(ξ, η)` given by the lift is multiplication by `1 + e f ⊗ w ξ η`. -/
theorem isBracketCompatible_iff
    {w : CompletedDifferential Unit K → CompletedDifferential Unit K → Û}
    {hw : ∀ ξ η : CompletedDifferential Unit K,
      ⁅(D₀ ξ : derivationLieAlgebra K Û), (D₀ η : derivationLieAlgebra K Û)⁆ =
        D₀ ⟦ξ, η⟧ + innerDerivation K (w ξ η)} :
    IsBracketCompatible φ ψ ω w hw ↔
      ∀ (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩)
        (N : (relativeDiscreteCentralCharacterModules.{w}
          (χ_ (IsomonodromyGroupoid.objEquiv _ _ p))).FullSubcategory) (m : N.obj),
        ((bracketTransportIso φ ψ ξ η p ω).hom.app N).hom.hom m =
          mixedTransportElem.{w} he hf (hD := continuousDerivationLieAlgebra.continuous (D₀ ξ))
            (hE := continuousDerivationLieAlgebra.continuous (D₀ η))
            (h := firstOrderCharacter_lie_isomonodromyOperCharacter hΦ hΦs h he hf ξ η p)
            ((1 + (e * f) ⊗ₜ[K] w ξ η : S ⊗[K] Û) • m) :=
  forall₃_congr fun ξ η _ ↦ eq_mixedTransportIsoOfLieEq_iff he hf (w ξ η) (hw ξ η) _ _

/-- **Central changes of the elements `w ξ η`.** If comparisons are compatible with the bracket
through `w`, they are compatible through `w + z`, for central elements `z ξ η`, exactly when the
scalars `e f χ_p(z ξ η)` act as zero on the modules in `C(p)`, for all opers `p`. -/
theorem isBracketCompatible_add_center_iff
    {w : CompletedDifferential Unit K → CompletedDifferential Unit K → Û}
    {hw : ∀ ξ η : CompletedDifferential Unit K,
      ⁅(D₀ ξ : derivationLieAlgebra K Û), (D₀ η : derivationLieAlgebra K Û)⁆ =
        D₀ ⟦ξ, η⟧ + innerDerivation K (w ξ η)}
    (hc : IsBracketCompatible φ ψ ω w hw)
    (z : CompletedDifferential Unit K → CompletedDifferential Unit K → Subalgebra.center K Û) :
    IsBracketCompatible φ ψ ω (fun ξ η ↦ w ξ η + z ξ η) (fun ξ η ↦ by
        rw [hw, map_add, innerDerivation_eq_zero_of_mem_center K (z ξ η).property, add_zero]) ↔
      ∀ (ξ η : CompletedDifferential Unit K) (p : S⸨X⸩)
        (N : (relativeDiscreteCentralCharacterModules.{w}
          (χ_ (IsomonodromyGroupoid.objEquiv _ _ p))).FullSubcategory) (m : N.obj),
        (e * f * χ_ (IsomonodromyGroupoid.objEquiv _ _ p) (z ξ η)) • m = 0 := by
  refine forall₃_congr fun ξ η p ↦ ?_
  rw [hc ξ η p, eq_comm]
  exact mixedTransportIsoOfLieEq_add_center_eq_iff he hf (w ξ η) (hw ξ η) _ (z ξ η)

end Bracket

end TauCeti.CurrentAlgebra.IsomonodromyOperLift.FlowComparison
