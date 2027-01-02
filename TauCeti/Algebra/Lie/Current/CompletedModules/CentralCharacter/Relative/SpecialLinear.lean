/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.SpecialLinear
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.ArtinianLift

/-!
# The affine character fibers over a varying base for `SLₙ`

The types `TauCeti.CurrentAlgebra.ArtinianLift` and `TauCeti.CurrentAlgebra.JetLift` of linear
equivariant lifts over Artinian coefficients are defined under the hypothesis that the loops with
coefficients in every local Artinian algebra fix the center of the completed enveloping algebra.
This file shows that `SLₙ` over a field of characteristic zero satisfies it, by
`baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero`.
For every finite-dimensional commutative algebra `S`, the loops of `SLₙ` with coefficients in `S`
also satisfy the hypothesis under which they act by twisting on the fiber of each `S`-valued
character of the center
(`TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionLoop`).

## Main definitions

* `TauCeti.CurrentAlgebra.specialLinearLoopAction`: this action, for `SLₙ`.

## Main results

* `TauCeti.CurrentAlgebra.artinianLoopsFixCenter_specialLinear`: the loops of `SLₙ` with Artinian
  coefficients satisfy the hypothesis of the types of lifts.
* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center`:
  the loops of `SLₙ` with coefficients in `S` satisfy the hypothesis of this action.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §10.1, for the action of the
  loop group on the categories of modules with a fixed central character.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti.Deformation
open scoped LaurentSeries TensorProduct

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w v u v₁ u₁

/-- For `SLₙ` over a field of characteristic zero, the loops with Artinian coefficients fix the
center of the completed enveloping algebra, at every level. -/
theorem artinianLoopsFixCenter_specialLinear {K : Type u} [Field K] [CharZero K] {n : ℕ}
    {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hΦs : Φ.IsSymm) (a : K) : ArtinianLoopsFixCenter hΦ hΦs a where
  one_tmul _ g z :=
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
      hΦ hΦs a g 1 z.property

/-- For `SLₙ` over a field of characteristic zero, the type of lifts over all Artinian coefficients
is defined for every compatible family of characters. -/
example {K : Type u} [Field K] [CharZero K] {n : ℕ} {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hΦs : Φ.IsSymm) (a : K) {Γ : ArtinLocalAlg K K ⥤ Cat.{v₁, u₁}}
    (χ : ∀ R, Γ.obj R →
      (Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K]
        (ArtinLocalAlg.forget K K).obj R))
    (hχ : ∀ {R S : ArtinLocalAlg K K} (f : R ⟶ S) (p : Γ.obj R),
      ((ArtinLocalAlg.forget K K).map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)) :
    Type _ :=
  ArtinianLift hΦ hΦs a χ (artinianLoopsFixCenter_specialLinear hΦ hΦs a) hχ

/-- The loops of `SLₙ` with coefficients in `S` fix `1 ⊗ z` for every `z` in the center of the
completed enveloping algebra, at every level. This is the hypothesis of
`TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionLoop`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
    {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    {hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    {hΦs : Φ.IsSymm} {a : K} (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (z : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g
      (1 ⊗ₜ (z : CompletedEnveloping Φ hΦ hΦs a)) = 1 ⊗ₜ (z : CompletedEnveloping Φ hΦ hΦs a) :=
  baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
    hΦ hΦs a g 1 z.property

/-- The twisting action of the loops of `SLₙ` with coefficients in `S` on the category `C(χ)` of a
character `χ : Z → S`. -/
-- This is `relativeDiscreteCentralCharacterMonoidalLeftActionLoop` for `SLₙ`, unfolded. The
-- hypotheses are given by `by exact`, so that their types contain the instances on the coordinate
-- algebra as they are in statements, and not the auxiliary lemmas to which the proofs in the
-- instances become abstracted here. Comparing the two exceeds the default recursion depth.
abbrev specialLinearLoopAction {K : Type*} [Field K] [CharZero K] {n : ℕ} {S : Type*} [CommRing S]
    [Algebra K S] [Module.Finite K S] {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    {hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    {hΦs : Φ.IsSymm} {a : K} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory :=
  (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
    a).relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ
      (by exact isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm)
      (by exact baseChangeLoopCompletedEnvelopingRingAut_algebraMap)
      (by exact baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center)

end TauCeti.CurrentAlgebra
