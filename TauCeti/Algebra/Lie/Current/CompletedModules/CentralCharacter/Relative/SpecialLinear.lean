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
It also gives the twisting action of loops with coefficients in an algebra `S`, if they fix the
center, on the fiber of each `S`-valued character of the center. For finite-dimensional `S`, the
loops of `SLₙ` fix the center.

## Main definitions

* `TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionLoop`: the twisting
  action of loops with coefficients in `S` which fix the center on the fiber of an `S`-valued
  character of the center.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center`:
  the loops of `SLₙ` with coefficients in `S` satisfy the hypothesis of this action.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §10.1, for the action of the
  loop group on the categories of modules with a fixed central character.
-/

public section

noncomputable section

open TauCeti.Deformation TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentSeries TensorProduct

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe v u v₁ u₁

open CategoryTheory in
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
  ArtinianLift hΦ hΦs a χ
    (fun _ g z ↦
      baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
        hΦ hΦs a g 1 z.property) hχ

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

open CategoryTheory MonoidalCategory in
/-- **The twisting action of loops which fix the center.** Let `Û` be the completed enveloping
algebra and `χ : Z → S` a character of its center `Z`. If the loops with coefficients in `S` fix
`1 ⊗ z` for all `z : Z`, they act on the category `C(χ)` of modules over `S ⊗[K] Û` which are
discrete over `Û` and have the strict central character `χ`. For the loops of `SLₙ` the hypothesis
is `baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center`, at every level. -/
-- This is stated for all Hopf algebras `H`. In an abbreviation for `SLₙ` alone, the proofs in the
-- instances on its coordinate algebra become auxiliary lemmas, and comparing the types of the
-- twists with those built from the action of the loops exceeds the default recursion depth.
abbrev relativeDiscreteCentralCharacterMonoidalLeftActionLoop {K H : Type*} [CommRing K]
    [CommRing H] [HopfAlgebra K H] [Module.Finite K (Bialgebra.CotangentSpace K H)]
    [Module.Projective K (Bialgebra.CotangentSpace K H)] {S : Type*} [CommRing S] [Algebra K S]
    [Module.Finite K S] [Module.Projective K S]
    {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
    {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))}
    {hΦs : Φ.IsSymm} {a : K} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S)
    (hz : ∀ (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ)
      (z : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)),
      baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g
        (1 ⊗ₜ (z : CompletedEnveloping Φ hΦ hΦs a)) = 1 ⊗ₜ (z : CompletedEnveloping Φ hΦ hΦs a)) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory :=
  (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
    a).relativeDiscreteCentralCharacterMonoidalLeftAction.{v} χ
      isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
      baseChangeLoopCompletedEnvelopingRingAut_algebraMap hz

end TauCeti.CurrentAlgebra
