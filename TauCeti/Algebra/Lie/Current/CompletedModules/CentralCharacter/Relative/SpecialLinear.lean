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
`baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center`. It also gives the
twisting action of the loops of `SLₙ` with coefficients in a finite-dimensional algebra `S` on the
fiber of each `S`-valued character of the center.

## Main definitions

* `TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionSpecialLinear`: the
  twisting action of the loops of `SLₙ` with coefficients in `S` on the fiber of an `S`-valued
  character of the center.

## Main results

* `baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_tmul_of_mem_center`:
  the loops of `SLₙ` with Artinian coefficients fix the center.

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

/-- **The loops of `SLₙ` with Artinian coefficients fix the center.** Over a field of characteristic
zero, the loops of `SLₙ` with coefficients in `R` fix `r ⊗ z` for `z` in the center, for every
invariant symmetric form `Φ` and every central value `a`. The case `r = 1` is the hypothesis on the
center in `TauCeti.CurrentAlgebra.ArtinianLift` and `TauCeti.CurrentAlgebra.JetLift`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_tmul_of_mem_center
    {K : Type u} [Field K] [CharZero K] {n : ℕ} {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hΦs : Φ.IsSymm) (a : K) (R : ArtinLocalAlg K K)
    (g : Derivation.adjointFormStabilizer ((ArtinLocalAlg.forget K K).obj R)⸨X⸩ Φ)
    (r : (ArtinLocalAlg.forget K K).obj R) {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    baseChangeLoopCompletedEnvelopingRingAut ((ArtinLocalAlg.forget K K).obj R) hΦ hΦs a g
      (r ⊗ₜ z) = r ⊗ₜ z :=
  letI : Algebra ℚ ((ArtinLocalAlg.forget K K).obj R) := Algebra.compHom _ (algebraMap ℚ K)
  baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center hΦ hΦs a g r hz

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
    (fun R g z ↦
      baseChangeLoopCompletedEnvelopingRingAut_forget_specialLinear_tmul_of_mem_center
        hΦ hΦs a R g 1 z.property) hχ

open CategoryTheory MonoidalCategory in
/-- **The twisting action of the loops of `SLₙ`** with coefficients in `S` on the category `C(χ)` of
modules over `S ⊗[K] Û` which are discrete over the completed enveloping algebra `Û` and have the
strict central character `χ : Z → S`, for the center `Z` of `Û`. It exists at every level, since
these loops fix `Z`. -/
abbrev relativeDiscreteCentralCharacterMonoidalLeftActionSpecialLinear {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
    {Φ : LinearMap.BilinForm K
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    {hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (SpecialLinear.coordinateHopfAlgebra K n)))}
    {hΦs : Φ.IsSymm} {a : K}
    (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory :=
  (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs
    a).relativeDiscreteCentralCharacterMonoidalLeftAction.{v} χ
      isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm
      baseChangeLoopCompletedEnvelopingRingAut_algebraMap
      (baseChangeLoopCompletedEnvelopingRingAut_specialLinear_one_tmul_center hΦ hΦs a)

end TauCeti.CurrentAlgebra
