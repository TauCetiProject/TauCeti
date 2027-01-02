/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Chevalley
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Relative.ArtinianLift

/-!
# The affine character fibers over a varying base for simply connected Chevalley groups

Let `G` be the group scheme of a Chevalley datum `D` whose weights span the full weight lattice, for
instance the simply connected datum of any Dynkin type. Let `K` be a field of characteristic zero,
`Û` the completed enveloping algebra of the residue central extension of the loop algebra of `G`
over `K`, at any level, and `Z` its center. For a finite-dimensional commutative `K`-algebra `S` and
a character `χ : Z → S`, let `C(χ)` be the category of modules over `S ⊗[K] Û` which are discrete
over `Û` and on which `Z` acts through `χ`.

This file shows that the loops of `G` with coefficients in `S` fix `1 ⊗ z` for every `z ∈ Z`. This
is the hypothesis under which they act on `C(χ)` by twisting
(`TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionLoop`), and under which
the family `TauCeti.CurrentAlgebra.loopCharacterFamily` of these categories and the types
`TauCeti.CurrentAlgebra.ArtinianLift` and `TauCeti.CurrentAlgebra.JetLift` of its linear equivariant
lifts over Artinian coefficients are defined.

## Main results

* `TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingRingAut_chevalley_one_tmul_center`:
  the loops of `G` with coefficients in `S` fix the image of the center of `Û`.

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §10.1, for the action of the
  loop group on the categories of modules with a fixed central character.
* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base, their base change and
  the loop group actions on them.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.Deformation TauCeti.DynkinType
open scoped LaurentSeries TensorProduct

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

-- Use the `ℤ`-module structure of the coordinate algebra in its tensor products.
attribute [local instance high] Algebra.toModule

namespace TauCeti.CurrentAlgebra

universe v u v₁ u₁

variable {t : DynkinType} {ht : t.Valid} {D : ChevalleyDatum t ht} (hD : D.weightLattice = ⊤)
  {K : Type u} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}

include hD in
/-- The loops of `G` with coefficients in `S` fix `1 ⊗ z` for every `z` in the center of the
completed enveloping algebra, at every level. This is the hypothesis of
`TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionLoop`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_chevalley_one_tmul_center
    {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
    {hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}
    {hΦs : Φ.IsSymm} {a : K} (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ)
    (z : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g
      (1 ⊗ₜ (z : CompletedEnveloping Φ hΦ hΦs a)) = 1 ⊗ₜ (z : CompletedEnveloping Φ hΦ hΦs a) :=
  baseChangeLoopCompletedEnvelopingRingAut_chevalley_tmul_of_mem_center hD hΦ hΦs a g 1 z.property

/-- The loops of `G` with coefficients in `S` act by twisting on the category `C(χ)`, for every
character `χ : Z → S`. -/
example {S : Type*} [CommRing S] [Algebra K S] [Module.Finite K S]
    {hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra)))}
    {hΦs : Φ.IsSymm} {a : K} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S) :
    MonoidalLeftAction (Discrete (Derivation.adjointFormStabilizer S⸨X⸩ Φ))
      (relativeDiscreteCentralCharacterModules.{v} χ).FullSubcategory :=
  relativeDiscreteCentralCharacterMonoidalLeftActionLoop χ
    (baseChangeLoopCompletedEnvelopingRingAut_chevalley_one_tmul_center hD)

/-- For `G` over a field of characteristic zero, the type of lifts over all Artinian coefficients is
defined for every compatible family of characters. -/
example (hΦ : Φ.lieInvariant
      (Module.Dual K (Bialgebra.CotangentSpace K (K ⊗[ℤ] D.coordinateHopfAlgebra))))
    (hΦs : Φ.IsSymm) (a : K) {Γ : ArtinLocalAlg K K ⥤ Cat.{v₁, u₁}}
    (χ : ∀ R, Γ.obj R →
      (Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K]
        (ArtinLocalAlg.forget K K).obj R))
    (hχ : ∀ {R S : ArtinLocalAlg K K} (f : R ⟶ S) (p : Γ.obj R),
      ((ArtinLocalAlg.forget K K).map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)) :
    Type _ :=
  ArtinianLift hΦ hΦs a χ
    ⟨fun _ ↦ baseChangeLoopCompletedEnvelopingRingAut_chevalley_one_tmul_center hD⟩ hχ

end TauCeti.CurrentAlgebra
