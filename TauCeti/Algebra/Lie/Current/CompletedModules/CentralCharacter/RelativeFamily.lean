/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Family
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Completion

/-!
# The family of affine character fibers over coefficient algebras

Let `G` be an affine group over a commutative ring `k`, with finite projective cotangent space and
Lie algebra `𝔤`, let `Φ` be an invariant symmetric bilinear form on `𝔤`, and let `Û` be the
completed enveloping algebra of the residue central extension of `𝔤((t))` at the central value `a`,
with center `Z`. Let `A` be a category of commutative `k`-algebras `R` which are finite projective
`k`-modules, for instance the finite-dimensional local algebras over a field. The group
`G(R((t)))_Φ` of loops with coefficients in `R` which preserve `Φ` acts on `R ⊗[k] Û`
(`TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut`).

Suppose given categories `Γ R` of parameters, functorially in `R`, and characters `χ R p : Z → R`
for `p` in `Γ R`, compatibly with the maps of coefficients. This file assembles the categories
`C_R(p)` of discrete modules over `R ⊗[k] Û` with central character `χ R p`, the twists by loops and
the base changes `M ↦ S ⊗[R] M` into one pseudofunctor on `TauCeti.PrescribedParameters`. Relative
equivariant lifts of this family (`TauCeti.RelativeEquivariantLift`) amount to coherent systems of
functors `C_R(p) ⥤ C_R(q)` for the arrows `p ⟶ q` of `Γ R`, equivariant for the loops and compatible
with base change.

The family is defined under the hypothesis that the loops with coefficients in `R` fix the image of
`Z` in `R ⊗[k] Û`, which makes the twists preserve the character fibers.

## Main definitions

* `TauCeti.CurrentAlgebra.loopCharacterFamily`: the family of character fibers.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  and the loop group actions on them.
* Edward Frenkel, *Langlands Correspondence for Loop Groups* (2007), §1.3.6, for the action of the
  loop group, and §10, for the categories attached to local parameters.
-/

public section

noncomputable section

open CategoryTheory Bicategory TauCeti.UniversalEnvelopingAlgebra
open scoped LaurentSeries TensorProduct
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w v u v₀ u₀ v₁ u₁

variable {k : Type w} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H))}
  (hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H)))
  (hΦs : Φ.IsSymm) (a : k)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

variable {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {F : A ⥤ CommAlgCat.{u} k}
  [∀ R, Module.Finite k (F.obj R)] [∀ R, Module.Projective k (F.obj R)]

/-- **The family of affine character fibers.** For a functor `F` to commutative `k`-algebras which
are finite projective `k`-modules, and a compatible family of characters `χ R p : Z → F R`, the
pseudofunctor sending `(R, p)` to the category of discrete modules over `F R ⊗[k] Û` with central
character `χ R p`. The loops with coefficients in `F R` act by twists, and the arrows of `A` by base
change. The hypothesis `hz` says that the loops fix the image of the center `Z` of `Û`. This is
`TauCeti.prescribedCharacterFamily`, whose description on objects, arrows and comparisons
applies. -/
abbrev loopCharacterFamily
    (χ : ∀ R, Γ.obj R → (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] F.obj R))
    (hz : ∀ R (g : Derivation.adjointFormStabilizer (F.obj R)⸨X⸩ Φ) (z : Subalgebra.center k Û),
      baseChangeLoopCompletedEnvelopingRingAut (F.obj R) hΦ hΦs a g
        ((1 : F.obj R) ⊗ₜ[k] (z : Û)) = 1 ⊗ₜ[k] (z : Û))
    (hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
      (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)) :
    LocallyDiscrete
        (PrescribedParameters Γ (F ⋙ loopStabilizerFunctor Φ ⋙ forget₂ GrpCat MonCat)) ⥤ᵖ
      Cat.{u, max (u + 1) v w} :=
  prescribedCharacterFamily χ (fun R ↦ baseChangeLoopCompletedEnvelopingRingAut (F.obj R) hΦ hΦs a)
    (fun _ ↦ baseChangeLoopCompletedEnvelopingRingAut_algebraMap)
    (fun f g x ↦ (map_baseChangeLoopCompletedEnvelopingRingAut (F.map f).hom g x).trans (by
      rw [Functor.comp_map, Functor.comp_map, loopStabilizerFunctor_map]
      -- The functor `forget₂ GrpCat MonCat` keeps the homomorphism, by definition.
      rfl))
    (fun _ ↦ isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm)
    hz hχ

end TauCeti.CurrentAlgebra
