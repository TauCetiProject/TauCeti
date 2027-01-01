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

* `TauCeti.CurrentAlgebra.relativeDiscreteCentralCharacterMonoidalLeftActionLoop`: the twisting
  action of the loops with coefficients in one algebra `S` on the fiber of one character `Z → S`.
* `TauCeti.CurrentAlgebra.loopCharacterFamily`: the family of character fibers.
* `TauCeti.CurrentAlgebra.preadditiveFiberLoopCharacterFamily`,
  `TauCeti.CurrentAlgebra.linearFiberLoopCharacterFamily`: the linear structures of the fibers.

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
open scoped LaurentSeries TensorProduct ModuleCat.Algebra
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe w v u v₀ u₀ v₁ u₁

open MonoidalCategory in
/-- **The twisting action of loops which fix the center.** Let `Û` be the completed enveloping
algebra and `χ : Z → S` a character of its center `Z`. If the loops with coefficients in `S` fix
`1 ⊗ z` for all `z : Z`, they act on the category `C(χ)` of modules over `S ⊗[K] Û` which are
discrete over `Û` and have the strict central character `χ`. -/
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

variable {k : Type w} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H))}
  (hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H)))
  (hΦs : Φ.IsSymm) (a : k)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

variable {A : Type u₀} [Category.{v₀} A] {Γ : A ⥤ Cat.{v₁, u₁}} {F : A ⥤ CommAlgCat.{u} k}
  [∀ R, Module.Finite k (F.obj R)] [∀ R, Module.Projective k (F.obj R)]

/-- The actions of the loops with coefficients in `F R` on `F R ⊗[k] Û` are compatible with the maps
`F f` of coefficients. -/
theorem map_loopStabilizerFunctor_baseChangeLoopCompletedEnvelopingRingAut {R S : A} (f : R ⟶ S)
    (g : (F ⋙ loopStabilizerFunctor Φ ⋙ forget₂ GrpCat MonCat).obj R) (x : F.obj R ⊗[k] Û) :
    Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Û)
        (baseChangeLoopCompletedEnvelopingRingAut (F.obj R) hΦ hΦs a g x) =
      baseChangeLoopCompletedEnvelopingRingAut (F.obj S) hΦ hΦs a
        (((F ⋙ loopStabilizerFunctor Φ ⋙ forget₂ GrpCat MonCat).map f).hom g)
        (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id k Û) x) :=
  (map_baseChangeLoopCompletedEnvelopingRingAut (F.map f).hom g x).trans (by
    rw [Functor.comp_map, Functor.comp_map, loopStabilizerFunctor_map]
    -- The functor `forget₂ GrpCat MonCat` keeps the homomorphism, by definition.
    rfl)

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
    (map_loopStabilizerFunctor_baseChangeLoopCompletedEnvelopingRingAut hΦ hΦs a)
    (fun _ ↦ isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingRingAut_symm)
    hz hχ

section Linear

variable
  (χ : ∀ R, Γ.obj R → (Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a) →ₐ[k] F.obj R))
  (hz : ∀ R (g : Derivation.adjointFormStabilizer (F.obj R)⸨X⸩ Φ)
    (z : Subalgebra.center k (CompletedEnveloping Φ hΦ hΦs a)),
    baseChangeLoopCompletedEnvelopingRingAut (F.obj R) hΦ hΦs a g
      ((1 : F.obj R) ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a)) =
        1 ⊗ₜ[k] (z : CompletedEnveloping Φ hΦ hΦs a))
  (hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
    (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p))
  (R : A) (p : Γ.obj R)

-- The general instances for `prescribedCharacterFamily` are not found here, because its proof
-- arguments are not recovered from the unfolded family.

/-- The affine character fibers are preadditive, as full subcategories of modules. -/
instance preadditiveFiberLoopCharacterFamily :
    Preadditive (EquivariantGroupoidLift.fiber
      (prescribedAction (loopCharacterFamily hΦ hΦs a χ hz hχ) R) p) :=
  inferInstanceAs
    (Preadditive (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory)

/-- The affine character fibers over `R` are linear over every commutative ring `S` for which
`F R ⊗[k] Û` is an `S`-algebra, in particular over `F R` and over `k`. -/
instance linearFiberLoopCharacterFamily (S : Type*) [CommRing S]
    [Algebra S (F.obj R ⊗[k] CompletedEnveloping Φ hΦ hΦs a)] :
    CategoryTheory.Linear S (EquivariantGroupoidLift.fiber
      (prescribedAction (loopCharacterFamily hΦ hΦs a χ hz hχ) R) p) :=
  inferInstanceAs
    (CategoryTheory.Linear S (relativeDiscreteCentralCharacterModules.{u} (χ R p)).FullSubcategory)

end Linear

end TauCeti.CurrentAlgebra
