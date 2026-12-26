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

* `TauCeti.CurrentAlgebra.loopStabilizerFunctor Φ`: the functor `R ↦ G(R((t)))_Φ`;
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
  (Φ : LinearMap.BilinForm k (Module.Dual k (Bialgebra.CotangentSpace k H)))

/-- The functor sending a commutative `k`-algebra `R` to the group of loops in `G(R((t)))` which
preserve `Φ`. -/
-- The body is exposed so that elements of its values unfold to loops, as the family below needs.
@[expose, simps obj]
def loopStabilizerFunctor : CommAlgCat.{u} k ⥤ MonCat.{max v u} where
  obj R := MonCat.of (Derivation.adjointFormStabilizer R⸨X⸩ Φ)
  map f := MonCat.ofHom (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom f.hom))
  -- After the rewriting, both sides of the functor laws are the same homomorphism, bundled in
  -- `MonCat` in two ways which agree by definition.
  map_id R := by
    have h : HahnSeries.mapAlgHom (Γ := ℤ) (AlgHom.id k R) = AlgHom.id k R⸨X⸩ := by ext; simp
    rw [CommAlgCat.hom_id, h, Derivation.adjointFormStabilizerMap_id]
    rfl
  map_comp f g := by
    have h : HahnSeries.mapAlgHom (Γ := ℤ) (g.hom.comp f.hom) =
      (HahnSeries.mapAlgHom g.hom).comp (HahnSeries.mapAlgHom f.hom) := by ext; simp
    rw [CommAlgCat.hom_comp, h, Derivation.adjointFormStabilizerMap_comp]
    rfl

/-- The functor of loops sends a map of algebras to the change of coefficients along it. -/
@[simp]
theorem loopStabilizerFunctor_map_hom {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ((loopStabilizerFunctor Φ).map f).hom =
      Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom f.hom) :=
  (rfl)

variable {Φ} (hΦ : Φ.lieInvariant (Module.Dual k (Bialgebra.CotangentSpace k H)))
  (hΦs : Φ.IsSymm) (a : k)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- The action of the loops with coefficients in `S` on `S ⊗[k] Û`, by ring automorphisms. -/
def baseChangeLoopRingAut (S : Type*) [CommRing S] [Algebra k S] [Module.Finite k S]
    [Module.Projective k S] :
    Derivation.adjointFormStabilizer S⸨X⸩ Φ →* RingAut (S ⊗[k] Û) :=
  (MulSemiringAction.toRingAut (S ⊗[k] Û ≃ₐ[S] S ⊗[k] Û) _).comp
    (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a)

@[simp]
theorem baseChangeLoopRingAut_apply (S : Type*) [CommRing S] [Algebra k S] [Module.Finite k S]
    [Module.Projective k S] (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[k] Û) :
    baseChangeLoopRingAut hΦ hΦs a S g z = baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z :=
  (rfl)

/-- Loops with coefficients in `S` fix the scalars in `S`. -/
theorem baseChangeLoopRingAut_algebraMap (S : Type*) [CommRing S] [Algebra k S] [Module.Finite k S]
    [Module.Projective k S] (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (s : S) :
    baseChangeLoopRingAut hΦ hΦs a S g (algebraMap S (S ⊗[k] Û) s) = algebraMap S (S ⊗[k] Û) s := by
  rw [baseChangeLoopRingAut_apply, AlgEquiv.commutes]

/-- The inverse of the action of a loop on `S ⊗[k] Û` is coefficientwise continuous on `Û`. -/
theorem isCoefficientwiseContinuous_baseChangeLoopRingAut_symm (S : Type*) [CommRing S]
    [Algebra k S] [Module.Finite k S] [Module.Projective k S]
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    IsCoefficientwiseContinuous fun x : Û ↦
      (baseChangeLoopRingAut hΦ hΦs a S g).symm ((1 : S) ⊗ₜ[k] x) := by
  have h (z : S ⊗[k] Û) : (baseChangeLoopRingAut hΦ hΦs a S g).symm z =
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g⁻¹ z := by
    have h' := baseChangeLoopRingAut_apply hΦ hΦs a S g⁻¹ z
    rwa [map_inv, RingAut.inv_apply] at h'
  simpa only [h] using isCoefficientwiseContinuous_baseChangeLoopCompletedEnvelopingAut g⁻¹

/-- The action of the loops on `S ⊗[k] Û` is natural in `S`. -/
theorem map_baseChangeLoopRingAut {S T : Type*} [CommRing S] [Algebra k S] [Module.Finite k S]
    [Module.Projective k S] [CommRing T] [Algebra k T] [Module.Finite k T] [Module.Projective k T]
    (f : S →ₐ[k] T) (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (z : S ⊗[k] Û) :
    Algebra.TensorProduct.map f (.id k Û) (baseChangeLoopRingAut hΦ hΦs a S g z) =
      baseChangeLoopRingAut hΦ hΦs a T
        (Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom f) g)
        (Algebra.TensorProduct.map f (.id k Û) z) := by
  rw [baseChangeLoopRingAut_apply, baseChangeLoopRingAut_apply,
    map_baseChangeLoopCompletedEnvelopingAut]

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
      baseChangeLoopRingAut hΦ hΦs a (F.obj R) g ((1 : F.obj R) ⊗ₜ[k] (z : Û)) = 1 ⊗ₜ[k] (z : Û))
    (hχ : ∀ {R S : A} (f : R ⟶ S) (p : Γ.obj R),
      (F.map f).hom.comp (χ R p) = χ S ((Γ.map f).toFunctor.obj p)) :
    LocallyDiscrete (PrescribedParameters Γ (F ⋙ loopStabilizerFunctor Φ)) ⥤ᵖ
      Cat.{u, max (u + 1) v w} :=
  prescribedCharacterFamily χ (fun R ↦ baseChangeLoopRingAut hΦ hΦs a (F.obj R))
    (fun R ↦ baseChangeLoopRingAut_algebraMap hΦ hΦs a (F.obj R))
    -- By definition, `loopStabilizerFunctor Φ` sends `f` to the change of coefficients along `f`.
    (fun f ↦ map_baseChangeLoopRingAut hΦ hΦs a (F.map f).hom)
    (fun R ↦ isCoefficientwiseContinuous_baseChangeLoopRingAut_symm hΦ hΦs a (F.obj R))
    hz hχ

end TauCeti.CurrentAlgebra
