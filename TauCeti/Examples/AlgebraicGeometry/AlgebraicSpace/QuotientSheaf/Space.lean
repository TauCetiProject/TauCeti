/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel.Examples
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Represented

/-!
# Checks: quotients of schemes by étale equivalence relations

The quotient sheaf of the kernel pair of an fppf covering of a scheme `X`, such as the fold map
`∐ X ⟶ X`, is `h_X` (`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf.kernelPairIso`). So
`quotientSpace` is an algebraic space, although the relation need not be étale.

The other examples are étale equivalence relations, so that
`TauCeti.AlgebraicGeometry.Spaces.etaleQuotientTheorem` applies: the kernel pair of an étale
surjective morphism, the diagonal relation, and the relation `Δ ⊔ Γ` given by the diagonal and the
graph of a fixed-point-free involution. A special case of the last is the quotient of the affine
line by `x ∼ -x` for `x ≠ 0`, over a ring in which `2` is a unit.

## References

* [Stacks Project, Example 65.14.1](https://stacks.math.columbia.edu/tag/02Z1)
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces

universe u

namespace TauCeti.QuotientSpaceExample

variable {X U : Scheme.{u}}

/-- The quotient by the kernel pair of an fppf covering is an algebraic space. -/
theorem isAlgebraicSpace_kernelPair (q : U ⟶ X) [Flat q] [LocallyOfFinitePresentation q]
    [Surjective q] : IsAlgebraicSpace (quotientSpace (pullback.snd q q) (pullback.fst q q)) :=
  (IsAlgebraicSpace.yoneda_obj X).of_iso
    (TauCeti.CategoryTheory.quotientSheaf.yonedaIso (quotientSheaf.kernelPairIso q)).symm

/-- For the kernel pair of an étale surjective morphism, the projection onto the quotient is an
étale atlas. -/
theorem etaleAtlas_π_kernelPair (q : U ⟶ X) [Etale q] [Surjective q] :
    EtaleAtlas (quotientSpace.π (pullback.snd q q) (pullback.fst q q)) :=
  quotientSpace.etaleAtlas_π (.of_isKernelPair (IsPullback.of_hasPullback q q))

/-- The quotient of a disjoint union `∐_{i : ι} X` of copies of `X`, with `ι` nonempty, by the
kernel pair of the fold map is an algebraic space. For `ι` with two elements this is
`(X ⊔ X)/(fold kernel pair)`. -/
theorem isAlgebraicSpace_fold (X : Scheme.{u}) (ι : Type*) [Small.{u} ι] [Nonempty ι] :
    IsAlgebraicSpace (quotientSpace
      (pullback.snd (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc fun _ : ι ↦ 𝟙 X))
      (pullback.fst (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc fun _ : ι ↦ 𝟙 X))) :=
  isAlgebraicSpace_kernelPair _

/-- The quotient of a scheme by the diagonal relation is an algebraic space. -/
theorem isAlgebraicSpace_id (X : Scheme.{u}) : IsAlgebraicSpace (quotientSpace (𝟙 X) (𝟙 X)) :=
  quotientSpace.isAlgebraicSpace (.id X)

/-- For the diagonal relation, the projection onto the quotient is an étale atlas. -/
theorem etaleAtlas_π_id (X : Scheme.{u}) : EtaleAtlas (quotientSpace.π (𝟙 X) (𝟙 X)) :=
  quotientSpace.etaleAtlas_π (.id X)

/-- For an étale monomorphism `ι : V ⟶ U` and an involution `τ` of `V` without fixed points, the
quotient of `U` by the relation `Δ ⊔ Γ`, which identifies `ι v` with `ι (τ v)`, is an algebraic
space. -/
theorem isAlgebraicSpace_coprodDesc {V : Scheme.{u}} (ι : V ⟶ U) (τ : V ⟶ V) [Etale ι] [Mono ι]
    (hττ : τ ≫ τ = 𝟙 V) (hτ : ∀ {T : Scheme.{u}} (f : T ⟶ V), f ≫ τ = f → IsEmpty T) :
    IsAlgebraicSpace (quotientSpace (coprod.desc (𝟙 U) (τ ≫ ι)) (coprod.desc (𝟙 U) ι)) :=
  quotientSpace.isAlgebraicSpace (.coprodDesc ι τ hττ hτ)

/-- The quotient of the affine line over `k` by the relation `Δ ⊔ Γ` with
`Γ = {(x, -x) : x ≠ 0}` is an algebraic space when `2` is a unit in `k`
(Stacks, Example 65.14.1 (02Z1)). -/
theorem isAlgebraicSpace_coprodDesc_gmToAffineLine {k : Type u} [CommRing k]
    (h2 : IsUnit (2 : k)) :
    IsAlgebraicSpace (quotientSpace (coprod.desc (𝟙 _) (gmNeg k ≫ gmToAffineLine k))
      (coprod.desc (𝟙 _) (gmToAffineLine k))) :=
  quotientSpace.isAlgebraicSpace (.coprodDesc_gmToAffineLine h2)

/-- The projection of the affine line over `k` onto its quotient by `Δ ⊔ Γ` is an étale atlas when
`2` is a unit in `k`. -/
theorem etaleAtlas_π_coprodDesc_gmToAffineLine {k : Type u} [CommRing k] (h2 : IsUnit (2 : k)) :
    EtaleAtlas (quotientSpace.π (coprod.desc (𝟙 _) (gmNeg k ≫ gmToAffineLine k))
      (coprod.desc (𝟙 _) (gmToAffineLine k))) :=
  quotientSpace.etaleAtlas_π (.coprodDesc_gmToAffineLine h2)

end TauCeti.QuotientSpaceExample
