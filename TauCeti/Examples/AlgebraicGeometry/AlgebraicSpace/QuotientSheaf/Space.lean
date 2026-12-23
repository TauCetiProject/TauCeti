/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Represented
import TauCeti.Examples.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Basic

/-!
# Checks: quotients of schemes by étale equivalence relations

The quotient sheaves of the diagonal relation `(𝟙, 𝟙)` on a scheme `X`, of the kernel pair of an
fppf covering of `X`, and of the kernel pair of the fold map `∐ X ⟶ X` are all `h_X`
(`TauCeti.AlgebraicGeometry.Spaces.QuotientSheafExample.diagonalQuotientSheafIso`,
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf.kernelPairIso`,
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf.sigmaDescIdKernelPairIso`). So in each case
`quotientSpace` is an algebraic space. For the diagonal relation and for the kernel pair of an
étale surjective morphism, the projection is an étale atlas.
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
    (isAlgebraicSpace_kernelPair q).representableDiagonal

/-- The quotient of a disjoint union `∐_{i : ι} X` of copies of `X`, with `ι` nonempty, by the
kernel pair of the fold map is an algebraic space. For `ι` with two elements this is
`(X ⊔ X)/(fold kernel pair)`. -/
theorem isAlgebraicSpace_fold (X : Scheme.{u}) (ι : Type*) [Small.{u} ι] [Nonempty ι] :
    IsAlgebraicSpace (quotientSpace
      (pullback.snd (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc fun _ : ι ↦ 𝟙 X))
      (pullback.fst (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc fun _ : ι ↦ 𝟙 X))) :=
  (IsAlgebraicSpace.yoneda_obj X).of_iso
    (TauCeti.CategoryTheory.quotientSheaf.yonedaIso
      (quotientSheaf.sigmaDescIdKernelPairIso X ι)).symm

/-- The quotient of a scheme by the diagonal relation is an algebraic space. -/
theorem isAlgebraicSpace_id (X : Scheme.{u}) : IsAlgebraicSpace (quotientSpace (𝟙 X) (𝟙 X)) :=
  (IsAlgebraicSpace.yoneda_obj X).of_iso
    (TauCeti.CategoryTheory.quotientSheaf.yonedaIso
      (QuotientSheafExample.diagonalQuotientSheafIso X).symm).symm

/-- For the diagonal relation, the projection onto the quotient is an étale atlas. -/
theorem etaleAtlas_π_id (X : Scheme.{u}) : EtaleAtlas (quotientSpace.π (𝟙 X) (𝟙 X)) :=
  quotientSpace.etaleAtlas_π (EtaleEquivRel.id X) (isAlgebraicSpace_id X).representableDiagonal

end TauCeti.QuotientSpaceExample
