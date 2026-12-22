/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf.Space
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Checks: quotients of schemes by étale equivalence relations

* The quotient of a scheme `X` by the diagonal relation `(𝟙, 𝟙)` is the functor of points of `X`.
* The quotient of a disjoint union of copies of `X`, for instance `X ⊔ X`, by the kernel pair of the
  fold map to `X` is the functor of points of `X`. More generally this holds for the kernel pair of
  every étale surjective morphism.
* In both cases the quotient is an algebraic space, and the projection is an étale atlas.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Spaces

universe u

namespace TauCeti.QuotientSpaceExample

variable {X U : Scheme.{u}}

/-- The quotient of the source of an étale surjective morphism `q : U ⟶ X` by its kernel pair is
the functor of points of `X`. -/
noncomputable def kernelPairIso (q : U ⟶ X) [Etale q] [Surjective q] :
    quotientSpace (pullback.snd q q) (pullback.fst q q) ≅ yoneda.obj X :=
  have := ((etaleAtlas_yoneda_map_iff q).2 ⟨‹_›, ‹_›⟩).isLocallySurjective
    (IsAlgebraicSpace.yoneda_obj X).isSheaf
  quotientSpace.isoOfIsKernelPair (IsAlgebraicSpace.yoneda_obj X).isSheaf (yoneda.map q)
    ((IsPullback.of_hasPullback q q).map yoneda)

/-- The quotient of a scheme by the diagonal relation is its functor of points. -/
noncomputable def idIso (X : Scheme.{u}) : quotientSpace (𝟙 X) (𝟙 X) ≅ yoneda.obj X :=
  have := ((etaleAtlas_yoneda_map_iff (𝟙 X)).2 ⟨inferInstance, inferInstance⟩).isLocallySurjective
    (IsAlgebraicSpace.yoneda_obj X).isSheaf
  quotientSpace.isoOfIsKernelPair (IsAlgebraicSpace.yoneda_obj X).isSheaf (yoneda.map (𝟙 X))
    ((IsKernelPair.id_of_mono (𝟙 X)).map yoneda)

/-- The quotient of a disjoint union `∐_{i : ι} X` of copies of `X`, with `ι` nonempty, by the
kernel pair of the fold map is the functor of points of `X`. For `ι` with two elements this is
`(X ⊔ X)/(fold kernel pair) ≅ h_X`. -/
noncomputable def foldIso (X : Scheme.{u}) (ι : Type u) [Nonempty ι] :
    quotientSpace (pullback.snd (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc fun _ : ι ↦ 𝟙 X))
      (pullback.fst (Sigma.desc fun _ : ι ↦ 𝟙 X) (Sigma.desc fun _ : ι ↦ 𝟙 X)) ≅ yoneda.obj X :=
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : Etale (Sigma.desc fun _ : ι ↦ 𝟙 X) :=
    IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  kernelPairIso _

/-- The quotient by the kernel pair of an étale surjective morphism is an algebraic space. -/
theorem isAlgebraicSpace_kernelPair (q : U ⟶ X) [Etale q] [Surjective q] :
    IsAlgebraicSpace (quotientSpace (pullback.snd q q) (pullback.fst q q)) :=
  (IsAlgebraicSpace.yoneda_obj X).of_iso (kernelPairIso q).symm

/-- For the kernel pair of an étale surjective morphism, the projection onto the quotient is an
étale atlas. -/
theorem etaleAtlas_π_kernelPair (q : U ⟶ X) [Etale q] [Surjective q] :
    EtaleAtlas (quotientSpace.π (pullback.snd q q) (pullback.fst q q)) :=
  quotientSpace.etaleAtlas_π (.of_isKernelPair (IsPullback.of_hasPullback q q))
    (isAlgebraicSpace_kernelPair q).representableDiagonal

/-- The quotient of a scheme by the diagonal relation is an algebraic space. -/
theorem isAlgebraicSpace_id (X : Scheme.{u}) : IsAlgebraicSpace (quotientSpace (𝟙 X) (𝟙 X)) :=
  (IsAlgebraicSpace.yoneda_obj X).of_iso (idIso X).symm

/-- For the diagonal relation, the projection onto the quotient is an étale atlas. -/
theorem etaleAtlas_π_id (X : Scheme.{u}) : EtaleAtlas (quotientSpace.π (𝟙 X) (𝟙 X)) :=
  quotientSpace.etaleAtlas_π (EtaleEquivRel.id X) (isAlgebraicSpace_id X).representableDiagonal

end TauCeti.QuotientSpaceExample
