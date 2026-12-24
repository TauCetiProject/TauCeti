/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuotientSheaf
public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Yoneda

/-!
# Quotients of schemes by étale equivalence relations

Let `s, t : R ⟶ U` be a pre-relation of schemes. An algebraic space is a presheaf with values in
`Type u`, and so is the underlying presheaf `quotientSpace s t` of the quotient sheaf
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`. It is the quotient `U/R`, with a projection
`quotientSpace.π s t : h_U ⟶ U/R`, where `h_U` is `yoneda.obj U`. Its universal property, its
kernel pair and the recognition of quotients hold on every subcanonical site on which presheaves of
`Type v` have a sheafification, where `v` is the universe of the morphisms, and are in
`TauCeti/CategoryTheory/Sites/QuotientSheaf/Yoneda.lean`.

Let `s, t` be an étale equivalence relation. A morphism `h_T ⟶ U/R` lifts to `U` over the members of
an fppf covering of `T`, where the base change of the projection is a base change of `s`. Being
étale and being surjective descend along fppf coverings, so the projection is an étale atlas as soon
as it is representable by schemes (`TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isKernelPair`).
Hence `U/R` is an algebraic space if and only if its diagonal is representable by schemes
(`quotientSpace.isAlgebraicSpace_iff`).

The diagonal of `U/R` is representable fppf locally for every equivalence relation `s, t` with `t`
locally of finite type, étale or not: its base change along `h_{U × U} ⟶ U/R × U/R` is
`(t, s) : R ⟶ U × U`, so for `x, y : h_T ⟶ U/R` there is an fppf covering of `T` over whose
members the locus where `x` and `y` agree is a scheme. Its structure morphism is a monomorphism
locally of finite type, since `(t, s)` is, and hence it is locally quasi-finite
(`quotientSpace.exists_cover_isPullback_diag`).

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace s t`: the fppf quotient `U/R` as a presheaf of
  `Type u` on schemes.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.π s t`: the projection `h_U ⟶ U/R`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.exists_cover_isPullback_diag`: the diagonal of
  `U/R` is fppf locally representable by schemes, for an equivalence relation `s, t` with `t`
  locally of finite type.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.isAlgebraicSpace_iff`: `U/R` is an algebraic
  space if and only if its diagonal is representable by schemes.

## References

* [Stacks Project, Lemma 65.10.4](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Theorem 65.10.5](https://stacks.math.columbia.edu/tag/02WW)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-! ### The quotient of a scheme by a pre-relation -/

section PreRelation

variable {R U : Scheme.{u}} (s t : R ⟶ U)

/-- The quotient `U/R` of a pre-relation `s, t : R ⟶ U` of schemes for the fppf topology, as a
presheaf of `Type u` on schemes: the underlying presheaf of the quotient sheaf
`TauCeti.AlgebraicGeometry.Spaces.quotientSheaf s t`. -/
noncomputable abbrev quotientSpace : SchemePresheaf.{u} :=
  (quotientSheaf s t).obj

/-- The projection `h_U ⟶ U/R` onto the quotient, sending a point of `U` to its class. This is
`TauCeti.CategoryTheory.quotientSheaf.yonedaπ` for the fppf topology, whose API applies. -/
noncomputable abbrev quotientSpace.π : yoneda.obj U ⟶ quotientSpace s t :=
  TauCeti.CategoryTheory.quotientSheaf.yonedaπ Scheme.fppfTopology s t

end PreRelation

/-! ### Quotients by equivalence relations -/

section EquivalenceRelation

variable {R U : Scheme.{u}} {s t : R ⟶ U}

/-- **The diagonal of `U/R` is fppf locally representable.** For an equivalence relation
`s, t : R ⟶ U` with `t` locally of finite type, for instance an étale equivalence relation, and
`x, y : h_T ⟶ U/R`, there is an fppf covering of `T` over whose members the base change of the
diagonal of `U/R` along `(x, y)` is a morphism of schemes. This morphism is a monomorphism, in
particular separated, and it is locally of finite type and locally quasi-finite. -/
theorem quotientSpace.exists_cover_isPullback_diag (h : IsEquivalenceRelation t s)
    [LocallyOfFiniteType t] {T : Scheme.{u}} (x y : yoneda.obj T ⟶ quotientSpace s t) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage T, ∀ i, ∃ (Z : Scheme.{u}) (p : Z ⟶ 𝒰.X i)
      (q : yoneda.obj Z ⟶ quotientSpace s t),
      IsPullback q (yoneda.map p) (diag (quotientSpace s t))
          (yoneda.map (𝒰.f i) ≫ prod.lift x y) ∧
        Mono p ∧ LocallyOfFiniteType p ∧ LocallyQuasiFinite p :=
  Spaces.exists_cover_isPullback_diag
    (TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ h) x y

end EquivalenceRelation

/-! ### Quotients by étale equivalence relations -/

section EtaleEquivRel

variable {R U : Scheme.{u}} {s t : R ⟶ U}

/-- For an étale equivalence relation `s, t : R ⟶ U` such that `U/R` has representable diagonal, the
projection `h_U ⟶ U/R` is an étale atlas. -/
theorem quotientSpace.etaleAtlas_π (h : EtaleEquivRel s t)
    (hd : RepresentableDiagonal (quotientSpace s t)) : EtaleAtlas (quotientSpace.π s t) :=
  have := h.etale_s
  .of_isKernelPair
    (TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ h.isEquivalenceRelation)
    (hd.relativelyRepresentable _)

/-- **Quotients by étale equivalence relations.** For an étale equivalence relation `s, t : R ⟶ U`
on a scheme, the quotient `U/R` is an algebraic space if and only if its diagonal is representable
by schemes. The projection is then an étale atlas (`quotientSpace.etaleAtlas_π`). -/
theorem quotientSpace.isAlgebraicSpace_iff (h : EtaleEquivRel s t) :
    IsAlgebraicSpace (quotientSpace s t) ↔ RepresentableDiagonal (quotientSpace s t) :=
  ⟨fun hF ↦ hF.representableDiagonal, fun hd ↦
    ⟨(quotientSheaf s t).property, hd, U, quotientSpace.π s t, quotientSpace.etaleAtlas_π h hd⟩⟩

end EtaleEquivRel

end TauCeti.AlgebraicGeometry.Spaces
