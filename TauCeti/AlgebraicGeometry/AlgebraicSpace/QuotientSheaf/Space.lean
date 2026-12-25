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

If `s, t` is an étale equivalence relation, then `U/R` is an algebraic space, the projection
`h_U ⟶ U/R` is an étale atlas, and `R` is its kernel pair (`etaleQuotientTheorem`). This is
`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_isKernelPair` for the projection, whose proof
descends the base changes of the diagonal and of the projection along fppf coverings.

The diagonal of `U/R` is representable for every equivalence relation `s, t` such that
`(t, s) : R ⟶ U × U` is locally of finite type (`quotientSpace.representableDiagonal`), whether or
not `s` and `t` are étale. Its base change along `h_{U × U} ⟶ U/R × U/R` is `(t, s)`, a
monomorphism, so it is locally of finite type, locally quasi-finite and separated
(`quotientSpace.diagonal_locallyQuasiFinite`).

## Main definitions

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace s t`: the fppf quotient `U/R` as a presheaf of
  `Type u` on schemes.
* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.π s t`: the projection `h_U ⟶ U/R`.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.quotientSpace.representableDiagonal`: the diagonal of `U/R` is
  representable by schemes, for an equivalence relation `s, t` with `(t, s) : R ⟶ U × U` locally of
  finite type.
* `TauCeti.AlgebraicGeometry.Spaces.etaleQuotientTheorem`: the quotient `U/R` by an étale
  equivalence relation is an algebraic space, with étale atlas `h_U ⟶ U/R`, whose kernel pair is
  `R`. The first two parts are also `quotientSpace.isAlgebraicSpace` and
  `quotientSpace.etaleAtlas_π`.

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

/-- For an equivalence relation `s, t : R ⟶ U` such that `(t, s) : R ⟶ U × U` is locally of finite
type, for instance an étale equivalence relation, the diagonal of `U/R` is representable by
monomorphisms of schemes that are locally of finite type, locally quasi-finite and separated. -/
theorem quotientSpace.diagonal_locallyQuasiFinite (h : IsEquivalenceRelation t s)
    [LocallyOfFiniteType (prod.lift t s)] :
    MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated ⊓
        MorphismProperty.monomorphisms Scheme.{u})
      (diag (quotientSpace s t)) :=
  diagonal_locallyQuasiFinite_of_isKernelPair (quotientSheaf s t).property
    (TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ h)

/-- **The diagonal of `U/R` is representable by schemes**, for an equivalence relation
`s, t : R ⟶ U` such that `(t, s) : R ⟶ U × U` is locally of finite type. -/
theorem quotientSpace.representableDiagonal (h : IsEquivalenceRelation t s)
    [LocallyOfFiniteType (prod.lift t s)] : RepresentableDiagonal (quotientSpace s t) :=
  representableDiagonal_iff_diag.2 (quotientSpace.diagonal_locallyQuasiFinite h).rep

end EquivalenceRelation

/-! ### Quotients by étale equivalence relations -/

section EtaleEquivRel

variable {R U : Scheme.{u}} {s t : R ⟶ U}

/-- **The quotient of a scheme by an étale equivalence relation is an algebraic space** (Stacks,
Spaces, Theorem 65.10.5 (02WW)). -/
theorem quotientSpace.isAlgebraicSpace (h : EtaleEquivRel s t) :
    IsAlgebraicSpace (quotientSpace s t) :=
  have := h.etale_s
  .of_isKernelPair (quotientSheaf s t).property
    (TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ h.isEquivalenceRelation)

/-- For an étale equivalence relation `s, t : R ⟶ U`, the projection `h_U ⟶ U/R` is an étale
atlas. -/
theorem quotientSpace.etaleAtlas_π (h : EtaleEquivRel s t) : EtaleAtlas (quotientSpace.π s t) :=
  have := h.etale_s
  .of_isKernelPair
    (TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ h.isEquivalenceRelation)
    ((quotientSpace.isAlgebraicSpace h).representableDiagonal.relativelyRepresentable _)

/-- **Quotients by étale equivalence relations** (Stacks, Spaces, Theorem 65.10.5 (02WW)). For an
étale equivalence relation `s, t : R ⟶ U` on a scheme, the quotient `U/R` is an algebraic space, the
projection `h_U ⟶ U/R` is an étale atlas, and `R` with `t` and `s` is its kernel pair. -/
theorem etaleQuotientTheorem (h : EtaleEquivRel s t) :
    IsAlgebraicSpace (quotientSpace s t) ∧ EtaleAtlas (quotientSpace.π s t) ∧
      IsKernelPair (quotientSpace.π s t) (yoneda.map t) (yoneda.map s) :=
  ⟨quotientSpace.isAlgebraicSpace h, quotientSpace.etaleAtlas_π h,
    TauCeti.CategoryTheory.quotientSheaf.isKernelPair_yonedaπ h.isEquivalenceRelation⟩

end EtaleEquivRel

end TauCeti.AlgebraicGeometry.Spaces
