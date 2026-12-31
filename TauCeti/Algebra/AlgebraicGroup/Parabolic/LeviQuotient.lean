/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical.LeviQuotient
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Quotient

/-!
# Parabolic subgroups of Levi quotients

Let `G` be an affine group of finite type over a field `F`, let `P` be a parabolic subgroup, and let
`P → M` be a Levi quotient (`TauCeti.HopfIdeal.IsLeviQuotient`). The inverse image in `P` of a
parabolic subgroup `Q` of `M` is a parabolic subgroup of `G`. Its unipotent radical maps into that
of `Q`, by `TauCeti.HopfIdeal.quotientPointsMap_mem_unipotentRadicalPoints`. This is the group
theory behind the transitivity of parabolic induction and restriction.

## Main results

* `TauCeti.HopfIdeal.IsLeviQuotient.isParabolic_comapOfSurjective_map`: inverse images of parabolic
  subgroups of `M` are parabolic subgroups of `G`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.22.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal.IsLeviQuotient

universe u

variable {F : Type u} [Field F] {G M : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G}
  {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I}

/-- **Parabolic subgroups of a Levi quotient.** Let `P → M` be a Levi quotient of a parabolic
subgroup `P` of `G`. The inverse image in `P` of a parabolic subgroup of `M` is a parabolic subgroup
of `G`. -/
theorem isParabolic_comapOfSurjective_map (hp : I.IsLeviQuotient p) (hI : I.IsParabolic F G.obj)
    {J : HopfIdeal F M} (hJ : J.IsParabolic F M.obj) :
    ((J.map p.hom).comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).IsParabolic F G.obj := by
  have hN := FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal
    (FiniteTypeCommHopfAlgCat.quotient G I)
  rw [← hp.kernelHopfIdeal_eq] at hN
  have hJ' := IsParabolic.map (G := FiniteTypeCommHopfAlgCat.quotient G I) hJ p hp.injective
    ((smoothCommHopfAlgProperty_iff _).mpr
      ((smoothUnipotentCommHopfAlgProperty_iff _ _).mp hN.smoothUnipotent).1)
  have hI' : (kerOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _)).IsParabolic F G.obj := by
    simpa only [CommHopfAlgCat.hom_mkQuotient, kerOfSurjective_mkBialgHom] using hI
  exact IsParabolic.comapOfSurjective (Q := FiniteTypeCommHopfAlgCat.quotient G I) _ _ hI' hJ'

end TauCeti.HopfIdeal.IsLeviQuotient
