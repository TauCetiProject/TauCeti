/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.Abelianization
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact

/-!
# The extension of an algebraic group by its abelianization

For an affine group `G` of finite type over a field, this file packages the derived subgroup
`G_der` and the quotient `G^ab = G / G_der` as affine groups of finite type, together with the short
exact sequence `1 → G_der → G → G^ab → 1`. The group `G` need be neither smooth nor connected.

## Main definitions

* `TauCeti.FiniteTypeCommHopfAlgCat.derived`, `TauCeti.FiniteTypeCommHopfAlgCat.derivedπ`: the
  coordinate Hopf algebra of `G_der`, and restriction of functions from `G` to `G_der`.
* `TauCeti.FiniteTypeCommHopfAlgCat.abelianization`,
  `TauCeti.FiniteTypeCommHopfAlgCat.abelianizationι`: the coordinate Hopf algebra of `G^ab`, and the
  coordinate map of the projection `G → G^ab`.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.isShortExact_abelianizationι_derivedπ`: the sequence
  `1 → G_der → G → G^ab → 1` is exact.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6.d.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The coordinate Hopf algebra of the derived subgroup of an affine group of finite type. -/
noncomputable abbrev derived : FiniteTypeCommHopfAlgCat.{u, u} k :=
  quotient H (CommHopfAlgCat.derivedDefiningIdeal H.obj)

/-- Restriction of functions to the derived subgroup, the coordinate map of `G_der → G`. -/
noncomputable abbrev derivedπ : H.obj ⟶ H.derived.obj :=
  CommHopfAlgCat.mkQuotient H.obj (CommHopfAlgCat.derivedDefiningIdeal H.obj)

/-- The coordinate Hopf algebra of the abelianization `G^ab = G / G_der` of an affine group of
finite type. It consists of the functions on `G` invariant under `G_der`. -/
noncomputable def abelianization : FiniteTypeCommHopfAlgCat.{u, u} k :=
  let hnormal := CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj
  ⟨CommHopfAlgCat.coinvariants hnormal, hnormal.finiteType_coinvariants⟩

/-- The coordinate Hopf algebra of `G^ab` consists of the coinvariants of `G_der`. -/
theorem abelianization_obj : H.abelianization.obj =
    CommHopfAlgCat.coinvariants (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj) :=
  (rfl)

/-- The inclusion of the functions invariant under `G_der`, the coordinate map of the projection
`G → G^ab`. -/
noncomputable def abelianizationι : H.abelianization.obj ⟶ H.obj :=
  CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj)

/-- The abelianization is commutative. -/
instance isCocomm_abelianization : Coalgebra.IsCocomm k H.abelianization.obj :=
  CommHopfAlgCat.isCocomm_coinvariants_derivedDefiningIdeal H.obj

/-- **The sequence `1 → G_der → G → G^ab → 1` is exact.** -/
theorem isShortExact_abelianizationι_derivedπ :
    CommHopfAlgCat.IsShortExact H.abelianizationι H.derivedπ :=
  CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient
    (CommHopfAlgCat.isNormal_derivedDefiningIdeal H.obj)

end FiniteTypeCommHopfAlgCat

end TauCeti
