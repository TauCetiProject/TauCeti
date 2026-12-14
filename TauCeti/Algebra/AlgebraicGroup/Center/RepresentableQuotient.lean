/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Coinvariants

/-!
# The represented center quotient of an affine group of finite type

The quotient of a finite-type affine group over a field by its full scheme-theoretic center is
represented by the finite-type Hopf algebra of center-coinvariant functions. The coordinate
inclusion is faithfully flat. The group need not be reduced.

This file names the quotient and projection and gives their universal property: a homomorphism
whose kernel contains the center factors uniquely through the quotient.

The functor of points of the represented quotient is identified with the fppf center quotient of
`TauCeti.CommHopfAlgCat.centerQuotientFppfSheaf`, compatibly with the quotient projections.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotient`: the finite-type coordinate Hopf
  algebra of the quotient by the center.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientι`: the coordinate inclusion representing
  the center-quotient projection.
* `TauCeti.FiniteTypeCommHopfAlgCat.liftCenterQuotient`: the universal factorization through
  the represented center quotient.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientFppfIso`: representability of the fppf
  center quotient by `centerQuotient`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5.c.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§15–16.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

noncomputable section

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} [Field k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The finite-type coordinate Hopf algebra of the quotient of a finite-type affine group by its
scheme-theoretic center. It consists of the functions invariant under the center. -/
@[expose] noncomputable def centerQuotient : FiniteTypeCommHopfAlgCat.{u, u} k :=
  let hnormal := (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal
  ⟨CommHopfAlgCat.coinvariants hnormal, hnormal.finiteType_coinvariants⟩

/-- The inclusion of center-coinvariant functions. Contravariantly, this is the quotient
projection from a finite-type affine group to its represented center quotient. -/
@[expose] noncomputable def centerQuotientι : H.centerQuotient.obj ⟶ H.obj :=
  CommHopfAlgCat.coinvariantsι (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- The represented center-quotient projection is faithfully flat. -/
theorem faithfullyFlat_centerQuotientι :
    H.centerQuotientι.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  CommHopfAlgCat.faithfullyFlat_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- The fppf quotient of a finite-type affine group over a field by its center is represented by
`centerQuotient`. The group need not be reduced. -/
noncomputable def centerQuotientFppfIso :
    CommHopfAlgCat.centerQuotientFppfSheaf H.obj ≅
      CommHopfAlgCat.pointsFppfGroupObject H.centerQuotient.obj :=
  CommHopfAlgCat.coinvariantsFppfQuotientIso
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal

/-- Under representability, the fppf center-quotient projection is the affine group morphism
induced by the inclusion of center-coinvariant functions. -/
@[reassoc (attr := simp), simp]
theorem centerQuotientFppfProjection_comp_centerQuotientFppfIso_hom :
    CommHopfAlgCat.centerQuotientFppfProjection H.obj ≫ H.centerQuotientFppfIso.hom =
      CommHopfAlgCat.pointsFppfGroupObjectMap H.centerQuotientι := by
  simpa only [CommHopfAlgCat.centerQuotientFppfProjection_def, centerQuotientFppfIso,
    FiniteTypeCommHopfAlgCat.centerQuotientι, FiniteTypeCommHopfAlgCat.centerQuotient] using
      (CommHopfAlgCat.fppfQuotientProjection_comp_coinvariantsFppfQuotientIso_hom
        (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal)

variable {H}

/-- A homomorphism whose kernel contains the center factors through the represented center
quotient. -/
@[expose] noncomputable def liftCenterQuotient {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj)
    (hf : CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj) :
    K ⟶ H.centerQuotient.obj :=
  CommHopfAlgCat.liftCoinvariants
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf

/-- The factorization through the represented center quotient recovers the original
homomorphism. -/
@[reassoc (attr := simp)]
theorem liftCenterQuotient_comp_centerQuotientι {K : _root_.CommHopfAlgCat.{u} k}
    (f : K ⟶ H.obj)
    (hf : CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj) :
    liftCenterQuotient f hf ≫ H.centerQuotientι = f :=
  CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf

/-- The factorization through the represented center quotient is unique. -/
theorem liftCenterQuotient_unique {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj)
    (hf : CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj)
    (g : K ⟶ H.centerQuotient.obj) (hg : g ≫ H.centerQuotientι = f) :
    g = liftCenterQuotient f hf :=
  CommHopfAlgCat.liftCoinvariants_unique
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f hf g hg

/-- A homomorphism factors through the represented center quotient exactly when its kernel
contains the scheme-theoretic center. -/
theorem exists_comp_centerQuotientι_iff {K : _root_.CommHopfAlgCat.{u} k} (f : K ⟶ H.obj) :
    (∃ g : K ⟶ H.centerQuotient.obj, g ≫ H.centerQuotientι = f) ↔
      CommHopfAlgCat.kernelHopfIdeal f ≤ CommHopfAlgCat.centerDefiningIdeal H.obj :=
  CommHopfAlgCat.exists_comp_coinvariantsι_iff
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj).isNormal f

end FiniteTypeCommHopfAlgCat

end

end TauCeti
