/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.CategoryTheory.Semisimple.SplitSimpleFamily
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple.Object
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.FiniteSemisimple

/-!
# The binary forms are a split simple family in characteristic zero

Let `k` be a field of characteristic zero, not necessarily algebraically closed. This file proves
that the binary forms of degrees `0, 1, 2, …` are a split simple family in the category of
finite-dimensional representations of `SL₂` over `k`: their endomorphisms are the scalars, there are
no nonzero morphisms between binary forms of different degrees, and every finite-dimensional
representation of `SL₂` is a finite direct sum of binary forms.

## Main results

* `TauCeti.SpecialLinear.isSplitSimpleFamily_binaryForms`: the binary forms are a split simple
  family.

## References

* W. Fulton, J. Harris, *Representation Theory*, Section 11.1.
-/

public section

open CategoryTheory Limits

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] polynomialComodule

/-- **The binary forms are a split simple family.** Over a field of characteristic zero, the
endomorphisms of the binary forms of degree `d` are the scalars, there are no nonzero morphisms
between binary forms of different degrees, and every finite-dimensional representation of `SL₂` is a
finite direct sum of binary forms. -/
theorem isSplitSimpleFamily_binaryForms :
    IsSplitSimpleFamily k fun d : ℕ ↦
      (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) := by
  let S (d : ℕ) : FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2) :=
    FGComoduleCat.of (binaryForms k d)
  have (d : ℕ) : Simple (S d) := simple_binaryForms_of_charZero k d
  let e : ℕ ≃ SimpleClasses (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) :=
    SimpleClasses.equivOfFamily S (fun X _ ↦ (existsUnique_nonempty_iso_binaryForms X).exists)
      fun d _ h ↦ (existsUnique_nonempty_iso_binaryForms (S d)).unique ⟨Iso.refl _⟩ h
  refine .of_isFiniteSemisimpleCategory e (fun d ↦ ?_) fun d ↦ ?_
  · rw [SimpleClasses.equivOfFamily_apply]
    exact ⟨(SimpleClasses.classOfReprIso (S d)).symm⟩
  · have := Subcomodule.isSimpleOrder_of_isAtom (isAtom_binaryForms_of_charZero (k := k) (d := d))
    refine Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap k _).injective, fun f ↦ ?_⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isSimpleOrder (k := k) (L := binaryForms k d) f.asHom.hom
    refine ⟨c, End.ext (ObjectProperty.hom_ext _ ?_)⟩
    -- The identity of the object is by definition the bundled `Comodule.Hom.id`, see
    -- `FGComoduleCat.ofHom_id`.
    rw [End.algebraMap_asHom, FGComoduleCat.hom_smul]
    exact hc.symm

end TauCeti.SpecialLinear
