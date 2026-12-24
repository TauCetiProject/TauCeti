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
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) where
  bijective_algebraMap d := by
    have := simple_binaryForms_of_charZero k d
    have := Subcomodule.isSimpleOrder_of_isAtom (isAtom_binaryForms_of_charZero (k := k) (d := d))
    refine ⟨(algebraMap k _).injective, fun f ↦ ?_⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isSimpleOrder (k := k) (L := binaryForms k d) f.asHom.hom
    refine ⟨c, End.ext ?_⟩
    rw [End.algebraMap_asHom]
    exact ObjectProperty.hom_ext _ hc.symm
  homOrthogonal d e hde := by
    have := simple_binaryForms_of_charZero k d
    have := simple_binaryForms_of_charZero k e
    have h (f : (FGComoduleCat.of (binaryForms k d) :
        FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k 2)) ⟶
          FGComoduleCat.of (binaryForms k e)) : f = 0 := by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hde ((existsUnique_nonempty_iso_binaryForms
        (FGComoduleCat.of (binaryForms k d))).unique ⟨Iso.refl _⟩ ⟨asIso f⟩)
    exact ⟨fun f g ↦ (h f).trans (h g).symm⟩
  exists_iso_biproduct X := by
    obtain ⟨κ, _, f, hf, _, ⟨i⟩⟩ := IsFiniteSemisimpleCategory.exists_biproduct_simples X
    choose d hd using fun l ↦ (existsUnique_nonempty_iso_binaryForms (f l)).exists
    exact ⟨κ, inferInstance, d, ⟨i ≪≫ biproduct.mapIso fun l ↦ (hd l).some⟩⟩

end TauCeti.SpecialLinear
