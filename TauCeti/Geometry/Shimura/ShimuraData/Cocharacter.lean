/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Cocharacter
public import TauCeti.Geometry.Shimura.ShimuraData.ConjugacyClass

/-!
# The cocharacter class of a Deligne torus conjugacy class

A real conjugacy class of homomorphisms from the Deligne torus determines a complex conjugacy
class of cocharacters. This is the class whose field of definition is the reflex field for
a Shimura datum. The construction is natural under real group homomorphisms.

See J. S. Milne, *Introduction to Shimura Varieties*, §12.
-/

public section

open CategoryTheory
open TauCeti.CommHopfAlgCat

namespace TauCeti.ShimuraData

/-- Conjugacy classes of algebraic cocharacters under the complex points of an affine group. -/
abbrev CocharacterClass (G : CommHopfAlgCat ℂ) :=
  MulAction.orbitRel.Quotient (HopfAlgebra.points (R := ℂ) (H := G) (CommAlgCat.of ℂ ℂ))
    (G ⟶ CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ))

namespace CocharacterClass

variable {G : CommHopfAlgCat ℂ}

/-- The complex conjugacy class represented by an algebraic cocharacter. -/
noncomputable def ofHom (μ : G ⟶ CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) : CocharacterClass G :=
  ⟦μ⟧

/-- Inner conjugation preserves the class of a cocharacter. -/
@[simp]
theorem ofHom_innerConjugation
    (g : HopfAlgebra.points (R := ℂ) (H := G) (CommAlgCat.of ℂ ℂ))
    (μ : G ⟶ CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)) :
    ofHom ((G.innerConjugationIso g).hom ≫ μ) = ofHom μ := by
  rw [← CommHopfAlgCat.smul_hom_def g, ofHom, ofHom]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq

/-- In a commutative group, as for a torus, conjugate cocharacters are equal. -/
@[simp]
theorem ofHom_inj_of_isCocomm [Coalgebra.IsCocomm ℂ G]
    {μ ν : G ⟶ CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ)} :
    ofHom μ = ofHom ν ↔ μ = ν := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
    exact hg.symm.trans (CommHopfAlgCat.smul_hom_of_isCocomm g ν)
  · exact congrArg ofHom

end CocharacterClass

namespace ConjugacyClass

variable {H K : CommHopfAlgCat ℝ}

/-- The complex conjugacy class containing the cocharacter of each member of `X`. -/
noncomputable def cocharacterClass (X : ConjugacyClass H) :
    CocharacterClass (baseChange (K := ℂ) H) :=
  Quotient.lift (fun h ↦ CocharacterClass.ofHom (DeligneTorus.cocharacter h)) (by
    intro h h' hh'
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hh'
    rw [← hg, DeligneTorus.cocharacter_smul, CocharacterClass.ofHom_innerConjugation]) X

/-- The cocharacter attached to any member of `X` represents its cocharacter class. -/
theorem cocharacterClass_eq_of_mem_orbit {X : ConjugacyClass H}
    {h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S} (hh : h ∈ X.orbit) :
    X.cocharacterClass = CocharacterClass.ofHom (DeligneTorus.cocharacter h) := by
  have hx := MulAction.orbitRel.Quotient.mem_orbit.mp hh
  rw [← hx]
  rfl

/-- The class attached to a real homomorphism is represented by its cocharacter. -/
@[simp]
theorem cocharacterClass_ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    (ofHom h).cocharacterClass = CocharacterClass.ofHom (DeligneTorus.cocharacter h) :=
  cocharacterClass_eq_of_mem_orbit (mem_orbit_iff.mpr rfl)

/-- The cocharacter class of the image of `X` is represented by the composite of the
cocharacter of any member of `X` with the complexified target map. -/
theorem cocharacterClass_map (f : K ⟶ H) {X : ConjugacyClass H}
    (h : X.orbit) :
    (map f X).cocharacterClass =
      CocharacterClass.ofHom (baseChangeMap (K := ℂ) f ≫ DeligneTorus.cocharacter h.val) := by
  rw [← DeligneTorus.cocharacter_comp, ← cocharacterClass_ofHom, ← map_ofHom]
  exact congrArg (fun Y ↦ (map f Y).cocharacterClass) (mem_orbit_iff.mp h.property).symm

end ConjugacyClass

end TauCeti.ShimuraData
