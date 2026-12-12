/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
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
  rw [← hx, cocharacterClass, Quotient.lift_mk]

/-- The class attached to a real homomorphism is represented by its cocharacter. -/
@[simp]
theorem cocharacterClass_ofHom (h : H ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S) :
    (ofHom h).cocharacterClass = CocharacterClass.ofHom (DeligneTorus.cocharacter h) :=
  cocharacterClass_eq_of_mem_orbit (mem_orbit_iff.mpr rfl)

/-- The cocharacter class of the image is the image of the cocharacter class under the
complexified target map. -/
theorem cocharacterClass_map (f : K ⟶ H) (X : ConjugacyClass H) :
    (map f X).cocharacterClass =
      CocharacterClass.map (baseChangeMap (K := ℂ) f) X.cocharacterClass := by
  obtain ⟨h, hh⟩ := X.nonempty_orbit
  rw [← mem_orbit_iff.mp hh, map_ofHom, cocharacterClass_ofHom, cocharacterClass_ofHom,
    DeligneTorus.cocharacter_comp, CocharacterClass.map_ofHom]

end ConjugacyClass

end TauCeti.ShimuraData
