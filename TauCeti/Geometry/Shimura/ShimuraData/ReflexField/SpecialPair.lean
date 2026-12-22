/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.Torus
public import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Reflex fields and special pairs

The reflex field `E(T, h)` of a special pair of a pure Shimura datum `(G, X)` contains the reflex
field `E(G, X)`. It is the field over which the reciprocity law at the special point is stated.

As `E(T, h)` is a number field, so is `E(G, X)` as soon as `(G, X)` has a special point, and then
the automorphisms of `ℂ` fixing `E(G, X)` are exactly those preserving the cocharacter class.
A morphism of data shrinks the reflex field of a special pair as well.

See J. S. Milne, *Introduction to Shimura varieties*, §12, Definition 12.5 and Remark 12.3.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

variable {D E : PureDatum}

/-- The reflex field of a pure Shimura datum is contained in that of each of its special pairs. -/
theorem SpecialPair.reflexField_le (P : D.SpecialPair) : D.reflexField ≤ P.datum.reflexField :=
  P.inclusion.reflexField_le

/-- The reflex field of the image of a special pair under a morphism of data is contained in the
reflex field of the pair. -/
theorem SpecialPair.reflexField_map_le (P : D.SpecialPair) (f : D ⟶ E) :
    (P.map f).datum.reflexField ≤ P.datum.reflexField :=
  (P.mapTorus f).reflexField_le

namespace IsSpecial

variable {x : D.Point}

/-- If a pure Shimura datum has a special point, the automorphisms of `ℂ` preserving its
cocharacter class form an open subgroup. -/
theorem isOpen_stabilizer_cocharacterClass (hx : IsSpecial x) :
    IsOpen (MulAction.stabilizer Gal(ℂ/ℚ) D.cocharacterClass : Set Gal(ℂ/ℚ)) := by
  obtain ⟨P, -⟩ := (isSpecial_def x).mp hx
  rw [← P.inclusion.map_cocharacterClass]
  exact Subgroup.isOpen_mono (CocharacterClass.stabilizer_le_stabilizer_map_baseChangeMap _ _)
    (isOpen_stabilizer_cocharacterClass_ofTorus P.torus P.lift)

/-- The reflex field of a pure Shimura datum with a special point is a number field. -/
theorem numberField_reflexField (hx : IsSpecial x) : NumberField D.reflexField :=
  have : FiniteDimensional ℚ D.reflexField := by
    rw [reflexField_def]
    exact CocharacterClass.finiteDimensional_fieldOfDefinition_of_isOpen
      hx.isOpen_stabilizer_cocharacterClass
  ⟨⟩

/-- For a pure Shimura datum with a special point, the automorphisms of `ℂ` fixing the reflex field
are exactly those preserving the cocharacter class. -/
theorem fixingSubgroup_reflexField (hx : IsSpecial x) :
    D.reflexField.fixingSubgroup = MulAction.stabilizer Gal(ℂ/ℚ) D.cocharacterClass := by
  rw [reflexField_def, CocharacterClass.fixingSubgroup_fieldOfDefinition_of_isOpen
    hx.isOpen_stabilizer_cocharacterClass]

/-- For a pure Shimura datum with a special point, the reflex field is the smallest subfield `F` of
`ℂ` such that every automorphism of `ℂ` over `F` preserves the cocharacter class. -/
theorem reflexField_le_iff (hx : IsSpecial x) {F : IntermediateField ℚ ℂ} :
    D.reflexField ≤ F ↔ F.fixingSubgroup ≤ MulAction.stabilizer Gal(ℂ/ℚ) D.cocharacterClass := by
  rw [reflexField_def, CocharacterClass.fieldOfDefinition_le_iff_of_isOpen
    hx.isOpen_stabilizer_cocharacterClass]

end IsSpecial

end TauCeti.Shimura.PureDatum
