/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# The reflex field of a pure Shimura datum

The cocharacters `μ_h(z) = h_ℂ(z, 1)` of the points `h` of a pure Shimura datum `(G, X)` lie in a
single conjugacy class of cocharacters of the complex group `G_ℂ`, and since `G` is defined over `ℚ`
the group `Aut(ℂ/ℚ)` acts on such classes. The reflex field `E(G, X)` is the
subfield of `ℂ` fixed by the automorphisms preserving the class. These automorphisms form an
open subgroup, so `E(G, X)` is a number field and they are exactly the automorphisms fixing it.

A morphism of data `(G, X) → (G', X')` carries the class of `X` to that of `X'`, so
`E(G', X') ⊆ E(G, X)`.

## Main declarations

* `TauCeti.Shimura.PureDatum.reflexField`: the reflex field, as a subfield of `ℂ`.
* `TauCeti.Shimura.PureDatum.Hom.reflexField_le`: a morphism of data shrinks the reflex field.
* `TauCeti.Shimura.PureDatum.numberField_reflexField`: the reflex field is a number field.
* `TauCeti.Shimura.PureDatum.fixingSubgroup_reflexField` and
  `TauCeti.Shimura.PureDatum.reflexField_le_iff`: its fixing subgroup is the stabilizer of the
  class, and it is the smallest subfield of `ℂ` with that property.
* `TauCeti.Shimura.PureDatum.reflexField_eq_bot_of_augmentation_eq_bot`: it is `ℚ` if `G` is
  trivial.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §12, Definition 12.2 and Remark 12.3.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

open TauCeti.CommHopfAlgCat

noncomputable section

variable {D E : PureDatum}

variable (D) in
/-- The **reflex field** `E(G, X)` of a pure Shimura datum: the field of definition in `ℂ` of its
conjugacy class of cocharacters. -/
def reflexField : IntermediateField ℚ ℂ :=
  D.cocharacterClass.fieldOfDefinition

/-- The reflex field is the field of definition of the cocharacter class. -/
theorem reflexField_def : D.reflexField = D.cocharacterClass.fieldOfDefinition :=
  (rfl)

/-- A complex number lies in the reflex field exactly when it is fixed by every automorphism of
`ℂ` preserving the cocharacter class. -/
@[simp]
theorem mem_reflexField_iff {x : ℂ} :
    x ∈ D.reflexField ↔ ∀ σ : Gal(ℂ/ℚ), σ • D.cocharacterClass = D.cocharacterClass → σ x = x := by
  simp [reflexField_def]

/-- A morphism `(G, X) → (G', X')` of pure Shimura data gives `E(G', X') ⊆ E(G, X)`. -/
theorem Hom.reflexField_le (f : D ⟶ E) : E.reflexField ≤ D.reflexField := by
  rw [reflexField_def, reflexField_def, ← f.map_cocharacterClass]
  exact CocharacterClass.fieldOfDefinition_map_baseChangeMap_le f.comap _

/-- Isomorphic pure Shimura data have the same reflex field. -/
theorem reflexField_eq_of_iso (e : D ≅ E) : D.reflexField = E.reflexField :=
  le_antisymm (Hom.reflexField_le e.inv) (Hom.reflexField_le e.hom)

variable (D) in
/-- The automorphisms of `ℂ` preserving the cocharacter class of a pure Shimura datum form an open
subgroup. -/
theorem isOpen_stabilizer_cocharacterClass :
    IsOpen (MulAction.stabilizer Gal(ℂ/ℚ) D.cocharacterClass : Set Gal(ℂ/ℚ)) :=
  have : Algebra.FiniteType ℚ D.G.obj.obj := FiniteTypeCommHopfAlgCat.finiteType D.G.obj
  CocharacterClass.isOpen_stabilizer_of_isAlgClosed _

/-- **The reflex field of a pure Shimura datum is a number field.** -/
instance numberField_reflexField : NumberField D.reflexField :=
  have : FiniteDimensional ℚ D.reflexField := by
    rw [reflexField_def]
    exact CocharacterClass.finiteDimensional_fieldOfDefinition_of_isOpen
      D.isOpen_stabilizer_cocharacterClass
  ⟨⟩

/-- The automorphisms of `ℂ` fixing the reflex field are exactly those preserving the cocharacter
class. -/
@[simp]
theorem fixingSubgroup_reflexField :
    D.reflexField.fixingSubgroup = MulAction.stabilizer Gal(ℂ/ℚ) D.cocharacterClass := by
  rw [reflexField_def, CocharacterClass.fixingSubgroup_fieldOfDefinition_of_isOpen
    D.isOpen_stabilizer_cocharacterClass]

/-- The reflex field is the smallest subfield `F` of `ℂ` such that every automorphism of `ℂ` over
`F` preserves the cocharacter class. -/
theorem reflexField_le_iff {F : IntermediateField ℚ ℂ} :
    D.reflexField ≤ F ↔ F.fixingSubgroup ≤ MulAction.stabilizer Gal(ℂ/ℚ) D.cocharacterClass := by
  rw [reflexField_def, CocharacterClass.fieldOfDefinition_le_iff_of_isOpen
    D.isOpen_stabilizer_cocharacterClass]

/-- The reflex field of a datum whose group is trivial is `ℚ`. -/
theorem reflexField_eq_bot_of_augmentation_eq_bot
    (hD : HopfIdeal.augmentation ℚ D.G.obj.obj = ⊥) : D.reflexField = ⊥ := by
  rw [eq_bot_iff, reflexField_le_iff]
  refine fun σ _ ↦ MulAction.mem_stabilizer_iff.mpr ?_
  -- The base change of the trivial group has only one cocharacter.
  rw [← ofHom_cocharacter (Classical.arbitrary D.Point), CocharacterClass.smul_ofHom]
  refine congrArg _ <| CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    AlgHom.ext_of_augmentation_eq_bot _ _ ?_
  rw [← baseChangeHopfIdeal_augmentation, hD, baseChangeHopfIdeal_bot]

end

end TauCeti.Shimura.PureDatum
