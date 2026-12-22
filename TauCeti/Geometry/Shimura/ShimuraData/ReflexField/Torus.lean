/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.ReflexField.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Torus
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.MultiplicativeType
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# The reflex field of a torus datum

For the pure Shimura datum of a rational torus `T` and an algebraic homomorphism `h` from the
Deligne torus to `T_ℝ`, conjugation is trivial, so the reflex field `E(T, h)` is the field of
definition of the single cocharacter `μ_h`. A torus is split by a finite extension, over which all
its cocharacters are defined. Hence `E(T, h)` is a number field, and it is `ℚ` if `T` is split.

See J. S. Milne, *Introduction to Shimura varieties*, §12, Example 12.4 and Definition 12.5.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

namespace TauCeti.Shimura.PureDatum

variable (T : TorusCommHopfAlgCat ℚ)
  (h : baseChange (K := ℝ) T.obj.obj ⟶ CommHopfAlgCat.of ℝ DeligneTorus.S)

/-- An automorphism of `ℂ` preserves the cocharacter class of a torus datum exactly when it fixes
the individual cocharacter `μ_h`. -/
theorem smul_cocharacterClass_ofTorus_eq_self_iff (σ : Gal(ℂ/ℚ)) :
    σ • (ofTorus T h).cocharacterClass = (ofTorus T h).cocharacterClass ↔
      CocharacterClass.scalarConjCocharacter σ (cocharacter (ofTorus.point T h)) =
        cocharacter (ofTorus.point T h) := by
  have : Coalgebra.IsCocomm ℚ (ofTorus T h).G.obj.obj :=
    torusCommHopfAlgProperty.isCocomm ℚ T.obj T.property
  rw [← ofHom_cocharacter (ofTorus.point T h), CocharacterClass.smul_ofHom,
    CocharacterClass.ofHom_inj_of_isCocomm]

/-- The stabilizer of the cocharacter of a torus datum is open in the automorphism group of `ℂ`. -/
theorem isOpen_stabilizer_cocharacterClass_ofTorus :
    IsOpen (MulAction.stabilizer Gal(ℂ/ℚ) (ofTorus T h).cocharacterClass : Set Gal(ℂ/ℚ)) :=
  CocharacterClass.isOpen_stabilizer_of_multiplicativeType
    (torusCommHopfAlgProperty.multiplicativeType ℚ T.obj T.property) _

/-- The reflex field `E(T, h)` of a torus datum is a number field. -/
instance numberField_reflexField_ofTorus : NumberField (ofTorus T h).reflexField :=
  have : FiniteDimensional ℚ (ofTorus T h).reflexField := by
    rw [reflexField_def]
    exact CocharacterClass.finiteDimensional_fieldOfDefinition_of_isOpen
      (isOpen_stabilizer_cocharacterClass_ofTorus T h)
  ⟨⟩

/-- The automorphisms of `ℂ` fixing the reflex field `E(T, h)` of a torus datum are exactly those
fixing the cocharacter `μ_h`. -/
theorem mem_fixingSubgroup_reflexField_ofTorus_iff (σ : Gal(ℂ/ℚ)) :
    σ ∈ (ofTorus T h).reflexField.fixingSubgroup ↔
      CocharacterClass.scalarConjCocharacter σ (cocharacter (ofTorus.point T h)) =
        cocharacter (ofTorus.point T h) := by
  rw [reflexField_def, CocharacterClass.fixingSubgroup_fieldOfDefinition_of_isOpen
    (isOpen_stabilizer_cocharacterClass_ofTorus T h), MulAction.mem_stabilizer_iff,
    smul_cocharacterClass_ofTorus_eq_self_iff]

/-- The reflex field of the datum of a split rational torus is `ℚ`. -/
theorem reflexField_ofTorus_eq_bot (hT : splitTorusCommHopfAlgProperty ℚ T.obj) :
    (ofTorus T h).reflexField = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [mem_reflexField_iff] at hx
  exact IntermediateField.mem_bot.mpr ((IsAlgClosed.mem_range_algebraMap_iff_fixed x).mpr fun σ ↦
    hx σ (CocharacterClass.smul_eq_self_of_groupLikeSpanned (hT.groupLikeSpanned ℚ _) σ _))

end TauCeti.Shimura.PureDatum
