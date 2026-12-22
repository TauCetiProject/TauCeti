/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter
public import TauCeti.Geometry.Shimura.ShimuraData.Pure

/-!
# The reflex field of a pure Shimura datum

For a point `h` of a pure Shimura datum `(G, X)`, the cocharacter `μ_h(z) = h_ℂ(z, 1)` is a
cocharacter of the complex group `G_ℂ`. Its conjugacy class does not depend on `h`, and since `G`
is defined over `ℚ` the group `Aut(ℂ/ℚ)` acts on such classes. The reflex field `E(G, X)` is the
subfield of `ℂ` fixed by the automorphisms preserving the class.

A morphism of data `(G, X) → (G', X')` carries the class of `X` to that of `X'`, so
`E(G', X') ⊆ E(G, X)`.

## Main declarations

* `TauCeti.Shimura.PureDatum.cocharacter`: the cocharacter `μ_h` of `G_ℂ`.
* `TauCeti.Shimura.PureDatum.cocharacterClass`: the conjugacy class of `μ_h`, for any `h`.
* `TauCeti.Shimura.PureDatum.reflexField`: the reflex field, as a subfield of `ℂ`.
* `TauCeti.Shimura.PureDatum.Hom.reflexField_le`: a morphism of data shrinks the reflex field.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §12, Definition 12.2 and Remark 12.3.
-/

public section

open CategoryTheory

namespace TauCeti.Shimura.PureDatum

open TauCeti.CommHopfAlgCat

noncomputable section

variable {D E : PureDatum}

/-- The cocharacter `μ_h(z) = h_ℂ(z, 1)` of a point of a pure Shimura datum, as a cocharacter of
the complex extension of the rational group. -/
def cocharacter (h : D.Point) : baseChange (K := ℂ) D.G.obj.obj ⟶
    CommHopfAlgCat.of ℂ (LaurentPolynomial ℂ) :=
  (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv ≫ DeligneTorus.cocharacter h.val

/-- The cocharacter of a point is that of its Deligne torus homomorphism, transported along the
comparison of the two ways to extend the rational group to `ℂ`. -/
theorem cocharacter_def (h : D.Point) :
    cocharacter h = (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv ≫
      DeligneTorus.cocharacter h.val :=
  (rfl)

/-- A morphism of data sends the cocharacter of a point to the cocharacter of its image. -/
@[simp]
theorem cocharacter_mapPoint (f : D ⟶ E) (h : D.Point) :
    cocharacter (f.mapPoint h) = baseChangeMap (K := ℂ) f.comap ≫ cocharacter h := by
  rw [cocharacter_def, cocharacter_def, Hom.coe_mapPoint, baseChangeFunctor_map,
    DeligneTorus.cocharacter_comp, Iso.inv_comp_eq,
    ← baseChangeMap_baseChangeMap_comp_baseChangeTowerIso_hom_assoc, Iso.hom_inv_id_assoc]

variable (D) in
/-- The conjugacy class of cocharacters of `G_ℂ` attached to a pure Shimura datum `(G, X)`. -/
def cocharacterClass : CocharacterClass (baseChange (K := ℂ) D.G.obj.obj) :=
  CocharacterClass.map (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv D.X.cocharacterClass

/-- The cocharacter of every point represents the class of the datum. -/
theorem ofHom_cocharacter (h : D.Point) :
    CocharacterClass.ofHom (cocharacter h) = D.cocharacterClass := by
  rw [cocharacterClass, ShimuraData.ConjugacyClass.cocharacterClass_eq_of_mem_orbit h.property,
    CocharacterClass.map_ofHom, cocharacter_def]

/-- A morphism of data carries the cocharacter class of the source to that of the target. -/
theorem Hom.map_cocharacterClass (f : D ⟶ E) :
    CocharacterClass.map (baseChangeMap (K := ℂ) f.comap) D.cocharacterClass =
      E.cocharacterClass := by
  obtain ⟨h⟩ : Nonempty D.Point := inferInstance
  rw [← ofHom_cocharacter h, CocharacterClass.map_ofHom, ← cocharacter_mapPoint,
    ofHom_cocharacter]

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

end

end TauCeti.Shimura.PureDatum
