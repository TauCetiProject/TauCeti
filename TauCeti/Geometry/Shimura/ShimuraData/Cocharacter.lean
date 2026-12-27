/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Cocharacter
public import TauCeti.Geometry.Shimura.ShimuraData.Pure

/-!
# The cocharacter class of a Deligne torus conjugacy class

A real conjugacy class of homomorphisms from the Deligne torus determines a complex conjugacy
class of cocharacters. This is the class whose field of definition is the reflex field for
a Shimura datum. The construction is natural under real group homomorphisms.

For a point `h` of a pure Shimura datum `(G, X)`, the cocharacter `μ_h(z) = h_ℂ(z, 1)` is a
cocharacter of the complex extension `G_ℂ` of the rational group. Its conjugacy class does not
depend on `h`, and a morphism of data carries the class of the source to that of the target.

## Main declarations

* `TauCeti.ShimuraData.ConjugacyClass.cocharacterClass`: the class attached to a real conjugacy
  class.
* `TauCeti.Shimura.PureDatum.cocharacter`: the cocharacter `μ_h` of `G_ℂ`, conjugated by `γ` when
  `h` is conjugated by a rational point `γ` (`TauCeti.Shimura.PureDatum.cocharacter_smul`).
* `TauCeti.Shimura.PureDatum.cocharacterClass`: the conjugacy class of `μ_h`, for any `h`.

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

namespace TauCeti.Shimura.PureDatum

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

/-- A morphism of data sends the cocharacter of a point to the cocharacter of its image. This is not
a `simp` lemma, because rewriting inside `CocharacterClass.ofHom (cocharacter (f.mapPoint h))` would
stop `ofHom_cocharacter` from reducing it to `E.cocharacterClass`. -/
theorem cocharacter_mapPoint (f : D ⟶ E) (h : D.Point) :
    cocharacter (f.mapPoint h) = baseChangeMap (K := ℂ) f.comap ≫ cocharacter h := by
  rw [cocharacter_def, cocharacter_def, Hom.coe_mapPoint, baseChangeFunctor_map,
    DeligneTorus.cocharacter_comp, Iso.inv_comp_eq,
    ← CommHopfAlgCat.Hom.baseChangeTowerIso_hom_naturality_assoc, Iso.hom_inv_id_assoc]

/-- Conjugating a point by a rational point `γ` conjugates its cocharacter by the image of `γ` in
`G(ℂ)`. -/
theorem cocharacter_smul (γ : D.RationalPoints) (h : D.Point) :
    cocharacter (γ • h) =
      ((baseChange (K := ℂ) D.G.obj.obj).innerConjugationIso
        (AlgHom.pointsBaseChange ℂ γ)).hom ≫ cocharacter h := by
  let _ := _root_.CommHopfAlgCat.instMulActionHom
    (H := baseChange (K := ℝ) D.G.obj.obj) (L := CommHopfAlgCat.of ℝ DeligneTorus.S)
  rw [cocharacter_def, cocharacter_def, rational_smul_def,
    MulAction.orbitRel.Quotient.orbit.coe_smul, DeligneTorus.cocharacter_smul,
    ← _root_.CommHopfAlgCat.Hom.innerConjugationIso_hom_comp_assoc]
  -- It remains to compare the two complex points of `G` obtained from `γ`.
  congr 3
  rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]
  apply WithConv.ofConv_injective
  ext x
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply]
  -- Apply the inverse tower comparison as a bialgebra map rather than through its coercion.
  change (AlgHom.pointsBaseChange ℂ (AlgHom.pointsBaseChange ℝ γ)).ofConv
    ((baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv.hom (1 ⊗ₜ x)) = _
  rw [baseChangeTowerIso_inv_apply, AlgHom.pointsBaseChange_apply_tmul,
    AlgHom.pointsBaseChange_apply_tmul, AlgHom.pointsBaseChange_apply_tmul]
  simp

variable (D) in
/-- The conjugacy class of cocharacters of `G_ℂ` attached to a pure Shimura datum `(G, X)`. -/
def cocharacterClass : CocharacterClass (baseChange (K := ℂ) D.G.obj.obj) :=
  CocharacterClass.map (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv D.X.cocharacterClass

/-- The class of the datum is the complex class attached to its real conjugacy class, transported
along the comparison of the two ways to extend the rational group to `ℂ`. -/
theorem cocharacterClass_def :
    D.cocharacterClass = CocharacterClass.map
      (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv D.X.cocharacterClass :=
  (rfl)

/-- The cocharacter of every point represents the class of the datum. -/
@[simp]
theorem ofHom_cocharacter (h : D.Point) :
    CocharacterClass.ofHom (cocharacter h) = D.cocharacterClass := by
  rw [cocharacterClass, ShimuraData.ConjugacyClass.cocharacterClass_eq_of_mem_orbit h.property,
    CocharacterClass.map_ofHom, cocharacter_def]

/-- A morphism of data carries the cocharacter class of the source to that of the target. -/
@[simp]
theorem Hom.map_cocharacterClass (f : D ⟶ E) :
    CocharacterClass.map (baseChangeMap (K := ℂ) f.comap) D.cocharacterClass =
      E.cocharacterClass := by
  obtain ⟨h⟩ : Nonempty D.Point := inferInstance
  rw [← ofHom_cocharacter h, CocharacterClass.map_ofHom, ← cocharacter_mapPoint,
    ofHom_cocharacter]

end

end TauCeti.Shimura.PureDatum
