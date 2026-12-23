/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.Basic
import Mathlib.Algebra.Group.Conj

/-!
# The conjugation action of a group object

A group object `G` of a cartesian monoidal category acts on itself by conjugation, through the
morphism `(g, x) ↦ g * x * g⁻¹` of `CategoryTheory.GrpObj.conj`. This file records the action as a
module object. The space on which `G` acts is a copy `TauCeti.ConjSpace G` of `G`. The copy is
necessary because the generalized points of `G` also act on themselves by left multiplication.

The power maps `x ↦ x ^ n` are equivariant.

The stabilizer of a global point `x` is its centralizer: a generalized point of `G` stabilizes `x`
exactly when it commutes with `x`. The fiber of the orbit morphism of `x` over a global point `y` is
the object of elements that conjugate `x` to `y`. For `y = x ^ q` it is the object of Frobenius
elements `g` with `g * x * g⁻¹ = x ^ q` for a given tame generator `x`.

## Main declarations

* `TauCeti.ConjSpace`: the copy of a group object on which it acts by conjugation.
* `TauCeti.ConjSpace.smul_def`: the action morphism is the conjugation morphism of `G`.
* `TauCeti.ConjSpace.smul_comp_iso_hom`, `TauCeti.ConjSpace.smul_iso_inv`: on generalized points the
  action is `g • x = g * x * g⁻¹`.
* `TauCeti.ConjSpace.pow`: the power maps, which are equivariant, with
  `TauCeti.ConjSpace.pow_comp_pow` for their composites.
* `TauCeti.ConjSpace.mem_stabilizerPoints_iff_commute`: stabilizers are centralizers.
* `TauCeti.ConjSpace.exists_orbitFiber_lift_iff`: orbit fibers are transporters for conjugation.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace TauCeti

universe u v

variable {C : Type u} [Category.{v} C]

/-- The copy of a group object `G` on which `G` acts by conjugation. -/
def ConjSpace (G : C) : C :=
  G

namespace ConjSpace

/-- The identification of the space of the conjugation action with the group object. -/
def iso (G : C) : ConjSpace G ≅ G :=
  Iso.refl G

variable [CartesianMonoidalCategory C]

section Power

variable {G : C} [MonObj G]

variable (G) in
/-- The power map `x ↦ x ^ n` on the space of the conjugation action. -/
def pow (n : ℕ) : ConjSpace G ⟶ ConjSpace G :=
  ((iso G).hom ^ n) ≫ (iso G).inv

@[reassoc (attr := simp)]
theorem pow_iso_hom (n : ℕ) : pow G n ≫ (iso G).hom = (iso G).hom ^ n := by
  rw [pow, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The power map on the generalized points that come from points of `G`. -/
@[reassoc (attr := simp)]
theorem comp_iso_inv_pow {T : C} (x : T ⟶ G) (n : ℕ) :
    x ≫ (iso G).inv ≫ pow G n = (x ^ n) ≫ (iso G).inv := by
  rw [← cancel_mono (iso G).hom]
  simp [comp_pow]

variable (G) in
/-- The power map with exponent `0` is the constant map with value the unit. -/
@[simp]
theorem pow_zero : pow G 0 = (1 : ConjSpace G ⟶ G) ≫ (iso G).inv := by
  rw [pow, _root_.pow_zero]

variable (G) in
/-- The power map with exponent `1` is the identity. -/
@[simp]
theorem pow_one : pow G 1 = 𝟙 (ConjSpace G) := by
  rw [pow, _root_.pow_one, Iso.hom_inv_id]

variable (G) in
/-- The exponents of composed power maps are multiplied. -/
@[reassoc]
theorem pow_comp_pow (m n : ℕ) : pow G m ≫ pow G n = pow G (m * n) := by
  rw [← cancel_mono (iso G).hom, Category.assoc, pow_iso_hom, comp_pow, pow_iso_hom, pow_iso_hom,
    pow_mul]

end Power

variable (G : C) [GrpObj G]

/-- **The conjugation action** of a group object on itself, `(g, x) ↦ g * x * g⁻¹`. -/
instance : ModObj G (ConjSpace G) where
  smul := G ◁ (iso G).hom ≫ GrpObj.conj G ≫ (iso G).inv
  one_smul := by
    rw [← cancel_mono (iso G).hom]
    simp [GrpObj.conj, comp_mul, GrpObj.comp_inv, one_eq_one, comp_one, leftUnitor_hom]
  mul_smul := by
    rw [← cancel_mono (iso G).hom]
    simp [GrpObj.conj, comp_mul, GrpObj.comp_inv, mul_eq_mul, _root_.mul_assoc]

/-- The action morphism is the conjugation morphism of `G`, transported to `ConjSpace G`. -/
theorem smul_def :
    γ[G, ConjSpace G] = G ◁ (iso G).hom ≫ GrpObj.conj G ≫ (iso G).inv :=
  (rfl)

/-- The identification with `G` takes the action morphism to the conjugation morphism. -/
@[reassoc]
theorem smul_iso_hom :
    γ[G, ConjSpace G] ≫ (iso G).hom = G ◁ (iso G).hom ≫ GrpObj.conj G := by
  simp [smul_def]

variable {G}

/-- The conjugation action on generalized points. -/
@[reassoc (attr := simp)]
theorem smul_comp_iso_hom {T : C} (g : T ⟶ G) (x : T ⟶ ConjSpace G) :
    (g • x) ≫ (iso G).hom = g * (x ≫ (iso G).hom) * g⁻¹ := by
  rw [← GrpObj.lift_conj_eq_mul_mul_inv, Hom.smul_def, Category.assoc, smul_iso_hom]
  simp

/-- The conjugation action on the generalized points that come from points of `G`. -/
@[simp]
theorem smul_iso_inv {T : C} (g x : T ⟶ G) :
    g • (x ≫ (iso G).inv) = (g * x * g⁻¹) ≫ (iso G).inv := by
  rw [← cancel_mono (iso G).hom]
  simp

/-- **The power maps are equivariant for conjugation.** -/
instance isModHom_pow (n : ℕ) : IsModHom G (pow G n) :=
  (isModHom_iff_map_smul _).2 fun _ g x ↦ by
    rw [← cancel_mono (iso G).hom, smul_comp_iso_hom, Category.assoc, Category.assoc, pow_iso_hom,
      comp_pow, comp_pow, smul_comp_iso_hom, conj_pow]

section Global

/-- **Stabilizers for conjugation are centralizers.** A generalized point of `G` stabilizes the
global point `x` exactly when it commutes with `x`. -/
theorem mem_stabilizerPoints_iff_commute (x : 𝟙_ C ⟶ ConjSpace G) {T : C} (g : T ⟶ G) :
    g ∈ stabilizerPoints G x T ↔ Commute g (toUnit T ≫ x ≫ (iso G).hom) := by
  rw [MulAction.mem_stabilizer_iff, ← cancel_mono (iso G).hom, smul_comp_iso_hom,
    mul_inv_eq_iff_eq_mul, Category.assoc]
  exact (commute_iff_eq _ _).symm

/-- **Orbit fibers for conjugation are transporters.** A generalized point `g` of `G` lies in the
fiber of the orbit morphism of `x` over `y` exactly when `g * x * g⁻¹ = y`. -/
theorem exists_orbitFiber_lift_iff (x y : 𝟙_ C ⟶ ConjSpace G) [HasPullback (orbitMap G x) y]
    {T : C} (g : T ⟶ G) :
    (∃ s : T ⟶ orbitFiber G x y, s ≫ orbitFiber.incl G x y = g) ↔
      g * (toUnit T ≫ x ≫ (iso G).hom) * g⁻¹ = toUnit T ≫ y ≫ (iso G).hom := by
  rw [orbitFiber.exists_lift_iff, comp_orbitMap, ← cancel_mono (iso G).hom, smul_comp_iso_hom,
    Category.assoc, Category.assoc]

end Global

end ConjSpace

end TauCeti
