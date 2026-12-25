/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.SchemePoints
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Conjugation
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Stabilizer.TwistedInertia
public import TauCeti.GroupTheory.SpecificGroups.TameGroup

/-!
# Representations of the tame group as a twisted inertia

Let `G` be an affine group scheme over a commutative ring `R`. A homomorphism from the tame group
`⟨τ, F | F * τ * F⁻¹ = τ ^ q⟩` to `G` is a pair `(y, x)` with `y * x * y⁻¹ = x ^ q`. For the
conjugation action of `G` on itself this equation is `y • x = x ^ q`. Hence the representation
scheme of the tame group is the twisted inertia (`TauCeti.twistedInertia`) of the power map
`x ↦ x ^ q`, by the map `ρ ↦ (ρ F, ρ τ)`.

## Main declarations

* `TauCeti.RepresentationScheme.tameIsoTwistedInertia`: the isomorphism.
* `TauCeti.RepresentationScheme.tameIsoTwistedInertia_hom_toGroup`,
  `TauCeti.RepresentationScheme.tameIsoTwistedInertia_hom_toSpace`: its two components are the
  values of the universal homomorphism at `F` and at `τ`.
* `TauCeti.RepresentationScheme.tameIsoTwistedInertia_inv_arithFrob`,
  `TauCeti.RepresentationScheme.tameIsoTwistedInertia_inv_τ`: the inverse pulls these values back to
  the two projections.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti

namespace RepresentationScheme

universe u

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [_root_.HopfAlgebra R A]

/-- The homomorphism from the tame group to the points of `G` with values in the twisted inertia,
given by its two projections. -/
private noncomputable def twistedInertiaHom (q : ℕ) : TameGroup q →*
    (twistedInertia ((Spec (.of A)).asOver (Spec (.of R)))
      (ConjSpace.pow ((Spec (.of A)).asOver (Spec (.of R))) q) ⟶
        (Spec (.of A)).asOver (Spec (.of R))) :=
  TameGroup.lift (x := twistedInertia.toSpace _ _ ≫ (ConjSpace.iso _).hom)
    (y := twistedInertia.toGroup _ _) (by
      rw [← ConjSpace.smul_comp_iso_hom, twistedInertia.toGroup_smul_toSpace, Category.assoc,
        ConjSpace.pow_iso_hom, MonObj.comp_pow])

variable {S : Type u} [Fintype S] [DecidableEq S] {q : ℕ} {s : S → TameGroup q}
  (hs : Subgroup.closure (Set.range s) = ⊤)

/-- The morphism `ρ ↦ (ρ F, ρ τ)` to the twisted inertia. -/
private noncomputable def toTwistedInertia :
    (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R)) ⟶
      twistedInertia ((Spec (.of A)).asOver (Spec (.of R)))
        (ConjSpace.pow ((Spec (.of A)).asOver (Spec (.of R))) q) :=
  twistedInertia.lift _ _ (Spec.mapMulEquiv (universalHom R A hs (.arithFrob q)))
    (Spec.mapMulEquiv (universalHom R A hs (.τ q)) ≫ (ConjSpace.iso _).inv) (by
      simp only [ConjSpace.smul_iso_inv, ← map_mul, ← map_inv, ← map_pow,
        TameGroup.arithFrob_mul_τ_mul_arithFrob_inv, Category.assoc, ConjSpace.comp_iso_inv_pow])

/-- **The representation scheme of the tame group is a twisted inertia.** The map
`ρ ↦ (ρ F, ρ τ)` identifies it with the scheme of pairs `(y, x)` with `y * x * y⁻¹ = x ^ q`. -/
noncomputable def tameIsoTwistedInertia :
    (Spec (.of (RepresentationAlgebra R A s))).asOver (Spec (.of R)) ≅
      twistedInertia ((Spec (.of A)).asOver (Spec (.of R)))
        (ConjSpace.pow ((Spec (.of A)).asOver (Spec (.of R))) q) where
  hom := toTwistedInertia hs
  inv := (schemePointsEquiv hs _).symm (twistedInertiaHom q)
  hom_inv_id := by
    refine (schemePointsEquiv hs _).injective (TameGroup.hom_ext ?_ ?_) <;>
      simp [toTwistedInertia, schemePointsEquiv_apply, twistedInertiaHom]
  inv_hom_id := by
    refine twistedInertia.hom_ext _ _ ?_ ?_ <;> simp [toTwistedInertia, twistedInertiaHom]

/-- The first component of `tameIsoTwistedInertia` is the value at Frobenius. -/
@[reassoc (attr := simp)]
theorem tameIsoTwistedInertia_hom_toGroup :
    (tameIsoTwistedInertia (R := R) (A := A) hs).hom ≫ twistedInertia.toGroup _ _ =
      Spec.mapMulEquiv (universalHom R A hs (.arithFrob q)) :=
  twistedInertia.lift_toGroup ..

/-- The second component of `tameIsoTwistedInertia` is the value at tame inertia. -/
@[reassoc (attr := simp)]
theorem tameIsoTwistedInertia_hom_toSpace :
    (tameIsoTwistedInertia (R := R) (A := A) hs).hom ≫ twistedInertia.toSpace _ _ =
      Spec.mapMulEquiv (universalHom R A hs (.τ q)) ≫ (ConjSpace.iso _).inv :=
  twistedInertia.lift_toSpace ..

/-- The inverse of `tameIsoTwistedInertia` pulls the value of the universal homomorphism at
Frobenius back to the first projection. -/
@[reassoc (attr := simp)]
theorem tameIsoTwistedInertia_inv_arithFrob :
    (tameIsoTwistedInertia (R := R) (A := A) hs).inv ≫
      Spec.mapMulEquiv (universalHom R A hs (.arithFrob q)) = twistedInertia.toGroup _ _ := by
  rw [Iso.inv_comp_eq, tameIsoTwistedInertia_hom_toGroup]

/-- The inverse of `tameIsoTwistedInertia` pulls the value of the universal homomorphism at tame
inertia back to the second projection. -/
@[reassoc (attr := simp)]
theorem tameIsoTwistedInertia_inv_τ :
    (tameIsoTwistedInertia (R := R) (A := A) hs).inv ≫
      Spec.mapMulEquiv (universalHom R A hs (.τ q)) =
        twistedInertia.toSpace _ _ ≫ (ConjSpace.iso _).hom := by
  rw [Iso.inv_comp_eq, tameIsoTwistedInertia_hom_toSpace_assoc, Iso.inv_hom_id, Category.comp_id]

end RepresentationScheme

end TauCeti
