/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-!
# Flatness of morphisms from an affine scheme to affine space

Elements `xᵢ` of an algebra `A` over a ring `R` give a morphism from `Spec A` to the affine space
over `Spec R`. It is flat exactly when `A` is flat over the polynomial ring by evaluation at `x`.

## Main declarations

* `AlgebraicGeometry.AffineSpace.flat_homOfAlgebra_iff`: the criterion for a family of elements.
* `AlgebraicGeometry.AffineSpace.flat_homOfAlgebra_const_iff`: the criterion for a single element,
  in terms of `R[X]`.
-/

public section

universe u

namespace AlgebraicGeometry.AffineSpace

variable {n R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- `homOfAlgebra R x : Spec (.of A) ⟶ 𝔸(n; Spec (.of R))` is flat if and only if
`MvPolynomial.aeval x` is flat. -/
theorem flat_homOfAlgebra_iff {x : n → A} :
    Flat (homOfAlgebra R x) ↔ (MvPolynomial.aeval (R := R) x).toRingHom.Flat := by
  rw [homOfAlgebra_def, CategoryTheory.MorphismProperty.cancel_right_of_respectsIso @Flat _
    (SpecIso n (.of R)).inv, Flat.SpecMap_iff, CommRingCat.hom_ofHom]

/-- The morphism from `Spec A` to the affine line over `Spec R` given by an element `x` of `A` is
flat if and only if `A` is flat over `R[X]` by evaluation at `x`. -/
theorem flat_homOfAlgebra_const_iff [Unique n] {x : A} :
    Flat (homOfAlgebra R fun _ : n ↦ x) ↔ (Polynomial.aeval (R := R) x).toRingHom.Flat := by
  let e := (MvPolynomial.uniqueAlgEquiv R n).toRingEquiv
  have he : (MvPolynomial.aeval (R := R) fun _ : n ↦ x).toRingHom =
      (Polynomial.aeval (R := R) x).toRingHom.comp e.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_ <;> simp [e]
  rw [flat_homOfAlgebra_iff, he]
  refine ⟨fun h ↦ ?_, .comp (.of_bijective e.bijective)⟩
  have h' := RingHom.Flat.comp (.of_bijective (f := e.symm.toRingHom) e.symm.bijective) h
  rwa [RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id] at h'

end AlgebraicGeometry.AffineSpace
