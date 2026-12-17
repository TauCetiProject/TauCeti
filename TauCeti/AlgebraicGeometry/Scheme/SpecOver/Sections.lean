/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Sections and algebra-valued points over an affine base

The self-algebra of a commutative ring `R` gives the tensor unit over `Spec R`
(`Scheme.Spec_asOver_self_eq_tensorUnit`). For a monoid scheme over this base,
`specSectionsMulEquiv` identifies its monoid of sections with its monoid of
`R`-valued points.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- The affine scheme `Spec R` over itself via its self-algebra is the tensor unit
in the category of schemes over `Spec R`. -/
theorem Scheme.Spec_asOver_self_eq_tensorUnit :
    (Spec (.of R)).asOver (Spec (.of R)) = 𝟙_ (Over (Spec (.of R))) := by
  simp only [Scheme.asOver, OverClass.asOver, specOverSpec_over, Algebra.algebraMap_self,
    CommRingCat.ofHom_id, Spec.map_id]
  exact congrArg Over.mk (Over.tensorUnit_hom (X := Spec (.of R))).symm

variable (G : Over (Spec (.of R))) [MonObj G]

/-- The sections of a monoid scheme over `Spec R` are its points with values in
the identity `R`-algebra. -/
noncomputable def specSectionsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) ≃* ((Spec (.of R)).asOver (Spec (.of R)) ⟶ G) :=
  ((yonedaMonObj G).mapIso
    (eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit R)).op).monCatIsoToMulEquiv

/-- Evaluation on the self-algebra precomposes a section with the map to the tensor unit. -/
@[simp]
theorem specSectionsMulEquiv_apply (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    specSectionsMulEquiv R G x = toUnit _ ≫ x := by
  let e := eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit R)
  have h := (yonedaMonObj G).mapIso_hom e.op
  simp only [Iso.op_hom, yonedaMonObj_map, Quiver.Hom.unop_op] at h
  -- The multiplicative equivalence evaluates the forward monoid homomorphism.
  exact (congrArg (fun f ↦ f.hom x) h).trans
    (congrArg (· ≫ x) (toUnit_unique e.hom (toUnit _)))

/-- A section is recovered from its evaluation on the self-algebra. -/
@[simp]
theorem specSectionsMulEquiv_symm_toUnit_comp (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    (specSectionsMulEquiv R G).symm (toUnit _ ≫ x) = x := by
  rw [← specSectionsMulEquiv_apply R, MulEquiv.symm_apply_apply]

/-- The section associated to a point recovers it on the self-algebra. -/
@[simp]
theorem toUnit_comp_specSectionsMulEquiv_symm
    (x : (Spec (.of R)).asOver (Spec (.of R)) ⟶ G) :
    toUnit _ ≫ (specSectionsMulEquiv R G).symm x = x := by
  rw [← specSectionsMulEquiv_apply R, MulEquiv.apply_symm_apply]

end AlgebraicGeometry
