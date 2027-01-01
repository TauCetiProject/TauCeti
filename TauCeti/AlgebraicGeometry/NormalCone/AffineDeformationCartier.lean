/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.RingTheory.ReesAlgebra.Extended

/-!
# The parameter Cartier divisor of the affine Rees deformation

The parameter `t⁻¹` is a nonzerodivisor in the extended Rees algebra. On its affine
spectrum it therefore defines an effective Cartier divisor. The closed immersion from the
parameter quotient has exactly this ideal sheaf, so the divisor is the scheme-theoretic special
fibre of the affine deformation.

Adapted from [GromovWitten, DeformationSpecialization.lean](
  https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean#L220-L293)
(Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Ideal.extendedReesAlgebra

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The deformation parameter viewed as a global section on the affine deformation space. -/
noncomputable def parameterSection :
    Γ(Spec (.of I.extendedReesAlgebra), ⊤) :=
  (Scheme.ΓSpecIso (.of I.extendedReesAlgebra)).inv (tInv I)

/-- The global section of the affine deformation parameter is the inverse Laurent variable. -/
theorem parameterSection_def :
    parameterSection I =
      (Scheme.ΓSpecIso (.of I.extendedReesAlgebra)).inv (tInv I) := parameterSection.eq_def I

/-- Applying the affine global-sections isomorphism recovers the deformation parameter. -/
@[simp]
theorem ΓSpecIso_hom_parameterSection :
    (Scheme.ΓSpecIso (.of I.extendedReesAlgebra)).hom (parameterSection I) = tInv I := by
  simp [parameterSection]

/-- The ideal sheaf cut out by the global deformation parameter. -/
noncomputable def parameterDivisor :
    (Spec (.of I.extendedReesAlgebra)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealSpec (R := .of I.extendedReesAlgebra)
    (Ideal.span {tInv I})

/-- The parameter divisor is the ideal sheaf associated with the parameter ideal. -/
theorem parameterDivisor_def :
    parameterDivisor I = Scheme.IdealSheafData.ofIdealSpec (R := .of I.extendedReesAlgebra)
      (Ideal.span {tInv I}) := parameterDivisor.eq_def I

/-- The parameter divisor is cut out by the global deformation parameter. -/
theorem parameterDivisor_eq_ofIdealTop :
    parameterDivisor I = Scheme.IdealSheafData.ofIdealTop (Ideal.span {parameterSection I}) := by
  rw [parameterDivisor_def, Scheme.IdealSheafData.ofIdealSpec, Ideal.map_span,
    Set.image_singleton, parameterSection_def]

/-- The parameter ideal defines an effective Cartier divisor on the affine deformation space. -/
theorem isEffectiveCartier_parameterDivisor : (parameterDivisor I).IsEffectiveCartier := by
  rw [parameterDivisor_def]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealSpec_span_singleton
    (isSMulRegular_tInv I)

/-- The closed immersion of the special fibre into the affine deformation space. -/
noncomputable def specialFiberι :
    Spec (.of (I.extendedReesAlgebra ⧸ Ideal.span {tInv I})) ⟶
      Spec (.of I.extendedReesAlgebra) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {tInv I})))

/-- The special-fibre immersion is induced by the quotient map. -/
theorem specialFiberι_def :
    specialFiberι I =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {tInv I}))) :=
  specialFiberι.eq_def I

/-- The parameter quotient map is a closed immersion on spectra. -/
instance isClosedImmersion_specialFiberι : IsClosedImmersion (specialFiberι I) := by
  rw [specialFiberι_def]
  exact IsClosedImmersion.spec_of_quotient_mk (R := .of I.extendedReesAlgebra)
    (Ideal.span {tInv I})

/-- The special-fibre immersion has exactly the ideal sheaf of the parameter Cartier divisor. -/
@[simp]
theorem ker_specialFiberι : (specialFiberι I).ker = parameterDivisor I := by
  rw [specialFiberι_def, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker,
    parameterDivisor_def]

/-- The special fibre is the closed subscheme cut out by the parameter Cartier divisor. -/
noncomputable def specialFiberCartierIso :
    Spec (.of (I.extendedReesAlgebra ⧸ Ideal.span {tInv I})) ≅
      (parameterDivisor I).subscheme := by
  let hker : (parameterDivisor I).subschemeι.ker = (specialFiberι I).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ker_specialFiberι]
  let e := IsClosedImmersion.lift (parameterDivisor I).subschemeι (specialFiberι I) hker.le
  have he : e ≫ (parameterDivisor I).subschemeι = specialFiberι I :=
    IsClosedImmersion.lift_fac _ _ _
  haveI : IsIso e :=
    IsClosedImmersion.isIso_of_ker_eq (specialFiberι I)
      (parameterDivisor I).subschemeι e he hker.symm
  exact asIso e

/-- The Cartier subscheme inclusion composed with `specialFiberCartierIso` is the fibre map. -/
@[reassoc (attr := simp)]
theorem specialFiberCartierIso_hom_ι :
    (specialFiberCartierIso I).hom ≫ (parameterDivisor I).subschemeι = specialFiberι I := by
  exact IsClosedImmersion.lift_fac _ _ _

end Ideal.extendedReesAlgebra
