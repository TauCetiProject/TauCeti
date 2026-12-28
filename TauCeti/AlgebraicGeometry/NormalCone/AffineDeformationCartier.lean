/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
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

/-- The ideal sheaf cut out by the global deformation parameter. -/
noncomputable def parameterDivisor :
    (Spec (.of I.extendedReesAlgebra)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {parameterSection I})

/-- The parameter ideal defines an effective Cartier divisor on the affine deformation space. -/
theorem parameterDivisor_isEffectiveCartier : (parameterDivisor I).IsEffectiveCartier := by
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
    (isSMulRegular_tInv I)

/-- The closed immersion of the special fibre into the affine deformation space. -/
noncomputable def specialFibreι :
    Spec (.of (I.extendedReesAlgebra ⧸ Ideal.span {tInv I})) ⟶
      Spec (.of I.extendedReesAlgebra) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

/-- The parameter quotient map is a closed immersion on spectra. -/
instance specialFibreι_isClosedImmersion : IsClosedImmersion (specialFibreι I) := by
  unfold specialFibreι
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The special-fibre immersion has exactly the ideal sheaf of the parameter Cartier divisor. -/
theorem specialFibreι_ker : (specialFibreι I).ker = parameterDivisor I := by
  rw [specialFibreι, Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom,
    Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  rfl

end Ideal.extendedReesAlgebra
