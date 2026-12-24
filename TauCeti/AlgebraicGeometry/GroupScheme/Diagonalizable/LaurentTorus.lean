/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.GroupTheory.Finiteness
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.Algebra.Polynomial.Laurent.MonoidAlgebra

/-!
# The Laurent torus is the multiplicative group

The scheme `Spec k[t, t⁻¹]` over `Spec k`, the parameter scheme
`TauCeti.AlgebraicGeometry.projectiveLine.scalingBase` of the scaling action on the projective line,
is the underlying scheme of the diagonalizable group scheme `D_k(ℤ)`
(`TauCeti.GroupScheme.scalingBaseIsoDiagonalizable`). The identification is the composite of the
identification of `k[t, t⁻¹]` with the group algebra `k[ℤ]`
(`TauCeti.monoidAlgebraAlgEquivLaurentPolynomial`), of `Spec k[ℤ]` with the diagonalizable group
scheme over `k` (`TauCeti.DiagonalizableGroup.groupSchemeIsoSpec`), and of the latter with the base
change of `D_ℤ(ℤ)` (`TauCeti.GroupScheme.diagonalizableSpecIso`).

## Main declarations

* `TauCeti.GroupScheme.scalingBaseIsoDiagonalizable`: the torus `Spec k[t, t⁻¹]` over `k` is the
  multiplicative group `D_k(ℤ)`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

variable (k : Type u) [CommRing k]

/-- The identification of the group algebra `k[ℤ]` with the Laurent polynomial ring `k[t, t⁻¹]`. -/
private noncomputable abbrev laurentAlgEquiv :
    MonoidAlgebra k (Multiplicative (ULift.{u} ℤ)) ≃ₐ[k] LaurentPolynomial k :=
  monoidAlgebraAlgEquivLaurentPolynomial k (AddEquiv.toMultiplicative AddEquiv.ulift)

/-- The identification `k[t, t⁻¹] ≅ k[ℤ]` commutes with the structure maps from `k`. -/
private lemma spec_laurentAlgEquiv_comp :
    Spec.map (CommRingCat.ofHom (laurentAlgEquiv k).toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MonoidAlgebra k (Multiplicative (ULift.{u} ℤ))))) =
      projectiveLine.scalingToBase k := by
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext (laurentAlgEquiv k).commutes

/-- **The Laurent torus is the multiplicative group**: the torus `Spec k[t, t⁻¹]` over `k` is the
underlying scheme of the diagonalizable group scheme `D_k(ℤ)`. -/
noncomputable def scalingBaseIsoDiagonalizable :
    Over.mk (projectiveLine.scalingToBase k) ≅ (diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X :=
  Over.isoMk
      (g := (Spec (.of (MonoidAlgebra k (Multiplicative (ULift.{u} ℤ))))).asOver (Spec (.of k)))
      (Scheme.Spec.mapIso (laurentAlgEquiv k).toRingEquiv.toCommRingCatIso.op)
      (spec_laurentAlgEquiv_comp k) ≪≫
    (DiagonalizableGroup.groupSchemeIsoSpec (R := k)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} ℤ)))).symm ≪≫
    (Grp.forget _).mapIso (diagonalizableSpecIso (ULift.{u} ℤ) k).symm

end TauCeti.GroupScheme
