/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.Polynomial.Laurent.MonoidAlgebra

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
## Main results

* `TauCeti.GroupScheme.scalingBaseIsoDiagonalizable_hom_comp_left`: composed with the
  identification of `D_k(ℤ)` with `Spec k[ℤ]`, the identification is `Spec` of
  `k[ℤ] ≃ k[t, t⁻¹]`.
* `TauCeti.GroupScheme.scalingUnit_comp_scalingBaseIsoDiagonalizable_hom`: the section `t = 1` goes
  to the unit of `D_k(ℤ)`.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj

universe u

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

variable (k : Type u) [CommRing k]

/-- The identification of the group algebra `k[ℤ]` with the Laurent polynomial ring `k[t, t⁻¹]`. -/
private noncomputable abbrev laurentAlgEquiv :
    MonoidAlgebra k (Multiplicative (ULift.{u} ℤ)) ≃ₐ[k] LaurentPolynomial k :=
  monoidAlgebraAlgEquivLaurentPolynomial k k (AddEquiv.toMultiplicative AddEquiv.ulift)

/-- The identification `k[t, t⁻¹] ≅ k[ℤ]` commutes with the structure maps from `k`, in the form
required by `Over.isoMk`. -/
private lemma spec_laurentAlgEquiv_comp :
    (Scheme.Spec.mapIso (laurentAlgEquiv k).toRingEquiv.toCommRingCatIso.op).hom ≫
        ((Spec (.of (MonoidAlgebra k (Multiplicative (ULift.{u} ℤ))))).asOver (Spec (.of k))).hom =
      projectiveLine.scalingToBase k := by
  simp only [Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op,
    OverClass.asOver_hom, specOverSpec_over]
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext (laurentAlgEquiv k).commutes

/-- The identification of `Spec k[t, t⁻¹]` with `Spec k[ℤ]` over `Spec k`. -/
private noncomputable def scalingBaseIsoSpec :
    Over.mk (projectiveLine.scalingToBase k) ≅
      (Spec (.of (MonoidAlgebra k (Multiplicative (ULift.{u} ℤ))))).asOver (Spec (.of k)) :=
  Over.isoMk (Scheme.Spec.mapIso (laurentAlgEquiv k).toRingEquiv.toCommRingCatIso.op)
    (spec_laurentAlgEquiv_comp k)

/-- The identification of `Spec k[t, t⁻¹]` with `Spec k[ℤ]` is `Spec` of `k[ℤ] ≃ k[t, t⁻¹]`. -/
private lemma scalingBaseIsoSpec_hom_left :
    (scalingBaseIsoSpec k).hom.left =
      Spec.map (CommRingCat.ofHom (laurentAlgEquiv k).toRingEquiv.toRingHom) :=
  -- by the definitions of `Over.isoMk` and `Scheme.Spec.mapIso`; `rw` and `simp` cannot reach the
  -- `left` of the `Over.isoMk`, whose argument is typed only up to unfolding `(Over.mk _).left`
  rfl

/-- **The Laurent torus is the multiplicative group**: the torus `Spec k[t, t⁻¹]` over `k` is the
underlying scheme of the diagonalizable group scheme `D_k(ℤ)`. -/
noncomputable def scalingBaseIsoDiagonalizable :
    Over.mk (projectiveLine.scalingToBase k) ≅ (diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X :=
  scalingBaseIsoSpec k ≪≫
    (DiagonalizableGroup.groupSchemeIsoSpec (R := k)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} ℤ)))).symm ≪≫
    (Grp.forget _).mapIso (diagonalizableSpecIso (ULift.{u} ℤ) k).symm

/-- Followed by the identifications of `D_k(ℤ)` with `D(ℤ)` over `k` and with `Spec k[ℤ]`, the
identification `scalingBaseIsoDiagonalizable` is the spectrum of the identification
`k[ℤ] ≃ k[t, t⁻¹]` of `TauCeti.monoidAlgebraAlgEquivLaurentPolynomial`. -/
lemma scalingBaseIsoDiagonalizable_hom_comp_left :
    ((scalingBaseIsoDiagonalizable k).hom ≫ (diagonalizableSpecIso (ULift.{u} ℤ) k).hom.hom.hom ≫
        (DiagonalizableGroup.groupSchemeIsoSpec (R := k)
          (FGCommGrpCat.of (Multiplicative (ULift.{u} ℤ)))).hom).left =
      Spec.map (CommRingCat.ofHom (monoidAlgebraAlgEquivLaurentPolynomial k k
        (AddEquiv.toMultiplicative AddEquiv.ulift)).toRingHom) := by
  -- by definition of `Iso.trans`, `Iso.symm` and `Functor.mapIso`; `simp` cannot split the
  -- composite, as `Grp.forget` only unfolds to `Grp.X` on objects by definition
  have h : (scalingBaseIsoDiagonalizable k).hom = (scalingBaseIsoSpec k).hom ≫
      (DiagonalizableGroup.groupSchemeIsoSpec (R := k)
        (FGCommGrpCat.of (Multiplicative (ULift.{u} ℤ)))).inv ≫
      (diagonalizableSpecIso (ULift.{u} ℤ) k).inv.hom.hom := by
    unfold scalingBaseIsoDiagonalizable
    rfl
  rw [h, Category.assoc, Category.assoc, ← Grp.comp_hom_hom_assoc, Iso.inv_hom_id, Grp.id_hom_hom,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id, scalingBaseIsoSpec_hom_left]

/-- **The identification carries `t = 1` to the unit**: the section `t = 1` of the torus
`Spec k[t, t⁻¹]` goes to the unit of the multiplicative group `D_k(ℤ)`. -/
lemma scalingUnit_comp_scalingBaseIsoDiagonalizable_hom :
    Over.homMk (V := Over.mk (projectiveLine.scalingToBase k)) (projectiveLine.scalingUnit k)
        (projectiveLine.scalingUnit_over k) ≫ (scalingBaseIsoDiagonalizable k).hom =
      η[(diagonalizable (Spec (.of k)) (ULift.{u} ℤ)).X] := by
  rw [← cancel_mono ((diagonalizableSpecIso (ULift.{u} ℤ) k).hom.hom.hom ≫
    (DiagonalizableGroup.groupSchemeIsoSpec (R := k)
      (FGCommGrpCat.of (Multiplicative (ULift.{u} ℤ)))).hom), IsMonHom.one_hom, Category.assoc]
  ext1
  rw [Over.comp_left, scalingBaseIsoDiagonalizable_hom_comp_left]
  simp only [Over.homMk_left, one_spec_asOver_spec_left, projectiveLine.scalingUnit_def]
  -- `rw [← Spec.map_comp]` does not apply, as the composite is stated between the `left`s of
  -- objects over `Spec k`, which are the spectra only after unfolding `Over.mk` and `asOver`
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  -- both sides send `r g` to `r`
  ext1
  refine MonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun g ↦ ?_) <;> simp

end TauCeti.GroupScheme
