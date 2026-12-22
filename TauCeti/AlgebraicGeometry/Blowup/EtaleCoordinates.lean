/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates

import Mathlib.AlgebraicGeometry.Pullbacks
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ReesAlgebra

/-!
# Étale coordinates on blowup charts

Suppose an affine scheme has an étale map to affine space, and the centre of a blowup is the
inverse image of the subspace cut out by a set of coordinates. On the chart of the blowup
corresponding to a chosen centre coordinate, the new coordinates are the ratios to that
coordinate, together with the unchanged remaining coordinates. They again define an étale map
to affine space.

The square with the original map to affine space is cartesian whenever the original map is flat.
Its right vertical morphism is the spectrum of the polynomial substitution
`TauCeti.coordinateBlowupSubst`.

## References

* J. Kollár, *Lectures on Resolution of Singularities*, (3.60.2).
* AxiomMath/MMP, revision `53e5ba1a99cff54a19cae10b910942ef991710e2`,
  `MMP/AlgebraicGeometry/Resolution/BlowupChartCoordinates.lean`, lines 144–200 and 297–377,
  for the statement and base-change argument. Here the identification is proved for the native
  affine blowup algebra using its universal property.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MvPolynomial TauCeti.Localization
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

variable {R : Type u} {σ : Type v} [CommRing R] (s : Set σ) (p : σ)
variable (A : Type (max u v)) [CommRing A] [Algebra (MvPolynomial σ R) A] [Algebra R A]
  [IsScalarTower R (MvPolynomial σ R) A]

local notation "Poly" => MvPolynomial σ R
local notation "I" => (Ideal.span ((X : σ → Poly) '' s))
local notation "x" => (fun i : σ => algebraMap Poly A (X i))
local notation "L" => Localization.Away (X p : Poly)
local notation "M" => Localization.Away (x p)
local notation "J" => (Ideal.map (algebraMap Poly A) I)
local notation "B" => (Ideal.affineBlowup I (X p) L)
local notation "C" => (Ideal.affineBlowup J (x p) M)

/-- The morphism from the native affine blowup chart to the affine space of chart coordinates. -/
def coordinateBlowupChartMap : Spec (.of C) ⟶ Spec (.of Poly) :=
  Spec.map (CommRingCat.ofHom (coordinateBlowupChartHom (R := R) s p A).toRingHom)

/-- The chart coordinate morphism is induced by the algebra homomorphism of chart coordinates. -/
theorem coordinateBlowupChartMap_def :
    coordinateBlowupChartMap (R := R) s p A =
      Spec.map (CommRingCat.ofHom (coordinateBlowupChartHom (R := R) s p A).toRingHom) := (rfl)

/-- The coordinate square of the chart is cartesian whenever the chosen denominator remains
regular in the tensor product of the original polynomial blowup chart with `A`. -/
theorem isPullback_coordinateBlowupChartMap
    (hreg : IsLeftRegular (algebraMap A (A ⊗[Poly] B) (x p))) :
    IsPullback
      (coordinateBlowupChartMap (R := R) s p A)
      (Spec.map (CommRingCat.ofHom (algebraMap A C)))
      (Spec.map (CommRingCat.ofHom (coordinateBlowupSubst (R := R) s p).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap Poly A))) := by
  rw [coordinateBlowupChartMap_def]
  apply isPullback_SpecMap_of_isPushout
  let e := coordinateBlowupEquiv (R := R) s p L
  let E : A ⊗[Poly] B ≃ₐ[A] C := Ideal.affineBlowupTensorEquiv I (X p) hreg
  refine (CommRingCat.isPushout_tensorProduct Poly A B).flip.of_iso
    (Iso.refl _) e.symm.toRingEquiv.toCommRingCatIso (Iso.refl _)
    E.toRingEquiv.toCommRingCatIso ?_ (by simp) ?_ ?_
  · refine CommRingCat.hom_ext (RingHom.ext fun f => ?_)
    exact coordinateBlowupEquiv_symm_algebraMap s p L f
  · refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    -- Express the transported pushout leg using the tensor inclusion and the two
    -- algebra equivalences, which are packaged as ring-category isomorphisms above.
    change E ((1 : A) ⊗ₜ[Poly] b) = coordinateBlowupChartHom (R := R) s p A (e.symm b)
    simp only [E, e, Ideal.affineBlowupTensorEquiv_apply, Ideal.affineBlowupTensorHom_tmul,
      map_one, one_mul, coordinateBlowupChartHom_equiv_symm]
  · exact CommRingCat.hom_ext (RingHom.ext E.commutes)

/-- The native standard open of the blowup of `Spec A` is the pullback of the polynomial chart.
For a flat coordinate map the denominator regularity follows from
`Ideal.isLeftRegular_algebraMap_tensorProduct_affineBlowup`. -/
theorem isPullback_coordinateBlowupChartMap_affineBlowupι (hp : p ∈ s)
    (hreg : IsLeftRegular (algebraMap A (A ⊗[Poly] B) (x p))) :
    IsPullback
      (coordinateBlowupChartMap (R := R) s p A)
      (affineBlowupι M (Ideal.mem_map_of_mem (algebraMap Poly A)
        (Ideal.subset_span ⟨p, hp, rfl⟩ : X p ∈ I)) ≫ Proj.toSpecCoeff (reesAlgebra.grade J))
      (Spec.map (CommRingCat.ofHom (coordinateBlowupSubst (R := R) s p).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap Poly A))) := by
  have hp' : x p ∈ J := Ideal.mem_map_of_mem (algebraMap Poly A)
    (Ideal.subset_span ⟨p, hp, rfl⟩ : X p ∈ I)
  rw [toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero M hp']
  exact isPullback_coordinateBlowupChartMap (R := R) s p A hreg

/-- The chart coordinates define an étale morphism if the original coordinates do. -/
theorem etale_coordinateBlowupChartMap [Algebra.Etale Poly A] :
    Etale (coordinateBlowupChartMap (R := R) s p A) := by
  have h := isPullback_coordinateBlowupChartMap (R := R) s p A
    (Ideal.isLeftRegular_algebraMap_tensorProduct_affineBlowup (A := A) (S := L) I (X p))
  apply MorphismProperty.of_isPullback (P := @Etale) h.flip
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
    RingHom.etale_algebraMap]
  infer_instance

end TauCeti.AlgebraicGeometry
