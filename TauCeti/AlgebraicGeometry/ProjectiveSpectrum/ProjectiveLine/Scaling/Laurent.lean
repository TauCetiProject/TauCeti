/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Rescaling the Laurent coordinate over a base scheme

The automorphism `laurentScale` acts on the Laurent coordinate by multiplication by a unit.
After base change to any scheme over the coefficient ring, `laurentShift` acts by the same
rescaling on the first factor and fixes the second projection. The unit section splits the
projection independently of the shift.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (R : Type u) [CommRing R] (q : Rˣ)

/-- Multiplication by a unit on the Laurent parameter scheme. -/
def laurentScale : scalingBase R ⟶ scalingBase R :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.rescale R q).toRingHom)

lemma laurentScale_def :
    laurentScale R q =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.rescale R q).toRingHom) := (rfl)

@[reassoc (attr := simp)]
lemma laurentScale_over : laurentScale R q ≫ scalingToBase R = scalingToBase R :=
  Spec.map_algHom_comp_map_algebraMap (LaurentPolynomial.rescale R q)

instance : IsIso (laurentScale R q) := by
  have h : CommRingCat.ofHom (LaurentPolynomial.rescale R q).toRingHom =
      (LaurentPolynomial.rescaleEquiv q).toRingEquiv.toCommRingCatIso.hom := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x ↦ (LaurentPolynomial.rescaleEquiv_apply q x).symm
  rw [laurentScale_def, h]
  infer_instance

variable {S : Scheme.{u}} (p : S ⟶ Spec (CommRingCat.of R))

/-- The projection from the Laurent family to its base, split by the unit section. -/
abbrev laurentProjection := Limits.pullback.snd (scalingToBase R) p

/-- The shift `(z, b) ↦ (qz, b)` on the Laurent family over `S`. -/
def laurentShift :=
  Limits.pullback.map (scalingToBase R) p (scalingToBase R) p
    (laurentScale R q) (𝟙 _) (𝟙 _) (by simp) (by simp)

lemma laurentShift_def :
    laurentShift R q p = Limits.pullback.map (scalingToBase R) p (scalingToBase R) p
      (laurentScale R q) (𝟙 _) (𝟙 _) (by simp) (by simp) := (rfl)

instance : IsIso (laurentShift R q p) := by
  rw [laurentShift_def]
  infer_instance

@[reassoc (attr := simp)]
lemma laurentShift_fst :
    laurentShift R q p ≫ Limits.pullback.fst (scalingToBase R) p =
      Limits.pullback.fst (scalingToBase R) p ≫ laurentScale R q := by
  simp [laurentShift_def]

@[reassoc (attr := simp)]
lemma laurentShift_projection :
    laurentShift R q p ≫ laurentProjection R p = laurentProjection R p := by
  simp [laurentShift_def, laurentProjection]

end

end TauCeti.AlgebraicGeometry.projectiveLine
