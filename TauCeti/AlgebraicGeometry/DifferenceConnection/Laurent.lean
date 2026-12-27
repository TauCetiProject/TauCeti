/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Laurent difference connections on a family over the projective line

The shift on the first factor of `𝔾ₘ × ℙ¹` fixes the projection to the second factor.
Thus every twist on the base gives a pole-free difference connection. The section at
one detects its underlying bundle even though the shift can move the section.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.projectiveLine

open RelativeDifferenceConnection

universe u

noncomputable section

variable (R : Type u) [CommRing R] (q : Rˣ)

/-- Multiplication by a unit on the Laurent parameter scheme. -/
def laurentScale : scalingBase R ⟶ scalingBase R :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.rescale R q).toRingHom)

@[reassoc (attr := simp)]
lemma laurentScale_over : laurentScale R q ≫ scalingToBase R = scalingToBase R := by
  have h : CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)) ≫
      CommRingCat.ofHom (LaurentPolynomial.rescale R q).toRingHom =
      CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x ↦ (LaurentPolynomial.rescale R q).commutes x
  simpa only [laurentScale, scalingToBase, Spec.map_comp] using congrArg Spec.map h

local notation "p" => projectiveLine R ↘ Spec (CommRingCat.of R)

/-- Projection of the Laurent family onto its projective-line base. -/
abbrev laurentProjection := Limits.pullback.snd (scalingToBase R) p

instance : IsSplitEpi (laurentProjection R) :=
  IsSplitEpi.mk' ⟨Limits.pullback.lift (p ≫ scalingUnit R) (𝟙 _) (by simp),
    by simp [laurentProjection]⟩

/-- The shift `(z, b) ↦ (qz, b)` on the Laurent family. -/
def laurentShift :=
  Limits.pullback.map (scalingToBase R) p (scalingToBase R) p
    (laurentScale R q) (𝟙 _) (𝟙 _) (by simp) (by simp)

@[reassoc (attr := simp)]
lemma laurentShift_projection :
    laurentShift R q ≫ laurentProjection R = laurentProjection R := by
  simp [laurentShift, laurentProjection]

local notation "ℒ" m => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) m) inferInstance :
    InvertibleSheaf (projectiveLine R))

local notation "E" m => Functor.obj (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R)) (ℒ m)

/-- The natural pole-free shift on the pullback of `𝒪(m)`. -/
def laurentTwist (m : ℤ) : RelativeDifferenceConnection (laurentShift R q) ⊤ :=
  ofPullbackInvariant (laurentProjection R) (laurentShift_projection R q) ⊤ (E m)

/-- The shift connections distinguish all twists on the base. -/
@[simp] theorem nonempty_iso_laurentTwist_iff [Nontrivial R] (m d : ℤ) :
    Nonempty (laurentTwist R q m ≅ laurentTwist R q d) ↔ m = d := by
  rw [laurentTwist, laurentTwist, nonempty_iso_ofPullbackInvariant_iff]
  refine ⟨fun ⟨e⟩ ↦ (nonempty_iso_twistingSheaf_iff_eq R m d).mp ⟨?_⟩,
    fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  exact (ObjectProperty.ι _).mapIso e

/-- In particular, the underlying line bundle for the shift on the pullback of
`𝒪(1)` is nontrivial over every nonzero ring. -/
@[simp] theorem nonempty_iso_laurentTwist_free_iff [Nontrivial R] (m : ℤ) :
    Nonempty ((laurentTwist R q m).sheaf ≅ FiniteLocallyFreeSheaf.free _ PUnit.{u+1}) ↔
      m = 0 := by
  rw [laurentTwist, ofPullbackInvariant_sheaf,
    FiniteLocallyFreeSheaf.nonempty_iso_pullback_free_iff_of_isSplitEpi]
  obtain ⟨i⟩ := (LineBundleClass.mk_eq_mk_iff (L := ℒ 0)
    (K := InvertibleSheaf.trivial (projectiveLine R))).mp (by
      rw [← twistingSheafClass_eq_mk, twistingSheafClass_zero, LineBundleClass.mk_trivial])
  let a : (E 0) ≅ FiniteLocallyFreeSheaf.free (projectiveLine R) PUnit.{u+1} :=
    (ObjectProperty.isoMk _ i : (E 0) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj (InvertibleSheaf.trivial _)) ≪≫
      InvertibleSheaf.trivialIsoFree _
  refine ⟨fun ⟨e⟩ ↦ (nonempty_iso_twistingSheaf_iff_eq R m 0).mp ?_, ?_⟩
  · exact ⟨(ObjectProperty.ι _).mapIso (e ≪≫ a.symm)⟩
  · rintro rfl
    exact ⟨a⟩

end

end TauCeti.AlgebraicGeometry.projectiveLine
