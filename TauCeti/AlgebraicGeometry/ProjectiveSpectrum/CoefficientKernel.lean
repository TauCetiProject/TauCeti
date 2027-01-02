/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Kernel

/-!
# The scheme-theoretic image of a projective quotient

Let `I` be a homogeneous ideal in an ℕ-graded algebra over `R` and `J` the ideal spanned
by a family `x`. Suppose the classes of `x` modulo `I` are homogeneous of positive degree,
span a finitely generated ideal and give a basic-open cover of the projective quotient.
The coefficient kernel on global sections is the contraction of the saturation of `I` by `J`.
Its ideal sheaf defines the image in `Spec R`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HomogeneousIdeal

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)
  {ι : Type*} (x : ι → A) {d : ι → ℕ}
  (hx : ∀ i, Ideal.Quotient.mk I.toIdeal (x i) ∈ I.quotientGrading (d i))
  (hd : ∀ i, 0 < d i)
  (hcover : ⨆ i, Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (x i)) = ⊤)
  (hfg : ((Ideal.span (Set.range x)).map (Ideal.Quotient.mk I.toIdeal)).FG)

include hx hd hcover hfg

/-- Suppose the classes of `x` modulo `I` are homogeneous of positive degree, span a finitely
generated ideal and give a basic-open cover of the projective quotient.
The coefficient kernel on global sections is the contraction of the saturation of `I` by
the span of `x`. -/
theorem ker_toSpecCoeff_appTop_eq_comap_of_iSup_basicOpen_eq_top :
    RingHom.ker ((Proj.toSpecCoeff I.quotientGrading).appTop.hom.comp
      (Scheme.ΓSpecIso (.of R)).inv.hom) =
      (⨆ m : ℕ, I.toIdeal.colon (↑(Ideal.span (Set.range x) ^ m) : Set A)).comap
        (algebraMap R A) := by
  have hc (a : R) :
      (algebraMap R (I.quotientGrading 0) a : A ⧸ I.toIdeal) =
        Ideal.Quotient.mk I.toIdeal (algebraMap R A a) := by
    rw [SetLike.GradeZero.coe_algebraMap, Ideal.Quotient.mk_algebraMap]
  rw [← I.toIdeal.ker_pi_fromZeroRingHom_eq_comap x hfg (algebraMap R A) I.quotientGrading _ hc]
  ext r
  rw [RingHom.mem_ker, RingHom.comp_apply, Pi.ker_ringHom, Submodule.mem_iInf]
  rw [Proj.toSpecCoeff_appTop_eq_zero_iff I.quotientGrading
    (fun i ↦ Ideal.Quotient.mk I.toIdeal (x i)) hx hd hcover]
  simp only [RingHom.mem_ker, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]

/-- Suppose the classes of `x` modulo `I` are homogeneous of positive degree, span a finitely
generated ideal and give a basic-open cover of the projective quotient.
The contraction of the saturation of `I` by the span of `x` cuts out the scheme-theoretic
image in coefficient space. -/
theorem map_ker_projι_toSpecCoeff_of_iSup_basicOpen_eq_top :
    I.projι.ker.map (Proj.toSpecCoeff 𝒜) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of R)
        ((⨆ m : ℕ, I.toIdeal.colon (↑(Ideal.span (Set.range x) ^ m) : Set A)).comap
          (algebraMap R A)) := by
  rw [Scheme.IdealSheafData.map_ker, projι_toSpecCoeff, Scheme.ker_of_isAffine]
  rw [Scheme.IdealSheafData.ofIdealSpec,
    ← I.ker_toSpecCoeff_appTop_eq_comap_of_iSup_basicOpen_eq_top x hx hd hcover hfg]
  rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).surjective]

end HomogeneousIdeal
