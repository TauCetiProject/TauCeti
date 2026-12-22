/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Equations
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Detecting projective stabilizers on forms of one degree

For a closed subset of polynomial projective space, its setwise stabilizer is detected by
the subspace of forms of any sufficiently large single degree vanishing on it. The degree
bound depends only on the closed subset, so it works simultaneously for every invertible
linear substitution. Over a field this is a subspace of a finite-dimensional representation.

The projective map uses pullback of coordinates by the transpose of the matrix, in agreement
with `TauCeti.polynomialRep`. The criterion concerns the underlying closed subset;
stabilizers of nonreduced closed subschemes require their scheme structure as well.

This criterion permits the setwise stabilizer of a projective variety to be constructed as
a subspace stabilizer in the representation on forms.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 2, second lemma.
-/

public noncomputable section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSpectrum

variable {R σ : Type*} [CommRing R]

/-- The submodule of degree-`n` forms vanishing on a subset of polynomial projective space. -/
def vanishingForms (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (n : ℕ) :
    Submodule R (homogeneousSubmodule σ R n) :=
  ((vanishingIdeal Z).toIdeal.restrictScalars R).comap
    (homogeneousSubmodule σ R n).subtype

/-- A form belongs to the equation submodule exactly when it vanishes at every point. -/
@[simp]
theorem mem_vanishingForms (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R)))
    (n : ℕ) (p : homogeneousSubmodule σ R n) :
    p ∈ vanishingForms Z n ↔ (p : MvPolynomial σ R) ∈ vanishingIdeal Z := (Iff.rfl)

/-- The underlying polynomials of the equation submodule are precisely the homogeneous
polynomials of the specified degree in the vanishing ideal. -/
theorem image_subtype_vanishingForms
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (n : ℕ) :
    Subtype.val '' (vanishingForms Z n : Set (homogeneousSubmodule σ R n)) =
      {p ∈ vanishingIdeal Z | p.IsHomogeneous n} := by
  simp only [vanishingForms, Submodule.comap_coe, Submodule.coe_subtype,
    Submodule.coe_restrictScalars]
  convert Subtype.image_preimage_coe
    (homogeneousSubmodule σ R n : Set (MvPolynomial σ R))
    (vanishingIdeal Z : Set (MvPolynomial σ R)) using 1
  ext p
  exact and_comm

end ProjectiveSpectrum

namespace TauCeti

open AlgebraicGeometry

section Graded

variable {R σ : Type*} [CommSemiring R] [Fintype σ]

/-- The graded coordinate substitution underlying the representation on forms. -/
def polynomialActionGraded (g : Matrix σ σ R) :
    homogeneousSubmodule σ R →+*ᵍ homogeneousSubmodule σ R where
  __ := (polynomialAction g).toRingHom
  map_mem hp := hp.polynomialAction g

/-- The graded substitution has the same value as the polynomial action. -/
@[simp]
theorem polynomialActionGraded_apply (g : Matrix σ σ R) (p : MvPolynomial σ R) :
    polynomialActionGraded g p = polynomialAction g p := (rfl)

variable [DecidableEq σ]

/-- Inverse matrices give inverse graded substitutions. -/
theorem polynomialActionGraded_inv_apply (g : Matrix.GeneralLinearGroup σ R)
    (p : MvPolynomial σ R) :
    polynomialActionGraded (g⁻¹ : Matrix.GeneralLinearGroup σ R)
      (polynomialActionGraded (g : Matrix σ σ R) p) = p := by
  simp only [polynomialActionGraded_apply, ← polynomialAction_mul_apply,
    Units.inv_mul, polynomialAction_one, AlgHom.id_apply]

end Graded

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- The projective coordinate homeomorphism induced by the representation on forms.
Its pullback sends `p(X)` to `p(gᵀ X)`. -/
def polynomialProjHomeomorph (g : Matrix.GeneralLinearGroup σ R) :
    ProjectiveSpectrum (homogeneousSubmodule σ R) ≃ₜ
      ProjectiveSpectrum (homogeneousSubmodule σ R) where
  toFun := ProjectiveSpectrum.comap (polynomialActionGraded (g : Matrix σ σ R))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
      intro p
      exact ⟨polynomialActionGraded (g⁻¹ : Matrix.GeneralLinearGroup σ R) p,
        by simpa using polynomialActionGraded_inv_apply g⁻¹ p⟩))
  invFun := ProjectiveSpectrum.comap
    (polynomialActionGraded (g⁻¹ : Matrix.GeneralLinearGroup σ R))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
      intro p
      exact ⟨polynomialActionGraded (g : Matrix σ σ R) p,
        polynomialActionGraded_inv_apply g p⟩))
  left_inv x := by
    apply ProjectiveSpectrum.ext
    ext p
    simpa only [ProjectiveSpectrum.comap, ContinuousMap.coe_mk,
      ProjectiveSpectrum.comapFun_asHomogeneousIdeal, HomogeneousIdeal.toIdeal_comap,
      Ideal.mem_comap, HomogeneousIdeal.mem_iff,
      GradedRingHom.toRingHom_eq_toRingHom, GradedRingHom.coe_toRingHom, inv_inv] using
      (congrArg (fun q ↦ q ∈ x.asHomogeneousIdeal)
        (polynomialActionGraded_inv_apply g⁻¹ p)).to_iff
  right_inv x := by
    apply ProjectiveSpectrum.ext
    ext p
    simpa only [ProjectiveSpectrum.comap, ContinuousMap.coe_mk,
      ProjectiveSpectrum.comapFun_asHomogeneousIdeal, HomogeneousIdeal.toIdeal_comap,
      Ideal.mem_comap, HomogeneousIdeal.mem_iff,
      GradedRingHom.toRingHom_eq_toRingHom, GradedRingHom.coe_toRingHom] using
      (congrArg (fun q ↦ q ∈ x.asHomogeneousIdeal)
        (polynomialActionGraded_inv_apply g p)).to_iff
  continuous_toFun := (ProjectiveSpectrum.comap _ _).continuous
  continuous_invFun := (ProjectiveSpectrum.comap _ _).continuous

/-- Membership in the prime at the transformed point is membership of the pulled-back
polynomial in the original prime. -/
@[simp]
theorem mem_polynomialProjHomeomorph_asHomogeneousIdeal
    (g : Matrix.GeneralLinearGroup σ R)
    (x : ProjectiveSpectrum (homogeneousSubmodule σ R)) (p : MvPolynomial σ R) :
    p ∈ (polynomialProjHomeomorph g x).asHomogeneousIdeal ↔
      polynomialAction (g : Matrix σ σ R) p ∈ x.asHomogeneousIdeal := (Iff.rfl)

/-- The identity matrix induces the identity projective homeomorphism. -/
@[simp]
theorem polynomialProjHomeomorph_one :
    polynomialProjHomeomorph (1 : Matrix.GeneralLinearGroup σ R) = Homeomorph.refl _ := by
  apply Homeomorph.ext
  intro x
  apply ProjectiveSpectrum.ext
  ext p
  simp only [mem_polynomialProjHomeomorph_asHomogeneousIdeal,
    Matrix.GeneralLinearGroup.coe_one, polynomialAction_one, AlgHom.id_apply,
    Homeomorph.refl_apply, HomogeneousIdeal.mem_iff, id_eq]

/-- Pullback of projective points reverses composition of coordinate substitutions. -/
theorem polynomialProjHomeomorph_mul (g h : Matrix.GeneralLinearGroup σ R) :
    polynomialProjHomeomorph (g * h) =
      (polynomialProjHomeomorph g).trans (polynomialProjHomeomorph h) := by
  apply Homeomorph.ext
  intro x
  apply ProjectiveSpectrum.ext
  ext p
  simp only [Homeomorph.trans_apply, HomogeneousIdeal.mem_iff,
    mem_polynomialProjHomeomorph_asHomogeneousIdeal,
    Matrix.GeneralLinearGroup.coe_mul, polynomialAction_mul_apply]

/-- Inverting the matrix inverts its projective homeomorphism. -/
@[simp]
theorem polynomialProjHomeomorph_inv (g : Matrix.GeneralLinearGroup σ R) :
    polynomialProjHomeomorph g⁻¹ = (polynomialProjHomeomorph g).symm := by
  ext x
  rfl

/-- A polynomial vanishes on the image of a set exactly when its pullback vanishes on the set. -/
theorem mem_vanishingIdeal_image_polynomialProjHomeomorph
    (g : Matrix.GeneralLinearGroup σ R)
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (p : MvPolynomial σ R) :
    p ∈ ProjectiveSpectrum.vanishingIdeal ((polynomialProjHomeomorph g) '' Z) ↔
      polynomialAction (g : Matrix σ σ R) p ∈ ProjectiveSpectrum.vanishingIdeal Z := by
  simp only [ProjectiveSpectrum.mem_vanishingIdeal, Set.forall_mem_image,
    mem_polynomialProjHomeomorph_asHomogeneousIdeal]

/-- A set invariant under a projective coordinate isomorphism has an invariant submodule of
equations in every degree. -/
theorem map_vanishingForms_eq_of_image_polynomialProjHomeomorph_eq
    (g : Matrix.GeneralLinearGroup σ R)
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R)))
    (hZ : (polynomialProjHomeomorph g) '' Z = Z) (n : ℕ) :
    (ProjectiveSpectrum.vanishingForms Z n).map (polynomialRep σ R n g) =
      ProjectiveSpectrum.vanishingForms Z n := by
  have hmem (p : homogeneousSubmodule σ R n) :
      polynomialRep σ R n g p ∈ ProjectiveSpectrum.vanishingForms Z n ↔
        p ∈ ProjectiveSpectrum.vanishingForms Z n := by
    simp only [ProjectiveSpectrum.mem_vanishingForms, coe_polynomialRep_apply]
    rw [← mem_vanishingIdeal_image_polynomialProjHomeomorph, hZ]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hmem q).mpr hq
  · intro hp
    obtain ⟨q, rfl⟩ := (polynomialRep σ R n).apply_bijective g |>.surjective p
    exact ⟨q, (hmem q).mp hp, rfl⟩

/-- Once the degree-`n` equations cut out a projective subset, their invariance detects its
setwise stabilizer. -/
theorem image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (n : ℕ)
    (hcut : ProjectiveSpectrum.zeroLocus (homogeneousSubmodule σ R)
      {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous n} = Z)
    (g : Matrix.GeneralLinearGroup σ R) :
    (polynomialProjHomeomorph g) '' Z = Z ↔
      (ProjectiveSpectrum.vanishingForms Z n).map (polynomialRep σ R n g) =
        ProjectiveSpectrum.vanishingForms Z n := by
  refine ⟨fun h ↦ map_vanishingForms_eq_of_image_polynomialProjHomeomorph_eq g Z h n,
    fun h ↦ ?_⟩
  have heq : polynomialAction (g : Matrix σ σ R) ''
      {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous n} =
        {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous n} := by
    rw [← ProjectiveSpectrum.image_subtype_vanishingForms, ← Set.image_comp]
    have hm := congrArg (fun W : Submodule R (homogeneousSubmodule σ R n) ↦
      Subtype.val '' (W : Set (homogeneousSubmodule σ R n))) h
    simpa only [Submodule.map_coe, ← Set.image_comp, Function.comp_def,
      coe_polynomialRep_apply] using hm
  have hpre : (polynomialProjHomeomorph g) ⁻¹' Z = Z := by
    rw [← hcut]
    ext x
    simp only [Set.mem_preimage, ProjectiveSpectrum.mem_zeroLocus, Set.subset_def,
      Set.mem_ofPred_eq, and_imp, SetLike.mem_coe,
      mem_polynomialProjHomeomorph_asHomogeneousIdeal]
    have hh := congrArg (fun S : Set (MvPolynomial σ R) ↦ S ⊆ x.asHomogeneousIdeal) heq
    simpa only [Set.image_subset_iff, Set.subset_def, Set.forall_mem_image,
      Set.mem_ofPred_eq, and_imp, SetLike.mem_coe] using hh.to_iff
  calc
    polynomialProjHomeomorph g '' Z =
        polynomialProjHomeomorph g ''
          ((polynomialProjHomeomorph g) ⁻¹' Z) := congrArg _ hpre.symm
    _ = Z := Set.image_preimage_eq _ (polynomialProjHomeomorph g).surjective

/-- The setwise stabilizer of a closed subset of polynomial projective space is the stabilizer
of its equation submodule in any sufficiently large single degree. The bound is uniform over
all invertible matrices. -/
theorem exists_forall_image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq
    [IsNoetherianRing R] (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R)))
    (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : Matrix.GeneralLinearGroup σ R,
      (polynomialProjHomeomorph g) '' Z = Z ↔
        (ProjectiveSpectrum.vanishingForms Z n).map (polynomialRep σ R n g) =
          ProjectiveSpectrum.vanishingForms Z n := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_projectiveSpectrum_zeroLocus_eq
  exact ⟨N, fun n hn ↦
    image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq Z n (hN n hn)⟩

end TauCeti
