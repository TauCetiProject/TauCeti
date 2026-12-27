/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Equations
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Detecting projective stabilizers on forms of one degree

For a closed subset of polynomial projective space over a Noetherian commutative ring in finitely
many variables, its setwise stabilizer is detected by the subspace of forms of any sufficiently
large single degree vanishing on it. The degree bound depends only on the closed subset, so it
works simultaneously for every invertible linear substitution. Over a field this is a subspace
of a finite-dimensional representation.

The projective map uses pullback of coordinates by the transpose of the matrix, in agreement
with `TauCeti.polynomialRep`. It is the homeomorphism underlying `AlgebraicGeometry.Proj.mapIso`
of the graded substitutions `Matrix.polynomialActionGraded` by the matrix and its inverse. The
criterion concerns the underlying closed subset; stabilizers of nonreduced closed subschemes
require their scheme structure as well.

A coordinate homeomorphism fixes a point exactly when pulling back along the matrix preserves the
homogeneous prime of the point (`Matrix.GeneralLinearGroup.polynomialProjHomeomorph_eq_self_iff`).
Since projective space is a `T0` space, this also describes the stabilizer of the closure of a
point, such as the closure of the generic point of an integral projective variety.

This criterion permits the setwise stabilizer of a projective variety to be constructed as
a subspace stabilizer in the representation on forms. The setwise stabilizer itself is the
subgroup `Set.polynomialProjStabilizer` of the general linear group.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955),
  1–11, Section 2, second lemma.
-/

public noncomputable section

open MvPolynomial AlgebraicGeometry TauCeti

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

namespace Matrix.GeneralLinearGroup

/-- The projective coordinate homeomorphism induced by the representation on forms.
Its pullback sends `p(X)` to `p(gᵀ X)`. -/
def polynomialProjHomeomorph (g : GL σ R) :
    ProjectiveSpectrum (homogeneousSubmodule σ R) ≃ₜ
      ProjectiveSpectrum (homogeneousSubmodule σ R) :=
  Scheme.homeoOfIso (Proj.mapIso (g : Matrix σ σ R).polynomialActionGraded
    ((g⁻¹ : GL σ R) : Matrix σ σ R).polynomialActionGraded
    (fun p ↦ by simpa only [inv_inv] using polynomialActionGraded_inv_apply g⁻¹ p)
    (polynomialActionGraded_inv_apply g))

/-- The projective coordinate homeomorphism is the homeomorphism underlying the scheme
isomorphism `AlgebraicGeometry.Proj.mapIso` of the graded substitutions by the matrix and its
inverse. -/
theorem polynomialProjHomeomorph_def (g : GL σ R) :
    polynomialProjHomeomorph g =
      Scheme.homeoOfIso (Proj.mapIso (g : Matrix σ σ R).polynomialActionGraded
        ((g⁻¹ : GL σ R) : Matrix σ σ R).polynomialActionGraded
        (fun p ↦ by simpa only [inv_inv] using polynomialActionGraded_inv_apply g⁻¹ p)
        (polynomialActionGraded_inv_apply g)) := (rfl)

/-- The pointwise form of `polynomialProjHomeomorph_def`: the projective coordinate
homeomorphism acts on points by the scheme isomorphism
`AlgebraicGeometry.Proj.mapIso` of the graded substitutions. -/
theorem polynomialProjHomeomorph_apply (g : GL σ R)
    (x : ProjectiveSpectrum (homogeneousSubmodule σ R)) :
    polynomialProjHomeomorph g x =
      (Proj.mapIso (g : Matrix σ σ R).polynomialActionGraded
        ((g⁻¹ : GL σ R) : Matrix σ σ R).polynomialActionGraded
        (fun p ↦ by simpa only [inv_inv] using polynomialActionGraded_inv_apply g⁻¹ p)
        (polynomialActionGraded_inv_apply g)).hom x := (rfl)

/-- Membership in the prime at the transformed point is membership of the pulled-back
polynomial in the original prime. -/
@[simp]
theorem mem_polynomialProjHomeomorph_asHomogeneousIdeal (g : GL σ R)
    (x : ProjectiveSpectrum (homogeneousSubmodule σ R)) (p : MvPolynomial σ R) :
    p ∈ (polynomialProjHomeomorph g x).asHomogeneousIdeal ↔
      polynomialAction (g : Matrix σ σ R) p ∈ x.asHomogeneousIdeal := by
  rw [polynomialProjHomeomorph_apply, Proj.mapIso_hom, Proj.map_asHomogeneousIdeal,
    ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_comap, Ideal.mem_comap]
  simp only [HomogeneousIdeal.mem_iff, RingHom.coe_coe, polynomialActionGraded_apply]

/-- Membership in the prime at the inversely transformed point is membership of the polynomial
pulled back by the inverse matrix. -/
@[simp]
theorem mem_polynomialProjHomeomorph_symm_asHomogeneousIdeal (g : GL σ R)
    (x : ProjectiveSpectrum (homogeneousSubmodule σ R)) (p : MvPolynomial σ R) :
    p ∈ ((polynomialProjHomeomorph g).symm x).asHomogeneousIdeal ↔
      polynomialAction ((g⁻¹ : GL σ R) : Matrix σ σ R) p ∈ x.asHomogeneousIdeal := by
  conv_rhs => rw [← (polynomialProjHomeomorph g).apply_symm_apply x]
  rw [mem_polynomialProjHomeomorph_asHomogeneousIdeal, ← polynomialAction_mul_apply,
    Units.mul_inv, polynomialAction_one, AlgHom.id_apply]

/-- The identity matrix induces the identity projective homeomorphism. -/
@[simp]
theorem polynomialProjHomeomorph_one :
    polynomialProjHomeomorph (1 : GL σ R) = Homeomorph.refl _ := by
  apply Homeomorph.ext
  intro x
  apply ProjectiveSpectrum.ext
  ext p
  simp only [mem_polynomialProjHomeomorph_asHomogeneousIdeal, coe_one,
    polynomialAction_one, AlgHom.id_apply, Homeomorph.refl_apply, HomogeneousIdeal.mem_iff, id_eq]

/-- Pullback of projective points reverses composition of coordinate substitutions. -/
theorem polynomialProjHomeomorph_mul (g h : GL σ R) :
    polynomialProjHomeomorph (g * h) =
      (polynomialProjHomeomorph g).trans (polynomialProjHomeomorph h) := by
  apply Homeomorph.ext
  intro x
  apply ProjectiveSpectrum.ext
  ext p
  simp only [Homeomorph.trans_apply, HomogeneousIdeal.mem_iff,
    mem_polynomialProjHomeomorph_asHomogeneousIdeal, coe_mul, polynomialAction_mul_apply]

/-- Inverting the matrix inverts its projective homeomorphism. -/
@[simp]
theorem polynomialProjHomeomorph_inv (g : GL σ R) :
    polynomialProjHomeomorph g⁻¹ = (polynomialProjHomeomorph g).symm := by
  apply Homeomorph.ext
  intro x
  apply ProjectiveSpectrum.ext
  ext p
  simp only [HomogeneousIdeal.mem_iff, mem_polynomialProjHomeomorph_asHomogeneousIdeal,
    mem_polynomialProjHomeomorph_symm_asHomogeneousIdeal]

/-- A projective coordinate homeomorphism fixes a point exactly when pulling back polynomials
along the matrix carries the homogeneous prime of the point onto itself. -/
theorem polynomialProjHomeomorph_eq_self_iff (g : GL σ R)
    (x : ProjectiveSpectrum (homogeneousSubmodule σ R)) :
    polynomialProjHomeomorph g x = x ↔
      x.asHomogeneousIdeal.toIdeal.comap (polynomialAction (g : Matrix σ σ R)) =
        x.asHomogeneousIdeal.toIdeal := by
  rw [ProjectiveSpectrum.ext_iff, ← HomogeneousIdeal.toIdeal_injective.eq_iff]
  refine Eq.congr_left (Ideal.ext fun p ↦ ?_)
  rw [HomogeneousIdeal.mem_iff, mem_polynomialProjHomeomorph_asHomogeneousIdeal, Ideal.mem_comap,
    HomogeneousIdeal.mem_iff, RingHom.coe_coe]

/-- A polynomial vanishes on the image of a set exactly when its pullback vanishes on the set. -/
@[simp]
theorem mem_vanishingIdeal_image_polynomialProjHomeomorph (g : GL σ R)
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (p : MvPolynomial σ R) :
    p ∈ ProjectiveSpectrum.vanishingIdeal (polynomialProjHomeomorph g '' Z) ↔
      polynomialAction (g : Matrix σ σ R) p ∈ ProjectiveSpectrum.vanishingIdeal Z := by
  simp only [ProjectiveSpectrum.mem_vanishingIdeal, Set.forall_mem_image,
    mem_polynomialProjHomeomorph_asHomogeneousIdeal]

/-- A polynomial vanishes on the image of a set under the inverse homeomorphism exactly when its
pullback by the inverse matrix vanishes on the set. -/
@[simp]
theorem mem_vanishingIdeal_image_polynomialProjHomeomorph_symm (g : GL σ R)
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (p : MvPolynomial σ R) :
    p ∈ ProjectiveSpectrum.vanishingIdeal ((polynomialProjHomeomorph g).symm '' Z) ↔
      polynomialAction ((g⁻¹ : GL σ R) : Matrix σ σ R) p ∈ ProjectiveSpectrum.vanishingIdeal Z := by
  simp only [ProjectiveSpectrum.mem_vanishingIdeal, Set.forall_mem_image,
    mem_polynomialProjHomeomorph_symm_asHomogeneousIdeal]

/-- A set invariant under a projective coordinate isomorphism has an invariant submodule of
equations in every degree. -/
theorem map_vanishingForms_eq_of_image_polynomialProjHomeomorph_eq (g : GL σ R)
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R)))
    (hZ : polynomialProjHomeomorph g '' Z = Z) (n : ℕ) :
    (Z.vanishingForms n).map (polynomialRep σ R n g) =
      Z.vanishingForms n := by
  have hmem (p : homogeneousSubmodule σ R n) :
      p ∈ Z.vanishingForms n ↔
        polynomialRep σ R n g p ∈ Z.vanishingForms n := by
    simp only [Set.mem_vanishingForms, coe_polynomialRep_apply]
    rw [← mem_vanishingIdeal_image_polynomialProjHomeomorph, hZ]
  refine SetLike.coe_injective ?_
  rw [Submodule.map_coe]
  exact (Set.eq_preimage_iff_image_eq ((polynomialRep σ R n).apply_bijective g)).mp
    (Set.ext hmem)

end Matrix.GeneralLinearGroup

open Matrix.GeneralLinearGroup

open scoped Pointwise in
/-- The setwise stabilizer of a subset of polynomial projective space: the invertible matrices
whose projective coordinate homeomorphism maps the subset onto itself. It is the preimage of the
stabilizer `MulAction.stabilizer` of `Z` in the homeomorphism group under
`polynomialProjHomeomorph`, which is a homomorphism on `(GL σ R)ᵐᵒᵖ` because composition in that
group is `f * g = g.trans f`. -/
def Set.polynomialProjStabilizer (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) :
    Subgroup (GL σ R) :=
  ((MulAction.stabilizer _ Z).comap
    (MonoidHom.mk' (fun g : (GL σ R)ᵐᵒᵖ ↦ polynomialProjHomeomorph g.unop)
      (fun g h ↦ polynomialProjHomeomorph_mul h.unop g.unop))).unop

/-- An invertible matrix lies in the setwise stabilizer of `Z` exactly when its projective
coordinate homeomorphism maps `Z` onto itself. -/
@[simp]
theorem Set.mem_polynomialProjStabilizer
    {Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))} {g : GL σ R} :
    g ∈ Z.polynomialProjStabilizer ↔ polynomialProjHomeomorph g '' Z = Z :=
  Iff.rfl

/-- Once the degree-`n` equations cut out a projective subset, their invariance detects its
setwise stabilizer. -/
theorem Set.image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq
    (Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))) (n : ℕ)
    (hcut : ProjectiveSpectrum.zeroLocus (homogeneousSubmodule σ R)
      {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous n} = Z)
    (g : GL σ R) :
    polynomialProjHomeomorph g '' Z = Z ↔
      (Z.vanishingForms n).map (polynomialRep σ R n g) = Z.vanishingForms n := by
  refine ⟨fun h ↦ map_vanishingForms_eq_of_image_polynomialProjHomeomorph_eq g Z h n,
    fun h ↦ ?_⟩
  have heq : polynomialAction (g : Matrix σ σ R) ''
      {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous n} =
        {p ∈ ProjectiveSpectrum.vanishingIdeal Z | p.IsHomogeneous n} := by
    rw [← Set.image_subtype_vanishingForms,
      ← Set.image_comm (coe_polynomialRep_apply (d := n) g), ← Submodule.map_coe, h]
  have hpre : polynomialProjHomeomorph g ⁻¹' Z = Z := by
    rw [← hcut]
    ext x
    conv_rhs => rw [← heq]
    simp only [Set.mem_preimage, ProjectiveSpectrum.mem_zeroLocus, Set.subset_def,
      SetLike.mem_coe, Set.forall_mem_image, mem_polynomialProjHomeomorph_asHomogeneousIdeal]
  exact (Set.eq_preimage_iff_image_eq (polynomialProjHomeomorph g).bijective).mp hpre.symm

/-- Over a Noetherian commutative ring in finitely many variables, the setwise stabilizer of a
closed subset of polynomial projective space is the stabilizer of its equation submodule in any
sufficiently large single degree. The bound is uniform over all invertible matrices. -/
theorem IsClosed.exists_forall_image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq
    [IsNoetherianRing R] {Z : Set (ProjectiveSpectrum (homogeneousSubmodule σ R))}
    (hZ : IsClosed Z) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : GL σ R,
      polynomialProjHomeomorph g '' Z = Z ↔
        (Z.vanishingForms n).map (polynomialRep σ R n g) =
          Z.vanishingForms n := by
  obtain ⟨N, hN⟩ := hZ.exists_forall_projectiveSpectrum_zeroLocus_eq
  exact ⟨N, fun n hn ↦ Z.image_polynomialProjHomeomorph_eq_iff_map_vanishingForms_eq n (hN n hn)⟩
