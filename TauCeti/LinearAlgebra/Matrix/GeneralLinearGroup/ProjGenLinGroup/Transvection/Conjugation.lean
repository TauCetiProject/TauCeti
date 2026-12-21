/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Weyl
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage

/-! # Conjugation of opposite projective root subgroups

Weyl conjugation transports a projective root subgroup to the opposite subgroup and negates
its parameter. Permutation-swap conjugation transports the same projective root subgroup to
the opposite subgroup without changing the parameter.

Native special-linear Weyl words with a unit parameter exchange the same root subgroups,
with signed inverse-square and square scaling of their parameters.
-/

public section
open Matrix
open scoped Pointwise
namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {i j : n}

/-- Weyl conjugation exchanges opposite native projective root images over any commutative ring. -/
@[simp]
theorem transvection_projectiveImage_conj_weyl (hij : i ≠ j) :
    MulAut.conj (ProjGenLinGroup.mk (transvectionWeylElement (A := R) hij)) •
        (transvectionHom (A := R) hij).projectiveImage =
      (transvectionHom (A := R) hij.symm).projectiveImage := by
  rw [← MonoidHom.projectiveImage_conj]
  ext x
  simp only [MonoidHom.mem_projectiveImage, MonoidHom.comp_apply, transvectionHom_apply]
  -- Unfold the conjugation homomorphism and the multiplicative root parameter; this
  -- exposes the existing general-linear conjugation formula under the projective quotient.
  change (∃ a : Multiplicative R, ProjGenLinGroup.mk
    (transvectionWeylElement hij * transvectionUnit hij a.toAdd *
      (transvectionWeylElement hij)⁻¹) = x) ↔
    ∃ a : Multiplicative R, ProjGenLinGroup.mk (transvectionUnit hij.symm a.toAdd) = x
  simp only [transvectionWeylElement_inv,
    transvectionWeylElement_mul_transvectionUnit_mul_inv_self]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨Multiplicative.ofAdd (-a.toAdd), ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨Multiplicative.ofAdd (-a.toAdd), ?_⟩
    -- The inverse parameter substitution is additive negation in Multiplicative R.
    change ProjGenLinGroup.mk (transvectionUnit hij.symm (- -a.toAdd)) = x
    rwa [neg_neg]

/-- Permutation swap conjugation exchanges opposite projective root images without a sign. -/
@[simp]
theorem transvection_projectiveImage_conj_swap (hij : i ≠ j) :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap i j))) •
        (transvectionHom (A := R) hij).projectiveImage =
      (transvectionHom (A := R) hij.symm).projectiveImage := by
  rw [← MonoidHom.projectiveImage_conj]
  ext x
  simp only [MonoidHom.mem_projectiveImage, MonoidHom.comp_apply, transvectionHom_apply]
  -- Unfold the conjugation homomorphism and the multiplicative root parameter; this
  -- exposes the existing general-linear conjugation formula under the projective quotient.
  change (∃ a : Multiplicative R, ProjGenLinGroup.mk
    (permutationGL (Equiv.swap i j) * transvectionUnit hij a.toAdd *
      (permutationGL (Equiv.swap i j))⁻¹) = x) ↔
    ∃ a : Multiplicative R, ProjGenLinGroup.mk (transvectionUnit hij.symm a.toAdd) = x
  simp only [permutationGL_swap_inv,
    permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap]


/-- The native special-linear unit-parameter Weyl word exchanges projective transvections and
rescales the root parameter by `-t⁻²`. -/
@[simp]
theorem projective_transvection_conj_weylUnit (hij : i ≠ j) (t : Rˣ) (a : R) :
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (SpecialLinearGroup.transvectionWeylUnit hij t)) *
      ProjGenLinGroup.mk (transvectionUnit hij a) *
        (ProjGenLinGroup.mk (SpecialLinearGroup.toGL
          (SpecialLinearGroup.transvectionWeylUnit hij t)))⁻¹ =
      ProjGenLinGroup.mk (transvectionUnit hij.symm (-(((t⁻¹ : Rˣ) : R) ^ 2 * a))) := by
  -- The projective map forgets determinant one and then takes the scalar quotient;
  -- conjugation therefore reduces to the image of the native SL conjugation identity.
  simpa only [map_mul, map_inv, toGL_transvection_eq_transvectionUnit] using
    congrArg (fun g : SpecialLinearGroup n R ↦ ProjGenLinGroup.mk (SpecialLinearGroup.toGL g))
      (SpecialLinearGroup.transvectionWeylUnit_mul_transvection_mul_inv hij t a)

/-- The native special-linear unit-parameter Weyl word exchanges opposite projective
transvections and rescales their parameter by `-t²`. -/
@[simp]
theorem projective_transvection_conj_weylUnit_symm (hij : i ≠ j) (t : Rˣ) (a : R) :
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (SpecialLinearGroup.transvectionWeylUnit hij t)) *
      ProjGenLinGroup.mk (transvectionUnit hij.symm a) *
        (ProjGenLinGroup.mk (SpecialLinearGroup.toGL
          (SpecialLinearGroup.transvectionWeylUnit hij t)))⁻¹ =
      ProjGenLinGroup.mk (transvectionUnit hij (-((t : R) ^ 2 * a))) := by
  -- Express projective conjugation as the quotient image of special-linear conjugation.
  simpa only [map_mul, map_inv, toGL_transvection_eq_transvectionUnit] using
    congrArg (fun g : SpecialLinearGroup n R ↦ ProjGenLinGroup.mk (SpecialLinearGroup.toGL g))
      (SpecialLinearGroup.transvectionWeylUnit_mul_transvection_symm_mul_inv hij t a)

end TauCeti
