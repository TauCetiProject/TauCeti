/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage

/-! # Conjugation of native projective root images

Reuse the landed general-linear transvection conjugation laws. Weyl conjugation exchanges the
opposite projective root images and negates their parameters; permutation swap conjugation
exchanges the same images without negating the parameter. No projective carrier is introduced.
-/

public section
open Matrix
open scoped Pointwise
namespace TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {i j : n}

/-- Weyl conjugation exchanges opposite native projective root images over any commutative ring. -/
theorem transvection_projectiveImage_conj_weyl (hij : i ≠ j) :
    MulAut.conj (ProjGenLinGroup.mk (transvectionWeylElement (A := R) hij)) •
        (transvectionHom (A := R) hij).projectiveImage =
      (transvectionHom (A := R) hij.symm).projectiveImage := by
  rw [← MonoidHom.projectiveImage_conj]
  ext x
  simp only [MonoidHom.mem_projectiveImage, MonoidHom.comp_apply, transvectionHom_apply]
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
    change ProjGenLinGroup.mk (transvectionUnit hij.symm (- -a.toAdd)) = x
    rwa [neg_neg]

/-- Permutation swap conjugation exchanges opposite projective root images without a sign. -/
theorem transvection_projectiveImage_conj_swap (hij : i ≠ j) :
    MulAut.conj (ProjGenLinGroup.mk (permutationGL (k := R) (Equiv.swap i j))) •
        (transvectionHom (A := R) hij).projectiveImage =
      (transvectionHom (A := R) hij.symm).projectiveImage := by
  rw [← MonoidHom.projectiveImage_conj]
  ext x
  simp only [MonoidHom.mem_projectiveImage, MonoidHom.comp_apply, transvectionHom_apply]
  change (∃ a : Multiplicative R, ProjGenLinGroup.mk
    (permutationGL (Equiv.swap i j) * transvectionUnit hij a.toAdd *
      (permutationGL (Equiv.swap i j))⁻¹) = x) ↔
    ∃ a : Multiplicative R, ProjGenLinGroup.mk (transvectionUnit hij.symm a.toAdd) = x
  simp only [permutationGL_swap_inv,
    permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap]

end TauCeti
