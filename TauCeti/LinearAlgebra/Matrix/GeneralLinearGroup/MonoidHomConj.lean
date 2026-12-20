/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Group.Hom.Conj

/-!
# Conjugation of matrix-valued monoid homomorphisms

Conjugation after mapping matrix entries can be checked on generators of the source monoid.
-/

public section

namespace MonoidHom

open Matrix

variable {m K A F I : Type*} [Fintype m] [DecidableEq m] [CommRing K] [CommRing A] [Monoid F]

/-- Let `σ` be a ring endomorphism that conjugates the matrices `ρ (of i)` by the image of the
inverse of an invertible matrix `g` under `ι`. If homomorphisms from `F` are determined by their
values on the elements `of i`, then mapping the entries of `ρ` is conjugation by this image. -/
theorem mapMatrix_comp_eq_conj_of_forall_of (ρ : F →* Matrix m m A) (of : I → F)
    (hof : ∀ f f' : F →* Matrix m m A, (∀ i, f (of i) = f' (of i)) → f = f')
    (σ : A →+* A) (ι : K →+* A) (g : GL m K)
    (h : ∀ i, (ρ (of i)).map σ = (g⁻¹).val.map ι * ρ (of i) * g.val.map ι) :
    (σ.mapMatrix (m := m)).toMonoidHom.comp ρ =
      ρ.conj (GeneralLinearGroup.map ι g)⁻¹ := by
  simp only [← GeneralLinearGroup.val_map_apply, map_inv] at h
  exact hof _ _ fun i ↦ (h i).trans (ρ.conj_inv_apply _ (of i)).symm

/-- Pointwise form of `MonoidHom.mapMatrix_comp_eq_conj_of_forall_of`. -/
theorem map_eq_conj_of_forall_of (ρ : F →* Matrix m m A) (of : I → F)
    (hof : ∀ f f' : F →* Matrix m m A, (∀ i, f (of i) = f' (of i)) → f = f')
    (σ : A →+* A) (ι : K →+* A) (g : GL m K)
    (h : ∀ i, (ρ (of i)).map σ = (g⁻¹).val.map ι * ρ (of i) * g.val.map ι) (x : F) :
    (ρ x).map σ = (g⁻¹).val.map ι * ρ x * g.val.map ι := by
  simp only [← GeneralLinearGroup.val_map_apply, map_inv]
  exact (DFunLike.congr_fun (ρ.mapMatrix_comp_eq_conj_of_forall_of of hof σ ι g h) x).trans
    (ρ.conj_inv_apply _ x)

end MonoidHom
