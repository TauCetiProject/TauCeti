/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Determinants relative to a coordinate submodule

A family may preserve a coordinate submodule and act diagonally modulo that submodule
without being triangular in the chosen basis. The determinant then contains the whole
determinant of the restricted family as one factor. We identify this block using a basis
of a second module mapping onto the coordinate submodule. This lets us use the formula
with a basis formed inside a span.
-/

public section

open Finset Submodule

namespace Module.Basis

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- Suppose `f` identifies the basis `a` with the part of `b` indexed by `s`, and the corresponding
part of `v` is the image of `w`. If the other vectors of `v` are diagonal modulo this submodule,
the determinant factors into the determinant of `w` in `a` and the remaining diagonal entries. -/
theorem det_eq_det_mul_prod_of_sub_smul_mem_span_image {N : Type*} [AddCommGroup N] [Module R N]
    (b : Basis ι R M) {s : Finset ι} (a : Basis s R N) (f : N →ₗ[R] M)
    {v : ι → M} {w : s → N} {r : ι → R} (ha : ∀ i, f (a i) = b i)
    (hw : ∀ i, f (w i) = v i) (h : ∀ i ∉ s, v i - r i • b i ∈ span R (b '' (s : Set ι))) :
    b.det v = a.det w * ∏ i ∈ sᶜ, r i := by
  have hblock : (b.toMatrix v).toBlock (· ∈ s) (· ∈ s) = a.toMatrix w := by
    ext i j
    have he : (b.coord i).comp f = a.coord i := by
      apply a.ext
      intro k
      simp [ha, coord_apply, Finsupp.single_apply]
    simpa only [LinearMap.comp_apply, hw, coord_apply, Matrix.toBlock, Matrix.submatrix_apply,
      toMatrix_apply] using LinearMap.congr_fun he (w j)
  have hdiag : (b.toMatrix v).toBlock (· ∉ s) (· ∉ s) =
      Matrix.diagonal (fun i : {i // i ∉ s} ↦ r i) := by
    ext i j
    have hz := b.mem_span_image_iff_repr_eq_zero.mp (h j j.property) i i.property
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero, map_smul, Finsupp.smul_apply,
      repr_self_apply] at hz
    by_cases hij : i = j
    · subst j
      simp [Matrix.toBlock, toMatrix_apply, hz]
    simp [Matrix.toBlock, toMatrix_apply, hz, Subtype.val_inj, hij, Ne.symm hij]
  rw [det_apply, Matrix.twoBlockTriangular_det _ (· ∈ s), hblock, hdiag, Matrix.det_diagonal,
    det_apply]
  · rw [prod_subtype sᶜ (p := (· ∉ s)) (fun _ ↦ mem_compl) r]
    congr!
  intro i hi j hj
  have he : (b.coord i).comp f = 0 := by
    apply a.ext
    intro k
    simp [ha, coord_apply, ne_of_mem_of_not_mem k.property hi]
  simpa only [LinearMap.comp_apply, hw, coord_apply, toMatrix_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun he (w ⟨j, hj⟩)

end Module.Basis
