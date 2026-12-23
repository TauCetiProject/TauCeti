/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence

/-!
# Gram determinants of bilinear forms

The **Gram determinant** of a finite family `v` for a bilinear form `B` on an `R`-module `M` is
`det (B (vᵢ) (vⱼ))` (`LinearMap.BilinForm.gramDet`). The discriminants of algebras are Gram
determinants of trace forms: `Algebra.regularDiscr` for the trace of left multiplication,
`TauCeti.Algebra.semisimpleReducedTraceDiscr` for the reduced trace of a semisimple algebra and
`QuaternionAlgebra.discr` for the reduced trace of a quaternion algebra. This file proves the change
of family formula and its consequences for lattices once for all of them.

Replacing `v` by the combinations `∑ i, P i j • v i` multiplies the Gram determinant by `det P ^ 2`.
Here the entries of `P` may lie in a ring `S` acting through `R`, for instance a subring of a field
`R` over which a lattice is defined. Over `ℤ` a change of basis has determinant `±1`, so the Gram
determinant of a lattice does not depend on the basis, and passing to a sublattice multiplies it by
the square of the index.

## Main definitions

* `LinearMap.BilinForm.gramDet B v`: the determinant of the matrix `B (vᵢ) (vⱼ)`.

## Main results

* `LinearMap.BilinForm.gramDet_eq_det_toMatrix`: on a basis it is the determinant of the form.
* `LinearMap.BilinForm.gramDet_sum_smul`: the change of family formula.
* `LinearMap.BilinForm.gramDet_comp_eq_det_toMatrix_sq_mul`: the change of basis formula, for a
  basis of a module over `S` with a linear map to `M`, for instance an `S`-submodule of `M`.
* `LinearMap.BilinForm.gramDet_comp_eq_gramDet_comp`: any two `ℤ`-bases of a lattice have the same
  Gram determinant.
* `LinearMap.BilinForm.gramDet_comp_eq_relIndex_sq_mul`: the Gram determinant of a sublattice is
  that of the lattice times the square of the index.
-/

public section

open Matrix Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- The **Gram determinant** of a finite family `v` for a bilinear form `B`: the determinant of the
matrix `B (vᵢ) (vⱼ)`. -/
def gramDet (B : BilinForm R M) (v : ι → M) : R :=
  (Matrix.of fun i j ↦ B (v i) (v j)).det

theorem gramDet_def (B : BilinForm R M) (v : ι → M) :
    B.gramDet v = (Matrix.of fun i j ↦ B (v i) (v j)).det :=
  (rfl)

/-- The Gram determinant of a basis is the determinant of the matrix of the form in that basis. -/
theorem gramDet_eq_det_toMatrix (B : BilinForm R M) (b : Basis ι R M) :
    B.gramDet b = (BilinForm.toMatrix b B).det := by
  rw [gramDet_def]
  congr 1
  ext i j
  rw [of_apply, BilinForm.toMatrix_apply]

/-- Reindexing a family does not change its Gram determinant. -/
@[simp]
theorem gramDet_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (B : BilinForm R M) (v : ι → M)
    (e : κ ≃ ι) : B.gramDet (v ∘ e) = B.gramDet v :=
  det_submatrix_equiv_self e (Matrix.of fun i j ↦ B (v i) (v j))

section Tower

variable {S : Type*} [CommRing S] [Algebra S R] [Module S M] [IsScalarTower S R M]

/-- **The change of family formula.** Replacing a family `v` by the combinations
`∑ i, P i j • v i`, for a matrix `P` with entries in a ring `S` acting through `R`, multiplies the
Gram determinant by `det P ^ 2`. -/
theorem gramDet_sum_smul (B : BilinForm R M) (v : ι → M) (P : Matrix ι ι S) :
    B.gramDet (fun j ↦ ∑ i, P i j • v i) = algebraMap S R P.det ^ 2 * B.gramDet v := by
  set Q := P.map (algebraMap S R)
  have hgram : (Matrix.of fun i j ↦ B (∑ k, P k i • v k) (∑ l, P l j • v l)) =
      Qᵀ * (Matrix.of fun i j ↦ B (v i) (v j)) * Q := by
    ext i j
    simp only [← algebraMap_smul R (P _ _), of_apply, Matrix.mul_apply, transpose_apply, map_sum,
      map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, Q, map_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [gramDet_def, hgram, det_mul, det_mul, det_transpose, gramDet_def, RingHom.map_det,
    RingHom.mapMatrix_apply]
  ring

/-- **The change of basis formula.** Let `f : L → M` be an `S`-linear map, for instance the
inclusion of an `S`-submodule, and `b` an `S`-basis of `L`. The Gram determinant of the image of a
family `v` in `L` is the square of the determinant of the coordinates of `v` in `b` times the Gram
determinant of the image of `b`. -/
theorem gramDet_comp_eq_det_toMatrix_sq_mul {L : Type*} [AddCommGroup L] [Module S L]
    (B : BilinForm R M) (f : L →ₗ[S] M) (b : Basis ι S L) (v : ι → L) :
    B.gramDet (f ∘ v) = algebraMap S R (b.toMatrix v).det ^ 2 * B.gramDet (f ∘ b) := by
  rw [← gramDet_sum_smul]
  congr 1
  ext j
  simp only [Function.comp_apply, ← map_smul, ← map_sum, b.sum_toMatrix_smul_self]

end Tower

section Int

/-- **The Gram determinant of a lattice does not depend on the basis**: the images in `M` of any two
`ℤ`-bases of `L` have the same Gram determinant. -/
theorem gramDet_comp_eq_gramDet_comp {κ L : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup L]
    (B : BilinForm R M) (f : L →ₗ[ℤ] M) (b : Basis ι ℤ L) (b' : Basis κ ℤ L) :
    B.gramDet (f ∘ b) = B.gramDet (f ∘ b') := by
  rw [gramDet_def, gramDet_def]
  convert det_toMatrix₂Aux_eq_det_toMatrix₂Aux ((B.restrictScalars₁₂ ℤ ℤ).compl₁₂ f f) b' b using 2
  all_goals
    ext i j
    simp [toMatrix₂Aux_apply]

/-- **The Gram determinant of a sublattice.** If `L' ≤ L` are lattices with bases indexed by the
same finite type, the Gram determinant of the image in `M` of the basis of `L'` is `[L : L'] ^ 2`
times that of the basis of `L`. -/
theorem gramDet_comp_eq_relIndex_sq_mul {D : Type*} [AddCommGroup D] {L' L : Submodule ℤ D}
    (B : BilinForm R M) (f : L →ₗ[ℤ] M) (h : L' ≤ L) (b' : Basis ι ℤ L') (b : Basis ι ℤ L) :
    B.gramDet (f ∘ Submodule.inclusion h ∘ b') =
      (L'.toAddSubgroup.relIndex L.toAddSubgroup : R) ^ 2 * B.gramDet (f ∘ b) := by
  -- `L'` and `L` are the submodules `L'.toAddSubgroup.toIntSubmodule` and
  -- `L.toAddSubgroup.toIntSubmodule` up to definitional unfolding, so `b'` and `b` are bases of
  -- these. The family `fun i ↦ ⟨b' i, _⟩` in `AddSubgroup.relIndex_eq_natAbs_det` is
  -- `Submodule.inclusion h ∘ b'` by definition.
  have hidx : L'.toAddSubgroup.relIndex L.toAddSubgroup =
      (b.toMatrix (Submodule.inclusion h ∘ b')).det.natAbs :=
    (AddSubgroup.relIndex_eq_natAbs_det _ _ h b' b).trans <|
      congrArg Int.natAbs (b.det_apply (Submodule.inclusion h ∘ b'))
  rw [gramDet_comp_eq_det_toMatrix_sq_mul B f b, hidx, eq_intCast, ← Int.cast_natCast,
    ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]

end Int

end LinearMap.BilinForm
