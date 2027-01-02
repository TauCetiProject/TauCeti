/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Basis.ToMatrix
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence
import TauCeti.LinearAlgebra.FreeModule.Int

/-!
# Gram determinants of bilinear forms

The **Gram determinant** of a finite family `v` for a bilinear form `B` on an `R`-module `M` is
`det (B (vᵢ) (vⱼ))` (`LinearMap.BilinForm.gramDet`). The discriminants of algebras are Gram
determinants of trace forms: `Algebra.regularDiscr` for the trace of left multiplication,
`TauCeti.Algebra.semisimpleReducedTraceDiscr` for the reduced trace of a semisimple algebra and
`QuaternionAlgebra.discr` for the reduced trace of a quaternion algebra. The determinant of an
integral lattice (`TauCeti.IntegralLattice.determinant`) is the Gram determinant of a basis. This
file proves the change of family formula and its consequences for lattices once for all of them.

Replacing `v` by the combinations `∑ i, P i j • v i` multiplies the Gram determinant by `det P ^ 2`.
Here the entries of `P` may lie in a ring `S` acting through `R`, for instance a subring of a field
`R` over which a lattice is defined. Over `ℤ` a change of basis has determinant `±1`, so the Gram
determinant of a lattice does not depend on the basis, and passing to a sublattice multiplies it by
the square of the index.

## Main definitions

* `LinearMap.BilinForm.gramDet B v`: the determinant of the matrix `B (vᵢ) (vⱼ)`.

## Main results

* `LinearMap.BilinForm.gramDet_eq_det_toMatrix`: on a basis it is the determinant of the form.
* `Matrix.gramDet_toBilin'_col`: for the form of a matrix `G` and the columns of a matrix `Y` it is
  `det (Yᵀ G Y)`.
* `RingHom.map_gramDet`: ring homomorphisms commute with Gram determinants.
* `LinearMap.BilinForm.existsUnique_forall_apply_sum_smul_eq`: if the Gram determinant of `v` is a
  unit, a combination of the `vᵢ` is determined by its pairings with the `vⱼ`, which are arbitrary.
* `LinearMap.BilinForm.gramDet_sum_smul`: the change of family formula.
* `LinearMap.BilinForm.exists_gramDet_eq_sq_mul_of_mem_span`: the Gram determinant of a family in
  the span over a subring is a square in that subring times the Gram determinant of the generators.
* `LinearMap.BilinForm.gramDet_eq_zero_iff_of_span_eq`: whether the Gram determinant vanishes
  depends only on the span of the family.
* `LinearMap.BilinForm.gramDet_pair` and `LinearMap.BilinForm.gramDet_pair_smul_add_smul`: the Gram
  determinant of a pair, and its change under a change of the pair.
* `LinearMap.BilinForm.gramDet_smul_left`: scaling the form by `c` multiplies the Gram determinant
  of a family of `n` elements by `c ^ n`.
* `LinearMap.BilinForm.gramDet_smul`: scaling a family of `n` elements by `t` multiplies its Gram
  determinant by `t ^ (2 * n)`.
* `LinearMap.BilinForm.gramDet_comp_isometryEquiv`: isometries preserve Gram determinants.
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

/-- The Gram determinant of the columns of a matrix `Y` for the bilinear form of a matrix `G` is
`det (Yᵀ G Y)`. -/
theorem _root_.Matrix.gramDet_toBilin'_col {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix κ κ R) (Y : Matrix κ ι R) :
    (Matrix.toBilin' G).gramDet Y.col = (Yᵀ * G * Y).det := by
  rw [gramDet_def]
  congr 1
  ext i j
  simp only [of_apply, Matrix.toBilin'_apply', Matrix.mul_mul_apply, Matrix.col_def]

/-- Reindexing a family does not change its Gram determinant. -/
@[simp]
theorem gramDet_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (B : BilinForm R M) (v : ι → M)
    (e : κ ≃ ι) : B.gramDet (v ∘ e) = B.gramDet v := by
  rw [gramDet_def, gramDet_def, ← det_submatrix_equiv_self e]
  exact congrArg det (Matrix.ext fun i j ↦ by simp)

/-- **Ring homomorphisms commute with Gram determinants**: if the homomorphism `f` maps the pairings
`B (vᵢ) (vⱼ)` to the pairings `B' (wᵢ) (wⱼ)`, then it maps the Gram determinant of `v` to that of
`w`. -/
theorem _root_.RingHom.map_gramDet {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    (f : R →+* S) {B : BilinForm R M} {B' : BilinForm S N} {v : ι → M} {w : ι → N}
    (h : ∀ i j, f (B (v i) (v j)) = B' (w i) (w j)) : f (B.gramDet v) = B'.gramDet w := by
  rw [gramDet_def, gramDet_def, RingHom.map_det]
  exact congrArg det (Matrix.ext fun i j ↦ by simp [h])

/-- **Solving for prescribed pairings**: if the Gram determinant of `v` for `B` is a unit, then for
all scalars `a j` there is exactly one linear combination `x = ∑ i, c i • v i`, with unique
coefficients, such that `B x (v j) = a j` for every `j`. -/
theorem existsUnique_forall_apply_sum_smul_eq {B : BilinForm R M} {v : ι → M}
    (hv : IsUnit (B.gramDet v)) (a : ι → R) :
    ∃! c : ι → R, ∀ j, B (∑ i, c i • v i) (v j) = a j := by
  have hG : IsUnit (Matrix.of fun i j ↦ B (v i) (v j)) := by
    rwa [Matrix.isUnit_iff_isUnit_det, ← gramDet_def]
  have key (c : ι → R) : (∀ j, B (∑ i, c i • v i) (v j) = a j) ↔
      c ᵥ* Matrix.of (fun i j ↦ B (v i) (v j)) = a := by
    simp [funext_iff, Matrix.vecMul, dotProduct]
  simp only [key]
  obtain ⟨c, hc⟩ := vecMul_surjective_iff_isUnit.2 hG a
  exact ⟨c, hc, fun d hd ↦ vecMul_injective_of_isUnit hG (hd.trans hc.symm)⟩

/-- Scaling the form by `c` multiplies the Gram determinant of a family by `c ^ Fintype.card ι`. -/
theorem gramDet_smul_left (c : R) (B : BilinForm R M) (v : ι → M) :
    (c • B).gramDet v = c ^ Fintype.card ι * B.gramDet v := by
  rw [gramDet_def, gramDet_def, ← Matrix.det_smul]
  exact congrArg det (Matrix.ext fun i j ↦ by simp)

/-- Isometries of bilinear forms preserve Gram determinants. -/
@[simp]
theorem gramDet_comp_isometryEquiv {N : Type*} [AddCommGroup N] [Module R N] {B : BilinForm R M}
    {B' : BilinForm R N} (e : B.IsometryEquiv B') (v : ι → M) :
    B'.gramDet (e ∘ v) = B.gramDet v := by
  simp only [gramDet_def, Function.comp_apply, IsometryEquiv.map_app]

section Tower

variable {S : Type*} [CommRing S] [Algebra S R] [Module S M] [IsScalarTower S R M]

/-- **The change of family formula.** Replacing a family `v` by the combinations
`∑ i, P i j • v i`, for a matrix `P` with entries in a ring `S` acting through `R`, multiplies the
Gram determinant by `det P ^ 2`. -/
theorem gramDet_sum_smul (B : BilinForm R M) (v : ι → M) (P : Matrix ι ι S) :
    B.gramDet (fun j ↦ ∑ i, P i j • v i) = algebraMap S R P.det ^ 2 * B.gramDet v := by
  set Q := P.map (algebraMap S R)
  -- These are the matrices of the `S`-bilinear map underlying `B`, by definition.
  have hgram : (Matrix.of fun i j ↦ B (∑ k, P k i • v k) (∑ l, P l j • v l)) =
      Qᵀ * (Matrix.of fun i j ↦ B (v i) (v j)) * Q :=
    toMatrix₂Aux_sum_smul (B.restrictScalars₁₂ S S) v v P P
  rw [gramDet_def, hgram, det_mul, det_mul, det_transpose, gramDet_def, RingHom.map_det,
    RingHom.mapMatrix_apply]
  ring

/-- The Gram determinant of a family in the `S`-span of a family `v` is the square of an element of
`S` times that of `v`: the square of the determinant of a matrix over `S` expressing the family in
`v`. -/
theorem exists_gramDet_eq_sq_mul_of_mem_span (B : BilinForm R M) {v x : ι → M}
    (hx : ∀ i, x i ∈ Submodule.span S (Set.range v)) :
    ∃ c : S, B.gramDet x = algebraMap S R c ^ 2 * B.gramDet v := by
  choose p hp using fun i ↦ (Submodule.mem_span_range_iff_exists_fun S).1 (hx i)
  refine ⟨(Matrix.of fun i j ↦ p j i).det, ?_⟩
  rw [← gramDet_sum_smul]
  simp only [Matrix.of_apply, hp]

/-- Whether the Gram determinant of a family vanishes depends only on the span of the family. -/
theorem gramDet_eq_zero_iff_of_span_eq {B : BilinForm R M} {v w : ι → M}
    (h : Submodule.span S (Set.range v) = Submodule.span S (Set.range w)) :
    B.gramDet v = 0 ↔ B.gramDet w = 0 := by
  have key {v w : ι → M} (h : Submodule.span S (Set.range v) = Submodule.span S (Set.range w))
      (hw : B.gramDet w = 0) : B.gramDet v = 0 := by
    obtain ⟨c, hc⟩ := B.exists_gramDet_eq_sq_mul_of_mem_span (S := S) (v := w) (x := v)
      fun i ↦ h ▸ Submodule.subset_span (Set.mem_range_self i)
    rw [hc, hw, mul_zero]
  exact ⟨key h.symm, key h⟩

/-- Scaling a family by `t` multiplies its Gram determinant by `t ^ (2 * Fintype.card ι)`. -/
theorem gramDet_smul (B : BilinForm R M) (t : S) (v : ι → M) :
    B.gramDet (t • v) = algebraMap S R t ^ (2 * Fintype.card ι) * B.gramDet v := by
  have h : t • v = fun j ↦ ∑ i, (diagonal fun _ : ι ↦ t) i j • v i := by
    ext j
    simp [diagonal_apply, ite_smul]
  rw [h, gramDet_sum_smul, det_diagonal]
  simp [pow_mul']

/-- **The change of basis formula.** Let `f : L → M` be an `S`-linear map, for instance the
inclusion of an `S`-submodule, and `b` an `S`-basis of `L`. The Gram determinant of the image of a
family `v` in `L` is the square of the determinant of the coordinates of `v` in `b` times the Gram
determinant of the image of `b`. -/
theorem gramDet_comp_eq_det_toMatrix_sq_mul {L : Type*} [AddCommGroup L] [Module S L]
    (B : BilinForm R M) (f : L →ₗ[S] M) (b : Basis ι S L) (v : ι → L) :
    B.gramDet (f ∘ v) = algebraMap S R (b.toMatrix v).det ^ 2 * B.gramDet (f ∘ b) := by
  rw [← gramDet_sum_smul]
  simp only [Function.comp_apply, b.sum_toMatrix_smul_map, Function.comp_def]

end Tower

/-- The Gram determinant of a pair is `B(u, u) B(v, v) - B(u, v) B(v, u)`. -/
theorem gramDet_pair (B : BilinForm R M) (u v : M) :
    B.gramDet ![u, v] = B u u * B v v - B u v * B v u := by
  simp [gramDet_def, Matrix.det_fin_two]

/-- For a symmetric form the Gram determinant of a pair is `B(u, u) B(v, v) - B(u, v) ^ 2`. -/
theorem IsSymm.gramDet_pair {B : BilinForm R M} (hB : B.IsSymm) (u v : M) :
    B.gramDet ![u, v] = B u u * B v v - B u v ^ 2 := by
  rw [BilinForm.gramDet_pair, hB.eq v u, sq]

/-- Replacing `(u, v)` by `(a u + b v, c u + d v)` multiplies the Gram determinant by
`(a d - b c) ^ 2`. -/
theorem gramDet_pair_smul_add_smul (B : BilinForm R M) (a b c d : R) (u v : M) :
    B.gramDet ![a • u + b • v, c • u + d • v] = (a * d - b * c) ^ 2 * B.gramDet ![u, v] := by
  simp only [BilinForm.gramDet_pair, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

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
  rw [gramDet_comp_eq_det_toMatrix_sq_mul B f b,
    Submodule.relIndex_toAddSubgroup_eq_natAbs_det_toMatrix h b' b, eq_intCast, ← Int.cast_natCast,
    ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]

end Int

end LinearMap.BilinForm
