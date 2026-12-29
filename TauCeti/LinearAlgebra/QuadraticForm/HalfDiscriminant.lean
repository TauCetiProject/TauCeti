/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Matrix.Determinant.Half
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# The discriminant and half-discriminant of a quadratic form over a ring

Let `q` be a quadratic form on a free module `M` of finite rank `l` over a commutative ring `R`,
with basis `b`. Its *discriminant* `disc(q)` is the determinant of the Gram matrix of the polar
form `b_q`. When `l` is odd, this determinant is divisible by `2` as a universal polynomial in the
coefficients of `q`, and the *half-discriminant* `disc'(q)` is the quotient: in a basis
`q(x) = xᵀ A x` with `A` upper triangular, `b_q` has Gram matrix `A + Aᵀ`, and
`disc'(q) = Matrix.halfDet A`. It does not depend on the choice of `A` among the matrices with
`q(x) = xᵀ A x`, it is compatible with base change, and a change of basis multiplies it by the
square of a unit, like `disc(q)`.

The form is *nondegenerate* in the sense of Conrad's *Reductive group schemes* (Appendix C.1)
when `disc(q)` (`l` even) or `disc'(q)` (`l` odd) is a unit; in rank `0` every form is.
`QuadraticForm.normalizedDiscr` is `disc` in even rank and `disc'` in odd rank, and
`QuadraticForm.IsDiscrNondegenerate` asks for it to be a unit in some basis, equivalently
in every basis. No invertibility of `2` is assumed: `x²` over `𝔽₂` has `disc' = 1` and is
nondegenerate although its polar form is zero.

## Main definitions

* `QuadraticForm.polarDiscr q b`: the Gram determinant `disc(q)` of the polar form.
* `QuadraticForm.halfDiscr q b`: the half-discriminant `disc'(q)`.
* `QuadraticForm.normalizedDiscr q b`: `disc(q)` in even rank, `disc'(q)` in odd rank.
* `QuadraticForm.IsDiscrNondegenerate q`: `normalizedDiscr q b` is a unit.

## Main results

* `QuadraticForm.polarDiscr_fin_two`: in rank two, `disc(q) = 4 a c - b²`.
* `QuadraticForm.halfDiscr_eq_halfDet`: `disc'(q)` computed from any bilinear form `B`
  with `B(x, x) = q(x)`.
* `QuadraticForm.two_mul_halfDiscr`: `2 disc'(q) = disc(q)` in odd rank.
* `QuadraticForm.halfDiscr_basis_change`, `QuadraticForm.halfDiscr_reindex`:
  `disc'(q)` is well defined up to the square of a unit.
* `QuadraticForm.polarDiscr_comp`, `QuadraticForm.halfDiscr_comp`,
  `QuadraticForm.normalizedDiscr_comp`: pulling `q` back along a linear map `f` multiplies the
  discriminants by the square of the determinant of the matrix of `f`.
* `QuadraticForm.bijective_of_isUnit_normalizedDiscr_comp`: so a linear map between free modules
  of the same finite rank along which `q` pulls back to a nondegenerate form is bijective.
* `QuadraticForm.IsDiscrNondegenerate.isometryEquivOfCompEq`: such a map is an isometry from the
  nondegenerate form to `q`.
* `QuadraticForm.polarDiscr_prod`, `QuadraticForm.halfDiscr_prod`,
  `QuadraticForm.normalizedDiscr_prod`: the discriminants of an orthogonal sum `q ⊥ q'`, the last
  two for `q` of even rank.
* `QuadraticForm.isDiscrNondegenerate_prod_iff`: for `q` of even rank, `q ⊥ q'` is nondegenerate
  exactly when `q` and `q'` are.
* `QuadraticForm.polarDiscr_baseChange`, `QuadraticForm.halfDiscr_baseChange`,
  `QuadraticForm.IsDiscrNondegenerate.baseChange`: compatibility with base change.
* `QuadraticForm.isDiscrNondegenerate_iff`: nondegeneracy can be read in any basis;
  `QuadraticForm.isDiscrNondegenerate_iff_of_even` and
  `QuadraticForm.isDiscrNondegenerate_iff_of_odd` read it on `disc(q)` and `disc'(q)`.
* `QuadraticForm.IsDiscrNondegenerate.free`, `QuadraticForm.IsDiscrNondegenerate.finite`: a module
  carrying a nondegenerate form is free and finite.
* `QuadraticMap.Equivalent.isDiscrNondegenerate_iff`: nondegeneracy is invariant under isometry;
  `QuadraticForm.IsDiscrNondegenerate.basisRepr` is the case of the form in coordinates.
* `QuadraticForm.IsDiscrNondegenerate.det_sq_eq_one`: an isometry of a nondegenerate form has
  determinant squaring to one, with no assumption on `2`.
* `QuadraticForm.halfDiscr_smul_sq`, `QuadraticForm.isDiscrNondegenerate_smul_sq_iff`: `a x²` has
  `disc' = a`, so it is nondegenerate exactly when `a` is a unit.
* `QuadraticForm.halfDiscr_sq`, `QuadraticForm.isDiscrNondegenerate_sq`: `x²` has `disc' = 1`, so it
  is nondegenerate.
* `QuadraticForm.halfDiscr_proj_add_proj`: `z² + xy` has `disc' = -1`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C.1.
* M.-A. Knus, *Quadratic and Hermitian forms over rings*, Chapter IV, §3.
-/

public section

open Module Matrix

namespace QuadraticForm

open _root_.QuadraticMap (polarBilin)
open LinearMap (BilinForm)

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The discriminant `disc(q)` of a quadratic form in the basis `b`: the determinant of the Gram
matrix of its polar form `b_q(x, y) = q(x + y) - q(x) - q(y)`. -/
noncomputable def polarDiscr (q : QuadraticForm R M) (b : Basis ι R M) : R :=
  (BilinForm.toMatrix b (polarBilin q)).det

/-- `disc(q)` is the determinant of the Gram matrix of the polar form. -/
theorem polarDiscr_def (q : QuadraticForm R M) (b : Basis ι R M) :
    polarDiscr q b = (BilinForm.toMatrix b (polarBilin q)).det :=
  (rfl)

/-- In rank two, `disc(q) = 4 a c - b²` for `q = a x² + b x y + c y²`; it is the negative of the
classical discriminant `discrim a b c = b² - 4 a c`. -/
theorem polarDiscr_fin_two (q : QuadraticForm R M) (b : Basis (Fin 2) R M) :
    polarDiscr q b = -discrim (q (b 0)) (QuadraticMap.polar q (b 0) (b 1)) (q (b 1)) := by
  simp only [polarDiscr_def, det_fin_two, BilinForm.toMatrix_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self,
    QuadraticMap.polar_comm q (b 1) (b 0), discrim]
  ring

/-- The half-discriminant `disc'(q)` of a quadratic form in the basis `b`: `Matrix.halfDet A` for
the Gram matrix `A` of any bilinear form `B` with `B(x, x) = q(x)`
(`QuadraticForm.halfDiscr_eq_halfDet`). In odd rank `2 disc'(q) = disc(q)`; in even rank it is `0`
by convention. -/
noncomputable def halfDiscr (q : QuadraticForm R M) (b : Basis ι R M) : R :=
  haveI := Module.Free.of_basis b
  (BilinForm.toMatrix b (LinearMap.BilinMap.toQuadraticMap_surjective q).choose).halfDet

/-- The half-discriminant can be computed from any bilinear form `B` with `B(x, x) = q(x)`. -/
theorem halfDiscr_eq_halfDet {q : QuadraticForm R M} (b : Basis ι R M) {B : BilinForm R M}
    (hB : B.toQuadraticMap = q) : halfDiscr q b = (BilinForm.toMatrix b B).halfDet := by
  have := Module.Free.of_basis b
  have hB' := (LinearMap.BilinMap.toQuadraticMap_surjective (N := R) q).choose_spec
  obtain ⟨Z, hZ⟩ := BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt b
    (D := B - (LinearMap.BilinMap.toQuadraticMap_surjective q).choose)
    (LinearMap.BilinMap.toQuadraticMap_eq_zero.mp (by
      rw [LinearMap.BilinMap.toQuadraticMap_sub, hB, hB', sub_self]))
  rw [halfDiscr, ← halfDet_add_sub_transpose _ Z, ← hZ, ← map_add]
  congr 2
  abel

/-- In even rank, `disc'(q)` is `0` by convention. -/
theorem halfDiscr_of_not_odd (hι : ¬Odd (Fintype.card ι)) (q : QuadraticForm R M)
    (b : Basis ι R M) : halfDiscr q b = 0 := by
  rw [halfDiscr, halfDet_of_not_odd hι]

/-- The discriminant can be computed from any bilinear form `B` with `B(x, x) = q(x)`: if `A` is its
Gram matrix, then `disc(q) = det (A + Aᵀ)`. -/
theorem polarDiscr_eq_det_add_transpose {q : QuadraticForm R M} (b : Basis ι R M)
    {B : BilinForm R M} (hB : B.toQuadraticMap = q) :
    polarDiscr q b = (BilinForm.toMatrix b B + (BilinForm.toMatrix b B)ᵀ).det := by
  -- `BilinForm.toMatrix b` is by definition `LinearMap.toMatrix₂ b b`
  have hflip : (BilinForm.toMatrix b B)ᵀ = BilinForm.toMatrix b (LinearMap.flip B) :=
    (LinearMap.toMatrix₂_flip b b B).symm
  rw [polarDiscr, ← hB, LinearMap.BilinMap.polarBilin_toQuadraticMap, map_add, hflip]

/-- In odd rank, `2 disc'(q) = disc(q)`. -/
theorem two_mul_halfDiscr (hι : Odd (Fintype.card ι)) (q : QuadraticForm R M)
    (b : Basis ι R M) : 2 * halfDiscr q b = polarDiscr q b := by
  have := Module.Free.of_basis b
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (N := R) q
  rw [halfDiscr_eq_halfDet b hB, two_mul_halfDet hι, polarDiscr_eq_det_add_transpose b hB]

/-- The discriminant of an orthogonal sum is the product of the discriminants. -/
@[simp]
theorem polarDiscr_prod {N : Type*} [AddCommGroup N] [Module R N] (q : QuadraticForm R M)
    (q' : QuadraticForm R N) (b : Basis ι R M) (b' : Basis κ R N) :
    polarDiscr (q.prod q') (b.prod b') = polarDiscr q b * polarDiscr q' b' := by
  have h : polarBilin (q.prod q') = BilinForm.prod (polarBilin q) (polarBilin q') :=
    LinearMap.ext₂ fun x y ↦ by simp
  rw [polarDiscr, h, LinearMap.BilinForm.toMatrix_prod, det_fromBlocks_zero₂₁, polarDiscr,
    polarDiscr]

/-- **The half-discriminant of an orthogonal sum** `q ⊥ q'`, for `q` of even rank, is
`disc(q) disc'(q')`. -/
theorem halfDiscr_prod (hι : Even (Fintype.card ι)) {N : Type*} [AddCommGroup N] [Module R N]
    (q : QuadraticForm R M) (q' : QuadraticForm R N) (b : Basis ι R M) (b' : Basis κ R N) :
    halfDiscr (q.prod q') (b.prod b') = polarDiscr q b * halfDiscr q' b' := by
  have := Module.Free.of_basis b
  have := Module.Free.of_basis b'
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (N := R) q
  obtain ⟨B', hB'⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (N := R) q'
  rw [halfDiscr_eq_halfDet _ (B := BilinForm.prod B B')
      (by rw [LinearMap.BilinForm.toQuadraticMap_prod, hB, hB']),
    LinearMap.BilinForm.toMatrix_prod, halfDet_fromBlocks_zero₁₂_zero₂₁ hι,
    polarDiscr_eq_det_add_transpose b hB, halfDiscr_eq_halfDet b' hB']

/-- Pulling `q` back along a linear map `f` multiplies `disc(q)` by the square of the determinant
of the matrix of `f`. For `f = id` this is `QuadraticForm.polarDiscr_basis_change`. -/
theorem polarDiscr_comp {N : Type*} [AddCommGroup N] [Module R N] (q : QuadraticForm R M)
    (b : Basis ι R N) (b' : Basis ι R M) (f : N →ₗ[R] M) :
    polarDiscr (q.comp f) b = (LinearMap.toMatrix b b' f).det ^ 2 * polarDiscr q b' := by
  have h : BilinForm.toMatrix b ((polarBilin q).compl₁₂ f f) =
      (LinearMap.toMatrix b b' f)ᵀ * BilinForm.toMatrix b' (polarBilin q) *
        LinearMap.toMatrix b b' f :=
    LinearMap.BilinForm.toMatrix_comp b' b (polarBilin q) f f
  rw [polarDiscr, polarDiscr, QuadraticMap.polarBilin_comp, h, det_mul, det_mul, det_transpose]
  ring

/-- Pulling `q` back along a linear map `f` multiplies `disc'(q)` by the square of the
determinant of the matrix of `f`. For `f = id` this is `QuadraticForm.halfDiscr_basis_change`. -/
theorem halfDiscr_comp {N : Type*} [AddCommGroup N] [Module R N] (q : QuadraticForm R M)
    (b : Basis ι R N) (b' : Basis ι R M) (f : N →ₗ[R] M) :
    halfDiscr (q.comp f) b = (LinearMap.toMatrix b b' f).det ^ 2 * halfDiscr q b' := by
  have := Module.Free.of_basis b'
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (N := R) q
  have hBf : LinearMap.BilinMap.toQuadraticMap (B.compl₁₂ f f) = q.comp f := by
    rw [LinearMap.BilinMap.toQuadraticMap_comp_same, hB]
  have h : BilinForm.toMatrix b (B.compl₁₂ f f) =
      (LinearMap.toMatrix b b' f)ᵀ * BilinForm.toMatrix b' B * LinearMap.toMatrix b b' f :=
    LinearMap.BilinForm.toMatrix_comp b' b B f f
  rw [halfDiscr_eq_halfDet b hBf, halfDiscr_eq_halfDet b' hB, h, halfDet_transpose_mul_mul]

/-- Changing the basis multiplies `disc(q)` by the square of the determinant of the change of
basis. -/
theorem polarDiscr_basis_change (q : QuadraticForm R M) (b b' : Basis ι R M) :
    polarDiscr q b' = b.det b' ^ 2 * polarDiscr q b := by
  rw [Basis.det_apply, ← LinearMap.toMatrix_id_eq_basis_toMatrix, ← polarDiscr_comp,
    QuadraticMap.comp_id]

/-- Changing the basis multiplies `disc'(q)` by the square of the determinant of the change of
basis; so `disc'(q)` is well defined up to the square of a unit. -/
theorem halfDiscr_basis_change (q : QuadraticForm R M) (b b' : Basis ι R M) :
    halfDiscr q b' = b.det b' ^ 2 * halfDiscr q b := by
  rw [Basis.det_apply, ← LinearMap.toMatrix_id_eq_basis_toMatrix, ← halfDiscr_comp,
    QuadraticMap.comp_id]

/-- Reindexing the basis does not change `disc(q)`. -/
@[simp]
theorem polarDiscr_reindex (q : QuadraticForm R M) (b : Basis ι R M) (e : ι ≃ κ) :
    polarDiscr q (b.reindex e) = polarDiscr q b := by
  rw [polarDiscr, polarDiscr, LinearMap.BilinForm.det_toMatrix_reindex]

/-- Reindexing the basis does not change `disc'(q)`. -/
@[simp]
theorem halfDiscr_reindex (q : QuadraticForm R M) (b : Basis ι R M) (e : ι ≃ κ) :
    halfDiscr q (b.reindex e) = halfDiscr q b := by
  have := Module.Free.of_basis b
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective (N := R) q
  rw [halfDiscr_eq_halfDet _ hB, halfDiscr_eq_halfDet _ hB,
    LinearMap.BilinForm.toMatrix_reindex, reindex_apply, halfDet_submatrix_equiv_self]

/-- The discriminant is compatible with base change: for a bilinear form `B` with
`B(x, x) = q(x)`, the form `x ↦ B_A(x, x)` on `A ⊗ M`, which has the same coefficients as `q`, has
discriminant the image of `disc(q)`. -/
theorem polarDiscr_baseChange (A : Type*) [CommRing A] [Algebra R A] {q : QuadraticForm R M}
    (b : Basis ι R M) {B : BilinForm R M} (hB : B.toQuadraticMap = q) :
    polarDiscr (B.baseChange A).toQuadraticMap (b.baseChange A) =
      algebraMap R A (polarDiscr q b) := by
  -- `polarBilin_toQuadraticMap` produces `LinearMap.flip`, not the `LinearMap.BilinForm.flip`
  -- of `LinearMap.BilinForm.baseChange_flip`, so this form is proved extensionally.
  have hflip : LinearMap.flip (B.baseChange A) = BilinForm.baseChange A (LinearMap.flip B) := by
    ext x y
    simp
  rw [polarDiscr, polarDiscr, ← hB, LinearMap.BilinMap.polarBilin_toQuadraticMap,
    LinearMap.BilinMap.polarBilin_toQuadraticMap, map_add, map_add, hflip,
    LinearMap.BilinForm.toMatrix_baseChange, LinearMap.BilinForm.toMatrix_baseChange,
    ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_add, RingHom.map_det]

/-- The half-discriminant is compatible with base change: for a bilinear form `B` with
`B(x, x) = q(x)`, the form `x ↦ B_A(x, x)` on `A ⊗ M`, which has the same coefficients as `q`, has
half-discriminant the image of `disc'(q)`. -/
theorem halfDiscr_baseChange (A : Type*) [CommRing A] [Algebra R A] {q : QuadraticForm R M}
    (b : Basis ι R M) {B : BilinForm R M} (hB : B.toQuadraticMap = q) :
    halfDiscr (B.baseChange A).toQuadraticMap (b.baseChange A) =
      algebraMap R A (halfDiscr q b) := by
  rw [halfDiscr_eq_halfDet _ rfl, halfDiscr_eq_halfDet _ hB, map_halfDet,
    LinearMap.BilinForm.toMatrix_baseChange]

/-- The discriminant that decides nondegeneracy: `disc(q)` in even rank and `disc'(q)` in odd
rank. -/
noncomputable def normalizedDiscr (q : QuadraticForm R M) (b : Basis ι R M) : R :=
  if Even (Fintype.card ι) then polarDiscr q b else halfDiscr q b

/-- In even rank, `normalizedDiscr` is `disc(q)`. -/
theorem normalizedDiscr_of_even (hι : Even (Fintype.card ι)) (q : QuadraticForm R M)
    (b : Basis ι R M) : normalizedDiscr q b = polarDiscr q b := by
  simp [normalizedDiscr, hι]

/-- In odd rank, `normalizedDiscr` is `disc'(q)`. -/
theorem normalizedDiscr_of_odd (hι : Odd (Fintype.card ι)) (q : QuadraticForm R M)
    (b : Basis ι R M) : normalizedDiscr q b = halfDiscr q b := by
  simp [normalizedDiscr, Nat.not_even_iff_odd.mpr hι]

/-- The normalized discriminant of an orthogonal sum `q ⊥ q'`, for `q` of even rank, is the product
of the normalized discriminants. -/
theorem normalizedDiscr_prod (hι : Even (Fintype.card ι)) {N : Type*} [AddCommGroup N] [Module R N]
    (q : QuadraticForm R M) (q' : QuadraticForm R N) (b : Basis ι R M) (b' : Basis κ R N) :
    normalizedDiscr (q.prod q') (b.prod b') = normalizedDiscr q b * normalizedDiscr q' b' := by
  rw [normalizedDiscr_of_even hι]
  rcases Nat.even_or_odd (Fintype.card κ) with hκ | hκ
  · rw [normalizedDiscr_of_even hκ, normalizedDiscr_of_even (by simpa using hι.add hκ),
      polarDiscr_prod]
  · rw [normalizedDiscr_of_odd hκ, normalizedDiscr_of_odd (by simpa using hι.add_odd hκ),
      halfDiscr_prod hι]

/-- Pulling `q` back along a linear map `f` multiplies `normalizedDiscr` by the square of the
determinant of the matrix of `f`. -/
theorem normalizedDiscr_comp {N : Type*} [AddCommGroup N] [Module R N] (q : QuadraticForm R M)
    (b : Basis ι R N) (b' : Basis ι R M) (f : N →ₗ[R] M) :
    normalizedDiscr (q.comp f) b =
      (LinearMap.toMatrix b b' f).det ^ 2 * normalizedDiscr q b' := by
  rcases Nat.even_or_odd (Fintype.card ι) with hι | hι
  · rw [normalizedDiscr_of_even hι, normalizedDiscr_of_even hι, polarDiscr_comp q b b']
  · rw [normalizedDiscr_of_odd hι, normalizedDiscr_of_odd hι, halfDiscr_comp q b b']

/-- **A linear map pulling `q` back to a nondegenerate form is bijective.** If `N` and `M` have
bases indexed by the same finite type and the normalized discriminant of `q ∘ f` is a unit, then
`f : N → M` is bijective. Nothing is assumed of `2`. -/
theorem bijective_of_isUnit_normalizedDiscr_comp {N : Type*} [AddCommGroup N] [Module R N]
    (q : QuadraticForm R M) (b : Basis ι R N) (b' : Basis ι R M) (f : N →ₗ[R] M)
    (h : IsUnit (normalizedDiscr (q.comp f) b)) : Function.Bijective f := by
  rw [normalizedDiscr_comp q b b' f] at h
  exact (LinearMap.isUnit_det_toMatrix_iff_bijective b b' f).mp
    ((isUnit_pow_iff two_ne_zero).mp (isUnit_of_mul_isUnit_left h))

/-- Changing the basis multiplies `normalizedDiscr` by the square of a unit. -/
theorem normalizedDiscr_basis_change (q : QuadraticForm R M) (b b' : Basis ι R M) :
    normalizedDiscr q b' = b.det b' ^ 2 * normalizedDiscr q b := by
  rw [Basis.det_apply, ← LinearMap.toMatrix_id_eq_basis_toMatrix, ← normalizedDiscr_comp,
    QuadraticMap.comp_id]

/-- Reindexing the basis does not change `normalizedDiscr`. -/
@[simp]
theorem normalizedDiscr_reindex (q : QuadraticForm R M) (b : Basis ι R M) (e : ι ≃ κ) :
    normalizedDiscr q (b.reindex e) = normalizedDiscr q b := by
  rw [normalizedDiscr, normalizedDiscr, polarDiscr_reindex, halfDiscr_reindex,
    Fintype.card_congr e]

/-- `normalizedDiscr` is compatible with base change, in the form of
`QuadraticForm.polarDiscr_baseChange` and `QuadraticForm.halfDiscr_baseChange`. -/
theorem normalizedDiscr_baseChange (A : Type*) [CommRing A] [Algebra R A]
    {q : QuadraticForm R M} (b : Basis ι R M) {B : BilinForm R M} (hB : B.toQuadraticMap = q) :
    normalizedDiscr (B.baseChange A).toQuadraticMap (b.baseChange A) =
      algebraMap R A (normalizedDiscr q b) := by
  rcases Nat.even_or_odd (Fintype.card ι) with hι | hι
  · rw [normalizedDiscr_of_even hι, normalizedDiscr_of_even hι, polarDiscr_baseChange A b hB]
  · rw [normalizedDiscr_of_odd hι, normalizedDiscr_of_odd hι, halfDiscr_baseChange A b hB]

/-- A quadratic form on a free module of finite rank is *nondegenerate* (Conrad, *Reductive group
schemes*, Appendix C.1) if in some basis its discriminant (even rank) or half-discriminant (odd
rank) is a unit; then this holds in every basis (`QuadraticForm.isDiscrNondegenerate_iff`). In
rank `0` every form is nondegenerate. -/
def IsDiscrNondegenerate (q : QuadraticForm R M) : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) R M), IsUnit (normalizedDiscr q b)

/-- A module carrying a nondegenerate quadratic form is free, as nondegeneracy is read in a
basis. -/
theorem IsDiscrNondegenerate.free {q : QuadraticForm R M} (hq : IsDiscrNondegenerate q) :
    Module.Free R M :=
  let ⟨_, b, _⟩ := hq
  .of_basis b

/-- A module carrying a nondegenerate quadratic form is finite, as nondegeneracy is read in a
finite basis. -/
theorem IsDiscrNondegenerate.finite {q : QuadraticForm R M} (hq : IsDiscrNondegenerate q) :
    Module.Finite R M :=
  let ⟨_, b, _⟩ := hq
  .of_basis b

/-- Nondegeneracy can be read in any basis. -/
theorem isDiscrNondegenerate_iff {q : QuadraticForm R M} (b : Basis ι R M) :
    IsDiscrNondegenerate q ↔ IsUnit (normalizedDiscr q b) := by
  refine ⟨fun ⟨n, b', h⟩ => ?_, fun h => ⟨_, b.reindex (Fintype.equivFin ι), by
    rwa [normalizedDiscr_reindex]⟩⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact isUnit_of_subsingleton _
  · rw [← normalizedDiscr_reindex q b' (b'.indexEquiv b),
      normalizedDiscr_basis_change q b] at h
    exact isUnit_of_mul_isUnit_right h

/-- In even rank, nondegeneracy says that `disc(q)` is a unit, in any basis. -/
theorem isDiscrNondegenerate_iff_of_even {q : QuadraticForm R M} (b : Basis ι R M)
    (hι : Even (Fintype.card ι)) : IsDiscrNondegenerate q ↔ IsUnit (polarDiscr q b) := by
  rw [isDiscrNondegenerate_iff b, normalizedDiscr_of_even hι]

/-- In odd rank, nondegeneracy says that `disc'(q)` is a unit, in any basis. -/
theorem isDiscrNondegenerate_iff_of_odd {q : QuadraticForm R M} (b : Basis ι R M)
    (hι : Odd (Fintype.card ι)) : IsDiscrNondegenerate q ↔ IsUnit (halfDiscr q b) := by
  rw [isDiscrNondegenerate_iff b, normalizedDiscr_of_odd hι]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- **Nondegeneracy of an orthogonal sum**: for `q` of even rank, `q ⊥ q'` is nondegenerate exactly
when `q` and `q'` are. -/
theorem isDiscrNondegenerate_prod_iff [Finite κ] (hι : Even (Fintype.card ι)) {N : Type*}
    [AddCommGroup N] [Module R N] {q : QuadraticForm R M} {q' : QuadraticForm R N} (b : Basis ι R M)
    (b' : Basis κ R N) :
    IsDiscrNondegenerate (q.prod q') ↔ IsDiscrNondegenerate q ∧ IsDiscrNondegenerate q' := by
  classical
  have := Fintype.ofFinite κ
  rw [isDiscrNondegenerate_iff (b.prod b'), normalizedDiscr_prod hι, IsUnit.mul_iff,
    ← isDiscrNondegenerate_iff, ← isDiscrNondegenerate_iff]

/-- Nondegeneracy is transported along an isometry. -/
theorem IsDiscrNondegenerate.of_equivalent {N : Type*} [AddCommGroup N] [Module R N]
    {q : QuadraticForm R M} {q' : QuadraticForm R N} (hq : IsDiscrNondegenerate q)
    (h : q.Equivalent q') : IsDiscrNondegenerate q' := by
  obtain ⟨n, b, hb⟩ := hq
  obtain ⟨e⟩ := h
  refine ⟨n, b.map e.toLinearEquiv, ?_⟩
  have hc : q'.comp (e.toLinearEquiv : M →ₗ[R] N) = q := QuadraticMap.ext e.map_app
  have hm : LinearMap.toMatrix b (b.map e.toLinearEquiv) (e.toLinearEquiv : M →ₗ[R] N) = 1 := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply]
  rwa [← hc, normalizedDiscr_comp q' b (b.map e.toLinearEquiv), hm, det_one, one_pow,
    one_mul] at hb

omit [Fintype ι] [DecidableEq ι] in
/-- A nondegenerate form stays nondegenerate when written in the coordinates of a basis. -/
theorem IsDiscrNondegenerate.basisRepr [Finite ι] {q : QuadraticForm R M}
    (hq : IsDiscrNondegenerate q) (b : Basis ι R M) :
    IsDiscrNondegenerate (QuadraticMap.basisRepr q b) :=
  hq.of_equivalent ⟨q.isometryEquivBasisRepr b⟩

/-- **A linear map carrying a nondegenerate form to a form of the same rank is bijective**: if
`q (f x) = q' x` for every `x`, where `q'` is nondegenerate and `q` lives on a free module of the
same finite rank, then `f` is bijective. Nothing is assumed of `2`. -/
theorem IsDiscrNondegenerate.bijective_of_comp_eq {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Free R M] [Module.Finite R M] {q : QuadraticForm R M} {q' : QuadraticForm R N}
    (hq' : IsDiscrNondegenerate q') (hn : finrank R M = finrank R N) {f : N →ₗ[R] M}
    (hf : q.comp f = q') : Function.Bijective f := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R M
    have := Module.subsingleton R N
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have := hq'.free
  have := hq'.finite
  let b := finBasis R N
  refine bijective_of_isUnit_normalizedDiscr_comp q b (finBasisOfFinrankEq R M hn) f ?_
  rw [hf]
  exact (isDiscrNondegenerate_iff b).mp hq'

/-- **A linear map carrying a nondegenerate form to a form of the same rank is an isometry**, by
`QuadraticForm.IsDiscrNondegenerate.bijective_of_comp_eq`. -/
noncomputable def IsDiscrNondegenerate.isometryEquivOfCompEq {N : Type*} [AddCommGroup N]
    [Module R N] [Module.Free R M] [Module.Finite R M] {q : QuadraticForm R M}
    {q' : QuadraticForm R N} (hq' : IsDiscrNondegenerate q') (hn : finrank R M = finrank R N)
    (f : N →ₗ[R] M) (hf : q.comp f = q') : q'.IsometryEquiv q where
  toLinearEquiv := LinearEquiv.ofBijective f (hq'.bijective_of_comp_eq hn hf)
  map_app' x := by
    rw [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.ofBijective_apply, ← hf,
      QuadraticMap.comp_apply]

/-- The underlying map of the isometry given by `f` is `f`. -/
@[simp]
theorem IsDiscrNondegenerate.isometryEquivOfCompEq_apply {N : Type*} [AddCommGroup N]
    [Module R N] [Module.Free R M] [Module.Finite R M] {q : QuadraticForm R M}
    {q' : QuadraticForm R N} (hq' : IsDiscrNondegenerate q') (hn : finrank R M = finrank R N)
    (f : N →ₗ[R] M) (hf : q.comp f = q') (x : N) :
    hq'.isometryEquivOfCompEq hn f hf x = f x :=
  (rfl)

/-- Isometric forms are nondegenerate together. -/
theorem _root_.QuadraticMap.Equivalent.isDiscrNondegenerate_iff {N : Type*} [AddCommGroup N]
    [Module R N] {q : QuadraticForm R M} {q' : QuadraticForm R N} (h : q.Equivalent q') :
    IsDiscrNondegenerate q ↔ IsDiscrNondegenerate q' :=
  ⟨fun hq ↦ hq.of_equivalent h, fun hq ↦ hq.of_equivalent h.symm⟩

/-- Nondegeneracy is preserved by base change: if `q` is nondegenerate and `B` is a bilinear form
with `B(x, x) = q(x)`, the form `x ↦ B_A(x, x)` on `A ⊗ M` is nondegenerate. -/
theorem IsDiscrNondegenerate.baseChange (A : Type*) [CommRing A] [Algebra R A]
    {q : QuadraticForm R M} (h : IsDiscrNondegenerate q) {B : BilinForm R M}
    (hB : B.toQuadraticMap = q) : IsDiscrNondegenerate (B.baseChange A).toQuadraticMap := by
  obtain ⟨n, b, hb⟩ := h
  exact ⟨n, b.baseChange A, by
    rw [normalizedDiscr_baseChange A b hB]
    exact hb.map _⟩

/-- **The determinant of an isometry of a nondegenerate quadratic form squares to one**: if
`q (f x) = q x` for every `x`, then `det f ^ 2 = 1`. Nothing is assumed of `2`; in odd rank over a
ring of characteristic two the polar form of `q` is degenerate and the half-discriminant is what
forces the conclusion. -/
theorem IsDiscrNondegenerate.det_sq_eq_one {q : QuadraticForm R M} (hq : IsDiscrNondegenerate q)
    {f : M →ₗ[R] M} (hf : q.comp f = q) : LinearMap.det f ^ 2 = 1 := by
  obtain ⟨n, b, hb⟩ := hq
  refine hb.mul_eq_right.mp ?_
  rw [← LinearMap.det_toMatrix b, ← normalizedDiscr_comp, hf]

/-- The form `a x²` on `R` has half-discriminant `a`. -/
@[simp]
theorem halfDiscr_smul_sq (a : R) :
    halfDiscr (a • QuadraticMap.sq : QuadraticForm R R) (Basis.singleton Unit R) = a := by
  rw [halfDiscr_eq_halfDet _ (B := a • LinearMap.mul R R) (by ext; simp), halfDet_unique]
  simp [LinearMap.BilinForm.toMatrix_apply]

/-- The form `a x²` on `R` is nondegenerate exactly when `a` is a unit. -/
@[simp]
theorem isDiscrNondegenerate_smul_sq_iff {a : R} :
    IsDiscrNondegenerate (a • QuadraticMap.sq : QuadraticForm R R) ↔ IsUnit a := by
  rw [isDiscrNondegenerate_iff_of_odd (Basis.singleton Unit R) (by simp), halfDiscr_smul_sq]

/-- The form `x²` on `R` has half-discriminant `1`. -/
@[simp]
theorem halfDiscr_sq :
    halfDiscr (QuadraticMap.sq : QuadraticForm R R) (Basis.singleton Unit R) = 1 := by
  simpa using halfDiscr_smul_sq (1 : R)

/-- The form `x²` on `R` is nondegenerate, with no assumption on `2`. -/
@[simp]
theorem isDiscrNondegenerate_sq : IsDiscrNondegenerate (QuadraticMap.sq : QuadraticForm R R) := by
  simpa using isDiscrNondegenerate_smul_sq_iff.mpr (isUnit_one (M := R))

/-- The form `z² + xy` on `R³` has half-discriminant `-1`. -/
theorem halfDiscr_proj_add_proj :
    halfDiscr (QuadraticMap.proj 2 2 + QuadraticMap.proj 0 1 : QuadraticForm R (Fin 3 → R))
      (Pi.basisFun R (Fin 3)) = -1 := by
  rw [halfDiscr_eq_halfDet _ (B := (LinearMap.mul R R).compl₁₂ (LinearMap.proj 2)
      (LinearMap.proj 2) + (LinearMap.mul R R).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))
      (by ext; simp), halfDet_fin_three]
  simp [LinearMap.BilinForm.toMatrix_apply]

end QuadraticForm
