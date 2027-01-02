/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Invertible matrices of linear automorphisms in a basis

Mathlib identifies `GL ι k` with the general linear group `LinearMap.GeneralLinearGroup k V` of a
module with a finite basis (`Matrix.GeneralLinearGroup.toLin'`), and that group with the linear
automorphisms `V ≃ₗ[k] V` (`LinearMap.GeneralLinearGroup.generalLinearEquiv`).  This file records
the composite, which sends a linear automorphism to its invertible matrix in the chosen basis.
It also describes bases of `ι → k` as translates of the standard basis by invertible matrices.

## Main definitions

* `Module.Basis.toGL`: the group isomorphism `(V ≃ₗ[k] V) ≃* GL ι k` given by a basis.
* `LinearEquiv.toMatrixGL`: the invertible matrix of a linear equivalence `V ≃ₗ[k] V'` in bases of
  the two modules.
* `LinearEquiv.toMatrixGLEquiv`: the bijection `(V ≃ₗ[k] V') ≃ GL ι k` given by these matrices.

## Main statements

* `LinearEquiv.toMatrixGL_trans`: the matrix of a composite is the product of the matrices.
* `LinearMap.coe_unitsMap_toMatrixAlgEquiv`: the invertible matrix of an invertible endomorphism.
* `Matrix.GeneralLinearGroup.coe_smul_basisFun`: the translate of the standard basis by an
  invertible matrix consists of the columns of the matrix, and
  `Matrix.GeneralLinearGroup.det_of_smul_basisFun` computes its determinant.
* `Matrix.GeneralLinearGroup.smul_basisFun_repr_mulVec` computes coordinates of a matrix action.
* `Matrix.GeneralLinearGroup.smul_basisFun_repr_smul_basisFun` computes changes of basis.
* `Matrix.GeneralLinearGroup.smul_basisFun_surjective`: each basis of `ι → k` is the translate
  of the standard basis by an invertible matrix.
* `Module.Basis.toLin'_toGL`: reading the matrix back through `toLin'` recovers the automorphism.
* `Module.Basis.toLin'_symm_ofLinearEquiv`: the matrix of `f` through `toLin'` is `b.toGL f`.
* `Module.Basis.coe_toGL`: the matrix of `f` is `LinearMap.toMatrix b b f`, so its `(i, j)` entry
  is the `i`-th coordinate of `f (b j)`.
* `Module.Basis.det_toGL` and `Module.Basis.toGL_smul_repr`: the matrix preserves the
  determinant and acts in basis coordinates, using `LinearMap.det_toMatrix` and
  `LinearMap.toMatrix_mulVec_repr`.
* `Module.Basis.natCard_generalLinearGroup_trace_eq`: the linear automorphisms with a given trace
  are as many as the invertible matrices with that trace.
* `Module.Basis.val_toGL_basisFun_mulVec`: in the standard basis of `ι → k`, the matrix of `e`
  sends the column vector `x` to `e x`.
* `Module.Basis.toGL_map`: mapping the basis by a linear automorphism conjugates the matrix,
  using `LinearMap.toMatrix_map_left` and `LinearMap.toMatrix_map_right`.
* `Module.Basis.toLin'_map`: reading a matrix in the basis `b.map e` transports along `e` the
  automorphism it gives in `b`.
* `Module.Basis.toGL_eq_conj_toGL_equiv` and `Module.Basis.conj_toGL_equiv_apply`: a change of basis
  conjugates the matrix.
* `Module.Basis.toGL_smulOfUnit`: multiplication by a unit has the scalar matrix of that unit.
* `Module.Basis.finTwoProd_toGL_symm_apply`: in the standard basis of `R × R`, an invertible
  `2 × 2` matrix acts by multiplication of column vectors.
* `Module.Basis.exists_toMatrix_eq`: every invertible matrix is the change of basis from a given
  basis to another one.
* `Module.Basis.fin_two_basis_generators`: an invertible two-by-two change of basis has
  nonzero first generator and generates the whole module.
-/

public section

open scoped MatrixGroups

namespace Matrix

/-- An invertible matrix acts on coordinate vectors as the identity exactly when it is `1`. -/
theorem toLin'_coe_eq_one_iff {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    {g : GL n R} : toLin' (g : Matrix n n R) = 1 ↔ g = 1 :=
  ⟨fun h ↦ Units.ext (toLin'.injective (h.trans mulVecLin_one.symm)),
    fun h ↦ by subst h; simp; rfl⟩

end Matrix

namespace Module.Basis

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]

/-- The invertible matrix of a linear automorphism in the basis `b`, as a group isomorphism
between the linear automorphisms of `V` and `GL ι k`. -/
noncomputable def toGL (b : Module.Basis ι k V) : (V ≃ₗ[k] V) ≃* GL ι k :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm.trans
    (Matrix.GeneralLinearGroup.toLin' b).symm

/-- Viewing `f` in `LinearMap.GeneralLinearGroup k V` and reading off its matrix through
`Matrix.GeneralLinearGroup.toLin' b` gives `b.toGL f`. -/
@[simp]
theorem toLin'_symm_ofLinearEquiv (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) :
    (Matrix.GeneralLinearGroup.toLin' b).symm (LinearMap.GeneralLinearGroup.ofLinearEquiv f) =
      b.toGL f :=
  -- `toGL` is this composite by definition; the parentheses opt out of the exported-theorem
  -- exposure check, so that `toGL` stays sealed.
  (rfl)

/-- The matrix of `f` in the basis `b` acts through `Matrix.GeneralLinearGroup.toLin' b` as `f`
itself. -/
@[simp]
theorem toLin'_toGL (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) :
    Matrix.GeneralLinearGroup.toLin' b (b.toGL f) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm f := by
  simp [toGL]

/-- The invertible matrix of `f` in the basis `b` is its matrix `LinearMap.toMatrix b b f`: the
`(i, j)` entry is the `i`-th coordinate of `f (b j)`. -/
@[simp]
theorem coe_toGL (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) :
    (b.toGL f : Matrix ι ι k) = LinearMap.toMatrix b b f := by
  -- Both matrices are determined by the linear maps they define in the basis `b`.
  apply (Matrix.toLin b b).injective
  ext v
  have hf : ((LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm f).toLinearEquiv = f :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).apply_symm_apply f
  have h := Matrix.GeneralLinearGroup.toLin'_apply b (b.toGL f) v
  rw [toLin'_toGL, hf] at h
  simpa [Matrix.toLin_apply, Fintype.linearCombination_apply] using h.symm

/-- An invertible matrix acts through `Matrix.GeneralLinearGroup.toLin' b` as the linear map
`Matrix.toLin b b` of its underlying matrix. -/
@[simp]
theorem coe_toLin' (b : Module.Basis ι k V) (M : GL ι k) :
    (Matrix.GeneralLinearGroup.toLin' b M : V →ₗ[k] V) = Matrix.toLin b b M := by
  obtain ⟨f, rfl⟩ := b.toGL.surjective M
  rw [toLin'_toGL, coe_toGL, Matrix.toLin_toMatrix,
    ← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap, MulEquiv.apply_symm_apply]

/-- In any basis, the invertible scalar matrix `a` acts through
`Matrix.GeneralLinearGroup.toLin' b` as multiplication by `a`. -/
theorem coe_toLin'_scalar (b : Module.Basis ι k V) (a : kˣ) :
    (Matrix.GeneralLinearGroup.toLin' b (Matrix.GeneralLinearGroup.scalar ι a) : V →ₗ[k] V) =
      (a : k) • LinearMap.id := by
  rw [b.coe_toLin', Matrix.GeneralLinearGroup.coe_scalar, Matrix.toLin_scalar]

/-- The determinant of the invertible matrix of an automorphism in a finite basis is the
determinant of the automorphism. -/
@[simp]
theorem det_toGL (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) : (b.toGL f).det = f.det := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_toGL, LinearMap.det_toMatrix,
    LinearEquiv.coe_det]

/-- The linear automorphisms with a given trace of a module with a finite basis are as many as the
invertible matrices with that trace. -/
theorem natCard_generalLinearGroup_trace_eq (b : Module.Basis ι k V) (c : k) :
    Nat.card {f : LinearMap.GeneralLinearGroup k V // LinearMap.trace k V f = c} =
      Nat.card {g : GL ι k // (g : Matrix ι ι k).trace = c} :=
  Nat.card_congr <| ((LinearMap.GeneralLinearGroup.generalLinearEquiv k V).trans
    b.toGL).toEquiv.subtypeEquiv fun f ↦ by
      simp [LinearMap.trace_eq_matrix_trace k b]

/-- The invertible matrix of an automorphism acts on the coordinate vector of `x` by sending it
to the coordinate vector of the image of `x`. -/
@[simp]
theorem toGL_smul_repr (b : Module.Basis ι k V) (f : V ≃ₗ[k] V) (x : V) :
    b.toGL f • (b.repr x : ι → k) = (b.repr (f x) : ι → k) := by
  simpa only [Units.smul_def, Matrix.smul_eq_mulVec, coe_toGL, LinearEquiv.coe_toLinearMap]
    using LinearMap.toMatrix_mulVec_repr b b f.toLinearMap x

open Matrix in
/-- In the standard basis of `ι → k`, the invertible matrix of a linear automorphism `e` acts on
column vectors as `e`: it sends `x` to `e x`. -/
theorem val_toGL_basisFun_mulVec (e : (ι → k) ≃ₗ[k] (ι → k)) (x : ι → k) :
    (((Pi.basisFun k ι).toGL e : GL ι k) : Matrix ι ι k) *ᵥ x = e x := by
  simpa only [← Module.Basis.equivFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    Units.smul_def, Matrix.smul_eq_mulVec] using (Pi.basisFun k ι).toGL_smul_repr e x

/-- In the basis obtained by applying `e` to `b`, the matrix of `f` is conjugated by the inverse
of the matrix of `e` in `b`. -/
theorem toGL_map (b : Module.Basis ι k V) (e f : V ≃ₗ[k] V) :
    (b.map e).toGL f = MulAut.conj (b.toGL e)⁻¹ (b.toGL f) := by
  rw [MulAut.conj_apply, inv_inv, ← map_inv, ← map_mul, ← map_mul]
  apply Units.ext
  simp only [coe_toGL, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right,
    LinearEquiv.symm_eq_inv, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp]

/-- An invertible matrix read in the basis `b.map e` of `W` is the automorphism it gives in the
basis `b` of `V`, transported along `e : V ≃ W`. -/
theorem toLin'_map {W : Type*} [AddCommGroup W] [Module k W] (b : Module.Basis ι k V)
    (e : V ≃ₗ[k] W) (M : GL ι k) :
    Matrix.GeneralLinearGroup.toLin' (b.map e) M =
      LinearMap.GeneralLinearGroup.congrLinearEquiv e (Matrix.GeneralLinearGroup.toLin' b M) := by
  refine Units.ext (LinearMap.ext fun w ↦ ?_)
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [← LinearMap.GeneralLinearGroup.coe_toLinearEquiv, Matrix.GeneralLinearGroup.toLin'_apply]
  simp [Matrix.GeneralLinearGroup.toLin'_apply, Fintype.linearCombination_apply]

/-- The matrices of `f` in two bases are conjugate by the matrix of the change of basis. -/
theorem toGL_eq_conj_toGL_equiv (b b' : Module.Basis ι k V) (f : V ≃ₗ[k] V) :
    b'.toGL f = MulAut.conj (b.toGL (b.equiv b' (Equiv.refl ι)))⁻¹ (b.toGL f) := by
  rw [← toGL_map, map_equiv, Equiv.refl_symm, reindex_refl]

open Matrix in
/-- Let `P` be the matrix whose columns are the vectors of a basis `b` of `ι → k`. The entries of
`P⁻¹ * A * P` are the coordinates in `b` of the images of the vectors of `b` under `A`. -/
theorem conj_toGL_equiv_apply (b : Module.Basis ι k (ι → k)) (A : GL ι k) (i j : ι) :
    (MulAut.conj ((Pi.basisFun k ι).toGL ((Pi.basisFun k ι).equiv b (Equiv.refl ι)))⁻¹ A).val i j =
      b.repr (A.val *ᵥ b j) i := by
  obtain ⟨f, rfl⟩ := (Pi.basisFun k ι).toGL.surjective A
  rw [← toGL_eq_conj_toGL_equiv, coe_toGL, LinearMap.toMatrix_apply, val_toGL_basisFun_mulVec,
    LinearEquiv.coe_toLinearMap]

/-- Multiplication by a unit `a` has matrix the scalar matrix `a` in every basis. -/
@[simp]
theorem toGL_smulOfUnit (b : Module.Basis ι k V) (a : kˣ) :
    b.toGL (LinearEquiv.smulOfUnit a) = Matrix.GeneralLinearGroup.scalar ι a := by
  apply (Matrix.GeneralLinearGroup.toLin' b).injective
  rw [toLin'_toGL]
  ext x
  -- The two general-linear-group wrappers have different coercions, so expose their common
  -- action on `V` before computing the scalar matrix in the basis.
  change LinearEquiv.smulOfUnit a x =
    (Matrix.GeneralLinearGroup.toLin' b (Matrix.GeneralLinearGroup.scalar ι a)).toLinearEquiv x
  rw [Matrix.GeneralLinearGroup.toLin'_apply]
  simp [Fintype.linearCombination_apply, Matrix.scalar, Pi.algebraMap_def,
    LinearEquiv.smulOfUnit_apply]

/-- In the standard basis of `R × R`, the linear automorphism of an invertible matrix `g` is
multiplication of column vectors by `g`: it sends `(x, y)` to `(g₀₀ x + g₀₁ y, g₁₀ x + g₁₁ y)`. -/
@[simp]
theorem finTwoProd_toGL_symm_apply {R : Type*} [CommRing R] (g : GL (Fin 2) R) (x y : R) :
    (Module.Basis.finTwoProd R).toGL.symm g (x, y) =
      (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  obtain ⟨f, rfl⟩ := (Module.Basis.finTwoProd R).toGL.surjective g
  have hxy : ((x, y) : R × R) = x • (1, 0) + y • (0, 1) := by simp
  rw [MulEquiv.symm_apply_apply, hxy, map_add, map_smul, map_smul]
  ext <;> simp [LinearMap.toMatrix_apply, mul_comm]


/-- An invertible change of a two-element basis has nonzero first generator and
still generates every element over the coefficient ring. -/
theorem fin_two_basis_generators
    {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (γ : Matrix.GeneralLinearGroup (Fin 2) R) :
    (γ 0 0 • b 0 + γ 1 0 • b 1) ≠ 0 ∧
      ∀ z : M, ∃ m n : R,
        m • (γ 0 0 • b 0 + γ 1 0 • b 1) +
          n • (γ 0 1 • b 0 + γ 1 1 • b 1) = z := by
  let e := (Matrix.GeneralLinearGroup.toLin' b γ).toLinearEquiv
  let c := b.map e
  have hc (i : Fin 2) : c i = γ 0 i • b 0 + γ 1 i • b 1 := by
    simp [c, e, Matrix.GeneralLinearGroup.toLin'_apply, Finsupp.coe_single,
      Fintype.linearCombination_apply, Fin.sum_univ_two]
  constructor
  · simpa only [hc] using c.ne_zero 0
  · intro z
    refine ⟨c.repr z 0, c.repr z 1, ?_⟩
    simpa only [Fin.sum_univ_two, hc] using c.sum_repr z


end Module.Basis

namespace LinearEquiv

section Semiring

variable {k V V' V'' ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid V']
  [Module k V'] [AddCommMonoid V''] [Module k V''] [Fintype ι] [DecidableEq ι]

/-- The invertible matrix of a linear equivalence `e : V ≃ₗ[k] V'` in bases of `V` and `V'` with the
same index type. -/
noncomputable def toMatrixGL (b : Module.Basis ι k V) (b' : Module.Basis ι k V') (e : V ≃ₗ[k] V') :
    GL ι k where
  val := LinearMap.toMatrix b b' e
  inv := LinearMap.toMatrix b' b e.symm
  val_inv := by rw [← LinearMap.toMatrix_comp b' b b', e.comp_symm, LinearMap.toMatrix_id]
  inv_val := by rw [← LinearMap.toMatrix_comp b b' b, e.symm_comp, LinearMap.toMatrix_id]

/-- The invertible matrix of `e` in the bases `b` and `b'` is `LinearMap.toMatrix b b' e`. -/
@[simp]
theorem coe_toMatrixGL (b : Module.Basis ι k V) (b' : Module.Basis ι k V') (e : V ≃ₗ[k] V') :
    (e.toMatrixGL b b' : Matrix ι ι k) = LinearMap.toMatrix b b' e :=
  (rfl)

/-- The inverse of the matrix of `e` is the matrix of `e.symm`. -/
@[simp]
theorem inv_toMatrixGL (b : Module.Basis ι k V) (b' : Module.Basis ι k V') (e : V ≃ₗ[k] V') :
    (e.toMatrixGL b b')⁻¹ = e.symm.toMatrixGL b' b :=
  Units.ext (rfl)

/-- The matrix of a composite is the product of the matrices. -/
theorem toMatrixGL_trans (b : Module.Basis ι k V) (b' : Module.Basis ι k V')
    (b'' : Module.Basis ι k V'') (e : V ≃ₗ[k] V') (e' : V' ≃ₗ[k] V'') :
    (e.trans e').toMatrixGL b b'' = e'.toMatrixGL b' b'' * e.toMatrixGL b b' :=
  Units.ext (by
    rw [Units.val_mul, coe_toMatrixGL, coe_toMatrixGL, coe_toMatrixGL, coe_trans,
      LinearMap.toMatrix_comp b b' b''])

/-- The matrix of the identity in one basis is `1`. -/
@[simp]
theorem toMatrixGL_refl (b : Module.Basis ι k V) : (refl k V).toMatrixGL b b = 1 :=
  Units.ext (by rw [coe_toMatrixGL, refl_toLinearMap, LinearMap.toMatrix_id, Units.val_one])

/-- Linear equivalences `V ≃ₗ[k] V'` correspond to invertible matrices, once bases of `V` and `V'`
with the same index type are chosen. -/
noncomputable def toMatrixGLEquiv (b : Module.Basis ι k V) (b' : Module.Basis ι k V') :
    (V ≃ₗ[k] V') ≃ GL ι k where
  toFun := toMatrixGL b b'
  invFun g := Matrix.toLinOfInv b b' g.val_inv g.inv_val
  left_inv e := toLinearMap_injective <| (LinearMap.toMatrix b b').injective <| by
    rw [← coe_toMatrixGL]
    exact LinearMap.toMatrix_toLin b b' _
  right_inv g := Units.ext <| by
    rw [coe_toMatrixGL]
    exact LinearMap.toMatrix_toLin b b' _

@[simp]
theorem toMatrixGLEquiv_apply (b : Module.Basis ι k V) (b' : Module.Basis ι k V')
    (e : V ≃ₗ[k] V') : toMatrixGLEquiv b b' e = e.toMatrixGL b b' :=
  (rfl)

/-- The linear equivalence with matrix `g` is the linear map `Matrix.toLin b b' g`. -/
@[simp]
theorem toMatrixGLEquiv_symm_apply (b : Module.Basis ι k V) (b' : Module.Basis ι k V')
    (g : GL ι k) (x : V) :
    (toMatrixGLEquiv b b').symm g x = Matrix.toLin b b' (g : Matrix ι ι k) x :=
  (rfl)

/-- The matrix of a linear equivalence `e` intertwines the matrices of two endomorphisms that `e`
intertwines. -/
theorem toMatrixGL_mul_toMatrix_of_comp_eq (b : Module.Basis ι k V) (b' : Module.Basis ι k V')
    {e : V ≃ₗ[k] V'} {f : Module.End k V} {f' : Module.End k V'}
    (h : e.toLinearMap ∘ₗ f = f' ∘ₗ e.toLinearMap) :
    (e.toMatrixGL b b' : Matrix ι ι k) * LinearMap.toMatrix b b f =
      LinearMap.toMatrix b' b' f' * e.toMatrixGL b b' := by
  rw [coe_toMatrixGL, ← LinearMap.toMatrix_comp b b b', ← LinearMap.toMatrix_comp b b' b', h]

end Semiring

section Ring

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]

/-- For an automorphism and a single basis `b`, the invertible matrix is `b.toGL e`. This is not a
simp lemma, since it would compete with `inv_toMatrixGL` and `toMatrixGL_refl`. -/
theorem toMatrixGL_eq_toGL (b : Module.Basis ι k V) (e : V ≃ₗ[k] V) : e.toMatrixGL b b = b.toGL e :=
  Units.ext (by rw [coe_toMatrixGL, Module.Basis.coe_toGL])

end Ring

end LinearEquiv

/-- Every invertible matrix is the change of basis from a given basis to another one. -/
theorem Module.Basis.exists_toMatrix_eq {k V ι : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (F : GL ι k) :
    ∃ b' : Module.Basis ι k V, b'.toMatrix b = F.val := by
  refine ⟨b.map (b.matrixLinearEquiv F).symm, ?_⟩
  rw [b.toMatrix_map, LinearEquiv.symm_symm, ← b.toMatrix_matrixLinearEquiv F,
    LinearMap.toMatrix_eq_basisToMatrix, LinearEquiv.coe_toLinearMap]

namespace LinearMap

/-- The invertible matrix of an invertible endomorphism `u` in the basis `b` is
`LinearMap.toMatrix b b u`. -/
theorem coe_unitsMap_toMatrixAlgEquiv {k V ι : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V) (u : (Module.End k V)ˣ) :
    (Units.map (toMatrixAlgEquiv b : Module.End k V →* Matrix ι ι k) u : Matrix ι ι k) =
      toMatrix b b u := by
  rw [Units.coe_map, MonoidHom.coe_ofClass, toMatrixAlgEquiv_eq_toMatrix]

end LinearMap

namespace Matrix.GeneralLinearGroup

variable {k ι : Type*} [CommSemiring k] [Fintype ι] [DecidableEq ι]

/-- The translate of the standard basis by an invertible matrix `P` is the family of columns of `P`.
This is not a simp lemma: `simp` rewrites `(P • Pi.basisFun k ι) j` with `smul_apply` instead. -/
theorem coe_smul_basisFun (P : GL ι k) : ⇑(P • Pi.basisFun k ι) = (P : Matrix ι ι k).col := by
  ext i j
  rw [smul_apply, Units.smul_def, Matrix.smul_eq_mulVec, Pi.basisFun_apply,
    Matrix.mulVec_single_one]

/-- The matrix whose rows are the vectors of `P • Pi.basisFun k ι` has the determinant of `P`. -/
theorem det_of_smul_basisFun {k : Type*} [CommRing k] (P : GL ι k) :
    (Matrix.of ⇑(P • Pi.basisFun k ι)).det = (P : Matrix ι ι k).det := by
  have hP : (Matrix.of (P : Matrix ι ι k).col)ᵀ = P := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.col_apply]
  rw [coe_smul_basisFun, ← Matrix.det_transpose, hP]

/-- Coordinates of a matrix applied to a basis vector after two changes of basis. -/
theorem smul_basisFun_repr_mulVec (P Q : GL ι k) (A : Matrix ι ι k) (i j : ι) :
    (P • Pi.basisFun k ι).repr (A.mulVec ((Q • Pi.basisFun k ι) j)) i =
      ((P⁻¹).val * A * Q.val) i j := by
  rw [Module.Basis.repr_smul, LinearEquiv.trans_apply, Pi.basisFun_repr, smul_apply,
    Units.smul_def, Matrix.smul_eq_mulVec, Pi.basisFun_apply]
  rw [DistribMulAction.toLinearEquiv_symm_apply, Units.smul_def, Matrix.smul_eq_mulVec]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one, Matrix.col_apply]

/-- The change of basis from the columns of `Q` to the columns of `P` is `P⁻¹ * Q`. -/
theorem smul_basisFun_repr_smul_basisFun (P Q : GL ι k) (i j : ι) :
    (P • Pi.basisFun k ι).repr ((Q • Pi.basisFun k ι) j) i = (P⁻¹ * Q).val i j := by
  simpa [Units.val_mul] using smul_basisFun_repr_mulVec P Q (1 : Matrix ι ι k) i j

/-- Each basis of `ι → k` consists of the columns of an invertible matrix. -/
theorem smul_basisFun_surjective :
    Function.Surjective (fun P : GL ι k ↦ P • Pi.basisFun k ι) := fun b ↦ by
  refine ⟨(LinearEquiv.refl k (ι → k)).toMatrixGL b (Pi.basisFun k ι), ?_⟩
  ext i j
  rw [smul_apply, Units.smul_def, Matrix.smul_eq_mulVec, Pi.basisFun_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, LinearEquiv.coe_toMatrixGL,
    LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id_eq_basis_toMatrix]
  simp [Module.Basis.toMatrix_apply, Pi.basisFun_repr]

end Matrix.GeneralLinearGroup
