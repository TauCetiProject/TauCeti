/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
import TauCeti.Analysis.Fourier.VectorValued
import TauCeti.Analysis.Matrix.GeneralLinearGroup.CompanionPencil
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Flatten

/-!
# Linearization of invertible loops

Let `A` be a unital complex Banach algebra and let `C(AddCircle T, A)` be the Banach algebra of
continuous loops in `A`, with the central invertible loop `z = fourier 1`. This file reduces
invertible matrices of loops to loops of degree one in `z`, up to homotopy and stabilization. It
is the first half of the proof that the Bott map is onto; the spectral separation of the
linear loops `a + z b` into the parts inside and outside the unit circle is the other half.

* **Reduction to polynomials.** Every invertible matrix `u` over `C(AddCircle T, A)` is joined by a
  path of invertible matrices to a Laurent polynomial in `z` with coefficients matrices over `A`.
  Indeed Laurent polynomials are dense and the path component of `u` is open. So for some `N`
  the matrix `zᴺ u` is joined to a polynomial `a₀ + a₁ z + ⋯ + a_{2N} z^{2N}`
  (`TauCeti.exists_joined_scalar_fourierUnit_mul_eq_sum`).
* **Reduction to degree one.** An invertible polynomial `p` is joined, after stabilization to
  `diag(1, …, 1, p)`, to its companion pencil, whose entries have degree at most one in `z`
  (`TauCeti.exists_joined_diagonal_companionPencil`).

On the stable component group `GL_∞ / (GL_∞)₀`, this says that every class `x` over
`C(AddCircle T, A)` becomes the class of an invertible linear loop `a + z b`, with `a` and `b`
square matrices over `A`, after multiplication by the class of a scalar loop `zᴺ`
(`TauCeti.StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear`).

The Banach algebra `A` is arbitrary. In particular it may be the algebra of continuous functions
from `[0, 1]` to another Banach algebra, and then the statements are about homotopies of loops.

## Main definitions

* `AddCircle.fourierUnit`: the invertible loop `zⁿ`, with values in the scalars of `A`.

## Main statements

* `TauCeti.exists_joined_scalar_fourierUnit_mul_eq_sum`: reduction to polynomial loops.
* `TauCeti.StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear`: reduction to
  linear loops.
-/

public section

noncomputable section

open Matrix Finset
open scoped Polynomial

variable {T : ℝ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

namespace AddCircle

variable (A) in
/-- The invertible loop `zⁿ = fourier n`, as a loop in the scalars of the algebra `A`. -/
def fourierUnit (n : ℤ) : C(AddCircle T, A)ˣ where
  val := fourier n • 1
  inv := fourier (-n) • 1
  val_inv := ContinuousMap.ext fun x ↦ by
    rw [mul_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, ← fourier_add]
    simp
  inv_val := ContinuousMap.ext fun x ↦ by
    rw [mul_apply, ContinuousMap.smul_apply', ContinuousMap.smul_apply', one_apply,
      smul_mul_smul_comm, ← fourier_add]
    simp

@[simp]
theorem fourierUnit_apply (n : ℤ) (x : AddCircle T) :
    (fourierUnit A n : C(AddCircle T, A)ˣ).val x = fourier n x • 1 :=
  (rfl)

@[simp]
theorem fourierUnit_zero : fourierUnit A (T := T) 0 = 1 :=
  Units.ext <| ContinuousMap.ext fun x ↦ by simp

theorem fourierUnit_add (m n : ℤ) :
    fourierUnit A (T := T) (m + n) = fourierUnit A m * fourierUnit A n :=
  Units.ext <| ContinuousMap.ext fun x ↦ by
    rw [Units.val_mul, mul_apply, fourierUnit_apply, fourierUnit_apply,
      fourierUnit_apply, fourier_add, smul_mul_smul_comm, one_mul]

theorem fourierUnit_one_pow (k : ℕ) : fourierUnit A (T := T) 1 ^ k = fourierUnit A k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourierUnit_add]

end AddCircle

namespace TauCeti

/-- The constant loops, as a ring homomorphism. -/
private def constLoop (T : ℝ) (A : Type*) [NormedRing A] : A →+* C(AddCircle T, A) where
  toFun := ContinuousMap.const _
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NormedAlgebra ℂ A] in
@[simp]
private theorem constLoop_apply (a : A) (t : AddCircle T) : constLoop T A a t = a :=
  rfl

omit [NormedAlgebra ℂ A] in
/-- The entries of the companion pencil at a scalar loop `w` of a polynomial with constant
coefficients are linear in `w`. -/
private theorem companionPencil_constLoop_apply {m d : ℕ} (q : (Matrix (Fin m) (Fin m) A)[X])
    (w : C(AddCircle T, A)) (i j : Fin (d + 1)) (s s' : Fin m) (t : AddCircle T) :
    companionPencil d (q.map (constLoop T A).mapMatrix) (scalar (Fin m) w) i j s s' t =
      companionPencil d q 0 i j s s' +
        w t * (-superdiagonalShift (d + 1) : Matrix _ _ (Matrix (Fin m) (Fin m) A)) i j s s' := by
  rw [companionPencil_eq_sub_smul, ← map_zero (constLoop T A).mapMatrix, ← companionPencil_map]
  by_cases h : (j : ℕ) = i + 1 <;> by_cases hs : s = s' <;>
    simp [superdiagonalShift_apply, h, hs, sub_eq_add_neg]

variable [CompleteSpace A] [Fact (0 < T)]

/-- **Reduction of invertible loops to polynomial loops**: for an invertible matrix `u` of loops in
the complex Banach algebra `A`, some `zᴺ u`, with `z = fourier 1`, is joined by a path of invertible
matrices to a polynomial `a₀ + a₁ z + ⋯ + a_{2N} z^{2N}` with coefficients square matrices over
`A`. -/
theorem exists_joined_scalar_fourierUnit_mul_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (u : GL n C(AddCircle T, A)) :
    ∃ (N : ℕ) (a : ℕ → Matrix n n A) (p : GL n C(AddCircle T, A)),
      (∀ i j x, (p : Matrix n n C(AddCircle T, A)) i j x =
        ∑ k ∈ range (2 * N + 1), AddCircle.fourier (k : ℤ) x • a k i j) ∧
      Joined (GeneralLinearGroup.scalar n (AddCircle.fourierUnit A N) * u) p := by
  -- A loop of matrices is a matrix of loops.
  let Φ (F : C(AddCircle T, n → n → A)) : Matrix n n C(AddCircle T, A) :=
    of fun i j ↦ ⟨fun x ↦ F x i j, by fun_prop⟩
  have hΦ : Continuous Φ := continuous_matrix fun i j ↦
    ContinuousMap.continuous_postcomp (⟨fun M ↦ M i j, by fun_prop⟩ : C(n → n → A, A))
  -- The matrices joined to `u` form an open set.
  have hO : IsOpen ((↑) '' pathComponent u : Set (Matrix n n C(AddCircle T, A))) := by
    open scoped Matrix.Norms.Operator in
    exact Units.isOpenEmbedding_val.isOpenMap _ (IsOpen.pathComponent u)
  obtain ⟨F, ⟨v, hv, hvF⟩, N, a, ha⟩ :=
    AddCircle.dense_setOf_fourier_smul_eq_sum.inter_open_nonempty _ (hO.preimage hΦ)
      ⟨⟨fun x i j ↦ (u : Matrix n n C(AddCircle T, A)) i j x, by fun_prop⟩,
      u, mem_pathComponent_self u, by ext; rfl⟩
  refine ⟨N, a, GeneralLinearGroup.scalar n (AddCircle.fourierUnit A N) * v, fun i j x ↦ ?_,
    (Joined.refl _).mul hv⟩
  have hvij : (v : Matrix n n C(AddCircle T, A)) i j x = F x i j := by rw [hvF]; rfl
  have := congr_fun₂ (ha x) i j
  simp only [Pi.smul_apply, Finset.sum_apply] at this
  rw [Units.val_mul, GeneralLinearGroup.scalar, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, scalar_apply, diagonal_mul, mul_apply, AddCircle.fourierUnit_apply, hvij,
    smul_mul_assoc, one_mul, this]

/-- The class of the flattening of the invertible block matrix `diag(1, …, 1, p)` is the class of
`p`. -/
private theorem mk_flattenGL_diagonal_snoc_one {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [PreconnectedSpace R] {m d : ℕ} (p : GL (Fin m) R) :
    StableComponentGroup.mk R _ (flattenGL (Fin m) R (d + 1) (GeneralLinearGroup.diagonal
      (Fin.snoc (α := fun _ ↦ GL (Fin m) R) 1 p))) = StableComponentGroup.mk R m p := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · have (k : ℕ) (hk : k = 0) (w : GL (Fin k) R) : StableComponentGroup.mk R k w = 1 := by
      subst hk
      rw [Subsingleton.elim w 1, map_one]
    have hm0 : m = 0 := Fin.isEmpty_iff.1 hm
    rw [this m hm0, this _ (by simp [hm0])]
  · rw [← AlgebraicK1.toStableComponentGroup_mk, ← AlgebraicK1.toStableComponentGroup_mk,
      ← AlgebraicK1.matrixEquiv_mk, ← AlgebraicK1.mkOfFintype_fin (d + 1),
      AlgebraicK1.mkOfFintype_diagGL, Fin.prod_univ_castSucc]
    simp [AlgebraicK1.matrixEquiv_ofUnits, AlgebraicK1.mkOfFintype_fin]

/-- **Linearization of invertible loops**: let `A` be a complex Banach algebra and `z = fourier 1`.
Every class in the stable component group of the loop algebra `C(AddCircle T, A)` becomes, after
multiplication by the class of a scalar matrix `zᴺ`, the class of an invertible loop `a + z b` of
degree one, with `a` and `b` square matrices over `A`. -/
theorem StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear
    (x : StableComponentGroup C(AddCircle T, A)) :
    ∃ (m N n : ℕ) (a b : Matrix (Fin n) (Fin n) A) (P : GL (Fin n) C(AddCircle T, A)),
      (∀ i j t, (P : Matrix (Fin n) (Fin n) C(AddCircle T, A)) i j t =
        a i j + AddCircle.fourier 1 t • b i j) ∧
      mk _ m (GeneralLinearGroup.scalar (Fin m) (AddCircle.fourierUnit A N)) * x = mk _ n P := by
  obtain ⟨m, u, rfl⟩ := exists_mk x
  obtain ⟨N, a, p, hp, hup⟩ := exists_joined_scalar_fourierUnit_mul_eq_sum u
  -- `p` is the value at the scalar matrix `z` of a polynomial `q` over the ring of matrices of
  -- loops, with constant coefficients.
  let c : Matrix (Fin m) (Fin m) A →+* Matrix (Fin m) (Fin m) C(AddCircle T, A) :=
    (constLoop T A).mapMatrix
  let z : Matrix (Fin m) (Fin m) C(AddCircle T, A) :=
    scalar (Fin m) (AddCircle.fourierUnit A 1).val
  have hz (k : ℕ) : z ^ k = scalar (Fin m) (AddCircle.fourierUnit A k).val := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, AddCircle.fourierUnit_one_pow]
  let q : (Matrix (Fin m) (Fin m) A)[X] := ∑ k ∈ range (2 * N + 1), Polynomial.monomial k (a k)
  have hq : (q.map c).natDegree ≤ 2 * N :=
    Polynomial.natDegree_map_le.trans <| Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hpq : (p : Matrix (Fin m) (Fin m) C(AddCircle T, A)) = (q.map c).eval z := by
    ext i j t
    simp only [hp, q, Polynomial.eval_map, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
      Matrix.sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hz, c]
  obtain ⟨P, hP, hpP⟩ := by
    open scoped Matrix.Norms.Operator in exact exists_joined_diagonal_companionPencil hq hpq
  -- The pencil is linear in `z`, so its flattening is linear in `z` as well.
  let e := ((Equiv.refl (Fin (2 * N + 1))).prodCongr (Fintype.equivFin (Fin m))).trans
    finProdFinEquiv
  refine ⟨m, N, _,
    of fun i j ↦ companionPencil (2 * N) q 0 (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2,
    of fun i j ↦ (-superdiagonalShift (2 * N + 1) : Matrix _ _ (Matrix (Fin m) (Fin m) A))
      (e.symm i).1 (e.symm j).1 (e.symm i).2 (e.symm j).2,
    flattenGL (Fin m) _ _ P, fun i j t ↦ ?_, ?_⟩
  · obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨j, s'⟩, rfl⟩ := e.surjective j
    have hflat := flattenGL_apply_finProdFinEquiv P i j s s'
    have he (q : Fin (2 * N + 1) × Fin m) :
        e q = finProdFinEquiv (q.1, Fintype.equivFin (Fin m) q.2) := rfl
    rw [of_apply, of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, he, he, hflat, hP]
    simpa [z, c] using
      companionPencil_constLoop_apply q (AddCircle.fourierUnit A 1 : C(AddCircle T, A)ˣ).val
        i j s s' t
  · rw [← map_mul, mk_eq_mk_of_joined hup, ← mk_eq_mk_of_joined (hpP.map (continuous_flattenGL _))]
    exact (mk_flattenGL_diagonal_snoc_one p).symm

end TauCeti
