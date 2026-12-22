/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.VectorValued
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
import TauCeti.Analysis.Matrix.GeneralLinearGroup.CompanionPencil
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MoritaK1
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Flatten
import TauCeti.Topology.ContinuousMap.ConstRingHom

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

## Main statements

* `TauCeti.exists_joined_scalar_fourierUnit_mul_eq_sum`: reduction to polynomial loops.
* `TauCeti.StableComponentGroup.exists_mk_scalar_fourierUnit_mul_eq_mk_linear`: reduction to
  linear loops.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math.
  112 (1964), 229–247, §3, for the linearization of polynomial clutching functions.
-/

public section

noncomputable section

open Matrix Finset ContinuousMap
open scoped Polynomial

variable {T : ℝ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

namespace TauCeti

omit [NormedAlgebra ℂ A] in
/-- The entries of the companion pencil at a scalar loop `w` of a polynomial with constant
coefficients are linear in `w`. -/
private theorem companionPencil_constRingHom_apply {m d : ℕ} (q : (Matrix (Fin m) (Fin m) A)[X])
    (w : C(AddCircle T, A)) (i j : Fin (d + 1)) (s s' : Fin m) (t : AddCircle T) :
    companionPencil d (q.map (constRingHom (AddCircle T) A).mapMatrix) (scalar (Fin m) w)
        i j s s' t =
      companionPencil d q 0 i j s s' +
        w t * (-superdiagonalShift (d + 1) : Matrix _ _ (Matrix (Fin m) (Fin m) A)) i j s s' := by
  rw [companionPencil_eq_sub_smul, ← map_zero (constRingHom (AddCircle T) A).mapMatrix,
    ← companionPencil_map]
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
      u, mem_pathComponent_self u, by ext; simp [Φ]⟩
  refine ⟨N, a, GeneralLinearGroup.scalar n (AddCircle.fourierUnit A N) * v, fun i j x ↦ ?_,
    (Joined.refl _).mul hv⟩
  have hvij : (v : Matrix n n C(AddCircle T, A)) i j x = F x i j := by simp [hvF, Φ]
  have := congr_fun₂ (ha x) i j
  simp only [Pi.smul_apply, Finset.sum_apply] at this
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, diagonal_mul,
    mul_apply, AddCircle.fourierUnit_apply, hvij, smul_mul_assoc, one_mul, this]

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
    (constRingHom (AddCircle T) A).mapMatrix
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
        e q = finProdFinEquiv (q.1, Fintype.equivFin (Fin m) q.2) := by
      simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply', Equiv.refl_apply]
    rw [of_apply, of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, he, he, hflat, hP]
    simpa [z, c] using
      companionPencil_constRingHom_apply q (AddCircle.fourierUnit A 1 : C(AddCircle T, A)ˣ).val
        i j s s' t
  · rw [← map_mul, mk_eq_mk_of_joined hup, ← mk_eq_mk_of_joined (hpP.map (continuous_flattenGL _))]
    exact (mk_flattenGL_diagonal_snoc_one p).symm

end TauCeti
