/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis

/-!
# Adjugation of two-by-two matrices

The adjugate of a two-by-two matrix is linear over any commutative ring, including in
characteristic two. It is the unique function reversing products for which every matrix plus its
image is scalar; linearity is not needed for this characterization. These facts identify Clifford
reversal with adjugation in the two-by-two matrix models of Spin(3) and Spin(4).
The product characterization also identifies adjugation in each factor of `M₂ × M₂`.

Taking traces of `adj M * N` gives `tr (adj M * N) = tr M * tr N - tr (M * N)`, from which
`TauCeti.LinearAlgebra.Matrix.Trace.FinTwo` derives the rank-two trace identity in `GL₂`. Since
`adj (adj A) = A` in size two, the adjugate of a nonzero matrix is nonzero
(`Matrix.adjugate_ne_zero_of_fin_two`). The adjugate has the same trace and determinant, hence the
same characteristic polynomial (`Matrix.charpoly_adjugate_fin_two`).

Polarizing `adj M * M = det M • 1` gives `adj M * N + adj N * M = tr (adj M * N) • 1`
(`Matrix.adjugate_mul_add_adjugate_mul_fin_two`). It is used to solve `N * Y = X`, `N * X = 0` for
matrices `X`, `Y` with `det X = 0` and `tr (adj X * Y) = 0` whose columns together span the plane
(`Matrix.exists_mul_eq_and_mul_eq_zero_of_mulVec_surjective`).

For complex matrices, composing adjugation with conjugate transpose gives a real-algebra
endomorphism. This packages the multiplicative map used by real low-rank matrix models.
-/

public section

namespace Matrix

variable {K : Type*} [CommRing K]

/-- The adjugate of a two-by-two matrix is its trace times the identity minus itself. -/
@[simp]
theorem adjugate_fin_two_eq_trace_smul_one_sub (A : Matrix (Fin 2) (Fin 2) K) :
    adjugate A = trace A • 1 - A := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `2 × 2` matrices, `tr (adj M * N) = tr M * tr N - tr (M * N)`, as `adj M = tr M • 1 - M`. -/
theorem trace_adjugate_mul_fin_two (M N : Matrix (Fin 2) (Fin 2) K) :
    (adjugate M * N).trace = M.trace * N.trace - (M * N).trace := by
  rw [adjugate_fin_two_eq_trace_smul_one_sub, sub_mul, smul_mul_assoc, one_mul, trace_sub,
    trace_smul, smul_eq_mul]

/-- A two-by-two matrix and its adjugate have the same characteristic polynomial. -/
theorem charpoly_adjugate_fin_two (A : Matrix (Fin 2) (Fin 2) K) :
    A.adjugate.charpoly = A.charpoly := by
  nontriviality K
  rw [charpoly_fin_two, charpoly_fin_two, det_adjugate, adjugate_fin_two]
  simp [trace_fin_two, add_comm]

/-- The adjugate of a nonzero two-by-two matrix is nonzero, since `adj (adj A) = A`. -/
theorem adjugate_ne_zero_of_fin_two {A : Matrix (Fin 2) (Fin 2) K} (h0 : A ≠ 0) :
    adjugate A ≠ 0 :=
  fun h ↦ h0 (by simpa [h] using (adjugate_adjugate' A).symm)

/-- The adjugate as a linear map on `2 × 2` matrices over a commutative ring. -/
noncomputable def adjugateFinTwoLinearMap :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  (traceLinearMap (Fin 2) K K).smulRight (1 : Matrix (Fin 2) (Fin 2) K) -
    LinearMap.id

/-- Applying `adjugateFinTwoLinearMap` computes the ordinary matrix adjugate. -/
@[simp] theorem adjugateFinTwoLinearMap_apply (A : Matrix (Fin 2) (Fin 2) K) :
    adjugateFinTwoLinearMap A = adjugate A := by
  simp [adjugateFinTwoLinearMap, adjugate_fin_two_eq_trace_smul_one_sub]

/-- The polarization of `adj M * M = det M • 1` for `2 × 2` matrices. -/
theorem adjugate_mul_add_adjugate_mul_fin_two (M N : Matrix (Fin 2) (Fin 2) K) :
    adjugate M * N + adjugate N * M = (adjugate M * N).trace • 1 := by
  rw [adjugate_fin_two M, adjugate_fin_two N, M.eta_fin_two, N.eta_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two] <;> ring

/-- Let `X` and `Y` be `2 × 2` matrices whose columns together span `K ^ 2`, such that
`det (X + t Y)` is divisible by `t ^ 2`, that is, `det X = 0` and `tr (adj X * Y) = 0`. Then there
is a matrix `N` with `N * Y = X` and `N * X = 0`. Neither `X` nor `Y` need be invertible. -/
theorem exists_mul_eq_and_mul_eq_zero_of_mulVec_surjective {X Y : Matrix (Fin 2) (Fin 2) K}
    (hX : X.det = 0) (hXY : (adjugate X * Y).trace = 0)
    (hs : Function.Surjective (fromCols X Y).mulVec) :
    ∃ N : Matrix (Fin 2) (Fin 2) K, N * Y = X ∧ N * X = 0 := by
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  obtain ⟨U, V, rfl⟩ : ∃ U V, S = fromRows U V := ⟨_, _, (fromRows_toRows S).symm⟩
  rw [fromCols_mul_fromRows] at hS
  -- `1 = adj (X * U + Y * V) = adj U * adj X + adj V * adj Y`.
  have hadj : adjugate U * adjugate X + adjugate V * adjugate Y = 1 := by
    rw [← adjugate_mul_distrib, ← adjugate_mul_distrib, ← adjugateFinTwoLinearMap_apply,
      ← adjugateFinTwoLinearMap_apply, ← map_add, hS, adjugateFinTwoLinearMap_apply, adjugate_one]
  have hXX : adjugate X * X = 0 := by rw [adjugate_mul, hX, zero_smul]
  have hYX : adjugate X * Y + adjugate Y * X = 0 := by
    rw [adjugate_mul_add_adjugate_mul_fin_two, hXY, zero_smul]
  -- A relation `X * A + Y * B = 0` forces `X * B = 0`, as `adj X` and `adj Y` both kill `X * B`.
  have key {A B : Matrix (Fin 2) (Fin 2) K} (h : X * A + Y * B = 0) : X * B = 0 := by
    have h₁ : adjugate X * Y * B = 0 := by
      have := congrArg (adjugate X * ·) h
      simpa only [mul_add, ← mul_assoc, hXX, zero_mul, zero_add, mul_zero] using this
    have h₂ : adjugate Y * X * B = 0 := by
      simpa only [add_mul, h₁, zero_add, zero_mul] using congrArg (· * B) hYX
    calc X * B = (adjugate U * adjugate X + adjugate V * adjugate Y) * (X * B) := by
          rw [hadj, one_mul]
      _ = adjugate U * (adjugate X * X * B) + adjugate V * (adjugate Y * X * B) := by
          simp only [add_mul, mul_assoc]
      _ = 0 := by simp only [hXX, h₂, zero_mul, mul_zero, add_zero]
  refine ⟨X * V, ?_, ?_⟩
  · rw [← sub_eq_zero, mul_assoc, ← mul_sub_one]
    refine key (A := U * Y) ?_
    rw [mul_sub_one, add_sub, ← mul_assoc, ← mul_assoc, ← add_mul, hS, one_mul, sub_self]
  · rw [mul_assoc]
    refine key (A := U * X - 1) ?_
    rw [mul_sub_one, sub_add_eq_add_sub, ← mul_assoc, ← mul_assoc, ← add_mul, hS, one_mul, sub_self]

/-- Adjugation followed by conjugate transpose, as a real-algebra endomorphism of complex
`2 × 2` matrices. -/
noncomputable def starAdjugateFinTwoAlgHom :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := star (adjugate A)
  map_zero' := by
    rw [← adjugateFinTwoLinearMap_apply, map_zero, star_zero]
  map_add' A B := by
    rw [← adjugateFinTwoLinearMap_apply, map_add,
      adjugateFinTwoLinearMap_apply, adjugateFinTwoLinearMap_apply, star_add]
  map_one' := by simp
  map_mul' A B := by simp [adjugate_mul_distrib, star_mul]
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one] <;> ring

/-- Applying `starAdjugateFinTwoAlgHom` computes the conjugate transpose of the adjugate. -/
theorem starAdjugateFinTwoAlgHom_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    starAdjugateFinTwoAlgHom A = star (adjugate A) := by rfl

/-- An anti-multiplicative function with scalar translates sends an off-diagonal unit
to its negative. -/
private theorem map_single_eq_neg_of_ne {R : Type*} [NonAssocRing R]
    (f : Matrix (Fin 2) (Fin 2) R → Matrix (Fin 2) (Fin 2) R)
    (hmul : ∀ A B, f (A * B) = f B * f A)
    (hscalar : ∀ A, ∃ r : R, A + f A = r • 1)
    (i j : Fin 2) (hij : i ≠ j) :
    f (single i j 1) = -(single i j 1) := by
  obtain ⟨r, hr⟩ := hscalar (single i j 1)
  obtain ⟨s, hs⟩ := hscalar (single j i 1)
  obtain ⟨t, ht⟩ := hscalar (single i i 1)
  have hf := eq_sub_of_add_eq' hr
  have hg := eq_sub_of_add_eq' hs
  have hd := eq_sub_of_add_eq' ht
  have hp := hmul (single i j 1) (single j i 1)
  simp only [single_mul_single_same, mul_one] at hp
  rw [hf, hg, hd] at hp
  have hr0 : r = 0 := by
    have h := congrArg (fun A => A j i) hp
    simpa [sub_mul, mul_sub, smul_one_eq_diagonal, hij, Ne.symm hij] using h
  simp [hf, hr0, smul_one_eq_diagonal]

/-- An anti-multiplicative function for which every matrix plus its image is scalar
is adjugation. No additivity or homogeneity assumption is needed. -/
theorem eq_adjugate_of_antimultiplicative_of_exists_add_eq_smul_one
    (f : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K)
    (hmul : ∀ A B, f (A * B) = f B * f A)
    (hscalar : ∀ A, ∃ r : K, A + f A = r • 1)
    (A : Matrix (Fin 2) (Fin 2) K) : f A = adjugate A := by
  obtain ⟨r, hr⟩ := hscalar A
  have hf := eq_sub_of_add_eq' hr
  obtain ⟨s, hs⟩ := hscalar (A * single 0 1 1)
  have hp := hmul A (single 0 1 1)
  rw [map_single_eq_neg_of_ne f hmul hscalar 0 1 (by decide),
    eq_sub_of_add_eq' hs, hf] at hp
  have h : -A 0 0 = -r + A 1 1 := by
    simpa [neg_mul, mul_sub] using congrArg (fun B => B 0 1) hp
  have hr : r = trace A := by
    rw [trace_fin_two]
    apply neg_injective
    simpa [neg_add, sub_eq_add_neg, add_assoc, add_comm] using
      (congrArg (· - A 1 1) h).symm
  rw [hf, hr, adjugate_fin_two_eq_trace_smul_one_sub]

/-- An additive anti-multiplicative map on a product of two-by-two matrix algebras is
coordinatewise adjugation if each component of every element plus its image is scalar. -/
theorem eq_adjugate_prod_of_antimultiplicative_of_exists_add_eq_smul_one
    (f : (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) →+
      Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K)
    (hmul : ∀ A B, f (A * B) = f B * f A)
    (hscalar : ∀ A, ∃ r s : K, A + f A = (r • 1, s • 1))
    (A : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) :
    f A = (adjugate A.1, adjugate A.2) := by
  have hfirst (B : Matrix (Fin 2) (Fin 2) K) : (f (B, 0)).1 = adjugate B := by
    apply eq_adjugate_of_antimultiplicative_of_exists_add_eq_smul_one
      (fun C => (f (C, 0)).1)
    · intro C D
      simpa only [Prod.mk_mul_mk, zero_mul, Prod.fst_mul] using
        congrArg Prod.fst (hmul (C, 0) (D, 0))
    · intro C
      obtain ⟨r, s, h⟩ := hscalar (C, 0)
      exact ⟨r, congrArg Prod.fst h⟩
  have hsecond (B : Matrix (Fin 2) (Fin 2) K) : (f (0, B)).2 = adjugate B := by
    apply eq_adjugate_of_antimultiplicative_of_exists_add_eq_smul_one
      (fun C => (f (0, C)).2)
    · intro C D
      simpa only [Prod.mk_mul_mk, zero_mul, Prod.snd_mul] using
        congrArg Prod.snd (hmul (0, C) (0, D))
    · intro C
      obtain ⟨r, s, h⟩ := hscalar (0, C)
      exact ⟨s, congrArg Prod.snd h⟩
  -- The orthogonal factor identities force the mixed components to vanish.
  have hzero1 (B : Matrix (Fin 2) (Fin 2) K) : (f (0, B)).1 = 0 := by
    have h := congrArg Prod.fst (hmul (1, 0) (0, B))
    simpa [Prod.mk_mul_mk, ← Prod.zero_eq_mk, hfirst] using h.symm
  have hzero2 (B : Matrix (Fin 2) (Fin 2) K) : (f (B, 0)).2 = 0 := by
    have h := congrArg Prod.snd (hmul (0, 1) (B, 0))
    simpa [Prod.mk_mul_mk, ← Prod.zero_eq_mk, hsecond] using h.symm
  have h := f.map_add (A.1, 0) (0, A.2)
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at h
  rw [h]
  exact Prod.ext (by simp [hfirst, hzero1]) (by simp [hsecond, hzero2])

end Matrix
