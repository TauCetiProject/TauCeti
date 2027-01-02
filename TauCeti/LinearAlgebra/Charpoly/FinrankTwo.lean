/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution

/-!
# Endomorphisms of a free module of rank two

An endomorphism `f` of a finite free module of rank two has characteristic polynomial
`X ^ 2 - tr(f) X + det(f)`, the basis-free form of Mathlib's `Matrix.charpoly_of_card_eq_two`.
Taking the trace of the Cayley–Hamilton identity `f ^ 2 - tr(f) f + det(f) = 0` gives
`tr(f²) = tr(f)² - 2 det(f)`, so that the characteristic polynomial is determined by the traces of
`f` and `f²` as soon as `2` is invertible. This is the case `n = 2` of Newton's identities, and it
is how a characteristic polynomial is computed from a trace formula.

## Main results

* `LinearMap.charpoly_of_finrank_eq_two`: `f.charpoly = X ^ 2 - C (tr f) * X + C (det f)`.
* `LinearMap.exists_map_charpoly_eq_mul_of_finrank_eq_two`: over an algebraically closed field `Ω`,
  the characteristic polynomial becomes `(X - α) (X - β)` with `αβ = det(f)` and `α + β = tr(f)`.
* `LinearMap.trace_mul_self_of_finrank_eq_two`: `tr (f * f) = tr f ^ 2 - 2 * det f`.
* `LinearMap.det_mul_trace_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two`: for
  `f' * f = 1`, `det f * tr (f' g) - tr f * tr g + tr (f g) = 0`.
* `LinearMap.charpoly_eq_charpoly_iff_of_finrank_eq_two`: endomorphisms of free modules of rank
  two have the same characteristic polynomial exactly when they have the same trace and
  determinant.
* `LinearMap.det_eq_neg_one_iff_trace_eq_zero_of_mul_self_eq_one`: an involution of a free module
  of rank two has determinant `-1` exactly when it is traceless.
* `LinearMap.charpoly_eq_X_sq_sub_one_iff_of_mul_self_eq_one`: an involution of a free module of
  rank two has determinant `-1` exactly when its characteristic polynomial is `X ^ 2 - 1`.
* `Module.End.sub_one_sq_eq_zero_of_det_eq_one_of_det_sub_one_eq_zero`: in rank two, if `det u = 1`
  and `det (u - 1) = 0`, then `(u - 1) ^ 2 = 0`.
-/

public section

open Module Polynomial

namespace LinearMap

variable {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **The characteristic polynomial of an endomorphism of a free module of rank two** is
`X ^ 2 - tr(f) X + det(f)`. -/
theorem charpoly_of_finrank_eq_two (h : finrank R M = 2) (f : M →ₗ[R] M) :
    f.charpoly = X ^ 2 - C (trace R M f) * X + C (LinearMap.det f) := by
  let b := Module.finBasisOfFinrankEq R M h
  rw [← charpoly_toMatrix f b, Matrix.charpoly_fin_two, ← trace_eq_matrix_trace, det_toMatrix]

/-- **The eigenvalues of an endomorphism of a free module of rank two.** Over an algebraically
closed field `Ω` over `R`, the characteristic polynomial of `f` becomes `(X - α) (X - β)`, the
determinant of `f` becomes `αβ` and the trace of `f` becomes `α + β`. -/
theorem exists_map_charpoly_eq_mul_of_finrank_eq_two (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra R Ω] (h : finrank R M = 2) (f : M →ₗ[R] M) :
    ∃ α β : Ω, f.charpoly.map (algebraMap R Ω) = (X - C α) * (X - C β) ∧
      algebraMap R Ω (LinearMap.det f) = α * β ∧ algebraMap R Ω (trace R M f) = α + β := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root
    (X ^ 2 - C (algebraMap R Ω (trace R M f)) * X + C (algebraMap R Ω (LinearMap.det f))) (by
      have h2 : (X ^ 2 - C (algebraMap R Ω (trace R M f)) * X +
          C (algebraMap R Ω (LinearMap.det f))).degree = 2 := by compute_degree!
      rw [h2]; decide)
  simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hα
  have hd : algebraMap R Ω (LinearMap.det f) = α * (algebraMap R Ω (trace R M f) - α) := by
    linear_combination hα
  refine ⟨α, algebraMap R Ω (trace R M f) - α, ?_, hd, by ring⟩
  rw [charpoly_of_finrank_eq_two h]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, hd, C_mul, C_sub]
  ring

/-- **The trace of the square of an endomorphism of a free module of rank two**:
`tr(f²) = tr(f)² - 2 det(f)`, the trace of the Cayley–Hamilton identity
`f ^ 2 - tr(f) f + det(f) = 0`. -/
theorem trace_mul_self_of_finrank_eq_two (h : finrank R M = 2) (f : M →ₗ[R] M) :
    trace R M (f * f) = trace R M f ^ 2 - 2 * LinearMap.det f := by
  have hCH := congrArg (trace R M) (aeval_self_charpoly f)
  rw [charpoly_of_finrank_eq_two h] at hCH
  simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, map_zero, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, map_smul, trace_one, h, smul_eq_mul, sq] at hCH
  push_cast at hCH
  linear_combination hCH

/-- **The rank-two trace identity** (Chenevier, arXiv:0809.0415v2, Lemma 1.9). For endomorphisms
`f`, `g` of a free module of rank two with `f' * f = 1`,
`det f * tr (f' g) - tr f * tr g + tr (f g) = 0`. -/
theorem det_mul_trace_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two
    (h : finrank R M = 2) {f f' : M →ₗ[R] M} (hf : f' * f = 1) (g : M →ₗ[R] M) :
    LinearMap.det f * trace R M (f' * g) - trace R M f * trace R M g + trace R M (f * g) = 0 := by
  have hCH := aeval_self_charpoly f
  rw [charpoly_of_finrank_eq_two h] at hCH
  simp only [map_add, map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    map_pow] at hCH
  have key := congrArg (fun x ↦ trace R M (f' * x * g)) hCH
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, sq,
    ← mul_assoc, hf, one_mul, map_add, map_sub, map_smul, smul_eq_mul, mul_zero, zero_mul,
    map_zero] at key
  linear_combination key

/-- **Rank-two characteristic polynomials are trace and determinant.** Endomorphisms of free
modules of rank two have the same characteristic polynomial exactly when they have the same trace
and the same determinant; the basis-free form of `Matrix.charpoly_eq_charpoly_iff_fin_two`. -/
theorem charpoly_eq_charpoly_iff_of_finrank_eq_two {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] (hM : finrank R M = 2) (hN : finrank R N = 2)
    (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    f.charpoly = g.charpoly ↔ trace R M f = trace R N g ∧ LinearMap.det f = LinearMap.det g := by
  refine ⟨fun h ↦ ⟨trace_eq_of_charpoly_eq h, det_eq_of_charpoly_eq h⟩, fun ⟨ht, hd⟩ ↦ ?_⟩
  rw [charpoly_of_finrank_eq_two hM, charpoly_of_finrank_eq_two hN, ht, hd]

/-- **Involutions of determinant `-1` in rank two are the traceless ones.** For an involution `f`
of a free module of rank two, Cayley–Hamilton reads `tr(f) f = (1 + det f) • 1`, so `det f = -1`
exactly when `tr f = 0`. No hypothesis on `2` is needed. This is the basis-free form of
`Matrix.trace_smul_eq_one_add_det_smul_of_mul_self_eq_one_fin_two`, read through a basis. -/
theorem det_eq_neg_one_iff_trace_eq_zero_of_mul_self_eq_one (h : finrank R M = 2)
    {f : M →ₗ[R] M} (hf : f * f = 1) : LinearMap.det f = -1 ↔ trace R M f = 0 := by
  let b := Module.finBasisOfFinrankEq R M h
  have hA : toMatrix b b f * toMatrix b b f = 1 := by
    rw [← toMatrix_mul, hf, toMatrix_one]
  rw [← det_toMatrix b, trace_eq_matrix_trace R b]
  refine ⟨Matrix.trace_eq_zero_of_mul_self_eq_one_of_det_eq_neg_one_fin_two hA, fun htr ↦ ?_⟩
  -- Cayley–Hamilton for the involution: `0 = (1 + det f) • 1`, read at the entry `(0, 0)`.
  have key := Matrix.trace_smul_eq_one_add_det_smul_of_mul_self_eq_one_fin_two hA
  rw [htr, zero_smul] at key
  exact eq_neg_of_add_eq_zero_right (by simpa using (congrFun (congrFun key 0) 0).symm)

/-- **Involutions of determinant `-1` in rank two are those with characteristic polynomial
`X ^ 2 - 1`.** No hypothesis on `2` is needed. This is the basis-free form of
`Matrix.charpoly_eq_X_sq_sub_one_iff_of_mul_self_eq_one_fin_two`. -/
theorem charpoly_eq_X_sq_sub_one_iff_of_mul_self_eq_one (h : finrank R M = 2) {f : M →ₗ[R] M}
    (hf : f * f = 1) : f.charpoly = X ^ 2 - 1 ↔ LinearMap.det f = -1 := by
  let b := Module.finBasisOfFinrankEq R M h
  rw [← charpoly_toMatrix f b, ← det_toMatrix b]
  exact Matrix.charpoly_eq_X_sq_sub_one_iff_of_mul_self_eq_one_fin_two
    (by rw [← toMatrix_mul, hf, toMatrix_one])

end LinearMap

namespace Module.End

variable {O T : Type*} [CommRing O] [AddCommGroup T] [Module O T]

/-- On a rank-two module over a commutative ring, a determinant-one endomorphism
whose difference from the identity has determinant zero has square-zero difference. -/
theorem sub_one_sq_eq_zero_of_det_eq_one_of_det_sub_one_eq_zero
    (u : End O T) (hrank : finrank O T = 2) (hdet : LinearMap.det u = 1)
    (hd : LinearMap.det (u - 1) = 0) : (u - 1) ^ 2 = 0 := by
  nontriviality T
  have := Module.nontrivial O T
  have hne : LinearMap.det (u - 1) ≠ 1 := hd ▸ zero_ne_one
  have : Module.Free O T := LinearMap.free_of_det_ne_one hne
  have : Module.Finite O T := LinearMap.finite_of_det_ne_one hne
  have hchar := LinearMap.charpoly_of_finrank_eq_two hrank u
  -- Evaluating the characteristic polynomial at `1` gives `det (1 - u) = 2 - tr u`.
  have htr : LinearMap.trace O T u = 2 := by
    have h := LinearMap.eval_charpoly u 1
    rw [hchar, map_one, ← neg_sub u 1, ← neg_one_smul O, LinearMap.det_smul, hd, hdet] at h
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h
    linear_combination -h
  have hCH := LinearMap.aeval_self_charpoly u
  rw [hchar, htr, hdet] at hCH
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_one] at hCH
  rw [← hCH]
  noncomm_ring

end Module.End
