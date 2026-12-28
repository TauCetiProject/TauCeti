/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Determinants of finite-rank perturbations of scalars

The **Weinstein–Aronszajn identity** with a scalar: for linear maps `X : F' →ₗ[R] F` and
`Y : F →ₗ[R] F'` between free modules of finite ranks `m ≤ n`,
`det (a • 1 + X ∘ₗ Y) = a ^ (n - m) * det (a • 1 + Y ∘ₗ X)`
(`LinearMap.det_smul_one_add_comp_comm`). It holds for every scalar `a`, including `a = 0`; for
`a = 1` it is `LinearMap.det_one_add_comp_comm`. The proof evaluates Mathlib's comparison of
characteristic polynomials `Matrix.charpoly_mul_comm_of_le` at `a`.

A sum of `m` rank-one endomorphisms factors through `Rᵐ`, which gives the **matrix determinant
lemma**: on a free module of finite rank `n ≥ m`,
`det (a • 1 + ∑ i, (φ i).smulRight (u i)) = a ^ (n - m) * det (a • 1 + (φ i (u j))ᵢⱼ)`
(`LinearMap.det_smul_one_add_sum_smulRight`), where the determinant on the right is that of an
`m × m` matrix. For a single rank-one endomorphism it reads
`det (a • 1 + φ.smulRight u) = a ^ (n - 1) * (a + φ u)`
(`LinearMap.det_smul_one_add_smulRight`). For `a = 0` this says that a rank-one endomorphism has
determinant `0` in rank at least two and `φ u` in rank one.

If `f` is an endomorphism of a finite free module over a commutative ring and every difference
`v - f v` lies in the span of a vector `x`, then `f x = det(f) • x`. So over a field the
determinant character is the normal character for the action on polynomial functions of an element
fixing a hyperplane pointwise.

The calculation uses the rank-one instance of the Weinstein–Aronszajn identity
`LinearMap.det_one_add_comp_comm`.
-/

public section

namespace LinearMap

section Span

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- If an endomorphism of a finite free module is the identity modulo the span of a vector, it
multiplies that vector by its determinant. -/
theorem apply_eq_det_smul_of_sub_mem_span (f : M →ₗ[R] M) {x : M}
    (hf : ∀ v, v - f v ∈ R ∙ x) : f x = LinearMap.det f • x := by
  -- `f - 1` has values in the span of `x`, so it factors through `a ↦ a • x`.
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_comp_eq_of_range_le (a := f - 1)
    (b := toSpanSingleton R M x) (by
      rintro _ ⟨v, rfl⟩
      rw [range_toSpanSingleton, ← Submodule.neg_mem_iff]
      simpa using hf v)
  have hrepr : f = 1 + (toSpanSingleton R M x).comp ψ := by
    rw [hψ, add_sub_cancel]
  have hd : LinearMap.det f = 1 + ψ x := by
    rw [hrepr, det_one_add_comp_comm]
    simp
  rw [hd, add_smul, one_smul]
  simpa using LinearMap.congr_fun hrepr x

end Span

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]

/-- The **Weinstein–Aronszajn identity** with a scalar: for linear maps `X : F' →ₗ[R] F` and
`Y : F →ₗ[R] F'` between free modules of finite ranks `m ≤ n`,
`det (a • 1 + X ∘ₗ Y) = a ^ (n - m) * det (a • 1 + Y ∘ₗ X)`. No invertibility of `a` is needed. -/
theorem det_smul_one_add_comp_comm {F F' : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [AddCommGroup F'] [Module R F'] [Module.Free R F'] [Module.Finite R F']
    (h : Module.finrank R F' ≤ Module.finrank R F) (a : R) (X : F' →ₗ[R] F) (Y : F →ₗ[R] F') :
    LinearMap.det (a • 1 + X ∘ₗ Y) =
      a ^ (Module.finrank R F - Module.finrank R F') * LinearMap.det (a • 1 + Y ∘ₗ X) := by
  classical
  nontriviality R
  by_cases hF : Module.Finite R F
  swap
  · -- If `F` is not finite, then `F' = 0` and both determinants are `1` by convention.
    rw [Module.finrank_of_not_finite hF, Nat.le_zero] at h
    have : Subsingleton F' := (Module.finrank_eq_zero_iff_of_free R F').1 h
    rw [Module.finrank_of_not_finite hF, Nat.zero_sub, pow_zero, one_mul,
      det_eq_one_of_not_module_finite hF, det_eq_one_of_subsingleton]
  let b := Module.Free.chooseBasis R F
  let b' := Module.Free.chooseBasis R F'
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b'] at h ⊢
  -- `det (a • 1 + X ∘ₗ Y)` is the characteristic polynomial of `-X ∘ₗ Y` at `a`.
  have h' := congr(Polynomial.eval a $(Matrix.charpoly_mul_comm_of_le
    (-toMatrix b' b X) (toMatrix b b' Y) h))
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Matrix.eval_charpoly,
    Matrix.eval_charpoly] at h'
  rw [← det_toMatrix b, ← det_toMatrix b', map_add, map_add, map_smul, map_smul, toMatrix_one,
    toMatrix_one, toMatrix_comp b b' b, toMatrix_comp b' b b', Matrix.smul_one_eq_diagonal,
    Matrix.smul_one_eq_diagonal]
  simpa using h'

/-- The **matrix determinant lemma** for a scalar plus a sum of rank-one endomorphisms: on a free
module of finite rank `n`, for families `φ` and `u` of `m ≤ n` linear forms and vectors,
`det (a • 1 + ∑ i, (φ i).smulRight (u i)) = a ^ (n - m) * det (a • 1 + (φ i (u j))ᵢⱼ)`, the second
determinant being that of an `m × m` matrix. No invertibility of `a` is needed. -/
theorem det_smul_one_add_sum_smulRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Fintype.card ι ≤ Module.finrank R M) (a : R) (φ : ι → Module.Dual R M) (u : ι → M) :
    LinearMap.det (a • 1 + ∑ i, (φ i).smulRight (u i)) =
      a ^ (Module.finrank R M - Fintype.card ι) *
        (a • 1 + Matrix.of fun i j => φ i (u j)).det := by
  nontriviality R
  have hsum : ∑ i, (φ i).smulRight (u i) = Fintype.linearCombination R u ∘ₗ LinearMap.pi φ := by
    ext v
    simp [Fintype.linearCombination_apply]
  rw [hsum, det_smul_one_add_comp_comm (by simpa using h), Module.finrank_fintype_fun_eq_card,
    ← det_toMatrix']
  congr 2
  ext i j
  simp [toMatrix'_apply, Matrix.one_apply, Pi.single_apply]

/-- The **matrix determinant lemma** for a scalar plus a rank-one endomorphism: on a free module of
positive finite rank `n`, `det (a • 1 + φ.smulRight u) = a ^ (n - 1) * (a + φ u)`. No
invertibility of `a` is needed. -/
theorem det_smul_one_add_smulRight (hM : 0 < Module.finrank R M) (a : R) (φ : Module.Dual R M)
    (u : M) : LinearMap.det (a • 1 + φ.smulRight u) = a ^ (Module.finrank R M - 1) * (a + φ u) := by
  simpa using det_smul_one_add_sum_smulRight (ι := Unit) (by simpa using Nat.succ_le_of_lt hM) a
    (fun _ => φ) fun _ => u

end CommRing

end LinearMap
