/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Determinants of rank-one perturbations of scalars

The **matrix determinant lemma** for a scalar plus a rank-one endomorphism: on a free module of
positive finite rank `n`, `det (a • 1 + φ.smulRight u) = a ^ (n - 1) * (a + φ u)`
(`LinearMap.det_smul_one_add_smulRight`). It holds for every scalar `a`, including `a = 0`, where
it says that a rank-one endomorphism has determinant `0` in rank at least two and `φ u` in rank
one. The proof evaluates Mathlib's characteristic polynomial of a rank-one matrix,
`Matrix.charpoly_vecMulVec`, at `-a`.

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

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On a projective module, an endomorphism that is the identity modulo the span of `x`
differs from the identity by a linear form times `x`. -/
theorem exists_apply_eq_add_smul_of_sub_mem_span [Module.Projective R M] (f : M →ₗ[R] M)
    {x : M} (hf : ∀ v, v - f v ∈ R ∙ x) :
    ∃ ψ : Module.Dual R M, ∀ v, f v = v + ψ v • x := by
  -- `f - 1` has values in the span of `x`, so it factors through `a ↦ a • x`.
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_comp_eq_of_range_le (a := f - 1)
    (b := toSpanSingleton R M x) (by
      rintro _ ⟨v, rfl⟩
      rw [range_toSpanSingleton, ← Submodule.neg_mem_iff]
      simpa using hf v)
  refine ⟨ψ, fun v ↦ ?_⟩
  have h := LinearMap.congr_fun hψ v
  simpa [eq_sub_iff_add_eq, add_comm, eq_comm] using h

variable [Module.Free R M] [Module.Finite R M]

/-- If an endomorphism of a finite free module is the identity modulo the span of a vector, it
multiplies that vector by its determinant. -/
theorem apply_eq_det_smul_of_sub_mem_span (f : M →ₗ[R] M) {x : M}
    (hf : ∀ v, v - f v ∈ R ∙ x) : f x = LinearMap.det f • x := by
  obtain ⟨ψ, hψ⟩ := f.exists_apply_eq_add_smul_of_sub_mem_span hf
  have hrepr : f = 1 + (toSpanSingleton R M x).comp ψ := LinearMap.ext hψ
  have hd : LinearMap.det f = 1 + ψ x := by
    rw [hrepr, det_one_add_comp_comm]
    simp
  rw [hd, add_smul, one_smul]
  exact hψ x

end Span

section CommRing

variable {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- The **matrix determinant lemma** for a scalar plus a rank-one endomorphism: on a free module of
positive finite rank `n`, `det (a • 1 + φ.smulRight u) = a ^ (n - 1) * (a + φ u)`. No
invertibility of `a` is needed. -/
theorem det_smul_one_add_smulRight (hM : 0 < Module.finrank R M) (a : R) (φ : Module.Dual R M)
    (u : M) : LinearMap.det (a • 1 + φ.smulRight u) = a ^ (Module.finrank R M - 1) * (a + φ u) := by
  classical
  let b := Module.Free.chooseBasis R M
  have hdot : b.repr u ⬝ᵥ (φ ∘ b) = φ u := by
    conv_rhs => rw [← b.sum_repr u, map_sum]
    simp [dotProduct]
  rw [← det_toMatrix b, map_add, map_smul, toMatrix_one, toMatrix_smulRight]
  set V := Matrix.vecMulVec (b.repr u) (φ ∘ b)
  -- `det (a • 1 + V)` is, up to the sign `(-1) ^ n`, the characteristic polynomial of `V` at `-a`.
  have h := V.eval_charpoly (-a)
  rw [Matrix.charpoly_vecMulVec, hdot] at h
  have hdet : (a • (1 : Matrix _ _ R) + V).det =
      (-1) ^ Fintype.card (Module.Free.ChooseBasisIndex R M) * (Matrix.scalar _ (-a) - V).det := by
    rw [← Matrix.det_neg]
    congr 1
    simp [Matrix.smul_one_eq_diagonal, add_comm, sub_eq_add_neg]
  rw [hdet, ← h, ← Module.finrank_eq_card_chooseBasisIndex]
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank R M = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hM).symm⟩
  rw [hk]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_smul,
    smul_eq_mul, add_tsub_cancel_right]
  have hsq : ((-1 : R) ^ k) ^ 2 = 1 := by simp [← pow_mul]
  rw [neg_pow, neg_pow a k, pow_succ]
  linear_combination (a ^ k * (a + φ u)) * hsq

end CommRing

end LinearMap
