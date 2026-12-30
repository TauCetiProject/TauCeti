/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Determinants of rank-one perturbations of scalars

A sum of `m` rank-one endomorphisms factors through `Rᵐ`, which gives the **matrix determinant
lemma**: on a free module of finite rank `n ≥ m`,
`det (a • 1 + ∑ i, (φ i).smulRight (u i)) = a ^ (n - m) * det (a • 1 + (φ i (u j))ᵢⱼ)`
(`LinearMap.det_smul_one_add_sum_smulRight`), where the determinant on the right is that of an
`m × m` matrix. This is the Weinstein–Aronszajn identity `LinearMap.det_smul_one_add_comp_comm`
for the two factors, and it holds for every scalar `a`, including `a = 0`. For a single rank-one
endomorphism it reads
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
