/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# The characteristic polynomial modulo an eigenline

For an eigenvector `y` of an endomorphism `T` of a finite-dimensional vector space `V`, with
eigenvalue `a`, the line `K ∙ y` is invariant and `T` acts on it as multiplication by `a`. By the
factorization of the characteristic polynomial along an invariant subspace and its quotient
(`LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`), the characteristic polynomial of
`T` is `X - C a` times that of the endomorphism induced on `V ⧸ K ∙ y`.

## Main results

* `LinearMap.charpoly_eq_X_sub_C_mul_charpoly_mapQ`: over a field, for an eigenvector `y` of `T`
  with eigenvalue `a`, `T.charpoly = (X - C a) * ((K ∙ y).mapQ (K ∙ y) T _).charpoly`.
-/

public section

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

open Polynomial Submodule in
/-- If `y` is an eigenvector of `T` with eigenvalue `a`, the characteristic polynomial of `T` is
`X - C a` times that of the endomorphism of `V ⧸ K ∙ y` induced by `T`. -/
theorem charpoly_eq_X_sub_C_mul_charpoly_mapQ {T : V →ₗ[K] V} {a : K} {y : V}
    (hy : Module.End.HasEigenvector T a y) (hL : (K ∙ y) ≤ (K ∙ y).comap T) :
    T.charpoly = (X - C a) * ((K ∙ y).mapQ (K ∙ y) T hL).charpoly := by
  -- On the eigenline, `T` restricts to multiplication by `a`.
  have hres : T.restrict (p := K ∙ y) (q := K ∙ y) hL = 0 - (-a) • 1 := by
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx
    simp [hy.apply_eq_smul, smul_comm c a]
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (K ∙ y) T hL, hres, charpoly_sub_smul,
    charpoly_zero, finrank_span_singleton hy.2]
  simp [sub_eq_add_neg]

end LinearMap
