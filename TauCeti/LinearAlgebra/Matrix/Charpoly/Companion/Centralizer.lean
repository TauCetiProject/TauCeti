/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

import TauCeti.LinearAlgebra.Matrix.CyclicVector

/-!
# The centralizer of a companion matrix

Let `p` be a polynomial of positive natural degree `d`. The companion matrix of `p` sends the
standard basis vector `e_k` to `e_(k+1)` for `k + 1 < d`, so `p.companion ^ k *ᵥ e₀ = e_k` for
`k < d`, and `e₀` is a cyclic vector. Hence, over a commutative ring, the centralizer of a
companion matrix is the algebra of polynomials in it, by
`Matrix.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top`. No field and no monic
polynomial is needed.

## Main results

* `Polynomial.companion_pow_mulVec_single_zero`: `p.companion ^ k *ᵥ e₀ = e_k` for
  `k < p.natDegree`.
* `Polynomial.span_pow_companion_mulVec_single_eq_top`: the first standard basis vector is a
  cyclic vector of the companion matrix.
* `Polynomial.centralizer_companion_eq_adjoin`: the centralizer of a companion matrix is the
  algebra of polynomials in it.
-/

public section

namespace Polynomial

open Matrix

section Ring

variable {R : Type*} [Ring R] {p : R[X]}

/-- **The orbit of the first standard basis vector under a companion matrix.** For
`k < p.natDegree`, the matrix `p.companion ^ k` sends the first standard basis vector `e₀` to the
`k`-th standard basis vector `e_k`. -/
theorem companion_pow_mulVec_single_zero (hd : 0 < p.natDegree) {k : ℕ} (hk : k < p.natDegree) :
    (p.companion ^ k) *ᵥ Pi.single ⟨0, hd⟩ 1 = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero => rw [pow_zero, one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega), mulVec_single_one]
    ext i
    simp [Pi.single_apply, Fin.ext_iff, hk.ne]

/-- **The first standard basis vector is a cyclic vector of the companion matrix.** For a
polynomial `p` of positive natural degree, the vectors `p.companion ^ k *ᵥ e₀`, `k : ℕ`, span
`Fin p.natDegree → R`. -/
theorem span_pow_companion_mulVec_single_eq_top (hd : 0 < p.natDegree) :
    Submodule.span R (Set.range fun k : ℕ ↦ (p.companion ^ k) *ᵥ Pi.single ⟨0, hd⟩ 1) = ⊤ := by
  refine top_unique ((Pi.basisFun R _).span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  exact ⟨j, by simp [companion_pow_mulVec_single_zero hd j.isLt]⟩

end Ring

/-- **The centralizer of a companion matrix** is the subalgebra of polynomials in it. The
polynomial `p` need not be monic. -/
theorem centralizer_companion_eq_adjoin {R : Type*} [CommRing R] (p : R[X]) :
    Subalgebra.centralizer R {p.companion} = Algebra.adjoin R {p.companion} := by
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · have : IsEmpty (Fin p.natDegree) := by rw [hd]; infer_instance
    exact p.companion.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top (v := 0)
      (Subsingleton.elim _ _)
  · exact p.companion.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top
      (span_pow_companion_mulVec_single_eq_top hd)

end Polynomial
