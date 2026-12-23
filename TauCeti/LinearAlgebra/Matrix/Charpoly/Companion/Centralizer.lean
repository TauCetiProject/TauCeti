/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion

import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.LinearAlgebra.End.CyclicVector

/-!
# The centralizer of a matrix with a cyclic vector

Over a commutative semiring `R`, let `A` be a square matrix with a cyclic vector `v`: the vectors
`A ^ k *ᵥ v`, `k : ℕ`, span `n → R`. Then every matrix commuting with `A` is a polynomial in `A`,
so the centralizer of `A` is the commutative subalgebra `R[A]`. The first standard basis vector is
a cyclic vector of a companion matrix, so the centralizer of a companion matrix is the algebra of
polynomials in it. No field and no monic polynomial is needed.

## Main results

* `Matrix.exists_aeval_eq_of_commute_of_span_pow_mulVec_eq_top`: a matrix commuting with a matrix
  `A` with a cyclic vector is `aeval A q` for a polynomial `q`.
* `Matrix.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top`: the centralizer of such an
  `A` is `R[A]`.
* `Polynomial.span_pow_companion_mulVec_single_eq_top`: the first standard basis vector is a
  cyclic vector of the companion matrix.
* `Polynomial.centralizer_companion_eq_adjoin`: the centralizer of a companion matrix is the
  algebra of polynomials in it.

## References

The matrix statements are the case `M = n → R` of
`Module.End.centralizer_singleton_eq_adjoin_of_span_pow_eq_top`, transported along
`Matrix.toLinAlgEquiv'`.
-/

public section

namespace Matrix

open Polynomial

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- **A matrix commuting with a matrix with a cyclic vector is a polynomial in it.** If the vectors
`A ^ k *ᵥ v`, `k : ℕ`, span `n → R` and `N` commutes with `A`, then `N = aeval A q` for some
polynomial `q`. -/
theorem exists_aeval_eq_of_commute_of_span_pow_mulVec_eq_top (A : Matrix n n R) {v : n → R}
    (hv : Submodule.span R (Set.range fun k : ℕ ↦ (A ^ k) *ᵥ v) = ⊤) {N : Matrix n n R}
    (hN : Commute A N) : ∃ q : R[X], aeval A q = N := by
  have hv' : Submodule.span R (Set.range fun k : ℕ ↦ (toLinAlgEquiv' A ^ k) v) = ⊤ := by
    simpa only [← map_pow, toLinAlgEquiv'_apply] using hv
  obtain ⟨q, hq⟩ :=
    Module.End.exists_aeval_eq_of_commute_of_span_pow_eq_top hv' (hN.map toLinAlgEquiv')
  refine ⟨q, toLinAlgEquiv'.injective ?_⟩
  rw [← hq, aeval_algEquiv, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

/-- **The centralizer of a matrix with a cyclic vector** is the subalgebra `R[A]` of polynomials
in `A`, when the vectors `A ^ k *ᵥ v`, `k : ℕ`, span `n → R`. -/
theorem centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top (A : Matrix n n R)
    {v : n → R} (hv : Submodule.span R (Set.range fun k : ℕ ↦ (A ^ k) *ᵥ v) = ⊤) :
    Subalgebra.centralizer R {A} = Algebra.adjoin R {A} := by
  refine le_antisymm (fun N hN ↦ ?_) (Algebra.adjoin_le ?_)
  · obtain ⟨q, rfl⟩ := A.exists_aeval_eq_of_commute_of_span_pow_mulVec_eq_top hv
      (Subalgebra.mem_centralizer_singleton_iff.mp hN)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact AlgHom.mem_range_self _ q
  · exact Set.singleton_subset_iff.2 (Subalgebra.mem_centralizer_singleton_iff.2 (Commute.refl A))

end Matrix

namespace Polynomial

open Matrix

variable {R : Type*} [CommRing R]

/-- **The first standard basis vector is a cyclic vector of the companion matrix.** For a
polynomial `p` of positive natural degree, the vectors `p.companion ^ k *ᵥ e₀`, `k : ℕ`, span
`Fin p.natDegree → R`. -/
theorem span_pow_companion_mulVec_single_eq_top {p : R[X]} (hd : 0 < p.natDegree) :
    Submodule.span R (Set.range fun k : ℕ ↦ (p.companion ^ k) *ᵥ Pi.single ⟨0, hd⟩ 1) = ⊤ := by
  have h (k : ℕ) (hk : k < p.natDegree) :
      (p.companion ^ k) *ᵥ Pi.single ⟨0, hd⟩ 1 = Pi.single ⟨k, hk⟩ 1 := by
    induction k with
    | zero => rw [pow_zero, one_mulVec]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih (by omega), mulVec_single_one]
      ext i
      simp [Pi.single_apply, Fin.ext_iff, hk.ne]
  refine top_unique ((Pi.basisFun R _).span_eq.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  exact ⟨j, by simp [h j j.isLt]⟩

/-- **The centralizer of a companion matrix** is the subalgebra of polynomials in it. The
polynomial `p` need not be monic. -/
theorem centralizer_companion_eq_adjoin (p : R[X]) :
    Subalgebra.centralizer R {p.companion} = Algebra.adjoin R {p.companion} := by
  rcases Nat.eq_zero_or_pos p.natDegree with hd | hd
  · have : IsEmpty (Fin p.natDegree) := by rw [hd]; infer_instance
    exact p.companion.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top (v := 0)
      (Subsingleton.elim _ _)
  · exact p.companion.centralizer_singleton_eq_adjoin_of_span_pow_mulVec_eq_top
      (span_pow_companion_mulVec_single_eq_top hd)

end Polynomial
