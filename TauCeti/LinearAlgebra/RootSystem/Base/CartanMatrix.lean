/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The Cartan matrix of a crystallographic root pairing

Mathlib's `RootPairing.Base.cartanMatrix_nondegenerate` assumes that the roots and the coroots span
the two modules, and that the coefficient ring is a domain. This file proves that the Cartan matrix
of a base of a finite crystallographic root pairing over a commutative ring of characteristic zero
is nondegenerate without these assumptions. For a root datum, there may be a central torus, as for
`GLₙ`, and the two lattices need not be free.

## Main results

* `RootPairing.Base.cartanMatrix_apply_int`: the entries of the Cartan matrix of an integral root
  datum are pairings.
* `RootPairing.Base.cartanMatrix_nondegenerate'`: the Cartan matrix is nondegenerate, without
  the assumptions that the roots and the coroots span and that the ring is a domain.
-/

public section

namespace RootPairing.Base

/-- The entries of the Cartan matrix of an integral root datum are the pairings of simple roots and
coroots. -/
theorem cartanMatrix_apply_int {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) (i j : b.support) :
    b.cartanMatrix i j = P.pairing i j := by
  simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j

/-- **The Cartan matrix of a finite crystallographic root pairing over a commutative ring of
characteristic zero is nondegenerate.** Unlike in `RootPairing.Base.cartanMatrix_nondegenerate`, the
roots and the coroots need not span the two modules, and the ring need not be a domain. -/
theorem cartanMatrix_nondegenerate' {ι R M N : Type*} [Finite ι] [CommRing R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base) :
    b.cartanMatrix.Nondegenerate := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine Matrix.nondegenerate_iff_det_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- `y = ∑ vⱼ αⱼ^∨` is killed by all simple roots, hence by all roots.
  let y : N := ∑ j : b.support, (v j : R) • P.coroot j
  have hsimple (i : b.support) : P.toLinearMap (P.root i) y = 0 := by
    have h : ((b.cartanMatrix.mulVec v i : ℤ) : R) = 0 := by rw [hv, Pi.zero_apply, Int.cast_zero]
    simpa [y, Matrix.mulVec, dotProduct, mul_comm, P.root_coroot_eq_pairing,
      ← b.algebraMap_cartanMatrixIn_apply ℤ] using h
  have hroot : P.rootSpan R ≤ LinearMap.ker (P.toLinearMap.flip y) := by
    rw [← b.span_root_support, Submodule.span_le]
    rintro - ⟨i, hi, rfl⟩
    exact hsimple ⟨i, hi⟩
  have hy (k : ι) : P.root' k y = 0 := hroot (Submodule.subset_span ⟨k, rfl⟩)
  -- `nⱼ αⱼ = 2 ∑ₖ ⟨αₖ, αⱼ^∨⟩ αₖ` with a positive integer `nⱼ`, so
  -- `∑ⱼ vⱼ nⱼ αⱼ = 2 ∑ₖ ⟨αₖ, y⟩ αₖ = 0`.
  let n (j : ι) : ℤ := ∑ k, P.pairingIn ℤ k j * P.pairingIn ℤ k j
  have hn (j : ι) : n j ≠ 0 :=
    (Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ⟨j, Finset.mem_univ _, by simp⟩).ne'
  have hnj (j : ι) : (n j : R) • P.root j = 2 • P.CoPolarization (P.coroot j) := by
    rw [← P.corootForm_self_smul_root]
    simp [n, P.corootForm_apply_apply, ← P.algebraMap_pairingIn ℤ]
  have h0 : ∑ j : b.support, ((v j * n j : ℤ) : R) • P.root j = 0 := by
    calc _ = 2 • P.CoPolarization y := by
          simp only [Int.cast_mul, mul_smul, hnj, y, map_sum, map_smul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      _ = 0 := by simp [P.CoPolarization_apply, hy]
  refine hv0 <| funext fun j ↦ ?_
  have h := Fintype.linearIndependent_iff.mp b.linearIndepOn_root.linearIndependent _ h0 j
  exact (mul_eq_zero.mp (Int.cast_eq_zero.mp h)).resolve_right (hn j)

end RootPairing.Base
