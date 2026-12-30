/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis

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
* `RootPairing.Base.linearIndependent_of_apply_eq_pairing`: vectors and functionals that pair as the
  simple coroots and the simple roots are linearly independent, over a domain of characteristic
  zero.
-/

public section

open Module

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
  let y : N := ∑ j : b.support, v j • P.coroot j
  have hy (k : ι) : P.root' k y = 0 :=
    P.flip.coroot'_eq_zero_of_forall_mem_support b.flip (fun i hi ↦
      (b.root'_sum_zsmul_coroot v ⟨i, hi⟩).trans (by rw [hv, Pi.zero_apply, Int.cast_zero])) k
  -- `nⱼ αⱼ = 2 ∑ₖ ⟨αₖ, αⱼ^∨⟩ αₖ`, where the positive integer `nⱼ` is the length of `αⱼ^∨` for the
  -- coroot form, so `∑ⱼ vⱼ nⱼ αⱼ = 2 ∑ₖ ⟨αₖ, y⟩ αₖ = 0`.
  let B : P.flip.RootPositiveForm ℤ := P.flip.posRootForm ℤ
  have hnj (j : ι) : (B.rootLength j : R) • P.root j = 2 • P.CoPolarization (P.coroot j) := by
    rw [← P.corootForm_self_smul_root]
    -- The coroot form of `P` is by definition the root form of `P.flip`.
    exact congrArg (· • P.root j) (B.algebraMap_rootLength j)
  have h0 : ∑ j : b.support, ((v j * B.rootLength j : ℤ) : R) • P.root j = 0 := by
    calc _ = 2 • P.CoPolarization y := by
          simp only [Int.cast_mul, mul_smul, hnj, y, map_sum, map_zsmul, Finset.smul_sum,
            Int.cast_smul_eq_zsmul]
          exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _
      _ = 0 := by simp [P.CoPolarization_apply, hy]
  refine hv0 <| funext fun j ↦ ?_
  have h := Fintype.linearIndependent_iff.mp b.linearIndepOn_root.linearIndependent _ h0 j
  exact (mul_eq_zero.mp (Int.cast_eq_zero.mp h)).resolve_right (B.rootLength_pos j).ne'

/-- Over a domain of characteristic zero, vectors and functionals that pair by the pairings of the
simple coroots and the simple roots are linearly independent, because the Cartan matrix is
nondegenerate. -/
theorem linearIndependent_of_apply_eq_pairing {ι X Y : Type*} [Finite ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base) (K : Type*) [CommRing K] [IsDomain K]
    [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    {c : b.support → V} {a : b.support → Dual K V} (h : ∀ i j, a i (c j) = (P.pairing i j : K)) :
    LinearIndependent K c ∧ LinearIndependent K a := by
  classical
  let := Fintype.ofFinite b.support
  have hdet : (b.cartanMatrix.map (Int.cast : ℤ → K)).det ≠ 0 := by
    rw [← Int.coe_castRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using Matrix.nondegenerate_iff_det_ne_zero.mp b.cartanMatrix_nondegenerate'
  constructor
  · refine .of_comp (LinearMap.pi a) ?_
    convert Matrix.linearIndependent_cols_of_det_ne_zero hdet using 1
    ext j i
    simp [h, cartanMatrix_apply_int]
  · refine .of_comp (LinearMap.pi fun j ↦ Dual.eval K V (c j)) ?_
    convert Matrix.linearIndependent_rows_of_det_ne_zero hdet using 1
    ext i j
    simp [h, cartanMatrix_apply_int]

end RootPairing.Base
