/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

import TauCeti.LinearAlgebra.RootSystem.CoweightLattice

/-!
# The Cartan matrix of a crystallographic root pairing

Mathlib's `RootPairing.Base.cartanMatrix_nondegenerate` assumes that the roots and the coroots span
the two modules. This file proves that the Cartan matrix of a base of a finite crystallographic root
pairing over a domain of characteristic zero is nondegenerate without this assumption. For a root
datum, there may be a central torus, as for `GLₙ`, and the two lattices need not be free.

## Main results

* `RootPairing.Base.cartanMatrix_apply_int`: the entries of the Cartan matrix of an integral root
  datum are pairings.
* `RootPairing.Base.cartanMatrix_nondegenerate'`: the Cartan matrix is nondegenerate, without
  the assumption that the roots and the coroots span.
-/

public section

namespace RootPairing.Base

/-- The entries of the Cartan matrix of an integral root datum are the pairings of simple roots and
coroots. -/
theorem cartanMatrix_apply_int {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) (i j : b.support) :
    b.cartanMatrix i j = P.pairing i j := by
  simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j

/-- **The Cartan matrix of a finite crystallographic root pairing over a domain of characteristic
zero is nondegenerate.** Unlike in `RootPairing.Base.cartanMatrix_nondegenerate`, the roots and the
coroots need not span the two modules. -/
theorem cartanMatrix_nondegenerate' {ι R M N : Type*} [Finite ι] [CommRing R]
    [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base) :
    b.cartanMatrix.Nondegenerate := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine Matrix.nondegenerate_iff_det_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- `v` gives an element of the span of the coroots killed by all simple roots, hence by all roots.
  let y : N := ∑ j : b.support, (v j : R) • P.coroot j
  have hsimple (i : b.support) : P.toLinearMap (P.root i) y = 0 := by
    have h : ((b.cartanMatrix.mulVec v i : ℤ) : R) = 0 := by rw [hv, Pi.zero_apply, Int.cast_zero]
    simpa [y, Matrix.mulVec, dotProduct, mul_comm, P.root_coroot_eq_pairing,
      ← b.algebraMap_cartanMatrixIn_apply ℤ] using h
  have hy : y ∈ P.corootSpan R :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hroot : P.rootSpan R ≤ LinearMap.ker (P.toLinearMap.flip y) := by
    rw [← b.span_root_support, Submodule.span_le]
    rintro - ⟨i, hi, rfl⟩
    exact hsimple ⟨i, hi⟩
  have hy0 : y = 0 := Submodule.disjoint_def.mp P.disjoint_corootSpan_ker_toDualRootSpan y hy <|
    LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by simpa using hroot x.property
  exact hv0 <| funext fun j ↦ Int.cast_injective (α := R) <| by
    simpa using Fintype.linearIndependent_iff.mp b.linearIndepOn_coroot.linearIndependent
      (fun j ↦ (v j : R)) hy0 j

end RootPairing.Base
