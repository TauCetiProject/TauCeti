/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# The Cartan matrix of an integral root datum

Mathlib's `RootPairing.Base.cartanMatrix_nondegenerate` assumes that the roots and the coroots span
the two modules. This file proves that the Cartan matrix of a base of a finite integral root datum
is nondegenerate without this assumption. The root datum may have a central torus, as for `GLₙ`, and
the two lattices need not be free.

## Main results

* `RootPairing.Base.cartanMatrix_apply_int`: the entries of the Cartan matrix are pairings.
* `RootPairing.Base.cartanMatrix_nondegenerate_int`: the Cartan matrix is nondegenerate.
-/

public section

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} (b : P.Base)

/-- The entries of the Cartan matrix of an integral root datum are the pairings of simple roots and
coroots. -/
theorem cartanMatrix_apply_int (i j : b.support) : b.cartanMatrix i j = P.pairing i j := by
  simpa using b.algebraMap_cartanMatrixIn_apply ℤ i j

/-- **The Cartan matrix of a finite integral root datum is nondegenerate.** The roots and the
coroots need not span the lattices. -/
theorem cartanMatrix_nondegenerate_int [Finite ι] : b.cartanMatrix.Nondegenerate := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine Matrix.nondegenerate_iff_det_ne_zero.mpr fun hdet ↦ ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  -- `v` gives an element of the span of the coroots killed by all simple roots, hence by all roots.
  let y : Y := ∑ j : b.support, v j • P.coroot j
  have hsimple (i : b.support) : P.toLinearMap (P.root i) y = 0 := by
    simpa [y, Matrix.mulVec, dotProduct, cartanMatrix_apply_int, mul_comm,
      P.root_coroot_eq_pairing] using congrFun hv i
  have hroot (i : ι) : P.toLinearMap (P.root i) y = 0 := by
    have hle : Submodule.span ℤ (P.root '' b.support) ≤
        LinearMap.ker (P.toLinearMap.flip y) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      exact hsimple ⟨j, hj⟩
    exact hle (b.root_mem_span_int i)
  have hy : y ∈ P.corootSpan ℤ :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hy0 : y = 0 := Submodule.disjoint_def.mp P.disjoint_corootSpan_ker_corootForm y hy <| by
    ext z
    simp [P.corootForm_apply_apply, RootPairing.root', hroot]
  exact hv0 <| funext <| Fintype.linearIndependent_iff.mp
    b.linearIndepOn_coroot.linearIndependent v hy0

end RootPairing.Base
