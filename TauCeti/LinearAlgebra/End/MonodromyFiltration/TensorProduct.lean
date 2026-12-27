/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.TensorProduct
import TauCeti.LinearAlgebra.End.JordanChain.Sl2
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Sl2

/-!
# The monodromy filtration of a tensor product

Let `N` and `N'` be nilpotent endomorphisms of finite-dimensional vector spaces `V` and `V'` over a
field of characteristic zero. The monodromy filtration of `N ⊗ 1 + 1 ⊗ N'` on `V ⊗ V'`, the
monodromy operator of a tensor product of Weil–Deligne representations, is the tensor product of
the monodromy filtrations:

`M_a(N ⊗ 1 + 1 ⊗ N') = ∑_b M_b(N) ⊗ M_(a - b)(N')`

(Deligne, *Weil II*, (1.6.9)). The proof goes through `𝔰𝔩₂`. If the lowering element of a triple
`(h, e, f)` acts on a finite-dimensional module as `N`, then the monodromy filtration of `N` is the
filtration by the eigenvalues of `h` (`TauCeti.IsSl2TripleOrZero.monodromyFiltration_toEnd_f`),
which is compatible with tensor products. By the Jacobson–Morozov theorem for `𝔤𝔩(V)` every
nilpotent `N` arises in this way.

Characteristic zero is necessary: in characteristic `2`, for `N = N'` a Jordan block of length two,
`N ⊗ 1 + 1 ⊗ N'` has square `2 N ⊗ N' = 0`, so its monodromy filtration vanishes in degree `-2`,
while `M_(-1)(N) ⊗ M_(-1)(N') ≠ 0`.

## Main results

* `Module.End.monodromyFiltration_rTensor_add_lTensor`: the monodromy filtration of
  `N ⊗ 1 + 1 ⊗ N'`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6, (1.6.9).
-/

public section

open Module LieModule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Module.End

variable {K V V' : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  {N : End K V} {N' : End K V'}

open TauCeti

/-- **The monodromy filtration of a tensor product.** For nilpotent `N` and `N'`, in characteristic
zero, the step `a` of the monodromy filtration of `N ⊗ 1 + 1 ⊗ N'` is the sum over `b` of the images
of `M_b(N) ⊗ M_(a - b)(N')`. -/
theorem monodromyFiltration_rTensor_add_lTensor (hN : IsNilpotent N) (hN' : IsNilpotent N')
    (a : ℤ) :
    monodromyFiltration (N.rTensor V' + N'.lTensor V : End K (V ⊗[K] V')) a =
      ⨆ b : ℤ, Submodule.map₂ (TensorProduct.mk K V V') (N.monodromyFiltration b)
        (N'.monodromyFiltration (a - b)) := by
  obtain ⟨h, e, t⟩ := exists_isSl2TripleOrZero hN
  obtain ⟨h', e', t'⟩ := exists_isSl2TripleOrZero hN'
  let := LieRingModule.compLieHom V (t.toLieHom K)
  let := LieRingModule.compLieHom V' (t'.toLieHom K)
  have := LieModule.compLieHom (R := K) V (t.toLieHom K)
  have := LieModule.compLieHom (R := K) V' (t'.toLieHom K)
  have s := isSl2TripleOrZero_single (R := K) (zero_ne_one : (0 : Fin 2) ≠ 1)
  have hf : toEnd K _ V (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) = N :=
    LinearMap.ext fun v ↦ by simp [LieRingModule.compLieHom_apply]
  have hf' :
      toEnd K _ V' (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K)) = N' :=
    LinearMap.ext fun v ↦ by simp [LieRingModule.compLieHom_apply]
  have key := s.weightFiltration_tensorProduct_eq_iSup_map₂ (K := K) (M := V) (N := V') a
  simp only [← s.monodromyFiltration_toEnd_f, hf, hf'] at key
  rw [← key]
  congr 1
  refine TensorProduct.ext' fun v v' ↦ ?_
  rw [toEnd_apply_apply, TensorProduct.LieModule.lie_tmul_right, ← toEnd_apply_apply K,
    ← toEnd_apply_apply K, hf, hf', LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul]

end Module.End
