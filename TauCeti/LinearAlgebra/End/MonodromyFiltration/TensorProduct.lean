/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.WeightFiltration
public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
import TauCeti.Algebra.Lie.Sl2.Lefschetz
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.TensorProduct
import TauCeti.LinearAlgebra.End.JordanChain.Sl2
import TauCeti.LinearAlgebra.End.MonodromyFiltration.Grading

/-!
# The monodromy filtration of a tensor product

Let `N` and `N'` be nilpotent endomorphisms of finite-dimensional vector spaces `V` and `V'` over a
field of characteristic zero. The monodromy filtration of `N ⊗ 1 + 1 ⊗ N'` on `V ⊗ V'`, the
monodromy operator of a tensor product of Weil–Deligne representations, is the tensor product of
the monodromy filtrations:

`M_a(N ⊗ 1 + 1 ⊗ N') = ∑_b M_b(N) ⊗ M_(a - b)(N')`

(Deligne, *Weil II*, (1.6.9)). The proof goes through `𝔰𝔩₂`. If the lowering element `f` of a triple
`(h, e, f)` acts on a finite-dimensional module as `N`, then `N ^ k` maps the eigenspace of `h` at
`k` isomorphically onto the eigenspace at `-k`, so the monodromy filtration of `N` is the filtration
by the eigenvalues of `h`, `TauCeti.weightFiltration`, which is compatible with tensor products. By
the Jacobson–Morozov theorem for `𝔤𝔩(V)` every nilpotent `N` arises in this way.

Characteristic zero is necessary: in characteristic `2`, for `N = N'` a Jordan block of length two,
`N ⊗ 1 + 1 ⊗ N'` has square `2 N ⊗ N' = 0`, so its monodromy filtration vanishes in degree `-2`,
while `M_(-1)(N) ⊗ M_(-1)(N') ≠ 0`.

## Main results

* `TauCeti.IsSl2TripleOrZero.monodromyFiltration_toEnd_f`: the monodromy filtration of the lowering
  operator of a triple is the weight filtration of its neutral element.
* `Module.End.monodromyFiltration_rTensor_add_lTensor`: the monodromy filtration of
  `N ⊗ 1 + 1 ⊗ N'`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6, (1.6.9).
-/

public section

open Module LieModule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.IsSl2TripleOrZero

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
  {h e f : L}

/-- **The monodromy filtration is the weight filtration.** If the lowering element `f` of a
zero-inclusive `𝔰𝔩₂` triple acts on `M` as `N`, then the step `a` of the monodromy filtration of `N`
is the sum of the eigenspaces of the neutral element `h` at the integers `j ≤ a`. -/
theorem monodromyFiltration_toEnd_f (t : IsSl2TripleOrZero h e f) :
    (toEnd K L M f).monodromyFiltration = weightFiltration K h M := by
  have t' := t.map (toEnd K L M)
  have hbij (j : ℕ) := Sl2.bijOn_f_pow_eigenspace t'.lie_h_e_nsmul t'.lie_h_f_nsmul t'.lie_e_f j
  have hgr : (toEnd K L M f).IsMonodromyGrading 0
      fun j : ℤ ↦ (toEnd K L M h).eigenspace (j : K) := by
    refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((toEnd K L M h).eigenspaces_iSupIndep.comp Int.cast_injective)
      t.iSup_eigenspace_toEnd_intCast_eq_top, fun k ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using t.lie_mem_eigenspace_sub_two hx
    · rw [← SetLike.coe_subset_coe, Submodule.map_coe]
      simpa using (hbij j).image_eq.ge
    · rw [Submodule.disjoint_def]
      intro x hx hx0
      exact (hbij j).injOn (by simpa using hx) (zero_mem _) (by simpa using hx0)
  funext a
  rw [hgr.monodromyFiltration_eq_biSup_le, zero_add, weightFiltration_def]

end TauCeti.IsSl2TripleOrZero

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
