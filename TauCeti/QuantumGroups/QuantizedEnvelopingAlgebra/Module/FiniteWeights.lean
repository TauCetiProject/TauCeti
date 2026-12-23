/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSums

/-!
# Weight modules with finitely many weights

Let `M` be a type-1 weight module over `U = QuantizedEnvelopingAlgebra D q`. If `M` has only
finitely many weights, then it lies in Kashiwara's category `O_int`: a word of length `l` in the
`Eᵢ` raises weights by a sum of `l` simple roots, the simple roots are linearly independent, so
sums of different lengths are different and a long enough word leaves the set of weights. The same
argument applies to words in the `Fᵢ`. In particular a finite-dimensional type-1 weight module lies
in `O_int` when `q` is generic, because its weight spaces are then independent.

The linear independence of the simple roots is part of `CartanDatum`. Without it the statement
can fail: finite-dimensional evaluation modules of quantum affine algebras without the degree
operator need not lie in `O_int`. In the two-dimensional evaluation module of quantum affine `sl₂`,
arbitrarily long words in `E₀` and `E₁` act by nonzero operators.

## Main results

* `IsTypeOneWeightModule.inOint_of_finite_setOf_weightSpace_ne_bot`: a type-1 weight module with
  finitely many weights lies in `O_int`, for every `q`.
* `IsTypeOneWeightModule.inOint_of_finite_of_isGenericQuantumParameter`: for generic `q`, a
  finite-dimensional type-1 weight module lies in `O_int`.

Both are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

## References

* M. Kashiwara, *On crystal bases*, CMS Conf. Proc. 16 (1995), 155–197.
-/

public section

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- **A type-1 weight module with finitely many weights lies in `O_int`**, for every `q`. -/
theorem IsTypeOneWeightModule.inOint_of_finite_setOf_weightSpace_ne_bot
    (hM : IsTypeOneWeightModule D q M)
    (hfin : {lam : X | weightSpace D q M lam ≠ ⊥}.Finite) : InOint D q M := by
  have he := hM.exists_forall_list_prod_smul_eq_zero (e D q) fun lam m hm => by
    obtain ⟨l, hl⟩ := D.linearIndependent_root.exists_forall_add_sum_map_notMem hfin lam
    exact ⟨l, fun w hw => (Submodule.eq_bot_iff _).mp (not_not.mp (hl w hw)) _
      (list_prod_e_smul_mem_weightSpace hm w)⟩
  have hf := hM.exists_forall_list_prod_smul_eq_zero (f D q) fun lam m hm => by
    obtain ⟨l, hl⟩ := D.linearIndependent_root.exists_forall_add_sum_map_notMem
      (hfin.preimage neg_injective.injOn) (-lam)
    refine ⟨l, fun w hw => (Submodule.eq_bot_iff _).mp (not_not.mp fun h => hl w hw ?_) _
      (list_prod_f_smul_mem_weightSpace hm w)⟩
    rwa [Set.mem_preimage, neg_add, neg_neg, ← sub_eq_add_neg]
  refine .mk (.mk hM (fun i m => ?_) fun i m => ?_) fun m => ?_
  · obtain ⟨l, hl⟩ := he m
    exact ⟨l, by simpa using hl (List.replicate l i) (by simp)⟩
  · obtain ⟨l, hl⟩ := hf m
    exact ⟨l, by simpa using hl (List.replicate l i) (by simp)⟩
  · obtain ⟨l, hl⟩ := he m
    exact ⟨l, fun w hw => hl w hw.ge⟩

/-- **A finite-dimensional type-1 weight module lies in `O_int`** when `q` is generic. -/
theorem IsTypeOneWeightModule.inOint_of_finite_of_isGenericQuantumParameter [Module.Finite K M]
    (hq : IsGenericQuantumParameter q) (hM : IsTypeOneWeightModule D q M) : InOint D q M :=
  hM.inOint_of_finite_setOf_weightSpace_ne_bot
    (WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq))

end QuantizedEnvelopingAlgebra

end TauCeti
