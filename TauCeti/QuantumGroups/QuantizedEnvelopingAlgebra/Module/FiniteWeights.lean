/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSums

/-!
# Weight modules with weights in finitely many cones, and with finitely many weights

Let `M` be a type-1 weight module over `U = QuantizedEnvelopingAlgebra D q`. If the weights of `M`
lie in finitely many cones `λ - Q⁺`, then every vector is killed by all long enough words in the
`Eᵢ`: a word of length `l` raises weights by a sum of `l` simple roots, and the simple roots are
linearly independent, so a long enough word leaves the cones.

If `M` has only finitely many weights, then it lies in Kashiwara's category `O_int`: the statement
on words in the `Eᵢ` applies, and the same argument applies to words in the `Fᵢ`. In particular a
finite-dimensional type-1 weight module lies in `O_int` when `q` is generic, because its weight
spaces are then independent.

The linear independence of the simple roots is part of `CartanDatum`. Without it both statements
can fail: finite-dimensional evaluation modules of quantum affine algebras without the degree
operator need not lie in `O_int`. In the two-dimensional evaluation module of quantum affine `sl₂`,
arbitrarily long words in `E₀` and `E₁` act by nonzero operators.

## Main results

* `IsTypeOneWeightModule.exists_forall_list_prod_e_smul_eq_zero`: in a type-1 weight module with
  weights in finitely many cones, every vector is killed by all long enough words in the `Eᵢ`.
* `IsTypeOneWeightModule.inOint_of_finite_setOf_weightSpace_ne_bot`: a type-1 weight module with
  finitely many weights lies in `O_int`, for every `q`.
* `IsTypeOneWeightModule.inOint_of_finite_of_isGenericQuantumParameter`: for generic `q`, a
  finite-dimensional type-1 weight module lies in `O_int`.

All are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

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

/-- In a type-1 weight module with weights in finitely many cones `λ - Q⁺`, every vector is killed
by all long enough words in the `Eᵢ`. -/
theorem IsTypeOneWeightModule.exists_forall_list_prod_e_smul_eq_zero
    (hM : IsTypeOneWeightModule D q M) {S : Set X} (hS : S.Finite)
    (hcone : ∀ mu, weightSpace D q M mu ≠ ⊥ →
      ∃ lam ∈ S, lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) (m : M) :
    ∃ l : ℕ, ∀ w : List ι, l ≤ w.length → (w.map (e D q)).prod • m = 0 := by
  refine hM.exists_forall_list_prod_smul_eq_zero (e D q) (fun mu m hm => ?_) m
  obtain ⟨l, hl⟩ := D.linearIndependent_root.exists_forall_add_sum_map_notMem hS mu
  refine ⟨l, fun w hw => by_contra fun h0 => ?_⟩
  obtain ⟨lam, hlam, hsub⟩ := hcone _ ((Submodule.ne_bot_iff _).mpr
    ⟨_, list_prod_e_smul_mem_weightSpace hm w, h0⟩)
  -- Extend `w` by a word `v` of simple roots that leads to `λ`.
  obtain ⟨u, hu, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure hsub
  obtain ⟨v, rfl⟩ : u ∈ Set.range (List.map D.root) := by
    rw [Set.range_list_map, Set.mem_ofPred_eq]
    exact hu
  refine hl (w ++ v) (hw.trans (by simp)) ?_
  rw [List.map_append, List.sum_append, hsum, ← add_assoc, add_sub_cancel]
  exact hlam

/-- **A type-1 weight module with finitely many weights lies in `O_int`**, for every `q`. -/
theorem IsTypeOneWeightModule.inOint_of_finite_setOf_weightSpace_ne_bot
    (hM : IsTypeOneWeightModule D q M)
    (hfin : {lam : X | weightSpace D q M lam ≠ ⊥}.Finite) : InOint D q M := by
  have he := hM.exists_forall_list_prod_e_smul_eq_zero hfin fun mu h =>
    ⟨mu, h, by rw [sub_self]; exact zero_mem _⟩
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
