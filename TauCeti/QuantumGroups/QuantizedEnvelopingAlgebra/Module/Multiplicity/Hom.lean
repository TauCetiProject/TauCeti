/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.HighestWeight.Vector

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Simple

/-!
# Multiplicities as dimensions of spaces of homomorphisms

Let `q` be generic, let `M ≃ ⨁ₖ V(λₖ)` be a direct sum of modules `V(λₖ)` over the quantized
enveloping algebra `U` of a Cartan datum of any symmetrizable type, and let `ν` be a dominant
weight. The highest vectors of the summands with `λₖ = ν` are a basis of the space of vectors of
weight `ν` in `M` killed by every `Eᵢ`. This space is `Hom_U(V(ν), M)`, so its dimension is the
number of `k` with `λₖ = ν`. The sets of simple roots and of summands can be infinite.

## Main results

All names are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `highestWeightSpace_eq_span_of_linearEquiv_directSum`,
  `linearIndependent_highestVector_of_linearEquiv_directSum`: the highest vectors of the summands
  with `λₖ = ν` span the space of highest-weight vectors of weight `ν`, and are linearly
  independent.
* `rank_linearMap_irreducibleIntegrable_eq_mk_fiber`,
  `finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber`: `dim Hom_U(V(ν), M) = #{k | λₖ = ν}`,
  as cardinals and as natural numbers.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485, §1.3.
-/

public section

open Module DirectSum
open scoped Cardinal

namespace TauCeti.QuantizedEnvelopingAlgebra

universe w

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {κ : Type w} {wt : κ → X}

/-- For generic `q` and `g : M ≃ ⨁ₖ V(λₖ)`, the vectors of weight `ν` in `M` killed by every `Eᵢ`
are spanned by the highest vectors of the summands with `λₖ = ν`. -/
theorem highestWeightSpace_eq_span_of_linearEquiv_directSum [DecidableEq κ]
    (hq : IsGenericQuantumParameter q)
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) (nu : X) :
    highestWeightSpace D q M nu = Submodule.span K (Set.range fun k : {k // wt k = nu} =>
      g.symm (lof (QuantizedEnvelopingAlgebra D q) κ _ k.val (highestVector D q (wt k)))) := by
  classical
  refine le_antisymm (fun m hm => ?_) (Submodule.span_le.mpr ?_)
  · -- The components of `m` are multiples of the highest vectors, and zero if `λₖ ≠ ν`.
    have hgm := mem_highestWeightSpace.mp (LinearMap.map_mem_highestWeightSpace
      (N := ⨁ k, IrreducibleIntegrable D q (wt k)) g.toLinearMap hm)
    have hk (k : κ) : g m k ∈ highestWeightSpace D q (IrreducibleIntegrable D q (wt k)) nu :=
      (component (QuantizedEnvelopingAlgebra D q) κ _ k).map_mem_highestWeightSpace
        (mem_highestWeightSpace.mpr hgm)
    rw [← g.symm_apply_apply m, ← sum_support_of (g m), map_sum]
    refine Submodule.sum_mem _ fun k hks => ?_
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((IrreducibleIntegrable.forall_e_smul_eq_zero_iff hq).mp (mem_highestWeightSpace.mp (hk k)).2)
    have hnu : wt k = nu := by
      by_contra hne
      refine DFinsupp.mem_support_iff.mp hks (Submodule.disjoint_def.mp
        ((iSupIndep_weightSpace hq).pairwiseDisjoint hne) _ ?_ (mem_highestWeightSpace.mp (hk k)).1)
      rw [← hc]
      exact Submodule.smul_mem _ c highestVector_mem_weightSpace
    rw [← hc, ← lof_eq_of (QuantizedEnvelopingAlgebra D q), LinearMap.map_smul_of_tower,
      ← LinearEquiv.coe_toLinearMap, LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨k, hnu⟩, rfl⟩)
  · rintro _ ⟨⟨k, rfl⟩, rfl⟩
    exact (g.symm.toLinearMap ∘ₗ lof (QuantizedEnvelopingAlgebra D q) κ _ k
      ).map_mem_highestWeightSpace highestVector_mem_highestWeightSpace

/-- For `q ≠ 0`, `ν` dominant and `g : M ≃ ⨁ₖ V(λₖ)`, the highest vectors of the summands with
`λₖ = ν` are linearly independent. For generic `q` they are a basis of the space of vectors of
weight `ν` in `M` killed by every `Eᵢ`, by `highestWeightSpace_eq_span_of_linearEquiv_directSum`. -/
theorem linearIndependent_highestVector_of_linearEquiv_directSum [DecidableEq κ]
    (hq : q ≠ 0) (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k))
    {nu : X} (hnu : D.IsDominant nu) :
    LinearIndependent K fun k : {k // wt k = nu} =>
      g.symm (lof (QuantizedEnvelopingAlgebra D q) κ _ k.val (highestVector D q (wt k))) := by
  refine linearIndependent_iff'.mpr fun s c hc k hk => ?_
  -- Compare the components at `k`.
  have h := congrArg (fun m => g m k.val) hc
  simp only [map_sum, DirectSum.sum_apply, map_zero, DirectSum.zero_apply] at h
  have hsmul (j : {k // wt k = nu}) : g (c j • g.symm (lof (QuantizedEnvelopingAlgebra D q) κ
      (fun k => IrreducibleIntegrable D q (wt k)) j.val (highestVector D q (wt j)))) k.val =
        c j • lof (QuantizedEnvelopingAlgebra D q) κ
          (fun k => IrreducibleIntegrable D q (wt k)) j.val (highestVector D q (wt j)) k.val := by
    rw [← DirectSum.smul_apply, ← g.coe_toLinearMap, LinearMap.map_smul_of_tower,
      g.coe_toLinearMap, g.apply_symm_apply]
  rw [Finset.sum_congr rfl fun j _ => hsmul j, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
    rw [lof_eq_of, of_eq_of_ne _ _ _ fun h => hj (Subtype.ext h.symm), smul_zero], lof_apply] at h
  exact (smul_eq_zero.mp h).resolve_right
    (highestVector_ne_zero hq (k.property.symm ▸ hnu))

/-- **The multiplicity of `V(ν)` is the dimension of `Hom_U(V(ν), M)`**, for generic `q` and `ν`
dominant: if `M ≃ ⨁ₖ V(λₖ)`, then `dim Hom_U(V(ν), M)` is the cardinality of the set of `k` with
`λₖ = ν`, which can be infinite. The other `λₖ` need not be dominant. -/
theorem rank_linearMap_irreducibleIntegrable_eq_mk_fiber (hq : IsGenericQuantumParameter q)
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) {nu : X}
    (hnu : D.IsDominant nu) :
    Cardinal.lift.{w} (Module.rank K
        (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q] M)) =
      Cardinal.lift #{k // wt k = nu} := by
  classical
  have hli := linearIndependent_highestVector_of_linearEquiv_directSum hq.ne_zero g hnu
  have hf (m : M) (i : ι) : ∃ n : ℕ, f D q i ^ n • m = 0 := by
    obtain ⟨n, hn⟩ := (IsIntegrable.directSum fun k =>
      isIntegrable_irreducibleIntegrable (lam := wt k) hq).exists_pow_f_smul_eq_zero i (g m)
    exact ⟨n, g.injective (by rw [map_smul, hn, map_zero])⟩
  have hgen (i : ι) := hq.pow (D.symmetrizer_pos i)
  exact ((Basis.span hli).map ((LinearEquiv.ofEq _ _
    (highestWeightSpace_eq_span_of_linearEquiv_directSum hq g nu).symm).trans
      (homEquivHighestWeightSpace hgen fun m _ => hf m).symm)).mk_eq_rank.symm

/-- For generic `q` and `ν` dominant, if `M ≃ ⨁ₖ V(λₖ)` and only finitely many `λₖ` are equal to
`ν`, then `Hom_U(V(ν), M)` is finite-dimensional and its dimension is their number. The equality
holds without the finiteness, by `rank_linearMap_irreducibleIntegrable_eq_mk_fiber`: then both sides
are zero by convention. -/
theorem finrank_linearMap_irreducibleIntegrable_eq_natCard_fiber (hq : IsGenericQuantumParameter q)
    (g : M ≃ₗ[QuantizedEnvelopingAlgebra D q] ⨁ k, IrreducibleIntegrable D q (wt k)) {nu : X}
    (hnu : D.IsDominant nu) :
    finrank K (IrreducibleIntegrable D q nu →ₗ[QuantizedEnvelopingAlgebra D q] M) =
      Nat.card {k // wt k = nu} := by
  simpa [finrank] using congrArg Cardinal.toNat
    (rank_linearMap_irreducibleIntegrable_eq_mk_fiber hq g hnu)

end TauCeti.QuantizedEnvelopingAlgebra
