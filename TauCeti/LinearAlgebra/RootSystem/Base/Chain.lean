/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
import TauCeti.LinearAlgebra.RootSystem.Positive.Coordinates

/-!
# Root strings through simple roots

Let `b` be a base of a finite crystallographic root pairing `P`. Mathlib computes the root string
of one simple root through another (`RootPairing.Base.chainTopCoeff_eq_of_ne`). This file draws two
consequences for sums of simple roots.

## Main results

* `RootPairing.Base.root_add_two_smul_notMem_range_root`: if `⟨α_v, α_u∨⟩ = -1` for distinct
  simple roots, then `α_v + 2 α_u` is not a root.
* `RootPairing.Base.root_add_notMem_range_root_of_pairingIn_eq_zero`: if `αₜ = αₐ + α_c` for
  distinct simple roots and a third simple root `αⱼ` is orthogonal to `αₜ`, then `αₜ + αⱼ` is not a
  root.
-/

public section

namespace RootPairing.Base

open Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic] (b : P.Base)

/-- If `⟨α_v, α_u∨⟩ = -1` for distinct simple roots, then `α_v + 2 α_u` is not a root. -/
theorem root_add_two_smul_notMem_range_root [CharZero R] [IsDomain R] {u v : ι}
    (hu : u ∈ b.support) (hv : v ∈ b.support) (huv : u ≠ v) (hvu : P.pairingIn ℤ v u = -1) :
    P.root v + 2 • P.root u ∉ range P.root := by
  have hne : (⟨u, hu⟩ : b.support) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
  have h := chainTopCoeff_eq_of_ne hne
  simp only [hvu, neg_neg] at h
  rw [P.root_add_nsmul_mem_range_iff_le_chainTopCoeff (b.linearIndependent_pair_of_ne hne)]
  simp only at h ⊢
  omega

/-- If `αₜ = αₐ + α_c` for distinct simple roots and a third simple root `αⱼ` is orthogonal to
`αₜ`, then `αₜ + αⱼ` is not a root. -/
theorem root_add_notMem_range_root_of_pairingIn_eq_zero [LinearOrder R] [IsStrictOrderedRing R]
    [P.IsReduced] [P.IsRootSystem] {a c j t : ι} (ha : a ∈ b.support) (hc : c ∈ b.support)
    (hj : j ∈ b.support) (hne : a ≠ c) (hja : j ≠ a) (hjc : j ≠ c)
    (ht : P.root t = P.root a + P.root c) (htj : P.pairingIn ℤ t j = 0) :
    P.root t + P.root j ∉ range P.root := by
  classical
  -- `αₜ - αⱼ` is not a root, so the `αⱼ`-chain through `αₜ` is trivial.
  intro hmem
  have hli : LinearIndependent R ![P.root j, P.root t] :=
    P.linearIndependent_of_add_mem_range_root' (by rwa [add_comm])
  have hsub : P.root t - P.root j ∉ range P.root := by
    rintro ⟨m, hm⟩
    have hrepr (n : b.support) : b.toWeightBasis.repr (P.root m) n =
        (if (n : ι) = a then 1 else 0) + (if (n : ι) = c then 1 else 0) -
          if (n : ι) = j then 1 else 0 := by
      rw [hm, ht, map_sub, map_add, ← b.toWeightBasis_apply ⟨a, ha⟩,
        ← b.toWeightBasis_apply ⟨c, hc⟩, ← b.toWeightBasis_apply ⟨j, hj⟩]
      simp only [Module.Basis.repr_self, Finsupp.sub_apply, Finsupp.add_apply,
        Finsupp.single_apply, Subtype.ext_iff, eq_comm]
    have hpos := hrepr ⟨a, ha⟩
    have hneg := hrepr ⟨j, hj⟩
    simp only [hne, hja, hjc, Ne.symm hja, ite_true, ite_false] at hpos hneg
    by_cases hm' : b.IsPos m
    · linarith [TauCeti.toWeightBasis_repr_root_nonneg hm' ⟨j, hj⟩]
    · linarith [TauCeti.toWeightBasis_repr_root_nonpos hm' ⟨a, ha⟩]
  have htop := P.chainBotCoeff_sub_chainTopCoeff hli
  rw [P.chainBotCoeff_eq_zero_iff.mpr (Or.inr hsub), htj] at htop
  have h1 := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hli (n := 1)).mp
    (by rwa [one_smul])
  omega

end RootPairing.Base
