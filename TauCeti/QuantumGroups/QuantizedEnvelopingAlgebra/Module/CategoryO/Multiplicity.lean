/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.CategoryO
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction

import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Data.Finsupp.Interval
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ChevalleyTwist

/-!
# Weight multiplicities and local finiteness in the category `O(U)`

Let `U` be the quantized enveloping algebra of a Cartan datum of any symmetrizable type. Two facts
about the category `O(U)` are proved here for every parameter `q`. The weight multiplicities
`dim M_μ` are additive on short exact sequences. The positive half of `U` acts locally finitely on
every module in `O(U)`: a vector is killed by all but finitely many of its multidegree components.
Hence the quantum Casimir operator is defined on `O(U)` for generic `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO.finrank_weightSpace_eq_add_of_exact`:
  `dim M_μ = dim N_μ + dim P_μ` for a short exact sequence `0 → N → M → P → 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO.isPositiveLocallyFinite`: the positive half acts
  locally finitely on a module in `O(U)`.

## References

* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*,
  arXiv:1506.00826, §4.
-/

public section

open Module

namespace TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
  {P : Type*} [AddCommGroup P] [Module K P] [Module (QuantizedEnvelopingAlgebra D q) P]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) P]

/-- **Weight multiplicities are additive on short exact sequences** in `O(U)`. -/
theorem finrank_weightSpace_eq_add_of_exact (hM : IsCategoryO D q M)
    {g : N →ₗ[QuantizedEnvelopingAlgebra D q] M} {p : M →ₗ[QuantizedEnvelopingAlgebra D q] P}
    (hg : Function.Injective g) (hp : Function.Surjective p) (hgp : Function.Exact g p) (mu : X) :
    finrank K (weightSpace D q M mu) =
      finrank K (weightSpace D q N mu) + finrank K (weightSpace D q P mu) := by
  have := hM.finiteDimensional_weightSpace mu
  have hker : weightSpace D q M mu ⊓ LinearMap.ker (p.restrictScalars K) =
      (weightSpace D q N mu).map (g.restrictScalars K) := by
    ext m
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.restrictScalars_apply, hgp m,
      ← LinearMap.comap_weightSpace_of_injective g hg mu, Submodule.map_comap_eq]
    simp [and_comm]
  rw [← (p.restrictScalars K).finrank_map_add_finrank_inf_ker (weightSpace D q M mu), hker,
    map_weightSpace_of_surjective hM.isTypeOneWeightModule p hp, add_comm]
  exact congrArg (· + _) (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
    (g.restrictScalars K) hg (weightSpace D q N mu))).symm

local notation "Σα" => Finsupp.linearCombination ℕ D.root

/-- The positive half acts locally finitely on every module in `O(U)`. -/
theorem isPositiveLocallyFinite (hM : IsCategoryO D q M) : IsPositiveLocallyFinite D q M := by
  refine isPositiveLocallyFinite_iff.mpr fun m => ?_
  have hm : m ∈ ⨆ mu, weightSpace D q M mu :=
    isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun γ ⟨x, hx, h⟩ => ?_
    by_contra hγ
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hγ
    exact h (by rw [smul_add, hγ.1 x hx, hγ.2 x hx, add_zero])
  | mem mu m hm =>
    obtain ⟨S, hS, hcone⟩ := hM.exists_finite_forall_sub_mem_closure
    -- For each `λ ∈ S` the degrees `γ` with `λ - (μ + γ) ∈ Q⁺` are bounded.
    have hfin (lam : X) : {γ : ι →₀ ℕ | ∃ δ : ι →₀ ℕ, mu + Σα γ + Σα δ = lam}.Finite := by
      by_cases h : ∃ β : ι →₀ ℕ, mu + Σα β = lam
      · obtain ⟨β, rfl⟩ := h
        refine (Set.finite_Iic β).subset fun γ ⟨δ, hδ⟩ => ?_
        rw [add_assoc, ← map_add, add_right_inj] at hδ
        exact Set.mem_Iic.mpr ((D.linearIndependent_root.restrict_scalars' ℕ) hδ ▸ le_self_add)
      · refine Set.finite_empty.subset fun γ ⟨δ, hδ⟩ => h ⟨γ + δ, ?_⟩
        rw [map_add, ← add_assoc, hδ]
    refine (hS.biUnion fun lam _ => hfin lam).subset fun γ ⟨x, hx, hxm⟩ => ?_
    -- `x⁺ m` has weight `μ + γ`, since `x⁻` lowers weights by `γ` on the Chevalley twist.
    have hw : positiveHalf D q x • m ∈ weightSpace D q M (mu + Σα γ) := by
      have h := negativeHalf_smul_mem_weightSpace (nu := -(mu + Σα γ))
        ((chevalleyTwist_mem_weightSpace_iff (mu := -mu)).mpr (by rwa [neg_neg])) hx (by abel)
      rwa [smul_chevalleyTwist, chevalleyInvolution_negativeHalf,
        chevalleyTwist_mem_weightSpace_iff, neg_neg] at h
    obtain ⟨lam, hlam, hsub⟩ := hcone _ ((Submodule.ne_bot_iff _).mpr ⟨_, hw, hxm⟩)
    obtain ⟨δ, hδ⟩ := AddSubmonoid.mem_closure_range_iff.mp hsub
    refine Set.mem_biUnion hlam ⟨δ, ?_⟩
    rw [Finsupp.linearCombination_apply ℕ δ, ← hδ, add_sub_cancel]

end TauCeti.QuantizedEnvelopingAlgebra.IsCategoryO
