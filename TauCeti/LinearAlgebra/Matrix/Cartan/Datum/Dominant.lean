/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
import TauCeti.GroupTheory.Coxeter.Geometric.Basic
import TauCeti.LinearAlgebra.Dual.LinearIndependent

/-!
# Dominant weights and coweights of a Cartan datum

A Cartan datum with finitely many simple coroots has weights whose pairings with all simple
coroots are as large as we like. No assumption on the lattices or on the Cartan type is needed: the
coroots are linearly independent and the pairing is perfect, so the functionals `λ ↦ ⟨λ, hᵢ⟩` are
linearly independent and have a dual family up to a common positive factor.

If the Weyl group is finite, a weight of this kind shows that every orbit in the coweight lattice
contains a coweight that pairs nonnegatively with every simple root.

## Main results

* `TauCeti.CartanDatum.exists_forall_coweight_eq_ite`: for finitely many simple coroots there are
  `n > 0` and weights `λᵢ` with `⟨λᵢ, hⱼ⟩ = n δᵢⱼ`.
* `TauCeti.CartanDatum.exists_mem_dominantWeights_coweight`: for finitely many simple coroots, every
  set `S` of nodes and every `N` there is a dominant weight `λ` with `⟨λ, hⱼ⟩ = 0` for `j ∈ S` and
  `⟨λ, hⱼ⟩ ≥ N` for `j ∉ S`.
* `TauCeti.CartanDatum.exists_forall_le_coweight`: for every `N` there is a weight `λ` with
  `⟨λ, hᵢ⟩ ≥ N` for all `i`.
* `TauCeti.CartanDatum.exists_mem_dominantWeights_le_coweight`: for every `i` and `N` there is a
  dominant weight with `⟨λ, hᵢ⟩ ≥ N` and `⟨λ, hⱼ⟩ = 0` for `j ≠ i`.
* `TauCeti.CartanDatum.exists_forall_pairing_root_nonneg`: for a finite Weyl group `W`, every
  coweight is mapped by some `w ∈ W` to a coweight that pairs nonnegatively with every simple root.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

/-- For finitely many simple coroots there is, for some `n > 0`, a family of weights `λᵢ` with
`⟨λᵢ, hⱼ⟩ = n δᵢⱼ`. -/
theorem exists_forall_coweight_eq_ite [Finite ι] [DecidableEq ι] :
    ∃ n : ℕ, 0 < n ∧ ∃ lam : ι → X, ∀ i j, D.coweight (lam i) j = if i = j then (n : ℤ) else 0 := by
  have hf : LinearIndependent ℤ (D.pairing.flip ∘ D.coroot) :=
    D.linearIndependent_coroot.map' D.pairing.flip
      (LinearMap.ker_eq_bot.2 (LinearMap.IsPerfPair.bijective_right D.pairing).injective)
  obtain ⟨a, ha, x, hx⟩ := hf.exists_forall_apply_eq_ite
  refine ⟨(a * a).natAbs, Int.natAbs_pos.2 (mul_ne_zero ha ha), fun i => a • x i, fun i j => ?_⟩
  have h : D.coweight (x i) j = if i = j then a else 0 := by simpa [D.coweight_def] using hx i j
  rw [coweight_zsmul, h, Int.natAbs_of_nonneg (mul_self_nonneg a)]
  split_ifs <;> simp

/-- For finitely many simple coroots, every set `S` of nodes and every bound `N` admit a dominant
weight with `⟨λ, hⱼ⟩ = 0` for `j ∈ S` and `⟨λ, hⱼ⟩ ≥ N` for `j ∉ S`. -/
theorem exists_mem_dominantWeights_coweight [Finite ι] (S : Set ι) (N : ℕ) :
    ∃ lam ∈ D.dominantWeights,
      (∀ j ∈ S, D.coweight lam j = 0) ∧ ∀ j ∉ S, (N : ℤ) ≤ D.coweight lam j := by
  classical
  cases nonempty_fintype ι
  obtain ⟨n, hn, lam, hlam⟩ := D.exists_forall_coweight_eq_ite
  have h (j : ι) : D.coweight (N • ∑ i with i ∉ S, lam i) j = if j ∈ S then 0 else (N * n : ℤ) := by
    have hsum : D.coweight (∑ i with i ∉ S, lam i) j = if j ∈ S then 0 else (n : ℤ) := by
      simp only [D.coweight_def] at hlam
      simp [D.coweight_def, map_sum, LinearMap.sum_apply, hlam, ite_not]
    rw [coweight_nsmul, hsum, nsmul_eq_mul, mul_ite, mul_zero]
  refine ⟨N • ∑ i with i ∉ S, lam i, D.mem_dominantWeights.2 (D.isDominant_iff.2 fun j => ?_),
    fun j hj => by rw [h, ite_eq_left hj], fun j hj => ?_⟩
  · rw [h]
    split_ifs
    exacts [le_rfl, by positivity]
  · rw [h, ite_eq_right hj]
    exact_mod_cast Nat.le_mul_of_pos_right N hn

/-- **There are arbitrarily large dominant weights**: if there are finitely many simple coroots,
then for every `N` some weight `λ` has `⟨λ, hᵢ⟩ ≥ N` for all `i`. -/
theorem exists_forall_le_coweight [Finite ι] (N : ℕ) :
    ∃ lam : X, ∀ i, (N : ℤ) ≤ D.coweight lam i := by
  obtain ⟨lam, -, -, h⟩ := D.exists_mem_dominantWeights_coweight ∅ N
  exact ⟨lam, fun i => h i (Set.notMem_empty i)⟩

/-- For finitely many simple coroots, every `i` and every bound `N` admit a dominant weight with
`⟨λ, hᵢ⟩ ≥ N` that vanishes on the other simple coroots. -/
theorem exists_mem_dominantWeights_le_coweight [Finite ι] (i : ι) (N : ℕ) :
    ∃ lam ∈ D.dominantWeights, (N : ℤ) ≤ D.coweight lam i ∧ ∀ j ≠ i, D.coweight lam j = 0 := by
  obtain ⟨lam, hdom, hzero, hle⟩ := D.exists_mem_dominantWeights_coweight {i}ᶜ N
  exact ⟨lam, hdom, hle i (Set.notMem_compl_iff.2 rfl),
    fun j hj => hzero j (Set.mem_compl_singleton_iff.2 hj)⟩

/-- **For a finite Weyl group, every orbit in the coweight lattice contains a coweight that pairs
nonnegatively with every simple root.** A Cartan datum of finite type has a finite Weyl group by
`TauCeti.CartanDatum.IsFiniteType.finite_weylGroup`. -/
theorem exists_forall_pairing_root_nonneg [Finite D.weylGroup] (y : Y) :
    ∃ w : D.weylGroup, ∀ i, 0 ≤ D.pairing (D.root i) ((w : Y ≃ₗ[ℤ] Y) y) := by
  classical
  have : Finite ι := .of_injective _ D.weylCoxeterSystem.simple_injective
  obtain ⟨rho, hrho⟩ := D.exists_forall_le_coweight 1
  -- Take `w` such that `⟨ρ, w y⟩` is maximal, for a weight `ρ` with `⟨ρ, hᵢ⟩ ≥ 1` for all `i`.
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : D.weylGroup ↦ D.pairing rho ((w : Y ≃ₗ[ℤ] Y) y)
  refine ⟨w, fun i ↦ ?_⟩
  have h := hw (D.weylCoxeterSystem.simple i * w)
  have hi : 1 ≤ D.pairing rho (D.coroot i) := by simpa [D.coweight_def] using hrho i
  rw [Subgroup.coe_mul, coe_weylCoxeterSystem_simple, mul_apply_eq_comp, coreflection_apply,
    map_sub, map_zsmul, smul_eq_mul] at h
  nlinarith

end TauCeti.CartanDatum
