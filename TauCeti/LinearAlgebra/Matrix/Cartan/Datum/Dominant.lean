/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import TauCeti.LinearAlgebra.Dual.LinearIndependent

/-!
# Dominant weights of a Cartan datum

A Cartan datum with finitely many simple coroots has weights whose pairings with all simple
coroots are as large as we like. No assumption on the lattices or on the Cartan type is needed: the
coroots are linearly independent and the pairing is perfect, so the functionals `λ ↦ ⟨λ, hᵢ⟩` are
linearly independent and have a dual family up to a common positive factor.

## Main results

* `TauCeti.CartanDatum.exists_forall_coweight_eq_ite`: for finitely many simple coroots there are
  `n > 0` and weights `λᵢ` with `⟨λᵢ, hⱼ⟩ = n δᵢⱼ`.
* `TauCeti.CartanDatum.exists_forall_le_coweight`: for every `N` there is a weight `λ` with
  `⟨λ, hᵢ⟩ ≥ N` for all `i`.
* `TauCeti.CartanDatum.exists_mem_dominantWeights_le_coweight`: for every `i` and `N` there is a
  dominant weight with `⟨λ, hᵢ⟩ ≥ N` and `⟨λ, hⱼ⟩ = 0` for `j ≠ i`.
* `TauCeti.CartanDatum.exists_mem_dominantWeights_coweight_eq_zero`: for finitely many simple
  coroots, every `i` and every `N` there is a dominant weight with `⟨λ, hᵢ⟩ = 0` and `⟨λ, hⱼ⟩ ≥ N`
  for `j ≠ i`.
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

/-- **There are arbitrarily large dominant weights**: if there are finitely many simple coroots,
then for every `N` some weight `λ` has `⟨λ, hᵢ⟩ ≥ N` for all `i`. -/
theorem exists_forall_le_coweight [Finite ι] (N : ℕ) :
    ∃ lam : X, ∀ i, (N : ℤ) ≤ D.coweight lam i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨n, hn, lam, hlam⟩ := D.exists_forall_coweight_eq_ite
  refine ⟨N • ∑ i, lam i, fun j => ?_⟩
  have h : D.coweight (∑ i, lam i) j = n := by
    simp only [D.coweight_def] at hlam
    simp [D.coweight_def, map_sum, LinearMap.sum_apply, hlam]
  rw [coweight_nsmul, h, nsmul_eq_mul]
  exact_mod_cast Nat.le_mul_of_pos_right N hn

/-- For finitely many simple coroots, every `i` and every bound `N` admit a dominant weight with
`⟨λ, hᵢ⟩ ≥ N` that vanishes on the other simple coroots. -/
theorem exists_mem_dominantWeights_le_coweight [Finite ι] (i : ι) (N : ℕ) :
    ∃ lam ∈ D.dominantWeights, (N : ℤ) ≤ D.coweight lam i ∧ ∀ j ≠ i, D.coweight lam j = 0 := by
  classical
  obtain ⟨n, hn, lam, hlam⟩ := D.exists_forall_coweight_eq_ite
  have hdom : D.IsDominant (lam i) := D.isDominant_iff.2 fun j => by rw [hlam]; split_ifs <;> simp
  refine ⟨N • lam i, D.mem_dominantWeights.2 (hdom.nsmul N), ?_, fun j hj => ?_⟩
  · rw [coweight_nsmul, hlam, ite_eq_left rfl, nsmul_eq_mul]
    exact_mod_cast Nat.le_mul_of_pos_right N hn
  · rw [coweight_nsmul, hlam, ite_eq_right hj.symm, smul_zero]

/-- For finitely many simple coroots, every `i` and every bound `N` admit a dominant weight with
`⟨λ, hᵢ⟩ = 0` and `⟨λ, hⱼ⟩ ≥ N` for all `j ≠ i`. -/
theorem exists_mem_dominantWeights_coweight_eq_zero [Finite ι] (i : ι) (N : ℕ) :
    ∃ lam ∈ D.dominantWeights, D.coweight lam i = 0 ∧ ∀ j ≠ i, (N : ℤ) ≤ D.coweight lam j := by
  classical
  cases nonempty_fintype ι
  choose lam hdom hle hzero using fun k => D.exists_mem_dominantWeights_le_coweight k N
  have hsum (j : ι) : D.coweight (∑ k ∈ Finset.univ.erase i, lam k) j =
      if j = i then 0 else D.coweight (lam j) j := by
    have h (k : ι) (hk : j ≠ k) : D.coweight (lam k) j = 0 := hzero k j hk
    simp only [D.coweight_def] at h ⊢
    rw [map_sum, LinearMap.sum_apply]
    split_ifs with hj
    · exact Finset.sum_eq_zero fun k hk => h k (hj ▸ (Finset.ne_of_mem_erase hk).symm)
    · exact Finset.sum_eq_single_of_mem j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        fun k _ hk => h k hk.symm
  exact ⟨_, D.dominantWeights.sum_mem fun k _ => hdom k, by rw [hsum, ite_eq_left rfl],
    fun j hj => by rw [hsum, ite_eq_right hj]; exact hle j⟩

end TauCeti.CartanDatum
