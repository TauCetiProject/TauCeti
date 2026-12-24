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

The dominant weights `X⁺ = {λ ∈ X : ⟨λ, hᵢ⟩ ≥ 0 for all i}` form a submonoid of the weight lattice.

## Main definitions

* `TauCeti.CartanDatum.dominantWeights`: the submonoid `X⁺` of dominant weights.

## Main results

* `TauCeti.CartanDatum.exists_forall_coweight_eq_ite`: for finitely many simple coroots there are
  `n > 0` and weights `λᵢ` with `⟨λᵢ, hⱼ⟩ = n δᵢⱼ`.
* `TauCeti.CartanDatum.exists_forall_le_coweight`: for every `N` there is a weight `λ` with
  `⟨λ, hᵢ⟩ ≥ N` for all `i`.
* `TauCeti.CartanDatum.exists_mem_dominantWeights_le_coweight`: for every `i` and `N` there is a
  dominant weight with `⟨λ, hᵢ⟩ ≥ N` and `⟨λ, hⱼ⟩ = 0` for `j ≠ i`.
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

/-- The submonoid `X⁺` of dominant weights: the `λ ∈ X` with `⟨λ, hᵢ⟩ ≥ 0` for every simple
coroot `hᵢ`. -/
def dominantWeights : AddSubmonoid X where
  carrier := {lam | D.IsDominant lam}
  zero_mem' := D.isDominant_zero
  add_mem' h h' := h.add h'

@[simp]
theorem mem_dominantWeights {lam : X} : lam ∈ D.dominantWeights ↔ D.IsDominant lam := Iff.rfl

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

end TauCeti.CartanDatum
