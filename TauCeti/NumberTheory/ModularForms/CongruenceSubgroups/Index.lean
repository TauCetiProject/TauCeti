/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import TauCeti.Data.ZMod.Divisibility
import TauCeti.LinearAlgebra.Matrix.PrimitiveRepsCard
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-!
# Indices of the congruence subgroups `Γ₀(N)` and `Γ₁(N)`

Coset representatives give the index of `Γ₀(p)` and the relative index from one power of `p` to
the next. Multiplying along this tower gives the prime-power formula. The Chinese remainder
decomposition of the level then gives Dedekind's formula at every positive level.

The prime-power calculation is ported from Chris Birkbeck's AINTLIB file
`LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean`
(<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).

The count by primitive determinant-N representatives uses Xiangmiao Yin’s formalization of Cox’s
[determinant-N matrices](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Cardinality.lean).

## Main results

* `CongruenceSubgroup.Gamma0_prime_index`: `[SL₂(ℤ) : Γ₀(p)] = p + 1` for prime `p`.
* `CongruenceSubgroup.Gamma1_prime_index`: `[SL₂(ℤ) : Γ₁(p)] = (p - 1) (p + 1)` for prime `p`.
* `CongruenceSubgroup.Gamma0_relIndex_pow_succ`: `[Γ₀(pᵏ) : Γ₀(p^(k+1))] = p` for `0 < p`
  and `0 < k`.
* `CongruenceSubgroup.Gamma0_prime_power_index`: `[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1) * (p + 1)` for
  prime `p` and `k ≥ 1`.
* `CongruenceSubgroup.Gamma0_four_index`: `[SL₂(ℤ) : Γ₀(4)] = 6`.
* `CongruenceSubgroup.Gamma0_index_dvd_of_dvd`: `M ∣ N` implies
  `[SL₂(ℤ) : Γ₀(M)] ∣ [SL₂(ℤ) : Γ₀(N)]`.
* `CongruenceSubgroup.upperGamma0`: the transpose `Γ⁰(N)` of `Γ₀(N)`, cut out by `N ∣ b`
  (`CongruenceSubgroup.mem_upperGamma0_iff_dvd`), with the same index as `Γ₀(N)`
  (`CongruenceSubgroup.upperGamma0_index`), so `p + 1` for prime `p`
  (`CongruenceSubgroup.upperGamma0_prime_index`).
* `CongruenceSubgroup.relIndex_eq_index_of_Gamma_le`: for coprime `M` and `N`, a subgroup
  containing `Γ(M)` has the same index in any subgroup containing `Γ(N)` as in `SL₂(ℤ)`.
* `CongruenceSubgroup.Gamma0_relIndex_Gamma0_of_coprime`: for coprime `a` and `b`,
  `[Γ₀(b) : Γ₀(a) ⊓ Γ₀(b)] = [SL₂(ℤ) : Γ₀(a)]`.
* `CongruenceSubgroup.Gamma0_index_mul_of_coprime`: the index of `Γ₀` is multiplicative in the
  level.
* `CongruenceSubgroup.Gamma0_index_eq_prod_factorization` and
  `CongruenceSubgroup.Gamma0_index_mul_prod_primeFactors`: `[SL₂(ℤ) : Γ₀(N)]` is
  `∏_{pᵏ ∥ N} p^(k-1) (p + 1) = N ∏_{p ∣ N} (1 + 1/p)` for `N ≠ 0`.
* `CongruenceSubgroup.Gamma0_index_eq_mul_prod_one_add_inv`: the same formula with the
  reciprocals `1/p` taken in a field of characteristic zero.
* `CongruenceSubgroup.Gamma0_index_eq_card_primitiveReps` identifies the index of `Γ₀(N)`
  with the number of primitive determinant-`N` representatives.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Theorem 3.24.
* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Exercise 1.2.3, for the
  index of `Γ₀(N)`.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CongruenceSubgroup

/-! ## The index of `Γ₀(pᵏ)`

The coset representatives of `Γ₀(p)` in `SL₂(ℤ)` are `TʲS` for `0 ≤ j < p` together with the
identity, giving `[SL₂(ℤ) : Γ₀(p)] = p + 1`; the relative index of `Γ₀(p^(k+1))` in `Γ₀(pᵏ)`
is `p` via lower-unitriangular representatives, and the tower multiplies to
`[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1)(p + 1)` for prime `p` and `k ≥ 1` — the degree count of
Shimura, Theorem 3.24. -/

section BaseCase

open ModularGroup

private lemma TjS_00 (j : ℤ) : (T ^ j * S).val 0 0 = j := by
  simp [coe_T_zpow, coe_S]

private lemma TjS_10 (j : ℤ) : (T ^ j * S).val 1 0 = 1 := by
  simp [coe_S]

private lemma TjS_inv_10 (j : ℤ) : ((T ^ j * S)⁻¹).val 1 0 = -1 := by
  rw [inv_apply_one_zero, TjS_10]

private lemma TjS_inv_11 (j : ℤ) : ((T ^ j * S)⁻¹).val 1 1 = j := by
  rw [inv_apply_one_one, TjS_00]

private lemma TjS_inv_mul_10 (j : ℤ) (σ : SL(2, ℤ)) :
    ((T ^ j * S)⁻¹ * σ).val 1 0 = j * σ.val 1 0 - σ.val 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [TjS_inv_10, TjS_inv_11]
  ring

private lemma rep_diff_10 (i j : ℤ) :
    ((T ^ j * S)⁻¹ * (T ^ i * S)).val 1 0 = j - i := by
  rw [TjS_inv_mul_10, TjS_10, TjS_00]
  ring

variable (p : ℕ)

private def Gamma0Rep (j : Fin (p + 1)) : SL(2, ℤ) :=
  if j.val < p then T ^ (j.val : ℤ) * S else 1

private lemma mk_Gamma0Rep_injective (hp : p ≠ 1) :
    Function.Injective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp
  intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hf
  rw [QuotientGroup.eq, Gamma0_mem] at hf
  simp only [Gamma0Rep] at hf
  split_ifs at hf with h1 h2
  · rw [rep_diff_10, ZMod.intCast_zmod_eq_zero_iff_dvd] at hf
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
    exact Fin.mk_eq_mk.mpr (by omega)
  · rw [mul_one, TjS_inv_10] at hf
    exact absurd hf (by norm_num)
  · rw [inv_one, one_mul, TjS_10] at hf
    exact absurd hf (by norm_num)
  · exact Fin.mk_eq_mk.mpr (by omega)

variable (hp : Nat.Prime p)
include hp

private lemma mk_Gamma0Rep_surjective :
    Function.Surjective (fun j : Fin (p + 1) ↦ QuotientGroup.mk (Gamma0Rep p j) :
      Fin (p + 1) → SL(2, ℤ) ⧸ (Gamma0 p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  by_cases h : ((σ.val 1 0 : ℤ) : ZMod p) = 0
  · refine ⟨⟨p, p.lt_succ_self⟩, ?_⟩
    rw [QuotientGroup.eq, Gamma0_mem]
    simpa [Gamma0Rep] using h
  · have hunit : IsUnit ((σ.val 1 0 : ℤ) : ZMod p) := Ne.isUnit h
    obtain ⟨j₀, hj₀⟩ := ZMod.exists_dvd_sub_val_mul p (σ.val 0 0) (σ.val 1 0) hunit
    refine ⟨⟨j₀.val, Nat.lt_succ_of_lt (ZMod.val_lt j₀)⟩, ?_⟩
    rw [QuotientGroup.eq, mem_Gamma0_iff_dvd]
    simp only [Gamma0Rep, ZMod.val_lt j₀, ite_true]
    rwa [TjS_inv_mul_10, dvd_sub_comm]

/-- `[SL₂(ℤ) : Γ₀(p)] = p + 1` for prime `p`. -/
theorem Gamma0_prime_index : (Gamma0 p).index = p + 1 :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨mk_Gamma0Rep_injective p hp.ne_one, mk_Gamma0Rep_surjective p hp⟩).symm

/-- `[SL₂(ℤ) : Γ₁(p)] = (p - 1) (p + 1)` for prime `p`. -/
theorem Gamma1_prime_index : (Gamma1 p).index = (p - 1) * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Gamma1_index, Gamma0_prime_index p hp, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]

end BaseCase

section InductiveStep

variable (p : ℕ)

private def lowerTriRep (k : ℕ) (c : Fin p) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) ((c : ℤ) * (p : ℤ) ^ k)

private lemma lowerTriRep_mem_Gamma0 (k : ℕ) (c : Fin p) :
    lowerTriRep p k c ∈ Gamma0 (p ^ k) := by
  rw [Gamma0_mem]
  simp [lowerTriRep, ← Nat.cast_pow, -Int.natCast_pow]

private lemma lowerTriRep_diff_entry (k : ℕ) (c₁ c₂ : Fin p) :
    ((lowerTriRep p k c₁)⁻¹ * lowerTriRep p k c₂).val 1 0 =
    ((c₂ : ℤ) - (c₁ : ℤ)) * (p : ℤ) ^ k := by
  rw [lowerTriRep, lowerTriRep, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add]
  simp
  ring

private lemma lowerTriRep_inv_mul_10 (k : ℕ) (c : Fin p) (σ : SL(2, ℤ)) :
    ((lowerTriRep p k c)⁻¹ * σ).val 1 0 = σ.val 1 0 - (c : ℤ) * (p : ℤ) ^ k * σ.val 0 0 := by
  rw [lowerTriRep, Matrix.SpecialLinearGroup.transvection_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def relindexRep (k : ℕ) (c : Fin p) : ↥(Gamma0 (p ^ k)) :=
  ⟨lowerTriRep p k c, lowerTriRep_mem_Gamma0 p k c⟩

private lemma Gamma0_relindex_step_inj (k : ℕ) :
    Function.Injective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hf
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_Gamma0_iff_dvd] at hf
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul] at hf
  rw [lowerTriRep_diff_entry p, Nat.cast_pow, pow_succ,
    mul_comm ((↑c₂ : ℤ) - ↑c₁) ((p : ℤ) ^ k),
    mul_dvd_mul_iff_left (pow_ne_zero k (Int.natCast_ne_zero.mpr (by omega)))] at hf
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
  exact Fin.mk_eq_mk.mpr (by omega)

variable (hp : 0 < p)
include hp

private lemma Gamma0_relindex_step_surj (k : ℕ) (hk : 0 < k) :
    Function.Surjective (fun c : Fin p ↦
      (QuotientGroup.mk (relindexRep p k c) :
        ↥(Gamma0 (p ^ k)) ⧸ (Gamma0 (p ^ (k + 1))).subgroupOf (Gamma0 (p ^ k)))) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro x
  obtain ⟨⟨σ, hσ_K⟩, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨q, hq⟩ : (↑(p ^ k) : ℤ) ∣ σ.val 1 0 := by
    rwa [← mem_Gamma0_iff_dvd]
  push_cast at hq
  have h00_unit : IsUnit ((σ.val 0 0 : ℤ) : ZMod p) :=
    isUnit_intCast_apply_zero_zero_of_mem_Gamma0
      (mem_Gamma0_iff_dvd.mpr (hq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') q))
  obtain ⟨c₀, hc₀⟩ := ZMod.exists_dvd_sub_val_mul p q (σ.val 0 0) h00_unit
  refine ⟨⟨c₀.val, ZMod.val_lt c₀⟩, ?_⟩
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [relindexRep, InvMemClass.coe_inv, MulMemClass.coe_mul]
  rw [mem_Gamma0_iff_dvd, lowerTriRep_inv_mul_10, hq, pow_succ]
  push_cast
  calc (p : ℤ) ^ k * (p : ℤ)
      ∣ (p : ℤ) ^ k * (q - ↑c₀.val * σ.val 0 0) := mul_dvd_mul_left _ hc₀
    _ = (p : ℤ) ^ k * q - ↑c₀.val * (p : ℤ) ^ k * σ.val 0 0 := by ring

/-- `[Γ₀(pᵏ) : Γ₀(p^(k+1))] = p` for any positive base `p` and `k ≥ 1`. -/
theorem Gamma0_relIndex_pow_succ (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ (k + 1))).relIndex (Gamma0 (p ^ k)) = p :=
  Nat.card_eq_of_equiv_fin (Equiv.ofBijective _
    ⟨Gamma0_relindex_step_inj p k, Gamma0_relindex_step_surj p hp k hk⟩).symm

end InductiveStep

/-- `[SL₂(ℤ) : Γ₀(pᵏ)] = p^(k-1) * (p + 1)` for prime `p` and `k ≥ 1`. -/
theorem Gamma0_prime_power_index (p : ℕ) (hp : Nat.Prime p) (k : ℕ) (hk : 0 < k) :
    (Gamma0 (p ^ k)).index = p ^ (k - 1) * (p + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using Gamma0_prime_index p hp
  | succ m hm ih =>
    rw [Nat.add_sub_cancel,
      ← Subgroup.relIndex_mul_index (Gamma0_le_Gamma0_of_dvd (pow_dvd_pow p m.le_succ)),
      Gamma0_relIndex_pow_succ p hp.pos m hm, ih, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm]

/-- `[SL₂(ℤ) : Γ₀(4)] = 2 · 3 = 6`. -/
theorem Gamma0_four_index : (Gamma0 4).index = 6 := by
  simpa using Gamma0_prime_power_index 2 Nat.prime_two 2 (by norm_num)

/-- The index of `Γ₀` is monotone for divisibility of the level: if `M ∣ N`, then
`[SL₂(ℤ) : Γ₀(M)]` divides `[SL₂(ℤ) : Γ₀(N)]`. -/
theorem Gamma0_index_dvd_of_dvd {M N : ℕ} (h : M ∣ N) : (Gamma0 M).index ∣ (Gamma0 N).index :=
  Subgroup.index_dvd_of_le (Gamma0_le_Gamma0_of_dvd h)

/-! ### The transpose `Γ⁰(N)` of `Γ₀(N)` -/

/-- `Γ⁰(N)`, the subgroup of `SL₂(ℤ)` whose upper right entry vanishes modulo `N`. It is the
transpose of `Γ₀(N)`, realised as the preimage of `Γ₀(N)` under conjugation by `S`. -/
def upperGamma0 (N : ℕ) : Subgroup SL(2, ℤ) :=
  (Gamma0 N).comap (MulAut.conj ModularGroup.S).toMonoidHom

/-- A matrix lies in `Γ⁰(N)` exactly when `N` divides its upper right entry. -/
@[simp]
theorem mem_upperGamma0_iff_dvd {N : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ upperGamma0 N ↔ (N : ℤ) ∣ γ 0 1 := by
  rw [upperGamma0, Subgroup.mem_comap, mem_Gamma0_iff_dvd]
  simp [ModularGroup.coe_S, coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- `Γ(N) ≤ Γ⁰(N)`. -/
theorem Gamma_le_upperGamma0 (N : ℕ) : Gamma N ≤ upperGamma0 N := fun γ hγ ↦
  Gamma_le_Gamma0 N ((Gamma_normal N).conj_mem γ hγ ModularGroup.S)

/-- `Γ⁰(N)` and `Γ₀(N)` have the same index in `SL₂(ℤ)`. -/
theorem upperGamma0_index (N : ℕ) : (upperGamma0 N).index = (Gamma0 N).index :=
  Subgroup.index_comap_of_surjective _ (MulAut.conj ModularGroup.S).surjective

/-- `[SL₂(ℤ) : Γ⁰(p)] = p + 1` for prime `p`. -/
theorem upperGamma0_prime_index {p : ℕ} (hp : p.Prime) : (upperGamma0 p).index = p + 1 := by
  rw [upperGamma0_index, Gamma0_prime_index p hp]

/-! ### The index of `Γ₀(N)` at every level -/

/-- A subgroup containing `Γ(M)` has the same index in every subgroup containing `Γ(N)`, for
coprime `M` and `N`, as in `SL₂(ℤ)`: `[B : K ⊓ B] = [SL₂(ℤ) : K]`. -/
theorem relIndex_eq_index_of_Gamma_le {M N : ℕ} (hMN : Nat.Coprime M N)
    {K B : Subgroup SL(2, ℤ)} (hK : Gamma M ≤ K) (hB : Gamma N ≤ B) :
    K.relIndex B = K.index := by
  -- a zero level forces the other level to be `1`, where `Γ(1) = ⊤`
  rcases eq_or_ne M 0 with rfl | hM
  · obtain rfl := Nat.coprime_zero_left _ |>.mp hMN
    rw [Gamma_one_top, top_le_iff] at hB
    rw [hB, Subgroup.relIndex_top_right]
  have : NeZero M := ⟨hM⟩
  have : K.FiniteIndex :=
    have := (Gamma_is_cong_sub M).finiteIndex
    Subgroup.finiteIndex_of_le hK
  -- `Γ(M) ⊔ Γ(N) = Γ(1) = ⊤` and `Γ(M) ≤ K`, so `K` and `Γ(N)` generate everything
  have hsup : K ⊔ Gamma N = ⊤ := top_unique <| by
    rw [← Gamma_one_top, ← hMN.gcd_eq_one, Gamma_gcd_eq_sup]
    exact sup_le_sup_right hK _
  have hΓ : K.relIndex (Gamma N) = K.index := by
    rw [← Subgroup.relIndex_sup_of_le_normalizer Subgroup.le_normalizer_of_normal, hsup,
      Subgroup.relIndex_top_right]
  have hne : K.relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.FiniteIndex.index_ne_zero
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top hne
  · rw [← hΓ]
    exact Subgroup.relIndex_le_of_le_right hB
      (Subgroup.relIndex_ne_zero_trans hne (by simp))

/-- For coprime levels `a` and `b`, `Γ₀(a)` has the same index in `Γ₀(b)` as in `SL₂(ℤ)`:
`[Γ₀(b) : Γ₀(a) ⊓ Γ₀(b)] = [SL₂(ℤ) : Γ₀(a)]`. -/
theorem Gamma0_relIndex_Gamma0_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 a).relIndex (Gamma0 b) = (Gamma0 a).index :=
  relIndex_eq_index_of_Gamma_le hab (Gamma_le_Gamma0 a) (Gamma_le_Gamma0 b)

/-- **The index of `Γ₀` is multiplicative in the level.** For coprime `a` and `b`,
`[SL₂(ℤ) : Γ₀(a b)] = [SL₂(ℤ) : Γ₀(a)] · [SL₂(ℤ) : Γ₀(b)]`. -/
theorem Gamma0_index_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    (Gamma0 (a * b)).index = (Gamma0 a).index * (Gamma0 b).index := by
  rw [Gamma0_mul_eq_inf_of_coprime hab, Subgroup.index_inf,
    Gamma0_relIndex_Gamma0_of_coprime hab]

/-- **The index of `Γ₀(N)`**, as a product over the prime factorization of the level:
`[SL₂(ℤ) : Γ₀(N)] = ∏_{pᵏ ∥ N} p^(k-1) (p + 1)` for `N ≠ 0`.

The proof is adapted from Mathlib's `Nat.totient_eq_prod_factorization`. -/
theorem Gamma0_index_eq_prod_factorization {N : ℕ} (hN : N ≠ 0) :
    (Gamma0 N).index = N.factorization.prod fun p k ↦ p ^ (k - 1) * (p + 1) := by
  rw [Nat.multiplicative_factorization (fun n ↦ (Gamma0 n).index)
    (fun _ _ ↦ Gamma0_index_mul_of_coprime) (by simp) hN]
  refine Finsupp.prod_congr fun p hp ↦ ?_
  exact Gamma0_prime_power_index p (Nat.prime_of_mem_primeFactors hp) _
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

/-- **Dedekind's formula for the index of `Γ₀(N)`**:
`[SL₂(ℤ) : Γ₀(N)] = N ∏_{p ∣ N} (1 + 1/p)`, with the denominators cleared.

At level zero both sides vanish, since `Γ₀(0)` has infinite index.
The proof is adapted from Mathlib's `Nat.totient_mul_prod_primeFactors`. -/
theorem Gamma0_index_mul_prod_primeFactors {N : ℕ} :
    (Gamma0 N).index * ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p + 1) := by
  by_cases hN : N = 0
  · simp [hN]
  rw [Gamma0_index_eq_prod_factorization hN]
  conv_rhs => arg 1; rw [← Nat.prod_factorization_pow_eq_self hN]
  simp only [Nat.prod_primeFactors_prod_factorization, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr (M := ℕ) (N := ℕ) fun p hp ↦ ?_
  rw [Finsupp.mem_support_iff, ← pos_iff_ne_zero] at hp
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]

/-- The index of `Γ₀(N)` equals `N ∏_{p ∣ N} (1 + 1/p)` in any field of characteristic zero. -/
theorem Gamma0_index_eq_mul_prod_one_add_inv (N : ℕ) {K : Type*} [Field K] [CharZero K] :
    ((Gamma0 N).index : K) = N * ∏ p ∈ N.primeFactors, (1 + (p : K)⁻¹) := by
  have hp0 {p : ℕ} (hp : p ∈ N.primeFactors) : (p : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ N.primeFactors, (p : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ ↦ hp0
  have h := congrArg (Nat.cast (R := K)) (Gamma0_index_mul_prod_primeFactors (N := N))
  push_cast at h
  rw [eq_div_of_mul_eq hprod h, mul_div_assoc, ← Finset.prod_div_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun p hp ↦ ?_)
  field_simp [hp0 hp]

open ArithmeticFunction FixedDetMatrices in
/-- The index of Γ₀(N) counts the primitive determinant-N representatives. -/
theorem Gamma0_index_eq_card_primitiveReps (n : ℕ) :
    (Gamma0 n).index = (primitiveReps (n : ℤ)).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_primitiveReps, Int.natAbs_natCast]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Gamma0_zero_index]
  exact_mod_cast (Gamma0_index_eq_mul_prod_one_add_inv n (K := ℚ)).trans
    (dedekindPsi_eq_prod hn).symm

end CongruenceSubgroup
