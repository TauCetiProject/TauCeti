/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Module.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.IntegralDomain

/-!
# Character sums averaged over subgroup translates

Averaging a character over a coset of a finite subgroup annihilates it unless its restriction
is trivial. Averaging a weighted character sum over translates of a finite subset of that
subgroup therefore keeps just the characters trivial on the subgroup. The cardinality of the
subset is the surviving multiplicity. The translating coset representative may differ by
summand, as in sums over a family of cosets. Neither normality nor finiteness of the ambient
group is required.

For conjugated complex character sums, compose the characters with complex conjugation; this
leaves the condition of being trivial on the subgroup unchanged. This is the form used to average
the thick-place contribution in Levent Alpöge's `Deduction.CharacterBalanceMoves.core`.

Summing instead over representatives of the cosets of `N` in a subgroup `K` of a commutative
group, for a character trivial on `N`, gives the index `[K : N]` or zero according as the character
is trivial on `K` or not (`MonoidHom.sum_quotient_subgroupOf_out`). Over a ring with zero divisors
this holds if the values `χ g ≠ 1` differ from `1` by non-zero-divisors
(`MonoidHom.sum_quotient_subgroupOf_out_of_mem_nonZeroDivisors`). This is the character sum of
finite Fourier inversion over a subquotient `K / N`
(`MonoidHom.sum_sum_smul_quotient_subgroupOf_out`).
-/

public section

open scoped BigOperators

namespace MonoidHom

variable {G 𝕜 : Type*} [Group G] [CommRing 𝕜] [IsDomain 𝕜] [Algebra ℚ≥0 𝕜]

open scoped Classical in
/-- The mean of a character on a left coset `gH` is its value at `g` if its restriction to
`H` is trivial, and is zero otherwise. -/
theorem expect_apply_mul_eq_ite (χ : G →* 𝕜) (H : Subgroup G) [Fintype H] (g : G) :
    (𝔼 u : H, χ (g * u)) = if χ.comp H.subtype = 1 then χ g else 0 := by
  classical
  simp_rw [map_mul, ← Finset.mul_expect, ← Subgroup.subtype_apply, ← MonoidHom.comp_apply]
  split_ifs with h
  · simp [h]
  · rw [Finset.expect, sum_hom_units_eq_zero (χ.comp H.subtype) h, smul_zero, mul_zero]

end MonoidHom

namespace Subgroup

open scoped Classical in
/-- The mean over `u ∈ H` of the weighted character sums on `g i * u * T` projects onto the
characters trivial on `H`. Each retained summand is counted `T.card` times. -/
theorem expect_sum_sum_mul_apply_mul_eq_card_mul_sum_filter {G 𝕜 ι : Type*} [Group G]
    [CommRing 𝕜] [IsDomain 𝕜] [Algebra ℚ≥0 𝕜] (H : Subgroup G) [Fintype H] (T : Finset H)
    (I : Finset ι) (χ : ι → G →* 𝕜) (c : ι → 𝕜) (g : ι → G) :
    (𝔼 u : H, ∑ t ∈ T, ∑ i ∈ I, c i * χ i (g i * u * t)) =
      (T.card : 𝕜) * ∑ i ∈ I.filter (fun i ↦ (χ i).comp H.subtype = 1), c i * χ i (g i) := by
  classical
  simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect, mul_assoc (g _) _ _]
  simp_rw [← Subgroup.coe_mul]
  have h (i : ι) (t : H) : (𝔼 u : H, χ i (g i * (↑(u * t) : G))) =
      if (χ i).comp H.subtype = 1 then χ i (g i) else 0 :=
    (Fintype.expect_equiv (Equiv.mulRight t) _ (fun u : H ↦ χ i (g i * u))
      fun _ ↦ rfl).trans
      ((χ i).expect_apply_mul_eq_ite H (g i))
  simp_rw [h, mul_ite, mul_zero, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]

end Subgroup

namespace MonoidHom

/-- **Character sums over a subquotient.** For a character `χ` of a commutative group trivial on
`N`, the sum of `χ` over representatives of the cosets of `N` in `K` is `[K : N]` when `χ` is
trivial on `K`, and `0` otherwise, provided that the values `χ g ≠ 1` on `K` differ from `1` by
non-zero-divisors. -/
theorem sum_quotient_subgroupOf_out_of_mem_nonZeroDivisors {G 𝕜 : Type*} [CommGroup G]
    [CommRing 𝕜] (χ : G →* 𝕜) {K N : Subgroup G} [Fintype (K ⧸ N.subgroupOf K)]
    (hN : ∀ g ∈ N, χ g = 1) (hχ : ∀ g ∈ K, χ g ≠ 1 → χ g - 1 ∈ nonZeroDivisors 𝕜)
    [Decidable (∀ g ∈ K, χ g = 1)] :
    ∑ b : K ⧸ N.subgroupOf K, χ (b.out : G) =
      if ∀ g ∈ K, χ g = 1 then (Fintype.card (K ⧸ N.subgroupOf K) : 𝕜) else 0 := by
  -- `χ` descends to a character of the finite group `K / N`.
  have hN' : N.subgroupOf K ≤ (χ.comp K.subtype).ker := fun g hg ↦
    MonoidHom.mem_ker.2 (hN g (Subgroup.mem_subgroupOf.1 hg))
  have hχ' (b : K ⧸ N.subgroupOf K) : QuotientGroup.lift _ _ hN' b = χ (b.out : G) := by
    conv_lhs => rw [← QuotientGroup.out_eq' b]
    rw [QuotientGroup.lift_mk, MonoidHom.comp_apply, Subgroup.coe_subtype]
  split_ifs with hK
  · simp [hK _ (Subtype.prop _)]
  · push Not at hK
    obtain ⟨g, hg, hg1⟩ := hK
    -- Translating the sum by `g` multiplies it by `χ g`.
    refine (mul_left_mem_nonZeroDivisors_eq_zero_iff (hχ g hg hg1)).1 ?_
    have hg' : χ g = QuotientGroup.lift _ _ hN' ((⟨g, hg⟩ : K) : K ⧸ N.subgroupOf K) := by
      rw [QuotientGroup.lift_mk, MonoidHom.comp_apply, Subgroup.coe_subtype]
    simp_rw [← hχ']
    rw [sub_mul, one_mul, sub_eq_zero, hg', Finset.mul_sum]
    simp_rw [← map_mul]
    exact (Group.mulLeft_bijective _).sum_comp fun b ↦ QuotientGroup.lift _ _ hN' b

/-- **Character sums over a subquotient, over a domain.** For a character `χ` of a commutative group
trivial on `N`, the sum of `χ` over representatives of the cosets of `N` in `K` is `[K : N]` when
`χ` is trivial on `K`, and `0` otherwise. -/
theorem sum_quotient_subgroupOf_out {G 𝕜 : Type*} [CommGroup G] [CommRing 𝕜] [IsDomain 𝕜]
    (χ : G →* 𝕜) {K N : Subgroup G} [Fintype (K ⧸ N.subgroupOf K)] (hN : ∀ g ∈ N, χ g = 1)
    [Decidable (∀ g ∈ K, χ g = 1)] :
    ∑ b : K ⧸ N.subgroupOf K, χ (b.out : G) =
      if ∀ g ∈ K, χ g = 1 then (Fintype.card (K ⧸ N.subgroupOf K) : 𝕜) else 0 :=
  χ.sum_quotient_subgroupOf_out_of_mem_nonZeroDivisors hN fun _ _ h ↦
    mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 h)

/-- **Finite Fourier inversion at the identity.** Let `c` be a pairing of commutative groups `P` and
`Q`, and let `N_P ≤ K_P` and `N_Q ≤ K_Q` be pairs of subgroups of finite index such that `c` is
trivial on `N_P × K_Q` and on `K_P × N_Q`, and `N_P` is the subgroup of `K_P` orthogonal to `K_Q`.
If the values `c p q ≠ 1` differ from `1` by non-zero-divisors and a function `f` is constant on
`N_P` with value `x`, then `∑_{b ∈ K_Q / N_Q} ∑_{a ∈ K_P / N_P} c a b • f a = [K_Q : N_Q] • x`. -/
theorem sum_sum_smul_quotient_subgroupOf_out {k E P Q : Type*} [CommRing k] [AddCommGroup E]
    [Module k E] [CommGroup P] [CommGroup Q] {c : P → Q →* k} {KP NP : Subgroup P}
    {KQ NQ : Subgroup Q} [Fintype (KP ⧸ NP.subgroupOf KP)] [Fintype (KQ ⧸ NQ.subgroupOf KQ)]
    (h₁ : ∀ p ∈ NP, ∀ q ∈ KQ, c p q = 1) (h₂ : ∀ p ∈ KP, ∀ q ∈ NQ, c p q = 1)
    (h₃ : ∀ p ∈ KP, (∀ q ∈ KQ, c p q = 1) → p ∈ NP)
    (hc : ∀ p ∈ KP, ∀ q ∈ KQ, c p q ≠ 1 → c p q - 1 ∈ nonZeroDivisors k) {f : P → E} {x : E}
    (hf : ∀ p ∈ NP, f p = x) :
    ∑ b : KQ ⧸ NQ.subgroupOf KQ, ∑ a : KP ⧸ NP.subgroupOf KP, c (a.out : P) (b.out : Q) •
        f (a.out : P) =
      Fintype.card (KQ ⧸ NQ.subgroupOf KQ) • x := by
  classical
  -- The trivial coset is the only one whose representative is orthogonal to `K_Q`.
  have hone (a : KP ⧸ NP.subgroupOf KP) : (∀ q ∈ KQ, c (a.out : P) q = 1) ↔ a = 1 := by
    conv_rhs => rw [← QuotientGroup.out_eq' a]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨h₃ _ a.out.property, fun h q hq ↦ h₁ _ h q hq⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, sum_quotient_subgroupOf_out_of_mem_nonZeroDivisors _
    (h₂ _ (Subtype.prop _)) (hc _ (Subtype.prop _)), hone, ite_smul, zero_smul,
    Finset.sum_ite_eq' Finset.univ (1 : KP ⧸ NP.subgroupOf KP), Finset.mem_univ, ite_true,
    Nat.cast_smul_eq_nsmul]
  rw [hf _ (h₃ _ (Subtype.prop _) ((hone 1).2 rfl))]

end MonoidHom
