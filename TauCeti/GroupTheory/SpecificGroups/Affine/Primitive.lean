/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finite.Perm
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.IntervalCases
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.Perm.Recognition

/-!
# The affine group `AGL(1, F)` as a primitive permutation group

The one-dimensional affine group `TauCeti.AffineGroup F` of a division ring `F` acts on `F` by
`x ↦ b + a x`. This action is `2`-transitive: any two distinct points can be sent to any two
distinct points by an affine map, and only one affine map does so, since an affine map fixing two
distinct points is the identity. In particular the action is primitive.

For a finite division ring with `q` elements the image of `AGL(1, F)` in the permutations of `F`
therefore has order `q (q - 1)`, which is smaller than the order `q! / 2` of the alternating group
as soon as `q ≥ 5`. It nevertheless contains long cycles, in two ways.

* For a finite field, multiplication by a generator of the cyclic group `Fˣ` is a single cycle
  of length `q - 1` fixing `0`.
* When `q` is prime, transitivity forces a cycle of length `q`.

These are the classical witnesses that the bound `p + 3 ≤ n` in Jordan's theorem
`TauCeti.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem` cannot be weakened to `p ≤ n` or to
`p + 1 ≤ n`: `AGL(1, 5)` is primitive of degree `5` and contains a `5`-cycle, and `AGL(1, 8)` is
primitive of degree `8` and contains a `7`-cycle, yet neither contains the alternating group. The
two counterexamples are stated in `TauCeti.GroupTheory.Perm.Jordan.Counterexamples`.

## Main results

* `TauCeti.AffineGroup.existsUnique_smul_eq_and_smul_eq`: `AGL(1, F)` is sharply
  `2`-transitive on `F`.
* `TauCeti.AffineGroup.isPreprimitive`: `AGL(1, F)` acts primitively on `F`, being
  `2`-transitive.
* `TauCeti.AffineGroup.isCancelSMul_embedding_two`: `AGL(1, F)` acts freely on the ordered pairs
  of distinct points, so over a division ring it is sharply `2`-transitive.
* `TauCeti.AffineGroup.natCard_range_toPermHom_eq_card_mul_card_units`: over any ring the
  permutation image of the affine group has order `|F| |Fˣ|`; over a division ring with `q`
  elements this is `q (q - 1)` (`TauCeti.AffineGroup.natCard_range_toPermHom`).
* `TauCeti.AffineGroup.not_alternatingGroup_le_range_toPermHom`: for `q ≥ 5` the image does not
  contain the alternating group.
* `TauCeti.AffineGroup.range_toPermHom_eq_top_iff`: over any finite ring with `q` elements the image
  is the full symmetric group exactly when `q ≤ 3`;
  `TauCeti.AffineGroup.range_toPermHom_zmod_three_eq_top` is the case of `𝔽₃`.
* `TauCeti.AffineGroup.exists_isCycle_mem_range_toPermHom_support_eq_compl_zero`: over a finite
  field with at least three elements the image contains a cycle with support `{0}ᶜ`.
* `TauCeti.AffineGroup.exists_isCycle_mem_range_toPermHom_support_eq_univ`: in prime degree the
  image contains a full cycle.

## References

* H. Wielandt, *Finite Permutation Groups*, §13.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, §3.3 and §7.7.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §2.6.
-/

public section

open Equiv Equiv.Perm Finset MulAction

namespace TauCeti

namespace AffineGroup

/-- The affine group of a ring without zero divisors acts freely on the ordered pairs of distinct
points: an affine map fixing two distinct points is the identity. Over a division ring, where the
action is `2`-transitive, it is therefore sharply `2`-transitive. -/
instance isCancelSMul_embedding_two {F : Type*} [Ring F] [NoZeroDivisors F] :
    IsCancelSMul (AffineGroup F) (Fin 2 ↪ F) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g e he ↦ ?_
  have hfix (i : Fin 2) : g • e i = e i := by rw [← smul_apply, he]
  -- The linear part of `g` multiplies the nonzero difference `e 0 - e 1` by `1`.
  have hright : (g.right : F) = 1 := by
    have hne : e 0 - e 1 ≠ 0 := sub_ne_zero.mpr (e.injective.ne (by decide))
    have := g.smul_sub_smul (e 0) (e 1)
    rw [hfix, hfix] at this
    exact mul_right_cancel₀ hne (this.symm.trans (one_mul _).symm)
  have hleft : g.left.toAdd = 0 := by
    have := hfix 0
    rwa [AffineGroup.smul_def, hright, one_mul, add_eq_right] at this
  exact AffineGroup.ext (by simpa using hleft) (by simpa using hright)

/-- The image of the affine group in the permutations of the ring has order `|F| |Fˣ|`. -/
theorem natCard_range_toPermHom_eq_card_mul_card_units {F : Type*} [Ring F] :
    Nat.card (toPermHom (AffineGroup F) F).range = Nat.card F * Nat.card Fˣ :=
  (Nat.card_range_of_injective (f := toPermHom (AffineGroup F) F) toPerm_injective).trans
    (card_affineGroup_eq_card_mul_card_units F)

section DivisionRing

variable {F : Type*} [DivisionRing F]

/-- The affine group of a division ring acts `2`-transitively on it: two distinct points can be
sent to any two distinct points by an affine map. -/
instance isMultiplyPretransitive_two : IsMultiplyPretransitive (AffineGroup F) F 2 := by
  rw [is_two_pretransitive_iff]
  intro a b c d hab hcd
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hs : (d - c) * (b - a)⁻¹ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hcd.symm) (inv_ne_zero hba)
  set s := (d - c) * (b - a)⁻¹ with hs_def
  have h : s * (b - a) = d - c := by rw [hs_def, mul_assoc, inv_mul_cancel₀ hba, mul_one]
  refine ⟨⟨Multiplicative.ofAdd (c - s * a), Units.mk0 s hs⟩, ?_, ?_⟩
  · simp only [AffineGroup.smul_def, toAdd_ofAdd, Units.val_mk0, sub_add_cancel]
  · simp only [AffineGroup.smul_def, toAdd_ofAdd, Units.val_mk0]
    -- `c - s a + s b = c + s (b - a)`, and `s (b - a) = d - c` by the choice of `s`.
    rw [sub_add_eq_add_sub, add_sub_assoc, ← mul_sub, h, add_sub_cancel]

/-- **The affine group of a division ring is sharply `2`-transitive**: two distinct points are sent
to two given distinct points by exactly one affine map. -/
theorem existsUnique_smul_eq_and_smul_eq {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃! g : AffineGroup F, g • x₁ = y₁ ∧ g • x₂ = y₂ := by
  obtain ⟨g, hg₁, hg₂⟩ :=
    (is_two_pretransitive_iff (G := AffineGroup F)).1 inferInstance hx hy
  refine ⟨g, ⟨hg₁, hg₂⟩, fun h ⟨hh₁, hh₂⟩ ↦ ?_⟩
  -- Both maps agree on the ordered pair `(x₁, x₂)`, on which the action is free.
  refine IsCancelSMul.right_cancel h g (Function.Embedding.embFinTwo hx) ?_
  ext i
  fin_cases i
  · simpa [smul_apply, Function.Embedding.embFinTwo_apply_zero] using hh₁.trans hg₁.symm
  · simpa [smul_apply, Function.Embedding.embFinTwo_apply_one] using hh₂.trans hg₂.symm

/-- The affine group of a division ring acts primitively on it. -/
instance isPreprimitive : IsPreprimitive (AffineGroup F) F :=
  isPreprimitive_of_is_two_pretransitive inferInstance

/-- The image of the affine group in the permutations of the division ring has order
`|F| (|F| - 1)`. -/
theorem natCard_range_toPermHom :
    Nat.card (toPermHom (AffineGroup F) F).range = Nat.card F * (Nat.card F - 1) := by
  rw [natCard_range_toPermHom_eq_card_mul_card_units, Nat.card_units]

/-- **`AGL(1, F)` does not contain the alternating group** once `F` has at least five elements:
its order `q (q - 1)` is smaller than `q! / 2`. -/
theorem not_alternatingGroup_le_range_toPermHom [Fintype F] [DecidableEq F]
    (hF : 5 ≤ Nat.card F) :
    ¬ alternatingGroup F ≤ (toPermHom (AffineGroup F) F).range := by
  intro h
  have hle := Subgroup.card_le_of_le h
  have h2 := two_mul_nat_card_alternatingGroup (α := F)
  rw [natCard_range_toPermHom] at hle
  rw [Nat.card_perm] at h2
  obtain ⟨m, hm⟩ : ∃ m, Nat.card F = m + 5 := ⟨Nat.card F - 5, by omega⟩
  simp only [hm, Nat.reduceSubDiff] at hle h2
  -- `(m + 5)! = (m + 5) (m + 4) (m + 3)!` with `(m + 3)! ≥ 3! = 6`.
  have h6 : 6 ≤ (m + 3).factorial := Nat.factorial_le (m := 3) (by omega)
  rw [Nat.factorial_succ, Nat.factorial_succ] at h2
  nlinarith

/-- **`AGL(1, F)` contains a full cycle in prime degree.** When the number of elements of `F` is
prime, the transitive group `AGL(1, F)` contains a cycle moving every point. -/
theorem exists_isCycle_mem_range_toPermHom_support_eq_univ [Fintype F] [DecidableEq F]
    (hp : (Nat.card F).Prime) :
    ∃ g ∈ (toPermHom (AffineGroup F) F).range, g.IsCycle ∧ g.supportFinset = univ :=
  exists_isCycle_mem_of_isPretransitive_of_prime_card
    ((isPretransitive_range_toPermHom_iff _ _).2 inferInstance)
    (Nat.card_eq_fintype_card (α := F) ▸ hp)

end DivisionRing

/-- **When the affine group is the full symmetric group.** For a finite ring `F` the affine
permutations exhaust the permutations of `F` exactly when `|F| ≤ 3`. -/
theorem range_toPermHom_eq_top_iff {F : Type*} [Ring F] [Finite F] :
    (toPermHom (AffineGroup F) F).range = ⊤ ↔ Nat.card F ≤ 3 := by
  cases subsingleton_or_nontrivial F
  · exact iff_of_true (Subsingleton.elim _ _) (by simp)
  rw [← Subgroup.card_eq_iff_eq_top, natCard_range_toPermHom_eq_card_mul_card_units, Nat.card_perm]
  refine ⟨fun h ↦ Nat.le_three_of_factorial_le_mul_sub_one <| h.symm.le.trans <|
    Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (natCard_units_lt F)), fun h3 ↦ ?_⟩
  -- A ring of order `2` or `3` is the prime field of that order, so has `|F| - 1` units.
  have hF : 2 ≤ Nat.card F := Finite.one_lt_card
  have hp : (Nat.card F).Prime := by interval_cases Nat.card F <;> decide
  have : Fact (Nat.card F).Prime := ⟨hp⟩
  have := Fintype.ofFinite F
  have e := ZMod.ringEquivOfPrime F hp Fintype.card_eq_nat_card
  rw [← Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv, Nat.card_units, Nat.card_zmod]
  interval_cases Nat.card F <;> rfl

/-- The affine group of `𝔽₃` is the full symmetric group of `𝔽₃`. -/
theorem range_toPermHom_zmod_three_eq_top :
    (toPermHom (AffineGroup (ZMod 3)) (ZMod 3)).range = ⊤ :=
  range_toPermHom_eq_top_iff.2 (Nat.card_zmod 3).le

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **`AGL(1, F)` contains a cycle of length `q - 1`.** Over a finite field with at least three
elements, multiplication by a generator of the cyclic group `Fˣ` is a single cycle moving every
nonzero element and fixing `0`. -/
theorem exists_isCycle_mem_range_toPermHom_support_eq_compl_zero (hF : 2 < Nat.card F) :
    ∃ g ∈ (toPermHom (AffineGroup F) F).range, g.IsCycle ∧ g.supportFinset = {0}ᶜ := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hu1 : u ≠ 1 := by
    rintro rfl
    have := orderOf_eq_card_of_forall_mem_zpowers hu
    rw [orderOf_one, Nat.card_units] at this
    omega
  have hu1' : (u : F) ≠ 1 := fun h ↦ hu1 (Units.ext h)
  set σ := toPermHom (AffineGroup F) F (SemidirectProduct.inr u) with hσ
  have hpow (k : ℤ) (x : F) : (σ ^ k) x = ((u ^ k : Fˣ) : F) * x := by
    -- `σ ^ k` is the image of `inr (u ^ k)`, which acts by `x ↦ 0 + u ^ k * x`.
    rw [hσ, ← map_zpow, ← map_zpow SemidirectProduct.inr]
    simp [AffineGroup.smul_def, -map_zpow]
  have hfix (x : F) : σ x = x ↔ x = 0 := by
    have := hpow 1 x
    rw [zpow_one, zpow_one] at this
    rw [this]
    refine ⟨fun h ↦ by_contra fun hx ↦ hu1' (mul_right_cancel₀ hx (h.trans (one_mul x).symm)),
      fun h ↦ by rw [h, mul_zero]⟩
  refine ⟨σ, ⟨_, rfl⟩, ⟨1, fun h ↦ one_ne_zero ((hfix 1).1 h), fun y hy ↦ ?_⟩, ?_⟩
  · have hy0 : y ≠ 0 := fun h ↦ hy ((hfix y).2 h)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hu (Units.mk0 y hy0))
    exact ⟨k, by rw [hpow, hk, Units.val_mk0, mul_one]⟩
  · ext x
    simp [mem_supportFinset_iff, hfix]

end Field

end AffineGroup

end TauCeti
