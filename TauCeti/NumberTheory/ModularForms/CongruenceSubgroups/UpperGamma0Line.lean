/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The cosets of `Γ ∩ Γ⁰(p)` and the projective line over `𝔽_p`

Let `p` be prime and `Γ ≤ SL(2, ℤ)`. Sending `γ = [[a, b], [c, d]]` to the line through `(d, -b)`
modulo `p` identifies two elements exactly when `γ⁻¹ γ'` has upper right entry divisible by `p`,
that is lies in the transpose `Γ⁰(p)` of `Γ₀(p)`. So it induces an injective map
`CongruenceSubgroup.upperCosetLine` from the cosets of `Γ ∩ Γ⁰(p)` in `Γ` to `ℙ¹(𝔽_p)`. When
`p ∤ N` and `Γ(N) ≤ Γ`, the subgroup `Γ ∩ Γ⁰(p)` has index `p + 1` in `Γ`, as many as there are
points of `ℙ¹(𝔽_p)`, so the map is a bijection.

## Main definitions

* `CongruenceSubgroup.upperCosetLine`: the point of `ℙ¹(𝔽_p)` attached to a coset of
  `Γ ∩ Γ⁰(p)` in `Γ`.
* `CongruenceSubgroup.upperCosetLineEquiv`: at tame level, the resulting equivalence
  `Γ ⧸ (Γ ∩ Γ⁰(p)) ≃ ℙ¹(𝔽_p)`.

## Main results

* `CongruenceSubgroup.index_upperGamma0_subgroupOf`: at tame level, `[Γ : Γ ∩ Γ⁰(p)] = p + 1`.
* `CongruenceSubgroup.upperCosetLine_injective`, `CongruenceSubgroup.upperCosetLine_bijective`:
  the point map is injective, and bijective at tame level.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace CongruenceSubgroup

variable {N p : ℕ} [hp : Fact p.Prime] {Γ : Subgroup SL(2, ℤ)}

variable (p) in
/-- The lines through `(d, -b)` and `(d', -b')` modulo `p` agree exactly when `γ⁻¹ γ'` lies in
`Γ⁰(p)`. -/
private theorem mk_coset_vec_eq_iff (γ γ' : SL(2, ℤ)) :
    Projectivization.mk (ZMod p) _
          (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ) =
        Projectivization.mk (ZMod p) _
          (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ') ↔
      γ⁻¹ * γ' ∈ upperGamma0 p := by
  rw [Projectivization.mk_eq_mk_iff_det_eq_zero, mem_upperGamma0_iff_dvd,
    inv_mul_apply_zero_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, det_fin_two]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val', empty_val', cons_val_fin_one]
  push_cast
  constructor <;> intro h <;> linear_combination -h

variable (p) in
/-- At tame level, `Γ ∩ Γ⁰(p)` has index `p + 1` in `Γ`, as `Γ⁰(p)` does in `SL(2, ℤ)`. -/
theorem index_upperGamma0_subgroupOf (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    ((upperGamma0 p).subgroupOf Γ).index = p + 1 := by
  rw [← Subgroup.relIndex, relIndex_eq_index_of_Gamma_le hpN (Gamma_le_upperGamma0 p) hΓ,
    upperGamma0_prime_index hp.out]

variable (p Γ) in
/-- The point of `ℙ¹(𝔽_p)` attached to a coset of `Γ ∩ Γ⁰(p)` in `Γ`: the line through `(d, -b)`
modulo `p` for a representative `γ = [[a, b], [c, d]]`. It is injective
(`CongruenceSubgroup.upperCosetLine_injective`), at tame level a bijection
(`CongruenceSubgroup.upperCosetLine_bijective`). -/
noncomputable def upperCosetLine :
    Γ ⧸ (upperGamma0 p).subgroupOf Γ → ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Quotient.lift (fun γ : Γ ↦ Projectivization.mk (ZMod p) _
      (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ))
    fun _ _ h ↦ (mk_coset_vec_eq_iff p _ _).mpr <|
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)

/-- The point of the coset of `γ` is the line through `(d, -b)` for `γ = [[a, b], [c, d]]`. -/
@[simp]
theorem upperCosetLine_mk (γ : Γ) :
    upperCosetLine p Γ (γ : Γ ⧸ (upperGamma0 p).subgroupOf Γ) =
      Projectivization.mk (ZMod p) _
        (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ) :=
  (rfl)

/-- Two cosets of `Γ ∩ Γ⁰(p)` in `Γ` with the same point of `ℙ¹(𝔽_p)` are equal. -/
theorem upperCosetLine_injective : Function.Injective (upperCosetLine p Γ) := by
  intro c c' h
  induction c using QuotientGroup.induction_on with | H γ => ?_
  induction c' using QuotientGroup.induction_on with | H γ' => ?_
  rw [upperCosetLine_mk, upperCosetLine_mk] at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact (mk_coset_vec_eq_iff p _ _).mp h

/-- At tame level, the point map on the cosets of `Γ ∩ Γ⁰(p)` in `Γ` is a bijection onto
`ℙ¹(𝔽_p)`: it is injective, and both sides have `p + 1` elements. -/
theorem upperCosetLine_bijective (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Function.Bijective (upperCosetLine p Γ) := by
  -- both sides have `p + 1` elements: `[Γ : Γ ∩ Γ⁰(p)] = [SL(2, ℤ) : Γ⁰(p)]` as `Γ(N) ≤ Γ`
  refine upperCosetLine_injective.bijective_of_nat_card_le ?_
  rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod,
    ← Subgroup.index_eq_card, index_upperGamma0_subgroupOf p hpN hΓ]

/-- At tame level, the cosets of `Γ ∩ Γ⁰(p)` in `Γ` correspond to the points of `ℙ¹(𝔽_p)`, by
`CongruenceSubgroup.upperCosetLine`. -/
noncomputable def upperCosetLineEquiv (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Γ ⧸ (upperGamma0 p).subgroupOf Γ ≃ ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Equiv.ofBijective _ (upperCosetLine_bijective hpN hΓ)

@[simp]
theorem upperCosetLineEquiv_apply (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (c : Γ ⧸ (upperGamma0 p).subgroupOf Γ) :
    upperCosetLineEquiv hpN hΓ c = upperCosetLine p Γ c := by
  rw [upperCosetLineEquiv, Equiv.ofBijective_apply]

end CongruenceSubgroup
