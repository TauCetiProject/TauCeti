/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Order.KrullDimension
public import Mathlib.SetTheory.Cardinal.ENat
public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Chains of convex subgroups and the rank over `ℤ`

Let `Γ` be a linearly ordered commutative group. Its rank over `ℤ`,
`Module.rank ℤ (Additive Γ)`, is the rational rank `dim_ℚ (ℚ ⊗ Γ)`. This file shows that the Krull
dimension of the chain of convex subgroups of `Γ` is at most this rank. For the value group of a
valuation, whose convex subgroups correspond to the coarsenings of the valuation, this is the
inequality *height ≤ rational rank*. The inequality can be strict: the subgroup `ℤ + ℤ√2` of `ℝ`
has rank two but only the two convex subgroups `⊥` and `⊤`.

The reason is that a convex subgroup `H` is *saturated*: if a nonzero power `g ^ n` lies in `H` then
so does `g`, because `|g|ₘ ≤ |g ^ n|ₘ`. Hence, given a strictly increasing chain
`H₀ < H₁ < ⋯ < Hₙ` of convex subgroups and elements `gᵢ ∈ Hᵢ₊₁ \ Hᵢ`, the `gᵢ` are independent
over `ℤ`: in a relation `∏ gᵢ ^ cᵢ = 1` whose last nonzero exponent is `c_j`, the power
`g_j ^ c_j` lies in `H_j`, so `g_j ∈ H_j`, a contradiction.

## Main results

* `TauCeti.ConvexSubgroup.mem_of_zpow_mem`: a convex subgroup containing a nonzero power of `g`
  contains `g`.
* `TauCeti.ConvexSubgroup.linearIndependent_of_mem_of_notMem`: elements chosen from the successive
  differences of a chain of convex subgroups are linearly independent over `ℤ`.
* `TauCeti.ConvexSubgroup.natCast_le_rank_of_strictMono`: a strictly increasing chain of `n + 1`
  convex subgroups forces rank at least `n`.
* `TauCeti.ConvexSubgroup.krullDim_le_rank`: the Krull dimension of the convex subgroups is at most
  the rank over `ℤ`.

## References

* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Mathematical
  Society Lecture Note Series 336, Cambridge University Press, 2006, Proposition 6.6.4.
-/

public section

open Cardinal

namespace TauCeti.ConvexSubgroup

variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]

/-- **Convex subgroups are saturated.** A convex subgroup containing a nonzero integer power of
`g` contains `g`. -/
theorem mem_of_zpow_mem {H : ConvexSubgroup Γ} {g : Γ} {n : ℤ} (hg : g ^ n ∈ H) (hn : n ≠ 0) :
    g ∈ H := by
  refine mem_of_mabs_le_mabs hg ?_
  rw [mabs_zpow, Int.abs_eq_natAbs, zpow_natCast]
  exact le_self_pow (one_le_mabs g) (Int.natAbs_ne_zero.mpr hn)

/-- **Independence along a chain of convex subgroups.** Let `H₀ ≤ H₁ ≤ ⋯ ≤ Hₙ` be convex subgroups
and `g₀, …, gₙ₋₁` elements with `gᵢ ∈ Hᵢ₊₁` and `gᵢ ∉ Hᵢ`. Then the `gᵢ` are linearly independent
over `ℤ` in `Additive Γ`. -/
theorem linearIndependent_of_mem_of_notMem {n : ℕ} {H : Fin (n + 1) → ConvexSubgroup Γ}
    (hH : Monotone H) {g : Fin n → Additive Γ} (hmem : ∀ i, (g i).toMul ∈ H i.succ)
    (hnotMem : ∀ i, (g i).toMul ∉ H i.castSucc) : LinearIndependent ℤ g := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    rw [← Fin.snoc_init_self g]
    refine .finSnoc' _ _ (ih (H := H ∘ Fin.castSucc) (hH.comp Fin.strictMono_castSucc.monotone)
      (fun i ↦ hmem i.castSucc) fun i ↦ hnotMem i.castSucc) fun c y hy hcy ↦ ?_
    -- The span of the first `n` elements lies in `Hₙ`.
    have hspan : ∀ z ∈ Submodule.span ℤ (Set.range (Fin.init g)),
        z.toMul ∈ H (Fin.last n).castSucc := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp [one_mem]) (fun a b _ _ ha hb ↦ ?_)
        (fun c a _ ha ↦ ?_) hz
      · rintro _ ⟨i, rfl⟩
        exact hH (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ)) (hmem i.castSucc)
      · simpa using mul_mem ha hb
      · simpa using zpow_mem ha c
    by_contra hc
    refine hnotMem (Fin.last n) (mem_of_zpow_mem (n := c) ?_ hc)
    have hneg : (c • g (Fin.last n)).toMul = (-y).toMul := by rw [eq_neg_of_add_eq_zero_left hcy]
    rw [toMul_zsmul] at hneg
    rw [hneg, toMul_neg]
    exact inv_mem (hspan y hy)

/-- **A chain of convex subgroups bounds the rank from below.** If `Γ` has a strictly increasing
chain `H₀ < H₁ < ⋯ < Hₙ` of convex subgroups, then `Γ` has rank at least `n` over `ℤ`. -/
theorem natCast_le_rank_of_strictMono {n : ℕ} (H : Fin (n + 1) → ConvexSubgroup Γ)
    (hH : StrictMono H) : (n : Cardinal) ≤ Module.rank ℤ (Additive Γ) := by
  have h (i : Fin n) : ∃ g : Γ, g ∈ H i.succ ∧ g ∉ H i.castSucc :=
    exists_mem_notMem_of_lt (hH (Fin.castSucc_lt_succ (i := i)))
  choose g hmem hnotMem using h
  simpa using (linearIndependent_of_mem_of_notMem hH.monotone
    (g := fun i ↦ Additive.ofMul (g i)) hmem hnotMem).cardinal_lift_le_rank

/-- **The Krull dimension of the convex subgroups is at most the rank over `ℤ`.** For the value
group of a valuation this is the inequality *height ≤ rational rank*. -/
theorem krullDim_le_rank :
    Order.krullDim (ConvexSubgroup Γ) ≤ (Module.rank ℤ (Additive Γ)).toENat := by
  refine iSup_le fun p ↦ WithBot.coe_le_coe.mpr ?_
  simpa using Cardinal.toENat.monotone' (natCast_le_rank_of_strictMono p p.strictMono)

end TauCeti.ConvexSubgroup
