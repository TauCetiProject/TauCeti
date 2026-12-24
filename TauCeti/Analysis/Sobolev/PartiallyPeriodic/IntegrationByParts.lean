/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Periodic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

/-!
# Integration by parts in partially periodic Sobolev spaces

For two elements `x` and `y` of the mixed Sobolev space `Hᵏ⁺¹_Λ` and any fundamental domain `F` of
the group of periods `Λ`,

`∫_F (∂ᵢ x) y = -∫_F x (∂ᵢ y)`.

There is no boundary term, although `F` may be unbounded. So the partial derivatives
`∂ᵢ : H¹_Λ → H⁰_Λ` are skew-symmetric for the inner product of `H⁰_Λ`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.setIntegral_weakDeriv_mul_eq_neg`: integration by parts for two
  elements of `Hᵏ⁺¹_Λ`, and `TauCeti.PartiallyPeriodicSobolev.sum_setIntegral_weakDeriv_mul_eq_neg`
  for maps to `ℝᴺ`.
* `TauCeti.PartiallyPeriodicSobolev.inner_eq_setIntegral`: the inner product of `H⁰_Λ` is that of
  `L²` over any fundamental domain.
* `TauCeti.PartiallyPeriodicSobolev.inner_weakDeriv_inclusion_eq_neg`: the partial derivatives are
  skew-symmetric.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ] {k : ℕ}
  {F : Set (EuclideanSpace ℝ (Fin n))}

/-- **Integration by parts in `Hᵏ⁺¹_Λ`**: `∫_F (∂ᵢ x) y = -∫_F x (∂ᵢ y)` for every fundamental
domain `F` of `Λ`. -/
theorem setIntegral_weakDeriv_mul_eq_neg (hF : IsAddFundamentalDomain Λ F volume) (i : Fin n)
    (x y : sobolevSpace Λ (k + 1)) :
    ∫ z in F, (weakDeriv i x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
        (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z =
      -∫ z in F, (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
        (weakDeriv i y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  have hL {l : ℕ} (z : sobolevSpace Λ l) :
      MemLp (z : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) 2 (volume.restrict F) := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily z
    simpa only [hg.zero_eq] using memLp_of_isWeakDerivFamily hF z hg (α := 0) (by simp)
  exact hF.setIntegral_mul_eq_neg_of_hasWeakLineDerivOn (hasWeakLineDerivOn_weakDeriv i x)
    (hasWeakLineDerivOn_weakDeriv i y) (fun _ ha ↦ ae_periodic x ha) (fun _ ha ↦ ae_periodic y ha)
    (hL x) (hL _) (hL y) (hL _)

/-- The inner product of `H⁰_Λ` is the `L²` inner product over any fundamental domain. -/
theorem inner_eq_setIntegral (hF : IsAddFundamentalDomain Λ F volume) (x y : sobolevSpace Λ 0) :
    ⟪x, y⟫_ℝ = ∫ z in F, (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
      (y : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  obtain ⟨h, hh⟩ := exists_isWeakDerivFamily y
  rw [inner_eq_sum_setIntegral hF hg hh]
  simp [Finset.Nat.antidiagonalTuple_zero_right, hg.zero_eq, hh.zero_eq]

/-- **Integration by parts as skew-symmetry of `∂ᵢ`**: in the inner product of `H⁰_Λ`,
`⟪∂ᵢ x, y⟫ = -⟪x, ∂ᵢ y⟫` for `x y : H¹_Λ`. -/
theorem inner_weakDeriv_inclusion_eq_neg (i : Fin n) (x y : sobolevSpace Λ 1) :
    ⟪weakDeriv i x, inclusion zero_le_one y⟫_ℝ = -⟪inclusion zero_le_one x, weakDeriv i y⟫_ℝ := by
  have hF := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain.choose_spec
  simpa only [inner_eq_setIntegral hF, coe_inclusion] using
    setIntegral_weakDeriv_mul_eq_neg hF i x y

/-- The partial derivative of an element of `H¹_Λ` is orthogonal in `H⁰_Λ` to the element. -/
theorem inner_weakDeriv_inclusion_self (i : Fin n) (x : sobolevSpace Λ 1) :
    ⟪weakDeriv i x, inclusion zero_le_one x⟫_ℝ = 0 := by
  have h := inner_weakDeriv_inclusion_eq_neg i x x
  rw [real_inner_comm (weakDeriv i x)] at h
  linarith

/-- **Integration by parts for maps to `ℝᴺ`**, summed over the coordinates. -/
theorem sum_setIntegral_weakDeriv_mul_eq_neg {N : ℕ} (hF : IsAddFundamentalDomain Λ F volume)
    (i : Fin n) (x y : sobolevSpaceVec Λ (k + 1) N) :
    ∑ j, ∫ z in F, (weakDeriv i (x j) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
        (y j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z =
      -∑ j, ∫ z in F, (x j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z *
        (weakDeriv i (y j) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ setIntegral_weakDeriv_mul_eq_neg hF i (x j) (y j)

end TauCeti.PartiallyPeriodicSobolev
