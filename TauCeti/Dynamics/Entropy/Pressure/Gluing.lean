/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Set.Defs
import TauCeti.Analysis.Asymptotics.ExpGrowth

/-!
# Shared counting and growth estimates for pressure gluing proofs

This module collects the dynamics-independent algebraic and counting lemmas shared by the discrete
and continuous-time specification upper bounds for topological pressure sums:

* `TauCeti.sum_le_of_pairwiseDisjoint_of_mem_ball`: bounding a sum over a finite set of indices
  mapped to points with pairwise disjoint balls by any bound on pairwise disjoint sums.
* `TauCeti.prod_ofReal_exp_le_pow_mul_of_sum_le`: converting an additive upper bound on a sum of
  exponents into a multiplicative bound on the product of `ENNReal.ofReal (Real.exp _)`.
* `TauCeti.sum_pow_le_mul_of_fiber_bound`: bounding `(∑ x ∈ s, w x) ^ k` by coding `k`-tuples
  into `Fin k → Finset.range M` and applying a uniform bound on each fiber.
* `TauCeti.le_ofReal_mul_exp_of_pow_le`: converting `a ^ k ≤ c ^ k * u ((n + τ) * k)` with
  `expGrowthSup u ≤ P` into `a ≤ c * exp (τ * P) * exp (n * P)`.
* `TauCeti.exists_forall_mem_Icc_of_lower_of_upper`: combining a uniform small-scale lower bound
  with a per-scale upper bound into a two-sided bound with constant `C ≥ 1`.
-/

public section

open ExpGrowth Set
open scoped ENNReal

namespace TauCeti

/-- If `y : α → X` maps points of `Q` to points whose balls `B (y x)` are separated whenever
`x ≠ x'`, and every point lies in its own ball, then `y` is injective on `Q` and its image is
pairwise disjoint for `B`. Hence the sum of weights along `y` is bounded by `S`. -/
theorem sum_le_of_pairwiseDisjoint_of_mem_ball {α X M : Type*} [AddCommMonoid M] [LE M]
    {B : X → Set X} (hself : ∀ p, p ∈ B p) {Q : Finset α} {y : α → X}
    (hsep : ∀ x ∈ Q, ∀ x' ∈ Q, ∀ z, z ∈ B (y x) → z ∈ B (y x') → x = x')
    (w : X → M) {S : M}
    (hS : ∀ s : Finset X, (s : Set X).PairwiseDisjoint B → ∑ p ∈ s, w p ≤ S) :
    ∑ x ∈ Q, w (y x) ≤ S := by
  classical
  have hinj : (Q : Set α).InjOn y := fun x hx x' hx' he ↦
    hsep x hx x' hx' (y x) (hself _) (he ▸ hself _)
  rw [← Finset.sum_image (f := w) hinj]
  refine hS _ ?_
  rw [Finset.coe_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
  exact Set.disjoint_left.2 fun z hz hz' ↦ hne (congrArg y (hsep x hx x' hx' z hz hz'))

/-- An additive bound `∑ i, a i ≤ card ι * c + b` converts into a product bound on
`ENNReal.ofReal (Real.exp (a i))`. -/
theorem prod_ofReal_exp_le_pow_mul_of_sum_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {b c : ℝ}
    (h : ∑ i, a i ≤ Fintype.card ι * c + b) :
    ∏ i, ENNReal.ofReal (Real.exp (a i)) ≤
      ENNReal.ofReal (Real.exp c) ^ Fintype.card ι * ENNReal.ofReal (Real.exp b) := by
  calc ∏ i, ENNReal.ofReal (Real.exp (a i))
      = ENNReal.ofReal (Real.exp (∑ i, a i)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (Fintype.card ι * c + b)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
    _ = ENNReal.ofReal (Real.exp c) ^ Fintype.card ι * ENNReal.ofReal (Real.exp b) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_natCast_mul,
          ENNReal.ofReal_pow (Real.exp_pos _).le]

/-- **Tuple-fiber counting.** If every `k`-tuple `x` of elements of `s` has weight product at most
`D ^ k * W x` and is assigned a code in `Fin k → {0, ..., M - 1}` whose fibers have `W`-sum at
most `S`, then `(∑ x ∈ s, w x) ^ k ≤ (M * D) ^ k * S`. -/
theorem sum_pow_le_mul_of_fiber_bound {X : Type*} {s : Finset X} {k M : ℕ}
    (w : X → ℝ≥0∞) (W : (Fin k → X) → ℝ≥0∞) (code : (Fin k → X) → (Fin k → ℕ))
    {D S : ℝ≥0∞}
    (hprod : ∀ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∏ i, w (x i) ≤ D ^ k * W x)
    (hcode : ∀ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s), ∀ i, code x i < M)
    (hfiber : ∀ h ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range M),
      ∑ x ∈ Fintype.piFinset (fun _ : Fin k ↦ s) with code x = h, W x ≤ S) :
    (∑ x ∈ s, w x) ^ k ≤ ((M : ℝ≥0∞) * D) ^ k * S := by
  classical
  let P : Finset (Fin k → X) := Fintype.piFinset fun _ : Fin k ↦ s
  let H : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.range M
  have hmaps : ∀ x ∈ P, code x ∈ H :=
    fun x hx ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (hcode x hx i)
  calc (∑ x ∈ s, w x) ^ k = ∑ x ∈ P, ∏ i, w (x i) := Finset.sum_pow' s w k
    _ ≤ ∑ x ∈ P, D ^ k * W x := Finset.sum_le_sum hprod
    _ = D ^ k * ∑ h ∈ H, ∑ x ∈ P with code x = h, W x := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ D ^ k * ∑ _h ∈ H, S := by
        gcongr with h hh
        exact hfiber h hh
    _ = ((M : ℝ≥0∞) * D) ^ k * S := by
        rw [Finset.sum_const, Fintype.card_piFinset_const, Finset.card_range, nsmul_eq_mul,
          mul_pow, ← mul_assoc]
        push_cast
        ring

/-- If `a ^ k ≤ (ofReal c) ^ k * u ((n + τ) * k)` for all `k`, with `c > 0`, `n + τ ≠ 0`, and
`expGrowthSup u ≤ P`, then `a ≤ ofReal (c * exp (τ * P) * exp (n * P))`. -/
theorem le_ofReal_mul_exp_of_pow_le {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞} {c P : ℝ} {n τ : ℕ}
    (hc : 0 < c) (hnt : n + τ ≠ 0)
    (hpow : ∀ k : ℕ, a ^ k ≤ ENNReal.ofReal c ^ k * u ((n + τ) * k))
    (hgrowth : expGrowthSup u ≤ (P : EReal)) :
    a ≤ ENNReal.ofReal (c * Real.exp (τ * P) * Real.exp (n * P)) := by
  refine (le_mul_exp_expGrowthSup (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hnt
    hpow).trans ?_
  calc ENNReal.ofReal c * EReal.exp ((n + τ : ℕ) * expGrowthSup u)
      ≤ ENNReal.ofReal c * EReal.exp ((n + τ : ℕ) * (P : EReal)) := by gcongr
    _ = ENNReal.ofReal (c * Real.exp (τ * P) * Real.exp (n * P)) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le,
          mul_assoc c, ← Real.exp_add]
        congr 3
        push_cast
        ring

/-- Combine a small-scale lower bound (with constant `C₁` independent of `ε ≤ ε₀`) and a per-scale
upper bound (with constant `C₂` depending on `ε`) into a two-sided bound with constant `C ≥ 1`. -/
theorem exists_forall_mem_Icc_of_lower_of_upper {ι : Type*} {Z : ℝ → ι → ℝ≥0∞} {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) {ε₀ C₁ : ℝ} (hε₀ : 0 < ε₀)
    (hlow : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal C₁ * Z ε i)
    (hup : ∀ ε, 0 < ε → ∃ C₂ : ℝ, ∀ i, Z ε i ≤ ENNReal.ofReal (C₂ * g i)) :
    ∃ ε₀' > 0, ∀ ε, 0 < ε → ε ≤ ε₀' → ∃ C ≥ 1, ∀ i,
      Z ε i ∈ Icc (ENNReal.ofReal (C⁻¹ * g i)) (ENNReal.ofReal (C * g i)) := by
  refine ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨C₂, hupε⟩ := hup ε hε
  let C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := one_pos.trans_le hC
  refine ⟨C, hC, fun i ↦ ⟨?_, (hupε i).trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  · rw [ENNReal.ofReal_mul (inv_pos.2 hC₀).le, ENNReal.ofReal_inv_of_pos hC₀,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC₀).ne' ENNReal.ofReal_ne_top]
    refine (hlow ε hε hle i).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hg i)

end TauCeti
