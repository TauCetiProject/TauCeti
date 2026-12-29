/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.Cyclotomic.Adjoin
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.NormedAlgebra
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RootsOfUnity.Ultrametric

/-!
# Reduction of integral elements at a finite cyclotomic level

For a primitive root `ζ` of order `p ^ (m + 1)` in a normed extension of `ℚ_[p]`,
`IsPrimitiveRoot.exists_norm_sum_sub_le` gives a polynomial in `ζ - 1` with natural
coefficients representing an integral element of that level modulo `p`.
-/

public section

open IntermediateField

/-- In `ℚ_p(μ_{p^(m+1)})`, with `ζ` a primitive `p ^ (m + 1)`-th root of unity, an element of norm
at most `1` is congruent modulo `p` to a polynomial in `ζ - 1` with natural coefficients. -/
theorem IsPrimitiveRoot.exists_norm_sum_sub_le {p m : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] {ζ x : K}
    (hζ : IsPrimitiveRoot ζ (p ^ (m + 1)))
    (hx : x ∈ adjoin ℚ_[p] {y : K | y ^ p ^ (m + 1) = 1}) (hx1 : ‖x‖ ≤ 1) :
    ∃ (d : ℕ) (b : ℕ → ℕ), ‖(∑ i ∈ Finset.range d, (b i : K) * (ζ - 1) ^ i) - x‖ ≤
      (p : ℝ)⁻¹ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hp : p.Prime := Fact.out
  have hπφ : ‖ζ - 1‖ ^ (p ^ (m + 1)).totient = (p : ℝ)⁻¹ :=
    hζ.norm'_sub_one_pow_totient_prime_pow.trans (TauCeti.norm_natCast_p (p := p))
  have hπ1 : ‖ζ - 1‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg _) (Nat.totient_pos.mpr
      (pow_pos hp.pos (m + 1))).ne').1
      (hπφ ▸ inv_le_one_of_one_le₀ (mod_cast hp.one_lt.le : (1 : ℝ) ≤ p))
  obtain ⟨a, rfl⟩ := hζ.exists_sum_smul_sub_one_pow_eq hx
  have hb : ∀ i, ∃ b : ℕ, i ∈ Finset.range (p ^ (m + 1)).totient →
      ‖(b : ℚ_[p]) - a i‖ ≤ (p : ℝ)⁻¹ := by
    intro i
    by_cases hi : i ∈ Finset.range (p ^ (m + 1)).totient
    swap
    · exact ⟨0, fun h ↦ (hi h).elim⟩
    have ha1 : ‖a i‖ ≤ 1 := TauCeti.norm_le_one_of_norm_sum_smul_pow_le_one hπφ hx1
      (Finset.mem_range.1 hi)
    let c : ℤ_[p] := ⟨a i, ha1⟩
    refine ⟨c.appr 1, fun _ ↦ ?_⟩
    have := c.norm_sub_appr_le 1
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, norm_sub_rev] at this
    exact this.trans_eq (by simp)
  choose b hb using hb
  refine ⟨(p ^ (m + 1)).totient, b, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  rw [← map_natCast (algebraMap ℚ_[p] K), ← Algebra.smul_def, ← sub_smul, norm_smul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hπ1)).trans (hb i hi)
