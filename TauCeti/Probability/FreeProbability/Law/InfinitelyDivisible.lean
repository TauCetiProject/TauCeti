/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
public import TauCeti.Probability.FreeProbability.Law.Arcsine
import TauCeti.Combinatorics.NoncrossingPartition.Asymptotic

/-!
# Free cumulants of freely infinitely divisible laws are conditionally positive

A compactly supported probability measure `μ` on `ℝ` is *freely infinitely divisible* when it has
compactly supported free convolution roots of every order: for every `N ≥ 1` there is a compactly
supported probability measure `ν` with `ν^{⊞N} = μ`. The free Lévy–Khintchine theorem
characterizes these laws by their free cumulants. This file proves that the condition it imposes
is necessary: the free cumulants of a freely infinitely divisible law are *conditionally
positive*, that is, the infinite Hankel matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` is positive
semidefinite, `∑_{i,j<r} ξᵢ ξⱼ κ_{i+j+2}(μ) ≥ 0` for every `r` and every `ξ : Fin r → ℝ`. Roots
of arbitrarily large order suffice.

If `ν^{⊞N} = μ`, the free cumulants of `ν` are `κ_k(μ) / N`, so by the moment–cumulant formula
`N m_n(ν) = ∑_{π ∈ NC(n)} N^{1 - |π|} ∏_{B ∈ π} κ_{|B|}(μ)` for `n ≥ 1`, which tends to `κ_n(μ)`
as `N → ∞`: only the partition with one block carries no negative power of `N`. The shifted
moment Hankel matrix `(m_{i+j+2}(ν))_{i,j}` of a measure is positive semidefinite, and so is
its multiple by `N`; positive semidefiniteness passes to the limit.

As an example, the symmetric Bernoulli law `β = (δ₋₁ + δ₁) / 2`, whose fourth free cumulant is
`κ₄(β) = -1`, is not freely infinitely divisible, although `β ⊞ β` is the arcsine law.

## Main results

* `MeasureTheory.Measure.posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq`: if `μ`
  has compactly supported free convolution roots `ν^{⊞N} = μ` of arbitrarily large order `N`,
  then the Hankel matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` is positive semidefinite.
* `MeasureTheory.Measure.not_frequently_exists_freeConvPow_eq_rademacherMeasure`: the symmetric
  Bernoulli law has no compactly supported free convolution roots of large order.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 13, in
  particular Theorem 13.16.
-/

public section

noncomputable section

open Filter Finset Matrix Polynomial TauCeti TauCeti.Probability Topology

namespace MeasureTheory.Measure

/-- If `ν^{⊞N} = μ` for a compactly supported probability measure `ν` and `N ≠ 0`, the moments of
`ν` are given by the free cumulants of `μ`: for `n ≥ 1`,
`∫ x ^ n dν = ∑_{π ∈ NC(n)} ∏_{B ∈ π} κ_{|B|}(μ) / N`. -/
private theorem integral_pow_eq_sum_prod_freeCumulant_div {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : IsCompact ν.support) {N : ℕ} (hN : N ≠ 0)
    (hνμ : ν.freeConvPow N = μ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, x ^ n ∂ν = ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
      ∏ B ∈ π.val.parts, μ.freeCumulant #B / N := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h := ν.integral_pow_card_eq_sum_prod_freeCumulant (univ_nonempty (α := Fin n))
  rw [card_univ, Fintype.card_fin] at h
  rw [h]
  refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun B hB => ?_
  rw [← hνμ, freeCumulant_freeConvPow hν (π.val.nonempty_of_mem_parts hB).card_ne_zero N]
  field_simp

/-- `N` times the moment `∑_{π ∈ NC(n)} ∏_{B ∈ π} κ_{|B|}(μ) / N` of an `N`-th free convolution
root of `μ` tends to `κ_n(μ)` as `N → ∞`, for `n ≥ 1`. -/
private theorem tendsto_natCast_mul_sum_prod_freeCumulant_div (μ : Measure ℝ) {n : ℕ}
    (hn : n ≠ 0) :
    Tendsto (fun N : ℕ => (N : ℝ) * ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
      ∏ B ∈ π.val.parts, μ.freeCumulant #B / N) atTop (𝓝 (μ.freeCumulant n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hm (k : ℕ) (_ : k ≠ 0) :
      Tendsto (fun N : ℕ => (N : ℝ) * (μ.freeCumulant k / N)) atTop (𝓝 (μ.freeCumulant k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    field_simp
  have h := tendsto_natCast_mul_sum_mul_prod (m := fun N k => μ.freeCumulant k / N) hm
    (univ_nonempty (α := Fin n)) fun _ => 1
  simpa only [one_mul, card_univ, Fintype.card_fin] using h

/-- **Free cumulants of freely infinitely divisible laws are conditionally positive.** If a
measure `μ` on `ℝ` has compactly supported free convolution roots `ν^{⊞N} = μ` of arbitrarily
large order `N`, then the infinite Hankel matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` of its free cumulants
is positive semidefinite: `∑_{i,j<r} ξᵢ ξⱼ κ_{i+j+2}(μ) ≥ 0` for every real vector `ξ`. In
particular this holds when `μ` is freely infinitely divisible, with roots of every order. -/
theorem posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq {μ : Measure ℝ}
    (h : ∃ᶠ N in atTop, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsCompact ν.support ∧
      ν.freeConvPow N = μ) :
    (Matrix.of fun i j : ℕ => μ.freeCumulant (i + j + 2)).PosSemidef := by
  set S := {N : ℕ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsCompact ν.support ∧
    ν.freeConvPow N = μ}
  have : (atTop ⊓ 𝓟 S).NeBot := frequently_iff_neBot.1 h
  -- The moments of an `N`-th root of `μ`, written through the free cumulants of `μ`.
  set M : ℕ → ℕ → ℝ := fun N n => ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
    ∏ B ∈ π.val.parts, μ.freeCumulant #B / N
  -- For `N ∈ S`, `N` times the shifted moment Hankel matrix of an `N`-th root is positive
  -- semidefinite.
  have hpos (N : ℕ) (hNS : N ∈ S) (hN : N ≠ 0) :
      (Matrix.of fun i j : ℕ => (N : ℝ) * M N (i + j + 2)).PosSemidef := by
    obtain ⟨ν, _, hν, hνμ⟩ := hNS
    convert ((represents_of_isCompact_support hν).posSemidef_hankel.submatrix Nat.succ).smul
      (Nat.cast_nonneg (α := ℝ) N) using 1
    ext i j
    rw [Matrix.smul_apply, submatrix_apply, of_apply, of_apply, smul_eq_mul,
      show i.succ + j.succ = i + j + 2 by omega,
      integral_pow_eq_sum_prod_freeCumulant_div hν hN hνμ (by omega)]
  refine (posSemidef_hankel_iff fun k => μ.freeCumulant (k + 2)).2 fun p => ?_
  -- The Riesz functionals of the multiplied moments converge to that of the free cumulants.
  have hlim : Tendsto (fun N : ℕ => rieszFunctional (fun k => (N : ℝ) * M N (k + 2)) (p * p))
      (atTop ⊓ 𝓟 S) (𝓝 (rieszFunctional (fun k => μ.freeCumulant (k + 2)) (p * p))) := by
    simp only [rieszFunctional_apply, Polynomial.sum_def]
    exact (tendsto_finsetSum _ fun k _ => (tendsto_natCast_mul_sum_prod_freeCumulant_div μ
      (by omega : k + 2 ≠ 0)).const_mul _).mono_left inf_le_left
  refine ge_of_tendsto hlim ?_
  filter_upwards [mem_inf_of_right (mem_principal_self S),
    mem_inf_of_left (eventually_ne_atTop 0)] with N hNS hN
  exact (posSemidef_hankel_iff fun k => (N : ℝ) * M N (k + 2)).1 (hpos N hNS hN) p

/-- **The symmetric Bernoulli law is not freely infinitely divisible.** The law
`β = (δ₋₁ + δ₁) / 2` has no compactly supported free convolution roots `ν^{⊞N} = β` of
arbitrarily large order `N`: its fourth free cumulant is `κ₄(β) = -1 < 0`. -/
theorem not_frequently_exists_freeConvPow_eq_rademacherMeasure :
    ¬ ∃ᶠ N in atTop, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsCompact ν.support ∧
      ν.freeConvPow N = rademacherMeasure := fun h => by
  have h4 := (posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq h).diag_nonneg (i := 1)
  have hκ := freeCumulant_rademacherMeasure_two_mul_add_two 1
  norm_num [catalan_one] at h4 hκ
  linarith

end MeasureTheory.Measure
