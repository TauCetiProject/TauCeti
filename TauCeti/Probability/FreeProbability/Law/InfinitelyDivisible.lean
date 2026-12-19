/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
public import TauCeti.Probability.FreeProbability.Law.Arcsine
public import TauCeti.Probability.FreeProbability.Law.Cumulant
import TauCeti.Combinatorics.NoncrossingPartition.Asymptotic
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Free cumulants of freely infinitely divisible laws are conditionally positive

A compactly supported probability measure `μ` on `ℝ` is *freely infinitely divisible* when it has
compactly supported free convolution roots of every order: for every `N ≥ 1` there is a compactly
supported probability measure `ν` with `ν^{⊞N} = μ`. The free Lévy–Khintchine theorem
characterizes these laws by their free cumulants. This file proves that the condition it imposes
is necessary: the free cumulants of a freely infinitely divisible law are *conditionally
positive*, that is, the infinite Hankel matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` is positive
semidefinite, `∑_{i,j<r} ξᵢ ξⱼ κ_{i+j+2}(μ) ≥ 0` for every `r` and every `ξ : Fin r → ℝ`. Roots
of arbitrarily large order suffice, and no assumption on the roots is needed: a positive free
convolution power of a measure that is not a compactly supported probability measure is `0`.

If `ν^{⊞N} = μ`, the free cumulants of `ν` are `κ_k(μ) / N`, so by the moment–cumulant formula
`N m_n(ν) = ∑_{π ∈ NC(n)} N^{1 - |π|} ∏_{B ∈ π} κ_{|B|}(μ)` for `n ≥ 1`, which tends to `κ_n(μ)`
as `N → ∞`: only the partition with one block carries no negative power of `N`. The shifted
moment Hankel matrix `(m_{i+j+2}(ν))_{i,j}` of a measure is positive semidefinite, and so is
its multiple by `N`; positive semidefiniteness passes to the limit.

As an example, the symmetric Bernoulli law `β = (δ₋₁ + δ₁) / 2`, whose fourth free cumulant is
`κ₄(β) = -1`, is not freely infinitely divisible, although `β ⊞ β` is the arcsine law.

## Main results

* `MeasureTheory.Measure.tendsto_natCast_mul_integral_pow_of_freeConvPow_eq`: if
  `ν_i^{⊞N_i} = μ` and `N_i → ∞`, then `N_i m_n(ν_i) → κ_n(μ)` for `n ≥ 1`.
* `MeasureTheory.Measure.posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq`: if `μ`
  has free convolution roots `ν^{⊞N} = μ` of arbitrarily large order `N`, then the Hankel
  matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` is positive semidefinite.
* `PositiveLinearMap.posSemidef_hankel_freeCumulant_of_frequently_exists_law_sum`: the same for
  the free cumulants `κ_{i+j+2}(a, …, a)` of an element `a` of a C⋆-algebra with a positive
  functional, when for infinitely many `N` the law of `a` is the law of a sum of `N` freely
  independent identically distributed selfadjoint elements.
* `MeasureTheory.Measure.not_frequently_exists_freeConvPow_eq_rademacherMeasure`: the symmetric
  Bernoulli law has no free convolution roots of large order.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 13, in
  particular Theorem 13.16.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Polynomial TauCeti TauCeti.Probability Topology
open scoped ComplexOrder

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

/-- **Free cumulants as limits of moments of convolution roots.** If `ν_i` are compactly
supported probability measures with `ν_i^{⊞N_i} = μ` and `N_i → ∞`, then the rescaled moments of
the roots converge to the free cumulants of `μ`: `N_i m_n(ν_i) → κ_n(μ)` for `n ≥ 1`. -/
theorem tendsto_natCast_mul_integral_pow_of_freeConvPow_eq {μ : Measure ℝ} {ι : Type*}
    {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop) {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, IsCompact (ν i).support)
    (hνμ : ∀ i, (ν i).freeConvPow (N i) = μ) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun i => (N i : ℝ) * ∫ x, x ^ n ∂ν i) l (𝓝 (μ.freeCumulant n)) := by
  refine ((tendsto_natCast_mul_sum_prod_freeCumulant_div μ hn).comp hN).congr' ?_
  filter_upwards [hN.eventually_ne_atTop 0] with i hi
  rw [Function.comp_apply, integral_pow_eq_sum_prod_freeCumulant_div (hν i) hi (hνμ i) hn]

/-- **Free cumulants of freely infinitely divisible laws are conditionally positive.** If a
measure `μ` on `ℝ` has free convolution roots `ν^{⊞N} = μ` of arbitrarily large order `N`, then
the infinite Hankel matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` of its free cumulants is positive
semidefinite: `∑_{i,j<r} ξᵢ ξⱼ κ_{i+j+2}(μ) ≥ 0` for every real vector `ξ`. In particular this
holds when `μ` is freely infinitely divisible, with roots of every order. No assumption on `ν` is
needed: a positive free convolution power of a measure that is not a compactly supported
probability measure is `0`, whose free cumulants `κ_n`, `n ≥ 1`, vanish. -/
theorem posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq {μ : Measure ℝ}
    (h : ∃ᶠ N in atTop, ∃ ν : Measure ℝ, ν.freeConvPow N = μ) :
    (Matrix.of fun i j : ℕ => μ.freeCumulant (i + j + 2)).PosSemidef := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · convert (Matrix.PosSemidef.zero : (0 : Matrix ℕ ℕ ℝ).PosSemidef) using 1
    ext i j
    simp
  -- The roots of the nonzero measure `μ` are compactly supported probability measures.
  replace h : ∃ᶠ N in atTop, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsCompact ν.support ∧
      ν.freeConvPow N = μ := by
    refine (h.and_eventually (eventually_ne_atTop 0)).mono fun N ⟨⟨ν, hνμ⟩, hN⟩ => ?_
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    by_cases hν : IsProbabilityMeasure ν ∧ IsCompact ν.support
    · exact ⟨ν, hν.1, hν.2, hνμ⟩
    · exact absurd (hνμ.symm.trans (by rw [freeConvPow_succ, freeConv_of_not_right hν])) hμ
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
`β = (δ₋₁ + δ₁) / 2` has no free convolution roots `ν^{⊞N} = β` of arbitrarily large order `N`:
its fourth free cumulant is `κ₄(β) = -1 < 0`. -/
theorem not_frequently_exists_freeConvPow_eq_rademacherMeasure :
    ¬ ∃ᶠ N in atTop, ∃ ν : Measure ℝ, ν.freeConvPow N = rademacherMeasure := fun h => by
  have h4 := (posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq h).diag_nonneg (i := 1)
  have hκ := freeCumulant_rademacherMeasure_two_mul_add_two 1
  norm_num [catalan_one] at h4 hκ
  linarith

end MeasureTheory.Measure

namespace PositiveLinearMap

/-- **Conditional positivity of the free cumulants of freely infinitely divisible elements.** Let
`a` be an element of a C⋆-algebra with a positive functional `φ`. If for infinitely many `N` the
law of `a` is the law of the sum of `N` freely independent selfadjoint elements with a common law
in some C⋆-algebra with a state, then the shifted Hankel matrix of the free cumulants of `a`,
`(κ_{i+j+2}(a, …, a))_{i,j ∈ ℕ}`, is positive semidefinite:
`∑_{i,j} star cᵢ * cⱼ * κ_{i+j+2}(a, …, a) ≥ 0` for every finitely supported complex `c`. The
hypothesis forces `a` to be selfadjoint, since the law of an element that is not selfadjoint is
`0`. -/
theorem posSemidef_hankel_freeCumulant_of_frequently_exists_law_sum {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) {a : A}
    (h : ∃ᶠ N in atTop, ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B)
      (_ : StarOrderedRing B) (ψ : B →ₚ[ℂ] ℂ) (b : Fin N → B), ψ 1 = 1 ∧
        (∀ i, IsSelfAdjoint (b i)) ∧ IsFreelyIndependentElements ψ.toLinearMap b ∧
        (∀ i j, ψ.law (b i) = ψ.law (b j)) ∧ ψ.law (∑ i, b i) = φ.law a) :
    (Matrix.of fun i j : ℕ =>
      freeCumulant φ.toLinearMap (fun _ : Fin (i + j + 2) => a) univ).PosSemidef := by
  -- The law of `a` is a probability measure, so `a` is selfadjoint.
  have ha : IsSelfAdjoint a := by
    obtain ⟨N, B, _, _, _, ψ, b, hψ, hb, -, -, hsum⟩ := h.exists
    have := isProbabilityMeasure_law ψ hψ (isSelfAdjoint_sum univ fun i _ => hb i)
    by_contra ha
    exact IsProbabilityMeasure.ne_zero _ (hsum.trans (law_of_not_isSelfAdjoint φ ha))
  -- The law of `a` is the `N`-th free convolution power of the common law of the summands.
  have hroot : ∃ᶠ N in atTop, ∃ ν : Measure ℝ, ν.freeConvPow N = φ.law a := by
    refine (h.and_eventually (eventually_ne_atTop 0)).mono fun N ⟨hN, hN0⟩ => ?_
    obtain ⟨B, _, _, _, ψ, b, hψ, hb, hfree, hlaw, hsum⟩ := hN
    have i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN0⟩
    refine ⟨ψ.law (b i₀), ?_⟩
    rw [← hsum, hfree.law_sum hψ (fun i _ => hb i) fun i _ => hlaw i i₀, card_univ,
      Fintype.card_fin]
  convert (Measure.posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq hroot).map_ofReal
    using 1
  ext i j
  rw [Matrix.of_apply, Matrix.map_apply, Matrix.of_apply, ofReal_freeCumulant_law φ ha]

end PositiveLinearMap
