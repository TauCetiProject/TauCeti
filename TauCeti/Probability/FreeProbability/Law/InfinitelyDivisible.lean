/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FreeProbability.Law.Cumulant
public import TauCeti.LinearAlgebra.Matrix.Hankel.RepresentingMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.FreeProbability.Law.Arcsine
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Order.Partition.Finpartition

/-!
# Free cumulants of freely infinitely divisible laws

A compactly supported probability measure `μ` on `ℝ` is *freely infinitely divisible* when for
every `N ≥ 1` it is the free convolution power `ν^{⊞N}` of a compactly supported probability
measure `ν`. Since free cumulants linearize free convolution, `κ_n(ν) = κ_n(μ) / N` for `n ≥ 1`,
and the moment–cumulant formula `m_n(ν) = ∑_{π ∈ NC(n)} ∏_{B ∈ π} κ_{|B|}(ν)` gives

`N m_n(ν) = ∑_{π ∈ NC(n)} N ^ (1 - #π) ∏_{B ∈ π} κ_{|B|}(μ) → κ_n(μ)` as `N → ∞`,

because only the partition with one block survives in the limit. The moments of `ν` form a
positive semidefinite Hankel matrix, so the limit gives the necessity half of the *free
Lévy–Khintchine theorem*: the free cumulants of `μ` are *conditionally positive*, that is, the
shifted Hankel matrix `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` is positive semidefinite, or equivalently
`∑_{i,j<r} star cᵢ * cⱼ * κ_{i+j+2}(μ) ≥ 0` for every `r` and `c ∈ ℂ^r`. Only infinitely many
`N` are needed. In particular the even cumulants `κ_{2k+2}(μ)` are nonnegative, which rules out the
Rademacher law `(δ₋₁ + δ₁) / 2`, whose fourth free cumulant is `-1`. The converse, which
constructs the convolution roots from conditionally positive cumulants, is not proved here.

## Main results

* `MeasureTheory.Measure.tendsto_natCast_mul_integral_pow_of_freeConvPow_eq`: if
  `ν_i^{⊞N_i} = μ` and `N_i → ∞`, then `N_i m_n(ν_i) → κ_n(μ)` for `n ≥ 1`.
* `MeasureTheory.Measure.posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq`: if `μ` is
  a free convolution power `ν^{⊞N}` for infinitely many `N`, then `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}` is
  positive semidefinite.
* `PositiveLinearMap.posSemidef_hankel_freeCumulant_of_frequently_exists_law_sum`: the same for
  the free cumulants `κ_{i+j+2}(a, …, a)` of an element `a` of a C⋆-algebra with a positive
  functional, when for infinitely many `N` the law of `a` is the law of a sum of `N` freely
  independent identically distributed selfadjoint elements.
* `TauCeti.Probability.not_frequently_exists_freeConvPow_eq_rademacherMeasure`: the Rademacher
  law is not freely infinitely divisible, although its free convolution square is the arcsine law.

## References

* A. Nica, R. Speicher, *Lectures on the Combinatorics of Free Probability*, Lecture 13,
  Theorem 13.16.
-/

public section

noncomputable section

open Finset Filter Topology MeasureTheory TauCeti
open scoped ComplexOrder

namespace MeasureTheory.Measure

variable {μ : Measure ℝ}

/-- The rescaled moments of a compactly supported probability measure `ν` through the free
cumulants of its power `ν^{⊞N}`, `N ≥ 1`:
`N m_n(ν) = ∑_{π ∈ NC(n)} N⁻¹ ^ (#π - 1) ∏_{B ∈ π} κ_{|B|}(ν^{⊞N})`. -/
private theorem natCast_mul_integral_pow_eq_sum {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : IsCompact ν.support) {N : ℕ} (hN : N ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (N : ℝ) * ∫ x, x ^ n ∂ν = ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
      (N : ℝ)⁻¹ ^ (#π.val.parts - 1) * ∏ B ∈ π.val.parts, (ν.freeConvPow N).freeCumulant #B := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hs : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  have hmom := integral_pow_card_eq_sum_prod_freeCumulant ν hs
  rw [card_univ, Fintype.card_fin] at hmom
  rw [hmom, mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  -- Each block contributes `κ_{|B|}(ν^{⊞N}) = N κ_{|B|}(ν)`, and `π` has at least one block.
  rw [prod_congr rfl fun B hB =>
      freeCumulant_freeConvPow hν (π.val.nonempty_of_mem_parts hB).card_ne_zero N,
    prod_mul_distrib, prod_const]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (card_pos.2 (π.val.parts_nonempty hs.ne_empty))
  -- The remaining identity is `N * P = N⁻¹ ^ k * (P * N ^ (k + 1))`, with `N ≠ 0` from `hN`.
  rw [hk, zero_add, Nat.add_sub_cancel, inv_pow]
  field_simp
  ring

/-- **Free cumulants as limits of moments of convolution roots.** If `ν_i` are compactly
supported probability measures with `ν_i^{⊞N_i} = μ` and `N_i → ∞`, then the rescaled moments of
the roots converge to the free cumulants of `μ`: `N_i m_n(ν_i) → κ_n(μ)` for `n ≥ 1`. -/
theorem tendsto_natCast_mul_integral_pow_of_freeConvPow_eq {ι : Type*} {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, IsCompact (ν i).support) (hνμ : ∀ i, (ν i).freeConvPow (N i) = μ) {n : ℕ}
    (hn : n ≠ 0) :
    Tendsto (fun i => (N i : ℝ) * ∫ x, x ^ n ∂ν i) l (𝓝 (μ.freeCumulant n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hne : (univ : Finset (Fin n)) ≠ ∅ := univ_nonempty.ne_empty
  -- The rescaled moment is a polynomial `g` in `N⁻¹`, whose value at `0` is `κ_n(μ)`: only the
  -- partition with one block has no positive power of `N⁻¹`.
  set g : ℝ → ℝ := fun t => ∑ π : NoncrossingPartition (univ : Finset (Fin n)),
    t ^ (#π.val.parts - 1) * ∏ B ∈ π.val.parts, μ.freeCumulant #B with hg
  have hg0 : g 0 = μ.freeCumulant n := by
    rw [hg]
    beta_reduce
    rw [Finset.sum_eq_single ⊤ (fun π _ hπ => ?_) (fun h => absurd (mem_univ _) h)]
    · simp [NoncrossingPartition.coe_top, Finpartition.parts_top hne]
    · have hpos := card_pos.2 (π.val.parts_nonempty hne)
      have hone : #π.val.parts ≠ 1 := fun h =>
        hπ (Subtype.ext ((Finpartition.card_parts_eq_one_iff hne).1 h))
      rw [zero_pow (by omega), zero_mul]
  have hinv : Tendsto (fun i => ((N i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  rw [← hg0]
  refine ((by fun_prop : Continuous g).tendsto 0 |>.comp hinv).congr' ?_
  filter_upwards [hN.eventually_ne_atTop 0] with i hi
  rw [Function.comp_apply, natCast_mul_integral_pow_eq_sum (hν i) hi hn, hνμ i]

/-- **Conditional positivity of the free cumulants of freely infinitely divisible laws.** If for
infinitely many `N` the measure `μ` is a free convolution power `ν^{⊞N}`, then the shifted Hankel
matrix of its free cumulants, `(κ_{i+j+2}(μ))_{i,j ∈ ℕ}`, is positive semidefinite:
`∑_{i,j} cᵢ cⱼ κ_{i+j+2}(μ) ≥ 0` for every finitely supported real `c`. This is the necessity half
of the free Lévy–Khintchine theorem. No assumption on `ν` is needed: a positive free convolution
power of a measure that is not a compactly supported probability measure is `0`, whose free
cumulants `κ_n`, `n ≥ 1`, vanish. -/
theorem posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq
    (h : ∃ᶠ N in atTop, ∃ ν : Measure ℝ, ν.freeConvPow N = μ) :
    (Matrix.of fun i j : ℕ => μ.freeCumulant (i + j + 2)).PosSemidef := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · convert (Matrix.PosSemidef.zero : (0 : Matrix ℕ ℕ ℝ).PosSemidef) using 1
    ext i j
    simp
  -- The roots of the nonzero measure `μ` are compactly supported probability measures.
  have h' : ∃ᶠ N in atTop, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsCompact ν.support ∧
      ν.freeConvPow N = μ := by
    refine (h.and_eventually (eventually_ne_atTop 0)).mono fun N ⟨⟨ν, hνμ⟩, hN⟩ => ?_
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    by_cases hν : IsProbabilityMeasure ν ∧ IsCompact ν.support
    · exact ⟨ν, hν.1, hν.2, hνμ⟩
    · exact absurd (hνμ.symm.trans (by rw [freeConvPow_succ, freeConv_of_not_right hν])) hμ
  obtain ⟨N, hN, hroot⟩ := extraction_of_frequently_atTop h'
  choose ν hνP hν hνμ using hroot
  -- The matrices `N_k (m_{i+j+2}(ν_k))_{i,j}` are positive semidefinite, as rescaled corners of the
  -- Hankel matrices of the moment sequences, and converge entrywise to `(κ_{i+j+2}(μ))_{i,j}`.
  refine isClosed_setOfPred_posSemidef.mem_of_tendsto
    (f := fun k => Matrix.of fun i j : ℕ => (N k : ℝ) * ∫ x, x ^ (i + j + 2) ∂ν k)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      tendsto_natCast_mul_integral_pow_of_freeConvPow_eq hN.tendsto_atTop hν hνμ (by omega))
    (Eventually.of_forall fun k => ?_)
  have hH := ((represents_of_isCompact_support (hν k)).posSemidef_hankel.submatrix
    Nat.succ).smul (Nat.cast_nonneg (α := ℝ) (N k))
  rw [Set.mem_ofPred_eq]
  convert hH using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
    Nat.succ_eq_add_one, show i + 1 + (j + 1) = i + j + 2 by omega]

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

namespace TauCeti.Probability

/-- **The Rademacher law is not freely infinitely divisible.** The law `(δ₋₁ + δ₁) / 2` is a free
convolution power `ν^{⊞N}` for at most finitely many `N`: its fourth free cumulant is
`κ₄ = m₄ - 2 m₂ ^ 2 = -1 < 0`, while the free cumulants of a freely infinitely divisible law have
`κ₄ ≥ 0`. -/
theorem not_frequently_exists_freeConvPow_eq_rademacherMeasure :
    ¬ ∃ᶠ N in atTop, ∃ ν : Measure ℝ, ν.freeConvPow N = rademacherMeasure := fun h => by
  have hκ := (Measure.posSemidef_hankel_freeCumulant_of_frequently_freeConvPow_eq h).diag_nonneg
    (i := 1)
  rw [Matrix.of_apply, show 1 + 1 + 2 = 2 * 1 + 2 by rfl,
    Measure.freeCumulant_rademacherMeasure_two_mul_add_two] at hκ
  norm_num [catalan_one] at hκ

end TauCeti.Probability
