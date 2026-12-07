/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Coefficients
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# Li coefficients as limits of sums over discs

Li's original definition of his coefficients is the sum `∑_ρ (1 - (1 - 1 / ρ) ^ n)` over the
nontrivial zeros of the Riemann zeta function. This sum does not converge absolutely, because
`∑_ρ 1 / ‖ρ‖` diverges, so it is not a `tsum`, and `liCoeff` is defined through a symmetric,
absolutely convergent form instead. Here Li's sum is recovered as the limit of its finite partial
sums over the discs `‖ρ‖ ≤ T`.

Each disc is invariant under complex conjugation, which preserves the zero multiset and conjugates
each summand, so the partial sums are real (`conj_finsum_mem_zetaZeroMult_mul`). Their real parts
form an absolutely summable family whose sum is `liCoeff n`, and the partial sums over the
exhausting discs converge to it.

## Main results

* `TauCeti.LFunctions.conj_finsum_mem_zetaZeroMult_mul`: a multiplicity-weighted sum over a set
  stable under conjugation, of a function commuting with conjugation, is real.
* `TauCeti.LFunctions.tendsto_finsum_norm_le_zetaZeroMult_mul`: for a function commuting with
  conjugation whose weighted real parts are summable, the sums over the discs `‖ρ‖ ≤ T` tend to
  the sum of the real parts.
* `TauCeti.LFunctions.tendsto_liCoeff`: the sums of `zetaZeroMult ρ * (1 - (1 - 1 / ρ) ^ n)`
  over the zeros with `‖ρ‖ ≤ T` tend to `liCoeff n` as `T → ∞`; by
  `TauCeti.LFunctions.tendsto_liCoeff_div_sub_one`, so do the sums with exponent `-n`.

## References

* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4, (1.1),
  p. 1.
* X.-J. Li, *The positivity of a sequence of numbers and the Riemann hypothesis*, J. Number
  Theory 65 (1997).
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- Let `S` be a set mapped into itself by complex conjugation, and let `f` commute with
conjugation. Then the multiplicity-weighted sum of `f` over the zeros in `S` is real: it is its
own conjugate. -/
theorem conj_finsum_mem_zetaZeroMult_mul {S : Set ℂ} (hS : ∀ z ∈ S, conj z ∈ S) {f : ℂ → ℂ}
    (hf : ∀ z, f (conj z) = conj (f z)) :
    conj (∑ᶠ ρ ∈ S, (zetaZeroMult ρ : ℂ) * f ρ) = ∑ᶠ ρ ∈ S, (zetaZeroMult ρ : ℂ) * f ρ := by
  have hbij : BijOn conj S S :=
    ⟨fun z hz ↦ hS z hz, star_injective.injOn,
      fun z hz ↦ ⟨conj z, hS z hz, conj_conj z⟩⟩
  calc
    conj (∑ᶠ ρ ∈ S, (zetaZeroMult ρ : ℂ) * f ρ) =
        ∑ᶠ ρ ∈ S, (zetaZeroMult (conj ρ) : ℂ) * f (conj ρ) := by
      -- Conjugation is an additive equivalence, so it commutes with `finsum` without any
      -- finiteness assumption.
      have hstar (x : ℂ) : conj x = starAddEquiv x := rfl
      simp_rw [hstar, AddEquivClass.map_finsum, ← hstar, map_mul, map_natCast, hf,
        zetaZeroMult_conj]
    _ = _ := finsum_mem_eq_of_bijOn conj hbij fun _ _ ↦ rfl

/-- A family vanishing off the zeros of the completed Riemann zeta function has finite support in
each disc `‖ρ‖ ≤ T`. -/
theorem finite_setOf_norm_le_inter_support_of_zetaZeroMult {M : Type*} [Zero M] {f : ℂ → M}
    (hf : ∀ ρ, zetaZeroMult ρ = 0 → f ρ = 0) (T : ℝ) :
    ({z : ℂ | ‖z‖ ≤ T} ∩ Function.support f).Finite :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := T)).finite_inter_support_zetaZeroMult.subset
    fun ρ ⟨hρT, hρ⟩ ↦ ⟨by simpa using hρT, fun hm ↦ hρ (hf ρ hm)⟩

/-- Let `f` vanish off the zeros of the completed Riemann zeta function. If `f` has sum `a`, then
its sums over the zeros with `‖ρ‖ ≤ T` tend to `a` as `T → ∞`. -/
theorem tendsto_finsum_norm_le_of_hasSum {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℂ → M} {a : M} (hf : HasSum f a) (hf₀ : ∀ ρ, zetaZeroMult ρ = 0 → f ρ = 0) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, f ρ) atTop (𝓝 a) :=
  hf.tendsto_finsum_mem (fun _ _ hTT' _ hz ↦ le_trans hz hTT')
    (finite_setOf_norm_le_inter_support_of_zetaZeroMult hf₀)
    fun ρ _ ↦ mem_iUnion.2 ⟨‖ρ‖, le_refl ‖ρ‖⟩

/-- Let `h` commute with complex conjugation, and let the multiplicity-weighted real parts of `h`
be summable over the zeros. Then the multiplicity-weighted sums of `h` over the zeros with
`‖ρ‖ ≤ T` tend to the sum of those real parts as `T → ∞`. -/
theorem tendsto_finsum_norm_le_zetaZeroMult_mul {h : ℂ → ℂ} (hh : ∀ z, h (conj z) = conj (h z))
    (hs : Summable fun ρ ↦ (zetaZeroMult ρ : ℝ) * (h ρ).re) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * h ρ) atTop
      (𝓝 (∑' ρ : ℂ, (zetaZeroMult ρ : ℝ) * (h ρ).re : ℝ)) := by
  refine (tendsto_finsum_norm_le_of_hasSum hs.hasSum fun ρ hm ↦ by simp [hm]).ofReal.congr
    fun T ↦ ?_
  -- By conjugation symmetry, each disc sum is the real number given by its real part.
  have hconj := conj_finsum_mem_zetaZeroMult_mul (S := {z : ℂ | ‖z‖ ≤ T})
    (fun z hz ↦ by simpa using hz) hh
  rw [← conj_eq_iff_re.1 hconj, ofReal_inj]
  simpa using (reAddGroupHom.map_finsum_mem' (f := fun ρ ↦ (zetaZeroMult ρ : ℂ) * h ρ)
    (finite_setOf_norm_le_inter_support_of_zetaZeroMult (fun ρ hm ↦ by simp [hm]) T)).symm

/-- **Li's coefficients as limits over discs.** The finite sums of
`zetaZeroMult ρ * (1 - (1 - 1 / ρ) ^ n)` over the zeros with `‖ρ‖ ≤ T` tend to `liCoeff n` as
`T → ∞`. -/
theorem tendsto_liCoeff (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * (1 - (1 - 1 / ρ) ^ n))
      atTop (𝓝 (liCoeff n : ℂ)) := by
  rw [liCoeff_eq_tsum_re_one_sub_one_sub_one_div_pow]
  exact tendsto_finsum_norm_le_zetaZeroMult_mul (fun z ↦ by simp)
    (summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow n)

/-- The finite sums of `zetaZeroMult ρ * (1 - (ρ / (ρ - 1)) ^ n)` over the zeros with `‖ρ‖ ≤ T`
tend to `liCoeff n` as `T → ∞`. These are Li's sums with the exponent `-n`, since
`ρ / (ρ - 1) = (1 - 1 / ρ)⁻¹` at every zero. -/
theorem tendsto_liCoeff_div_sub_one (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * (1 - (ρ / (ρ - 1)) ^ n))
      atTop (𝓝 (liCoeff n : ℂ)) := by
  rw [liCoeff_eq_tsum]
  exact tendsto_finsum_norm_le_zetaZeroMult_mul (fun z ↦ by simp)
    (summable_zetaZeroMult_mul_re_one_sub_div_sub_one_pow n)

end TauCeti.LFunctions
