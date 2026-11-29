/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IntegralTrace
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.Cyclotomic.Different
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.RingTheory.DedekindDomain.Different.PowerBasis

/-!
# Integral lengths from the cyclotomic trace-dual basis

Over an imaginary quadratic base, each suitably scaled trace-dual vector has integral sum of
squared absolute values over the embeddings extending the chosen base embedding. Consequently
the uncorrected cyclotomic orbit frame length is a natural multiple of the cyclotomic order,
permitting the coprimality test after the trace correction.

The frame-length expression is that of `New.Parameters.dualResolutionFactor` in
`grh/src/New/Derivatives/Vacuum/ShortVectors.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open NumberField IsCMField

namespace IsPrimitiveRoot

/-- Over an imaginary quadratic base, scaling the cyclotomic trace-dual vectors by a base
scalar whose squared absolute value is a natural multiple of the level makes the uncorrected
orbit frame length a natural multiple of the level. -/
theorem exists_natCast_eq_uncorrected_traceDual_length {K E : Type*}
    [Field K] [NumberField K] [IsCMField K] [Field E] [NumberField E]
    [Algebra K E] [Algebra K ℂ] {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} K E] {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) (hcop : (discr K).natAbs.Coprime n)
    (hK : Module.finrank ℚ K = 2) (b : K) {N : ℕ} (hnN : n ∣ N)
    (hb : ‖algebraMap K ℂ b‖ ^ 2 = (N : ℝ)) :
    ∃ A : ℕ, ((n * A : ℕ) : ℝ) = (n : ℝ) * (1 + ∑ i, ∑ σ : E →ₐ[K] ℂ,
      ‖σ (b • (hζ.powerBasis K).basis.traceDual i)‖ ^ 2) := by
  classical
  have : IsCMField E := IsCMField.of_isCyclotomicExtension {n} K E
  have hInt : IsIntegral (𝓞 K) (hζ.powerBasis K).gen := by
    rw [hζ.powerBasis_gen K]
    exact (hζ.isIntegral (NeZero.pos n)).tower_top
  have hspan := (hζ.powerBasis K).traceDual_span_of_adjoin_eq_top hInt
    (hζ.coe_toInteger.trans (hζ.powerBasis_gen K).symm)
    (hζ.adjoin_toInteger_eq_top_of_coprime_discr hcop)
  have hN : (N : 𝓞 E) ∈ differentIdeal (𝓞 K) (𝓞 E) := by
    obtain ⟨m, rfl⟩ := hnN
    rw [Nat.cast_mul]
    exact (differentIdeal (𝓞 K) (𝓞 E)).mul_mem_right _
      (IsCyclotomicExtension.natCast_mem_differentIdeal K E n)
  have hs (i : Fin (hζ.powerBasis K).dim) : ∃ a : ℕ, (a : ℝ) =
      ∑ σ : E →ₐ[K] ℂ, ‖σ (b • (hζ.powerBasis K).basis.traceDual i)‖ ^ 2 := by
    have hi : (hζ.powerBasis K).basis.traceDual i ∈
        Submodule.span (𝓞 K) (Set.range (hζ.powerBasis K).basis.traceDual) :=
      Submodule.subset_span (Set.mem_range_self i)
    rw [← hspan, Submodule.restrictScalars_mem] at hi
    obtain ⟨a, ha⟩ := exists_natCast_eq_mul_sum_norm_sq_of_mem_codifferent hK hN hi
    refine ⟨a, ha.trans ?_⟩
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, norm_mul, mul_pow, hb, Finset.mul_sum]
  choose a ha using hs
  exact ⟨1 + ∑ i, a i, by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum, ha]⟩

end IsPrimitiveRoot
