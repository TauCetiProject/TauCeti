/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.CircleMoment
import TauCeti.Algebra.Polynomial.OfFn
import TauCeti.MeasureTheory.Group.Circle
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Determinacy of the truncated moment problem on the circle for singular sections

Let `φ : ℤ → ℂ` and `N : ℕ`. If the Toeplitz section `toeplitzSection φ N` is not positive
definite, at most one finite measure on the unit circle has the moments
`μ.circleMoment k = φ k` for `|k| < N`.

Every such measure has `toeplitzSection φ N` as the section of size `N` of its moments. That
section is positive semidefinite and not positive definite, so its quadratic form has a nonzero
null vector `x`, and the polynomial `p = ∑ⱼ conj(xⱼ) Xʲ` of degree less than `N` vanishes almost
everywhere for each such measure. Hence all of them are carried by the same set of fewer than `N`
points, the roots of `p`, and their masses there are determined by the moments of orders
`0, …, N - 1` through an invertible Vandermonde system
(`TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support`).

The hypothesis cannot be dropped: for `N = 1` and `φ 0 = 1` the section `[1]` is positive
definite, and every Dirac mass on the circle has the moment `1` of order `0`.

## Main results

* `TauCeti.measure_eq_of_not_posDef_toeplitzSection`: uniqueness of the finite measure on the
  circle with prescribed moments `φ k`, `|k| < N`, when the section of size `N` of `φ` is not
  positive definite.

## References

* Zai Yang and Lihua Xie, *Frequency-selective Vandermonde decomposition of Toeplitz matrices
  with applications*, arXiv:1605.02431, Theorem 1, p. 4 (uniqueness of the Vandermonde
  decomposition of a singular positive semidefinite Toeplitz matrix, the atomic case of the
  statement here).
-/

public section

open MeasureTheory Polynomial
open scoped ComplexOrder Matrix

namespace TauCeti

open MeasureTheory.Measure

/-- **Uniqueness for singular Toeplitz sections.** If the Toeplitz section of size `N` of
`φ : ℤ → ℂ` is not positive definite, any two finite measures on the circle whose moments
`circleMoment k` agree with `φ k` for `|k| < N` are equal. -/
theorem measure_eq_of_not_posDef_toeplitzSection {φ : ℤ → ℂ} {N : ℕ}
    (h : ¬(toeplitzSection φ N).PosDef) {μ ν : Measure Circle} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : ∀ k : ℤ, |k| < N → circleMoment μ k = φ k)
    (hν : ∀ k : ℤ, |k| < N → circleMoment ν k = φ k) : μ = ν := by
  classical
  have hTμ := (toeplitzSection_eq_iff _ _ _).mpr hμ
  have hTν := (toeplitzSection_eq_iff _ _ _).mpr hν
  -- The section `T` of `φ` is the section of the moments of `μ`: it is positive semidefinite and,
  -- not being positive definite, has a nonzero null vector `x`.
  obtain ⟨x, hx, hx0⟩ : ∃ x : Fin N → ℂ, x ≠ 0 ∧ star x ⬝ᵥ toeplitzSection φ N *ᵥ x = 0 := by
    by_contra! hne
    rw [← hTμ] at h hne
    exact h <| .of_dotProduct_mulVec_pos (isHermitian_toeplitzSection_circleMoment μ N)
      fun x hx ↦ lt_of_le_of_ne
        ((posSemidef_toeplitzSection_circleMoment μ N).dotProduct_mulVec_nonneg x) (hne x hx).symm
  -- The polynomial of `x` is nonzero, of degree less than `N`, and has fewer than `N` roots.
  set P : ℂ[X] := ofFn N (star x)
  have hP : P ≠ 0 := fun hP ↦ hx <| by
    simpa using injective_ofFn N (hP.trans (map_zero (ofFn N)).symm)
  have hcard : P.roots.toFinset.card < N :=
    calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ < N := ofFn_natDegree_lt (Nat.one_le_iff_ne_zero.mpr (ne_zero_of_ofFn_ne_zero hP)) _
  -- Each measure with the section `T` is carried, after the inclusion in `ℂ`, by these roots.
  have hroots (ρ : Measure Circle) [IsFiniteMeasure ρ]
      (hρ : toeplitzSection (circleMoment ρ) N = toeplitzSection φ N) :
      ρ.map (fun z : Circle ↦ (z : ℂ)) (↑P.roots.toFinset)ᶜ = 0 := by
    have hae := (star_dotProduct_toeplitzSection_circleMoment_mulVec_eq_zero_iff ρ x).mp
      (hρ ▸ hx0)
    rw [Circle.measurableEmbedding_coe.map_apply]
    refine measure_mono_null (fun z hz ↦ Set.mem_ofPred.mpr fun hzero ↦ hz ?_) (ae_iff.mp hae)
    simpa [mem_roots hP, P, eval_ofFn] using hzero
  -- Both images in `ℂ` have the moments `φ k` for `k < N`, so they agree, and so do `μ` and `ν`.
  have hmom (ρ : Measure Circle) (k : ℕ) :
      ∫ w : ℂ, w ^ k ∂ρ.map (fun z : Circle ↦ (z : ℂ)) = circleMoment ρ k := by
    simp [Circle.measurableEmbedding_coe.integral_map, circleMoment_def]
  have hmap : μ.map (fun z : Circle ↦ (z : ℂ)) = ν.map fun z : Circle ↦ (z : ℂ) :=
    Measure.ext_of_forall_lt_card_integral_pow_eq_of_support _ (hroots μ hTμ) (hroots ν hTν)
      fun k hk ↦ by
        have hk' : |(k : ℤ)| < N := by rw [Nat.abs_cast]; exact_mod_cast hk.trans hcard
        rw [hmom, hmom, hμ _ hk', hν _ hk']
  rw [← Circle.measurableEmbedding_coe.comap_map μ, ← Circle.measurableEmbedding_coe.comap_map ν,
    hmap]

/-! ### Checks -/

/-- A finite measure on the circle with total mass `0` is the zero measure: the section `[0]` of
size `1` of the zero sequence is not positive definite. -/
example {μ : Measure Circle} [IsFiniteMeasure μ] (hμ : circleMoment μ 0 = 0) : μ = 0 :=
  measure_eq_of_not_posDef_toeplitzSection (φ := 0) (N := 1)
    (fun h ↦ (h.diag_pos (i := 0)).ne' (by simp))
    (fun k hk ↦ by rw [show k = 0 by grind, hμ, Pi.zero_apply])
    (fun k hk ↦ by rw [show k = 0 by grind]; simp)

end TauCeti
