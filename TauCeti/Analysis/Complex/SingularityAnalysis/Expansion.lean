/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.SingularityAnalysis.SeveralSingularities

/-!
# Transfer of a singular expansion at one dominant singularity

Suppose a generating function has a finite expansion in powers and logarithms at a point
`ζ ≠ 0` on its circle of convergence. Each term `standardFn α β (z / ζ) • c` contributes
`(ζ⁻¹ ^ n * standardCoeff α β n) • c` to the coefficient of degree `n`. Theorems
`TauCeti.coeff_sub_isBigO_of_singularExpansion` and
`TauCeti.coeff_sub_isLittleO_of_singularExpansion` bound the error after subtracting these
contributions. No ordering of the terms or non-cancellation hypothesis is needed.

These are the specializations of the several-point theorems to a singleton index type.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.4, p. 393 and the discussion of little-o errors on p. 398.
-/

public section

open Asymptotics Filter Metric Set
open scoped Real Topology

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {φ R A B : ℝ} {ζ : ℂ} {f : ℂ → E} {a : ℕ → E}
  (s : Finset ι) (c : ι → E) (α β : ι → ℂ)

/-- **Singularity analysis at one dominant singularity** (Flajolet–Sedgewick, Theorem VI.4).
A finite expansion in standard functions at `ζ` with error
`O(|1 - z/ζ|^(-A) log^B(1/|1 - z/ζ|))` gives the corresponding coefficient expansion
with error `O(|ζ|^(-n) n^(A-1) log^B n)`. -/
theorem coeff_sub_isBigO_of_singularExpansion (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : (fun z ↦ f z - ∑ k ∈ s, standardFn (α k) (β k) (z / ζ) • c k)
      =O[𝓝[deltaDomainAt ζ φ R] ζ] fun z ↦ ‖1 - z / ζ‖ ^ (-A) * Real.log ‖1 - z / ζ‖⁻¹ ^ B) :
    (fun n ↦ a n - ζ⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
      =O[atTop] fun n ↦ ‖ζ‖⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  simpa only [Fintype.sum_unique] using coeff_sub_isBigO_of_singularExpansions
    (ζ := fun _ : Unit ↦ ζ) (A := A) (B := B) s (fun _ ↦ c) (fun _ ↦ α) (fun _ ↦ β)
    hφ hR (norm_pos_iff.2 hζ) (fun _ ↦ rfl) (Function.injective_of_subsingleton _)
    (by simpa only [iInter_const] using hf) ha (fun _ ↦ by simpa only [iInter_const] using hexp)

/-- **Singularity analysis with a little-o remainder** at one dominant singularity.
An error `o(|1 - z/ζ|^(-A) log^B(1/|1 - z/ζ|))` in the singular expansion gives an error
`o(|ζ|^(-n) n^(A-1) log^B n)` in the coefficient expansion. -/
theorem coeff_sub_isLittleO_of_singularExpansion (hφ : φ < π / 2) (hR : 1 < R) (hζ : ζ ≠ 0)
    (hf : DifferentiableOn ℂ f (deltaDomainAt ζ φ R))
    (ha : ∀ z ∈ ball (0 : ℂ) ‖ζ‖, HasSum (fun n ↦ z ^ n • a n) (f z))
    (hexp : (fun z ↦ f z - ∑ k ∈ s, standardFn (α k) (β k) (z / ζ) • c k)
      =o[𝓝[deltaDomainAt ζ φ R] ζ] fun z ↦ ‖1 - z / ζ‖ ^ (-A) * Real.log ‖1 - z / ζ‖⁻¹ ^ B) :
    (fun n ↦ a n - ζ⁻¹ ^ n • ∑ k ∈ s, standardCoeff (α k) (β k) n • c k)
      =o[atTop] fun n ↦ ‖ζ‖⁻¹ ^ n * (n : ℝ) ^ (A - 1) * Real.log n ^ B := by
  simpa only [Fintype.sum_unique] using coeff_sub_isLittleO_of_singularExpansions
    (ζ := fun _ : Unit ↦ ζ) (A := A) (B := B) s (fun _ ↦ c) (fun _ ↦ α) (fun _ ↦ β)
    hφ hR (norm_pos_iff.2 hζ) (fun _ ↦ rfl) (Function.injective_of_subsingleton _)
    (by simpa only [iInter_const] using hf) ha (fun _ ↦ by simpa only [iInter_const] using hexp)

end TauCeti
