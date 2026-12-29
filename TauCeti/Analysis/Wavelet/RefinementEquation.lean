/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Multiresolution.RefinableFunction
public import TauCeti.Analysis.Wavelet.Multiresolution

/-!
# The refinement equation in `L²(ℝ)`

The refinement equation of a finite mask `(hₙ)_{n ∈ s}` has two forms. For functions on the line it
reads `φ(x) = ∑ₙ hₙ φ(2x - n)` for almost every `x` (`TauCeti.IsRefinable`); this is the form to
which the Fourier transform applies. In the Hilbert space `L²(ℝ)` it is the finite expansion
`φ = ∑ₙ (hₙ / √2) φ_{1,n}` in the atoms `φ_{1,n} = √2 φ(2 · - n)` of level `1`; this is the form
that occurs in a multiresolution analysis. This file shows that they are equivalent, so that the
results on refinable functions, such as the product formula, uniqueness and the decay of the Fourier
transform, apply to scaling functions given by their expansion in `L²(ℝ)`.

As an application, the only `φ ∈ L²(ℝ)` with `∫ φ = 1` that satisfies the refinement equation of the
Haar mask `h₀ = h₁ = 1` is the indicator of `[0, 1)`.

## Main results

* `TauCeti.isRefinable_coeFn_iff`: the equivalence of the two forms of the refinement equation.
* `TauCeti.daubechiesScaling_one_eq_indicator`: the scaling function of the Haar mask.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §§2.6 and 2.7.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- A function `φ` of `L²(ℝ)` is refinable for the finite mask `(hₙ)_{n ∈ s}`, that is,
`φ = ∑_{n ∈ s} hₙ φ(2 · - n)` almost everywhere, if and only if `φ = ∑_{n ∈ s} (hₙ / √2) φ_{1,n}` in
`L²(ℝ)`. -/
theorem isRefinable_coeFn_iff {s : Finset ℤ} {h : ℤ → ℝ} {φ : L2R} :
    IsRefinable s h φ ↔ φ = ∑ n ∈ s, (h n / √2) • waveletAtom 1 n φ := by
  have hsum : (∑ n ∈ s, (h n / √2) • waveletAtom 1 n φ : L2R) =ᵐ[volume]
      fun x ↦ ∑ n ∈ s, h n • φ (2 * x - n) := by
    filter_upwards [coeFn_sum_smul_waveletAtom s (fun n ↦ h n / √2) 1 id φ] with x hx
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    rw [Int.cast_one, ← Real.sqrt_eq_rpow, Finset.mul_sum] at hx
    refine hx.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [zpow_one, id_eq, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ h2]
  rw [isRefinable_iff, Lp.ext_iff]
  exact ⟨fun hφ ↦ hφ.trans hsum.symm, fun hφ ↦ hφ.trans hsum⟩

/-- **The Haar function.** A function `φ` of `L²(ℝ)` with integral `1` that satisfies the refinement
equation `φ = φ(2 ·) + φ(2 · - 1)` of the Haar mask, the Daubechies mask of order `1`, is the
indicator function of `[0, 1)` almost everywhere. -/
theorem daubechiesScaling_one_eq_indicator {φ : L2R}
    (hφ : φ = ∑ n ∈ Finset.Icc (0 : ℤ) 1, (1 / √2 : ℝ) • waveletAtom 1 n φ)
    (hint : ∫ y, φ y = 1) : φ =ᵐ[volume] (Ico (0 : ℝ) 1).indicator 1 := by
  refine ae_eq_indicator_Ico_of_integral_eq_one ?_ hint
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  rw [hIcc] at hφ
  simpa [isRefinable_iff] using isRefinable_coeFn_iff (h := fun _ ↦ 1).2 hφ

end TauCeti
