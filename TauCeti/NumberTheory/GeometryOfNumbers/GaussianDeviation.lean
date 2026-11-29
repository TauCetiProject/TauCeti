/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Poisson.Remainder
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Gaussian mass of a translated dual lattice

The Gaussian at unit scale on a translate of the dual lattice has mass close to the covolume
of the original lattice whenever the nonzero vectors of that lattice carry little Gaussian
mass. The estimate is uniform in the translate, as needed for covering-radius bounds.

This is Lemma 9 of Oded Regev, [*Transference Theorems*][regev], Lecture 11 of *Lattices in
Computer Science* (2004).

[regev]: https://cims.nyu.edu/~regev/teaching/lattices_fall_2004/ln/transference.pdf
-/

public section

open Complex MeasureTheory
open scoped FourierTransform

namespace Submodule

open ZLattice

/-- The error from the covolume in the unit-scale Gaussian mass of any dual translate is bounded
by the covolume times the Gaussian mass of the nonzero vectors of the original lattice. -/
theorem abs_tsum_gaussian_dual_sub_covolume_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (v : E) :
    |(∑' y : dual L, Real.exp (-(Real.pi * ‖v + (y : E)‖ ^ 2))) - covolume L volume| ≤
      covolume L volume * ∑' x : {x : L // x ≠ 0}, Real.exp (-(Real.pi * ‖(x.val : E)‖ ^ 2)) := by
  let ρ (x : E) := Real.exp (-(Real.pi * ‖x‖ ^ 2))
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  let f : SchwartzMap E ℂ := SchwartzMap.gaussian hπ
  have hFourier (x : E) : 𝓕 (f : E → ℂ) x = (ρ x : ℂ) := by
    simp only [f, ρ, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hπ x,
      Complex.ofReal_exp]
    have hπ₀ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_self hπ₀, one_cpow, one_mul]
    congr 1
    push_cast
    field_simp
  have hmodeZero : 𝓕 (f : E → ℂ) 0 = 1 := by
    rw [hFourier]
    simp [ρ]
  have hmodeNorm (x : E) : ‖𝓕 (f : E → ℂ) x‖ = ρ x := by
    rw [hFourier, Complex.norm_real]
    exact Real.norm_of_nonneg (Real.exp_pos _).le
  have hmass : (∑' y : dual L, f (v + (y : E))) = (↑(∑' y : dual L, ρ (v + (y : E))) : ℂ) := by
    rw [ofReal_tsum]
    exact tsum_congr fun y ↦ congrFun (SchwartzMap.coe_gaussian_ofReal hπ) (v + (y : E))
  have hcovolume : (covolume (dual L) volume)⁻¹ = covolume L volume := by
    rw [covolume_dual, inv_inv]
  calc
    |(∑' y : dual L, ρ (v + (y : E))) - covolume L volume| =
        ‖(∑' y : dual L, f (v + (y : E))) - (covolume L volume : ℂ)‖ := by
      rw [hmass, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    _ ≤ _ := by
      have h := f.norm_tsum_lattice_sub_le (dual L) v
      rw [dual_dual] at h
      simpa only [← ofReal_inv, hcovolume, hmodeZero, mul_one, hmodeNorm] using h

end Submodule
