/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Algebra.Module.ZLattice.Periodization
import TauCeti.Analysis.Distribution.SchwartzSpace.Decay

/-!
# Summing Schwartz functions over a lattice

A Schwartz function decays faster than every power of `1 + ‖x‖`. So the results of
`TauCeti.Algebra.Module.ZLattice.Periodization` on functions with power decay apply, over a discrete
subgroup `L` of a finite-dimensional real normed space: every translate `ℓ ↦ f (v + ℓ)` of a
Schwartz function is absolutely summable over `L`, the domination is uniform for `v` in a ball, and
the periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` is continuous.

The summability of both sides and the continuity of the periodization are the analytic inputs
to Poisson summation over a full lattice `L` in a finite-dimensional real inner product space,
which is not proved here,

`∑' ℓ : L, f (v + ℓ) = (covolume L)⁻¹ * ∑' m : L^∨, exp (2πi ⟪v, m⟫) • 𝓕 f m`,

for a Schwartz function `f`. The lattice side is summable by the comparison above, and the dual
side because the Fourier transform of a Schwartz function is again a Schwartz function and the
phases `exp (2πi ⟪v, m⟫)` have norm one. Both are recorded on their own, in absolute form and in
the plain form for a complete codomain, so that each side can be manipulated on its own.

## Main statements

* `SchwartzMap.summable_norm_apply_sum_intCast_smul` gives absolute summability in
  orthonormal coordinates using `ZLattice.summable_norm_poisson_left`.
* `SchwartzMap.summable_norm_apply_intCast` specializes this to integer samples on `ℝ`.
* `ZLattice.summable_norm_poisson_left`, `ZLattice.summable_poisson_left`: the translates of a
  Schwartz function are (absolutely) summable over a discrete subgroup `L`.
* `ZLattice.summable_one_add_norm_pow_mul_norm`: on `L`, a Schwartz function stays summable after
  multiplication by any power of `1 + ‖ℓ‖`.
* `ZLattice.exists_summable_forall_norm_poisson_left_le`: these translates are dominated by one
  summable family, uniformly for `x` in a ball.
* `ZLattice.continuous_tsum_poisson_left`: hence the periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` is
  continuous.
* `ZLattice.summable_norm_poisson_right_smul`, `ZLattice.summable_poisson_right_smul`: the
  Fourier transform of a Schwartz function, twisted by the phases `exp (2πi ⟪v, m⟫)`, is
  (absolutely) summable over the dual `L^∨` of a full lattice `L`.
* `ZLattice.summable_norm_poisson_right`, `ZLattice.summable_poisson_right`: the same for a
  complex-valued Schwartz function, with the summand `𝓕 f m * exp (2πi ⟪v, m⟫)`.
-/

public section

open Complex Module
open scoped Real RealInnerProductSpace SchwartzMap FourierTransform

namespace ZLattice

section Left

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Submodule ℤ E) [DiscreteTopology L]

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function are absolutely summable over a discrete
subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_norm_poisson_left (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ ‖f (v + ℓ)‖ := by
  obtain ⟨r, hr⟩ := exists_lt (-finrank ℤ L : ℝ)
  obtain ⟨C, hC⟩ := f.exists_norm_le_mul_one_add_norm_rpow r
  exact summable_norm_apply_add L hr hC v

/-- The translates `ℓ ↦ f (v + ℓ)` of a Schwartz function with values in a Banach space are
summable over a discrete subgroup `L` of a finite-dimensional real normed space. -/
theorem summable_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) (v : E) :
    Summable fun ℓ : L ↦ f (v + ℓ) :=
  (summable_norm_poisson_left L f v).of_norm

/-- On a discrete subgroup `L` of a finite-dimensional real normed space, a Schwartz function
decays faster than every power of `1 + ‖ℓ‖`: the family `ℓ ↦ (1 + ‖ℓ‖) ^ k * ‖f ℓ‖` is summable
for every `k`. -/
theorem summable_one_add_norm_pow_mul_norm (f : 𝓢(E, F)) (k : ℕ) :
    Summable fun ℓ : L ↦ (1 + ‖(ℓ : E)‖) ^ k * ‖f ℓ‖ :=
  summable_one_add_norm_pow_mul_norm_of_decay L (fun N ↦ ⟨_, fun y ↦ by
    simpa using f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
      le_rfl le_rfl y⟩) k

/-- The translates `ℓ ↦ f (x + ℓ)` of a Schwartz function are dominated, uniformly for `x` in a
closed ball, by a single summable family over a discrete subgroup `L`. -/
theorem exists_summable_forall_norm_poisson_left_le (f : 𝓢(E, F)) (R : ℝ) :
    ∃ u : L → ℝ, Summable u ∧
      ∀ ℓ : L, ∀ x ∈ Metric.closedBall (0 : E) R, ‖f (x + ℓ)‖ ≤ u ℓ := by
  obtain ⟨r, hr⟩ := exists_lt (-finrank ℤ L : ℝ)
  obtain ⟨C, hC⟩ := f.exists_norm_le_mul_one_add_norm_rpow r
  exact exists_summable_forall_norm_apply_add_le L hr hC R

omit [DiscreteTopology L] in
/-- The periodization `x ↦ ∑' ℓ : L, f (x + ℓ)` of a Schwartz function over a subgroup `L` is
continuous. -/
theorem continuous_tsum_poisson_left [CompleteSpace F] (f : 𝓢(E, F)) :
    Continuous fun x : E ↦ ∑' ℓ : L, f (x + ℓ) := by
  obtain ⟨r, hr⟩ := exists_lt (-finrank ℤ L : ℝ)
  obtain ⟨C, hC⟩ := f.exists_norm_le_mul_one_add_norm_rpow r
  exact continuous_tsum_apply_add L hr f.continuous hC

end Left

section Right

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The Fourier transform of a Schwartz function, twisted by the phases `exp (2πi ⟪v, m⟫)`, is
absolutely summable over the dual `L^∨` of a full lattice `L`: the dual side of Poisson
summation. -/
theorem summable_norm_poisson_right_smul (f : 𝓢(E, F)) (v : E) :
    Summable fun m : dual L ↦ ‖cexp (2 * π * I * ⟪v, (m : E)⟫) • 𝓕 (f : E → F) m‖ := by
  have hphase (m : dual L) : ‖cexp (2 * π * I * ⟪v, (m : E)⟫)‖ = 1 := by
    rw [norm_exp]
    simp
  simpa [norm_smul, hphase, SchwartzMap.fourier_coe] using
    summable_norm_poisson_left (dual L) (𝓕 f) 0

/-- The Fourier transform of a Schwartz function with values in a complex Banach space, twisted by
the phases `exp (2πi ⟪v, m⟫)`, is summable over the dual `L^∨` of a full lattice `L`. -/
theorem summable_poisson_right_smul [CompleteSpace F] (f : 𝓢(E, F)) (v : E) :
    Summable fun m : dual L ↦ cexp (2 * π * I * ⟪v, (m : E)⟫) • 𝓕 (f : E → F) m :=
  (summable_norm_poisson_right_smul L f v).of_norm

/-- The Fourier transform of a complex-valued Schwartz function, times the phases
`exp (2πi ⟪v, m⟫)`, is absolutely summable over the dual `L^∨` of a full lattice `L`. -/
theorem summable_norm_poisson_right (f : 𝓢(E, ℂ)) (v : E) :
    Summable fun m : dual L ↦ ‖𝓕 (f : E → ℂ) m * cexp (2 * π * I * ⟪v, (m : E)⟫)‖ :=
  (summable_norm_poisson_right_smul L f v).congr fun m ↦ by rw [smul_eq_mul, mul_comm]

/-- The Fourier transform of a complex-valued Schwartz function, times the phases
`exp (2πi ⟪v, m⟫)`, is summable over the dual `L^∨` of a full lattice `L`: the dual side of
Poisson summation. -/
theorem summable_poisson_right (f : 𝓢(E, ℂ)) (v : E) :
    Summable fun m : dual L ↦ 𝓕 (f : E → ℂ) m * cexp (2 * π * I * ⟪v, (m : E)⟫) :=
  (summable_norm_poisson_right L f v).of_norm

end Right

end ZLattice

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- A Schwartz function is absolutely summable over the points `∑ i, n i • o i`, `n ∈ ℤ^ι`, of the
lattice spanned by an orthonormal basis `o`. -/
theorem SchwartzMap.summable_norm_apply_sum_intCast_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (o : OrthonormalBasis ι ℝ E) :
    Summable fun n : ι → ℤ ↦ ‖f (∑ i, (n i : ℝ) • o i)‖ := by
  have : FiniteDimensional ℝ E := o.toBasis.finiteDimensional_of_finite
  have h := ZLattice.summable_norm_poisson_left (Submodule.span ℤ (Set.range o.toBasis)) f 0
  simp only [zero_add] at h
  simpa only [Function.comp_def, LinearEquiv.coe_toEquiv, o.coe_latticeEquiv] using
    o.latticeEquiv.toEquiv.summable_iff.2 h

end

/-- The integer samples of a Schwartz function on `ℝ` are absolutely summable. -/
theorem SchwartzMap.summable_norm_apply_intCast {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ, F)) :
    Summable fun n : ℤ ↦ ‖f (n : ℝ)‖ := by
  have h := f.summable_norm_apply_sum_intCast_smul (OrthonormalBasis.singleton Unit ℝ)
  have hinj : Function.Injective (fun (n : ℤ) (_ : Unit) ↦ n) := fun _ _ hn ↦ congrFun hn ()
  simpa only [Function.comp_def, Finset.univ_unique, OrthonormalBasis.singleton_apply,
    smul_eq_mul, mul_one, Finset.sum_singleton] using h.comp_injective hinj
