/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Derivation
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.Iterate
public import TauCeti.RingTheory.Derivation.Wronskian.Monic

/-!
# Serre iterates as monic differential iterates

The changing-weight Serre iterates of the existing modular derivative API are the monic
perturbations of the normalized derivation on holomorphic (`MDiff`) functions on the upper
half-plane.

## Main results

* `TauCeti.serreIter_eq_monicDifferentialIter` identifies changing-weight Serre iterates with
  generic monic differential iterates.
* `TauCeti.monicDifferentialCoeff_normalizedDerivation_val` identifies their coefficient
  recurrences.
* `TauCeti.serreIterCoeff_eq_zero_of_lt` and `TauCeti.serreIterCoeff_self` say that
  `c_{j,t} = 0` for `t > j` and `c_{j,j} = 1`.
* `TauCeti.serreIter_eq_sum`: `∂_k^[j] f = ∑_{t ≤ j} c_{j,t} D^[t] f` for holomorphic `f`, with
  `c_{j,t} = serreIterCoeff k j t`.
-/

public noncomputable section

open UpperHalfPlane Derivative Derivation TauCeti.UpperHalfPlane
open scoped Manifold

namespace TauCeti

/-! Concrete application to MDifferentiable functions on the upper half-plane. -/
private def mdiffE2 : mdiffFunctions :=
  ⟨EisensteinSeries.E2, mem_mdiffFunctions.mpr E2_mdifferentiable⟩
/-- The zeroth-order coefficient of the Serre step at weight `k + 2n`. -/
public def serreStepCoeff (k : ℤ) (n : ℕ) : mdiffFunctions :=
  -algebraMap ℂ mdiffFunctions (((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * mdiffE2

@[simp] private theorem mdiffE2_val : mdiffE2.val = EisensteinSeries.E2 := (rfl)

/-- The underlying function of the bundled Serre step coefficient. -/
@[simp] theorem serreStepCoeff_val (k : ℤ) (n : ℕ) :
    (serreStepCoeff k n).val =
      fun τ => -(((k + 2 * (n : ℤ) : ℤ) : ℂ) * 12⁻¹) * EisensteinSeries.E2 τ := by
  ext τ
  simp [serreStepCoeff, Pi.algebraMap_apply]

/-- Changing-weight Serre iterates are monic iterates of the normalized derivation. -/
theorem serreIter_eq_monicDifferentialIter (k : ℤ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    (⟨serreIter k n f, mem_mdiffFunctions.mpr (mdifferentiable_serreIter hf k n)⟩ :
      mdiffFunctions) = monicDifferentialIter normalizedDerivation (serreStepCoeff k) n
        ⟨f, mem_mdiffFunctions.mpr hf⟩ := by
  induction n with
  | zero => simp only [serreIter_zero, monicDifferentialIter_zero]
  | succ n ih =>
      rw [monicDifferentialIter_succ, ← ih]
      apply Subtype.ext
      ext τ
      simp only [serreIter_succ, Derivative.serreDerivative_apply,
        normalizedDerivation_apply_val, serreStepCoeff_val, Subalgebra.coe_add,
        Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply]
      ring_nf


/-- The coefficients of the normalized derivation's monic iterates are the canonical
changing-weight Serre coefficients. -/
theorem monicDifferentialCoeff_normalizedDerivation_val (k : ℤ) (n i : ℕ) :
    (monicDifferentialCoeff normalizedDerivation (serreStepCoeff k) n i).val =
      serreIterCoeff k n i := by
  induction n generalizing i with
  | zero =>
      cases i with
      | zero =>
          funext τ
          simp [serreIterCoeff_zero_zero]
      | succ i =>
          funext τ
          simp [monicDifferentialCoeff_zero_succ, serreIterCoeff_zero_succ]
  | succ n ih =>
      cases i with
      | zero =>
          rw [monicDifferentialCoeff_succ_zero]
          simp only [Subalgebra.coe_add, normalizedDerivation_apply_val,
            Subalgebra.coe_mul, ih, serreStepCoeff_val, serreIterCoeff_succ_zero]
          funext τ
          simp only [Pi.add_apply, Pi.mul_apply, Derivative.serreDerivative_apply]
          ring
      | succ i =>
          rw [monicDifferentialCoeff_succ_succ]
          simp only [Subalgebra.coe_add, normalizedDerivation_apply_val,
            Subalgebra.coe_mul, ih, serreStepCoeff_val, serreIterCoeff_succ_succ]
          funext τ
          simp only [Pi.add_apply, Pi.mul_apply, Derivative.serreDerivative_apply]
          ring

/-- The coefficient of `D^[t]` in `∂_k^[j]` vanishes above the diagonal `t = j`. -/
theorem serreIterCoeff_eq_zero_of_lt (k : ℤ) {j t : ℕ} (h : j < t) :
    serreIterCoeff k j t = 0 := by
  rw [← monicDifferentialCoeff_normalizedDerivation_val]
  exact congrArg Subtype.val
    (monicDifferentialCoeff_of_lt normalizedDerivation (serreStepCoeff k) h)

/-- The leading coefficient of `∂_k^[j]` in terms of `D^[j]` is one. -/
@[simp] theorem serreIterCoeff_self (k : ℤ) (j : ℕ) : serreIterCoeff k j j = 1 := by
  rw [← monicDifferentialCoeff_normalizedDerivation_val]
  exact congrArg Subtype.val
    (monicDifferentialCoeff_diag normalizedDerivation (serreStepCoeff k) j)

/-- **Triangular form of the iterated Serre derivative.** For holomorphic `f`,
`∂_k^[j] f = D^[j] f + ∑_{t < j} c_{j,t} D^[t] f`, where the holomorphic coefficients
`c_{j,t} = serreIterCoeff k j t` do not depend on `f`. -/
theorem serreIter_eq_sum {f : ℍ → ℂ} (hf : MDiff f) (k : ℤ) (j : ℕ) :
    serreIter k j f = ∑ t ∈ Finset.range (j + 1), serreIterCoeff k j t * D^[t] f := by
  have h := congrArg Subtype.val (serreIter_eq_monicDifferentialIter k j hf)
  rw [monicDifferentialIter_eq_sum] at h
  funext τ
  have ht := congrFun h τ
  simpa [monicDifferentialCoeff_normalizedDerivation_val,
    normalizedDerivation_iterate_val] using ht

end TauCeti
