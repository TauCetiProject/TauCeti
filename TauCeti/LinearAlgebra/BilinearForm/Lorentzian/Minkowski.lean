/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# The Minkowski form

For a real inner product space `E`, the Minkowski form on `ℝ × E` is
`((t, x), (s, y)) ↦ -t s + ⟪x, y⟫`, the orthogonal sum of the negative-definite form `-t s` on
the time axis and the inner product on the spatial factor. Its quadratic form is `-t² + ‖x‖²`.
It is the scalar product of Minkowski space `ℝ^{1+n}` in the signature convention `(−, +, …, +)`,
and the model of every Lorentzian form: it is Lorentzian exactly when `E` is finite-dimensional.

## Main definitions

* `TauCeti.minkowskiForm`: the Minkowski form on `ℝ × E`.

## Main results

* `TauCeti.minkowskiForm_apply_self`: `minkowskiForm E v v = -v.1 ^ 2 + ‖v.2‖ ^ 2`.
* `TauCeti.isLorentzian_minkowskiForm`: the Minkowski form of a finite-dimensional inner product
  space is Lorentzian.
* `TauCeti.isLorentzian_minkowskiForm_iff`: the Minkowski form is Lorentzian exactly when `E` is
  finite-dimensional.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019), §1.3.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Minkowski form on `ℝ × E`: `((t, x), (s, y)) ↦ -t s + ⟪x, y⟫`, the orthogonal sum of the
form `-t s` on `ℝ` and the inner product of `E`. -/
noncomputable def minkowskiForm : LinearMap.BilinForm ℝ (ℝ × E) :=
  LinearMap.BilinForm.prod (-LinearMap.mul ℝ ℝ) (innerₗ E)

variable {E}

@[simp]
theorem minkowskiForm_apply (v w : ℝ × E) :
    minkowskiForm E v w = -(v.1 * w.1) + ⟪v.2, w.2⟫_ℝ := by
  simp [minkowskiForm]

/-- The quadratic form of the Minkowski form is `-t² + ‖x‖²`. -/
theorem minkowskiForm_apply_self (v : ℝ × E) : minkowskiForm E v v = -v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  simp [sq]

/-- The Minkowski form is symmetric. -/
theorem isSymm_minkowskiForm : (minkowskiForm E).IsSymm :=
  ⟨fun v w ↦ by simp [mul_comm, real_inner_comm]⟩

/-- The Minkowski form of a finite-dimensional inner product space is Lorentzian: the time
direction `(1, 0)` has square `-1` and the form is the inner product on its orthogonal complement
`0 × E`. -/
theorem isLorentzian_minkowskiForm [FiniteDimensional ℝ E] : (minkowskiForm E).IsLorentzian := by
  refine LinearMap.BilinForm.isLorentzian_iff_exists_apply_self_neg.mpr
    ⟨isSymm_minkowskiForm, (1, 0), by simp, fun w hw hw0 ↦ ?_⟩
  have hw1 : w.1 = 0 := by simpa using hw
  have hw2 : w.2 ≠ 0 := fun h ↦ hw0 (Prod.ext hw1 h)
  rw [minkowskiForm_apply_self, hw1]
  simpa using pow_pos (norm_pos_iff.mpr hw2) 2

/-- The Minkowski form is Lorentzian exactly when the spatial factor is finite-dimensional. -/
theorem isLorentzian_minkowskiForm_iff :
    (minkowskiForm E).IsLorentzian ↔ FiniteDimensional ℝ E := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isLorentzian_minkowskiForm⟩
  have := h.finiteDimensional
  exact Module.Finite.of_surjective (LinearMap.snd ℝ ℝ E) LinearMap.snd_surjective

end TauCeti
