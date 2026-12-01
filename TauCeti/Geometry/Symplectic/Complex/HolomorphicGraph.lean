/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Prod.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Graphs of holomorphic functions are symplectic curves

The standard symplectic form of `ℂ²` is the direct sum `ω ⊕ ω` of two copies of the area form
`ω = stdComplexSymplecticForm` of `ℂ`. The graph `z ↦ (z, g z)` of a function `g : ℂ → ℂ` has
derivative `v ↦ (v, Dg v)`. When `g` is complex-differentiable at `z` with derivative `c`, the form
`ω ⊕ ω` evaluates on the images `(1, c)` and `(I, c I)` of the oriented frame `(1, I)` as
`1 + |c|² > 0`. So the graph of a holomorphic function is a symplectic curve in `ℂ²`. The same
holds for every map `u : ℂ → ℂ²` with a nonzero complex derivative `c`: the form evaluates on the
images of `(1, I)` as `|c₁|² + |c₂|²`.

## Main declarations

* `TauCeti.prod_stdComplexSymplecticForm_one_I`: `ω ⊕ ω` on the vectors `(1, a)` and `(I, b)` is
  `1 + Im (conj a b)`.
* `HasDerivAt.prod_stdComplexSymplecticForm_fderiv`: if `g` has complex derivative `c` at `z`,
  then `ω ⊕ ω` on `(1, Dg 1)` and `(I, Dg I)` is `1 + |c|²`.
* `DifferentiableAt.prod_stdComplexSymplecticForm_fderiv_pos`: the graph of a complex-differentiable
  function is a symplectic curve.
* `HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I`,
  `HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I_pos`: more generally, a map `u : ℂ → ℂ²`
  with complex derivative `c` pulls `ω ⊕ ω` back to `|c₁|² + |c₂|²` times the area form, which is
  positive when `c ≠ 0`.
* `TauCeti.SymplecticForm.injective_of_apply_one_I_ne_zero`: a real-linear map from `ℂ` on whose
  frame `(1, I)` a symplectic form does not vanish is injective, so a map on whose tangent frames
  the form is positive is an immersion.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 2.1 (the standard structures on `ℂⁿ`).
-/

public section

open scoped ComplexConjugate

namespace TauCeti

/-- The standard symplectic form `ω ⊕ ω` of `ℂ²` on the vectors `(1, a)` and `(I, b)` is
`1 + Im (conj a b)`. -/
theorem prod_stdComplexSymplecticForm_one_I (a b : ℂ) :
    stdComplexSymplecticForm.prod stdComplexSymplecticForm (1, a) (Complex.I, b) =
      1 + (conj a * b).im := by
  rw [SymplecticForm.prod_apply, stdComplexSymplecticForm_eq_im_conj_mul,
    stdComplexSymplecticForm_eq_im_conj_mul]
  simp

/-- **Positivity on a frame forces injectivity.** If a symplectic form `ω` does not vanish on the
images `L 1` and `L I` of the frame `(1, I)` under a real-linear map `L : ℂ → V`, then `L` is
injective: these images are linearly independent, since `ω` is alternating, and `(1, I)` spans
`ℂ`. -/
theorem SymplecticForm.injective_of_apply_one_I_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : SymplecticForm V) {L : ℂ →ₗ[ℝ] V} (h : ω (L 1) (L Complex.I) ≠ 0) :
    Function.Injective L := by
  refine LinearMap.injective_of_linearIndependent (v := ![1, Complex.I]) ?_ ?_
  · rw [← Complex.coe_basisOneI]
    exact Complex.basisOneI.span_eq
  · convert ω.isAlt.linearIndependent_pair_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero h) using 1
    ext i
    fin_cases i <;> rfl

end TauCeti

open TauCeti

/-- **The graph of a holomorphic function is a symplectic curve, quantitatively.** If `g : ℂ → ℂ`
has complex derivative `c` at `z`, the standard symplectic form `ω ⊕ ω` of `ℂ²` evaluates on the
images `(1, Dg 1)` and `(I, Dg I)` of the oriented frame `(1, I)` under the derivative of the graph
`z ↦ (z, g z)` as `1 + |c|²`. -/
theorem HasDerivAt.prod_stdComplexSymplecticForm_fderiv {g : ℂ → ℂ} {c z : ℂ}
    (h : HasDerivAt g c z) :
    stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (1, fderiv ℝ g z 1) (Complex.I, fderiv ℝ g z Complex.I) =
      1 + Complex.normSq c := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv, prod_stdComplexSymplecticForm_one_I]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul, mul_left_comm (conj c), ← Complex.normSq_eq_conj_mul_self]
  simp

/-- **The graph of a holomorphic function is a symplectic curve.** If `g : ℂ → ℂ` is
complex-differentiable at `z`, the standard symplectic form `ω ⊕ ω` of `ℂ²` is positive on the
images `(1, Dg 1)` and `(I, Dg I)` of the oriented frame `(1, I)` under the derivative of the graph
`z ↦ (z, g z)`. -/
theorem DifferentiableAt.prod_stdComplexSymplecticForm_fderiv_pos {g : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ g z) :
    0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (1, fderiv ℝ g z 1) (Complex.I, fderiv ℝ g z Complex.I) := by
  rw [h.hasDerivAt.prod_stdComplexSymplecticForm_fderiv]
  linarith [Complex.normSq_nonneg (deriv g z)]

/-- **A holomorphic map to `ℂ²` pulls `ω ⊕ ω` back to its energy density.** If `u : ℂ → ℂ × ℂ` has
complex derivative `c` at `z`, the standard symplectic form `ω ⊕ ω` of `ℂ²` evaluates on the images
`Du 1` and `Du I` of the oriented frame `(1, I)` as `|c₁|² + |c₂|²`. -/
theorem HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I {u : ℂ → ℂ × ℂ} {c : ℂ × ℂ}
    {z : ℂ} (h : HasDerivAt u c z) :
    stdComplexSymplecticForm.prod stdComplexSymplecticForm
        (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      Complex.normSq c.1 + Complex.normSq c.2 := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv, SymplecticForm.prod_apply,
    stdComplexSymplecticForm_eq_im_conj_mul, stdComplexSymplecticForm_eq_im_conj_mul]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm (conj _),
    ← Complex.normSq_eq_conj_mul_self]
  simp

/-- **A holomorphic map to `ℂ²` with nonzero derivative is a symplectic immersion there.** If
`u : ℂ → ℂ × ℂ` has a nonzero complex derivative at `z`, the standard symplectic form `ω ⊕ ω` of
`ℂ²` is positive on the images `Du 1` and `Du I` of the oriented frame `(1, I)`. -/
theorem HasDerivAt.prod_stdComplexSymplecticForm_fderiv_one_I_pos {u : ℂ → ℂ × ℂ} {c : ℂ × ℂ}
    {z : ℂ} (h : HasDerivAt u c z) (hc : c ≠ 0) :
    0 < stdComplexSymplecticForm.prod stdComplexSymplecticForm
      (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) := by
  rw [h.prod_stdComplexSymplecticForm_fderiv_one_I]
  rcases ne_or_eq c.1 0 with h₁ | h₁
  · linarith [Complex.normSq_pos.2 h₁, Complex.normSq_nonneg c.2]
  · have h₂ : c.2 ≠ 0 := fun h₂ ↦ hc (Prod.ext h₁ h₂)
    linarith [Complex.normSq_pos.2 h₂, Complex.normSq_nonneg c.1]
