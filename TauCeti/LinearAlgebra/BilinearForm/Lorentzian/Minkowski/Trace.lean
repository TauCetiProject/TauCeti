/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic

/-!
# The trace with respect to the Minkowski form

An orthonormal basis `b` of `E` gives the orthogonal basis `e₀ = (1, 0)`, `fᵢ = (0, bᵢ)` of `ℝ × E`
for the Minkowski form, with `⟪e₀, e₀⟫ = -1` and `⟪fᵢ, fᵢ⟫ = 1`. So the trace of a bilinear map `C`
with respect to the Minkowski form is `∑ᵢ C(fᵢ, fᵢ) - C(e₀, e₀)`.

## Main results

* `OrthonormalBasis.isOrthoᵢ_minkowskiForm_prod`: the basis `e₀, fᵢ` is orthogonal.
* `OrthonormalBasis.traceOf_minkowskiForm`: the trace in this basis.
-/

public section

open Module

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- For an orthonormal basis `b` of `E`, the basis `(1, 0)`, `(0, bᵢ)` of `ℝ × E` is orthogonal for
the Minkowski form. -/
theorem _root_.OrthonormalBasis.isOrthoᵢ_minkowskiForm_prod (b : OrthonormalBasis ι ℝ E) :
    (minkowskiForm E).IsOrthoᵢ ((Basis.singleton Unit ℝ).prod b.toBasis) := by
  rintro (i | i) (j | j) hij <;>
    simp only [Function.onFun, Basis.prod_apply, minkowskiForm_apply]
  · exact absurd (Subsingleton.elim i j) fun h ↦ hij (congrArg Sum.inl h)
  · simp
  · simp
  · simpa using b.orthonormal.2 fun h ↦ hij (congrArg Sum.inr h)

/-- The trace of a bilinear map `C` with respect to the Minkowski form is
`∑ᵢ C((0, bᵢ), (0, bᵢ)) - C((1, 0), (1, 0))`, for any orthonormal basis `b` of `E`. -/
theorem _root_.OrthonormalBasis.traceOf_minkowskiForm [FiniteDimensional ℝ E] {F : Type*}
    [AddCommGroup F] [Module ℝ F] (b : OrthonormalBasis ι ℝ E)
    (C : LinearMap.BilinMap ℝ (ℝ × E) F) :
    (minkowskiForm E).traceOf nondegenerate_minkowskiForm C =
      ∑ i, C (0, b i) (0, b i) - C (1, 0) (1, 0) := by
  rw [LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ _ C _ b.isOrthoᵢ_minkowskiForm_prod,
    Fintype.sum_sum_type]
  simp [Basis.prod_apply, b.orthonormal.1, neg_add_eq_sub]

end TauCeti
