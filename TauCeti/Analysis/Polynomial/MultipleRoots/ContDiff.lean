/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Polynomial.SimpleRoots.ContDiff

/-!
# Smooth roots with constant multiplicity

Let `F x` be polynomials over a normed field `𝕜` whose coefficients are `Cⁿ` functions of a
parameter `x` in a Banach space over `𝕂 = ℝ` or `ℂ`, with `𝕜` a normed `𝕂`-algebra. A continuous
function `r` picking a root of `F x` for every `x` near `x₀` is `Cⁿ` at `x₀` when the root is
simple (`TauCeti.Polynomial.contDiffAt_of_eventually_isRoot`). The same holds for repeated roots
whose multiplicity does not change near `x₀`
(`TauCeti.Polynomial.contDiffAt_of_eventually_rootMultiplicity_eq`): if `r x` is a root of
multiplicity `m > 0` of `F x` for all `x` near `x₀`, then it is a simple root of the derivative of
order `m - 1` of `F x`, whose coefficients are again `Cⁿ`
(`isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq`,
in `TauCeti.Algebra.Polynomial.Roots`).
This is the smooth counterpart of `TauCeti.Polynomial.analyticAt_of_eventually_rootMultiplicity_eq`.
A root whose multiplicity jumps, such as the double root `0` of `z² - x` at `x = 0`, need not be
differentiable.
-/

public section

open Filter Polynomial Topology

namespace TauCeti.Polynomial

variable {𝕂 : Type*} [RCLike 𝕂] {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕂 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] {F : E → 𝕜[X]} {x₀ : E} {d : ℕ}
  {n : WithTop ℕ∞}

/-- **A continuous root of constant multiplicity of a `Cⁿ` family of polynomials is `Cⁿ`.** Let
`F` be a family of polynomials over `𝕜` with coefficients `Cⁿ` at `x₀` over `𝕂`, `n ≠ 0`, and
degree at most `d` near `x₀`. If `r` is continuous at `x₀` and `r x` is a root of `F x` of the same
positive multiplicity `m` for all `x` near `x₀`, then `r` is `Cⁿ` at `x₀`. -/
theorem contDiffAt_of_eventually_rootMultiplicity_eq [CompleteSpace 𝕜] [CompleteSpace E]
    (hn : n ≠ 0) (hF : ∀ i ≤ d, ContDiffAt 𝕂 n (fun x ↦ (F x).coeff i) x₀)
    (hdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d) {r : E → 𝕜} (hr : ContinuousAt r x₀) {m : ℕ}
    (hm : 0 < m) (hmult : ∀ᶠ x in 𝓝 x₀, (F x).rootMultiplicity (r x) = m) :
    ContDiffAt 𝕂 n r x₀ := by
  have : CharZero 𝕜 := (RingHom.charZero_iff (algebraMap 𝕂 𝕜).injective).1 inferInstance
  obtain ⟨hmd, hdegree, hroot, hsimple⟩ :=
    isRoot_iterate_derivative_pred_and_eval_derivative_ne_zero_of_eventually_rootMultiplicity_eq
      (pure_le_nhds x₀) hdeg hm hmult
  refine contDiffAt_of_eventually_isRoot hn (fun i hi ↦ ?_) hdegree hr hroot hsimple
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact contDiffAt_const.mul (hF _ (by omega))

end TauCeti.Polynomial
