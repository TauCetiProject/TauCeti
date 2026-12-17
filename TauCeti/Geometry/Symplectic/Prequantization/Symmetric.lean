/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Prequantization.Operator
import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Divergence

/-!
# Formal symmetry of prequantum operators

Let `σ` be a two-form on `M`, `ℏ` a real number and `∇` a connection on the trivial complex line
`M × ℂ` which is compatible with the standard real fibre metric. Such a connection commutes with
multiplication by `i` and satisfies `d⟪s, t⟫ = ⟪∇s, t⟫ + ⟪s, ∇t⟫` for the Hermitian metric
`⟪z, w⟫ = conj z w` (`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_complex`). For a real
function `f`, the prequantum operator `Q_f s = -iℏ ∇_{X_f} s + f s`
(`TauCeti.SmoothTwoForm.prequantumOperator`) then satisfies the pointwise identity

`⟪s, Q_f t⟫ = ⟪Q_f s, t⟫ - iℏ d⟪s, t⟫(X_f)`

(`TauCeti.SmoothTwoForm.inner_prequantumOperator_right`). If `σ` is symplectic and `M` is a
Hausdorff Lindelöf manifold without boundary, Hamiltonian vector fields are divergence-free for the
Liouville measure `μ = |σⁿ / n!|`
(`TauCeti.SmoothTwoForm.IsSymplectic.integral_mvfderiv_hamiltonianVectorField_eq_zero`), so the
last term integrates to zero whenever `⟪s, t⟫` is compactly supported. This is the formal
symmetry identity of `Q_f` for the Liouville measure of a boundaryless `M`:

`∫ ⟪Q_f s, t⟫ dμ = ∫ ⟪s, Q_f t⟫ dμ`

for a smooth real function `f` and `C¹` sections `s`, `t` with `⟪s, t⟫` compactly supported
(`TauCeti.SmoothTwoForm.IsSymplectic.integral_inner_prequantumOperator_left`). The
boundarylessness is essential: on a manifold with boundary, `d⟪s, t⟫(X_f)` may integrate to a
nonzero boundary flux even when `⟪s, t⟫` is compactly supported. No completeness of `X_f` and no
integrability of the integrands is assumed: when one side is not integrable, neither is the other,
and both Bochner integrals vanish.

## References

* B. Kostant, *Quantization and unitary representations*, in Lectures in Modern Analysis and
  Applications III, Lecture Notes in Mathematics 170, Springer, 1970, 87–208.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992, Section 8.3.
-/

public noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {cov : CovariantDerivative I ℂ (Trivial M ℂ)} (ℏ : ℝ)
  {f : M → ℝ} {s t : M → ℂ}
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] {n : ℕ} [Fact (Module.finrank ℝ E = 2 * n)]

/-- **Formal symmetry of prequantum operators.** Let `σ` be a symplectic form with Liouville
measure `μ` on a Hausdorff Lindelöf manifold without boundary, `∇` a connection on the trivial
complex line compatible with the real fibre metric and `f` a smooth real function. For `C¹`
sections `s`, `t` whose Hermitian product `⟪s, t⟫` is compactly supported,
`∫ ⟪Q_f s, t⟫ dμ = ∫ ⟪s, Q_f t⟫ dμ`. -/
theorem IsSymplectic.integral_inner_prequantumOperator_left (hσ : σ.IsSymplectic)
    (hcov : cov.IsMetricCompatible) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hs : ContMDiff I 𝓘(ℝ, ℂ) 1 s)
    (ht : ContMDiff I 𝓘(ℝ, ℂ) 1 t) (hst : HasCompactSupport fun x ↦ inner ℂ (s x) (t x)) :
    ∫ x, inner ℂ (σ.prequantumOperator cov ℏ f s x) (t x) ∂σ.liouvilleMeasure n =
      ∫ x, inner ℂ (s x) (σ.prequantumOperator cov ℏ f t x) ∂σ.liouvilleMeasure n := by
  set μ := σ.liouvilleMeasure n
  have hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun x ↦ inner ℂ (s x) (t x) :=
    contDiff_inner.contMDiff.comp (hs.prodMk_space ht)
  -- The correction term `-iℏ d⟪s, t⟫(X_f)` is integrable with integral zero.
  have hc := (hσ.isNondegenerate.integrable_mvfderiv_hamiltonianVectorField (n := n)
    (hf.of_le (by simp)) hg hst).const_mul (-Complex.I * ℏ)
  have h0 := hσ.integral_mvfderiv_hamiltonianVectorField_eq_zero (n := n) hf hg hst
  simp_rw [σ.inner_prequantumOperator_right cov ℏ hcov (hs.mdifferentiableAt one_ne_zero)
    (ht.mdifferentiableAt one_ne_zero), sub_eq_add_neg, ← neg_mul]
  by_cases ha : Integrable (fun x ↦ inner ℂ (σ.prequantumOperator cov ℏ f s x) (t x)) μ
  · rw [integral_add ha hc, integral_const_mul, h0, mul_zero, add_zero]
  · exact (integral_undef ha).trans
      (integral_undef fun h ↦ ha ((integrable_add_iff_integrable_left' hc).mp h)).symm

end TauCeti.SmoothTwoForm
