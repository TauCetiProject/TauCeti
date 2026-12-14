/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
public import TauCeti.Geometry.Symplectic.Prequantization.Operator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure.Divergence

/-!
# Formal symmetry of prequantum operators

Let `σ` be a two-form on `M`, `ℏ` a real number and `∇` a connection on the trivial complex line
`M × ℂ` which is Hermitian: it is compatible with the standard real fibre metric and commutes with
multiplication by `i`, so that `d⟪s, t⟫ = ⟪∇s, t⟫ + ⟪s, ∇t⟫` for the Hermitian metric
`⟪z, w⟫ = conj z w` (`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_complex`). For a real
function `f`, the prequantum operator `Q_f s = iℏ ∇_{X_f} s + f s`
(`TauCeti.SmoothTwoForm.prequantumOperator`) then satisfies the pointwise identity

`⟪s, Q_f t⟫ = ⟪Q_f s, t⟫ + iℏ d⟪s, t⟫(X_f)`

(`TauCeti.SmoothTwoForm.inner_prequantumOperator_right`). If `σ` is symplectic, Hamiltonian vector
fields are divergence-free for the Liouville measure `μ = |σⁿ / n!|`
(`TauCeti.SmoothTwoForm.IsSymplectic.integral_mvfderiv_hamiltonianVectorField_eq_zero`), so the
last term integrates to zero whenever `⟪s, t⟫` is compactly supported. This is the formal
symmetry of `Q_f` on `L²(M, μ)`:

`∫ ⟪Q_f s, t⟫ dμ = ∫ ⟪s, Q_f t⟫ dμ`

for a smooth real function `f` and `C¹` sections `s`, `t` with `⟪s, t⟫` compactly supported
(`TauCeti.SmoothTwoForm.IsSymplectic.integral_inner_prequantumOperator_left`). No completeness of
`X_f` and no integrability of the integrands is assumed: when one side is not integrable, neither
is the other, and both Bochner integrals vanish.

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
  (σ : SmoothTwoForm I M) {cov : CovariantDerivative I ℂ (Trivial M ℂ)} (ℏ : ℝ)
  {f : M → ℝ} {s t : M → ℂ}

/-- **The prequantum operator is formally symmetric up to a derivative.** For a Hermitian
connection `∇` on the trivial complex line, a real function `f` and sections `s`, `t`
differentiable at `x`, `⟪s, Q_f t⟫ = ⟪Q_f s, t⟫ + iℏ d⟪s, t⟫(X_f)` at `x`, where
`⟪z, w⟫ = conj z w`. -/
theorem inner_prequantumOperator_right (hcov : cov.IsMetricCompatible)
    (hI : ∀ s : M → ℂ, cov (Complex.I • s) = Complex.I • cov s) {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s x) (ht : MDifferentiableAt I 𝓘(ℝ, ℂ) t x) :
    inner ℂ (s x) (σ.prequantumOperator cov ℏ f t x) =
      inner ℂ (σ.prequantumOperator cov ℏ f s x) (t x) +
        Complex.I * ℏ *
          mvfderiv I (fun y ↦ inner ℂ (s y) (t y)) x (σ.hamiltonianVectorField f x) := by
  rw [hcov.mvfderiv_inner_complex hI hs ht, prequantumOperator_def, prequantumOperator_def]
  simp only [RCLike.inner_apply', map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] {n : ℕ} [Fact (Module.finrank ℝ E = 2 * n)] {σ}

/-- **Formal symmetry of prequantum operators.** Let `σ` be a symplectic form with Liouville
measure `μ`, `∇` a Hermitian connection on the trivial complex line and `f` a smooth real
function. For `C¹` sections `s`, `t` whose Hermitian product `⟪s, t⟫` is compactly supported,
`∫ ⟪Q_f s, t⟫ dμ = ∫ ⟪s, Q_f t⟫ dμ`. -/
theorem IsSymplectic.integral_inner_prequantumOperator_left (hσ : σ.IsSymplectic)
    (hcov : cov.IsMetricCompatible) (hI : ∀ s : M → ℂ, cov (Complex.I • s) = Complex.I • cov s)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hs : ContMDiff I 𝓘(ℝ, ℂ) 1 s)
    (ht : ContMDiff I 𝓘(ℝ, ℂ) 1 t) (hst : HasCompactSupport fun x ↦ inner ℂ (s x) (t x)) :
    ∫ x, inner ℂ (σ.prequantumOperator cov ℏ f s x) (t x) ∂σ.liouvilleMeasure n =
      ∫ x, inner ℂ (s x) (σ.prequantumOperator cov ℏ f t x) ∂σ.liouvilleMeasure n := by
  set μ := σ.liouvilleMeasure n
  have hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun x ↦ inner ℂ (s x) (t x) :=
    contDiff_inner.contMDiff.comp (hs.prodMk_space ht)
  -- The correction term `iℏ d⟪s, t⟫(X_f)` is integrable with integral zero.
  have hc := (hσ.isNondegenerate.integrable_mvfderiv_hamiltonianVectorField (n := n) hf hg
    hst).const_mul (Complex.I * ℏ)
  have h0 := hσ.integral_mvfderiv_hamiltonianVectorField_eq_zero (n := n) hf hg hst
  simp_rw [σ.inner_prequantumOperator_right ℏ hcov hI (hs.mdifferentiableAt one_ne_zero)
    (ht.mdifferentiableAt one_ne_zero)]
  by_cases ha : Integrable (fun x ↦ inner ℂ (σ.prequantumOperator cov ℏ f s x) (t x)) μ
  · rw [integral_add ha hc, integral_const_mul, h0, mul_zero, add_zero]
  · refine (integral_undef ha).trans (integral_undef fun h ↦ ha ?_).symm
    simpa only [Pi.sub_def, add_sub_cancel_right] using h.sub hc

end TauCeti.SmoothTwoForm
