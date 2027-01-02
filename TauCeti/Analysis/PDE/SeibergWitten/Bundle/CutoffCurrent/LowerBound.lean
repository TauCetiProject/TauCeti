/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar

/-!
# Lower bounds for the cutoff current on complex lines

Let `(V, J, ∇)` be a Hermitian line with curvature `i F_∇ = -f` over a manifold `M` with an almost
complex structure `j`, let `α` be a smooth section and let `Θ = d(χ(s) τ) - f`, `s = |α|²`, be its
cutoff current (`CovariantDerivative.cutoffCurrent`). This file evaluates `Θ` on the complex lines
`(v, j v)` of `TM` and bounds it from below there.

**On a complex line.** Write `∂bar_∇ α` for the antilinear part of `∇α`
(`CovariantDerivative.covariantDBar`) and `∂_∇ α = ∇α - ∂bar_∇ α` for its linear part. Then
`⟪J ∇_v α, ∇_{j v} α⟫ = |∂_v α|² - |∂bar_v α|²`
(`CovariantDerivative.inner_apply_covariantDerivative_apply`), so

`Θ(v, j v) = -(1 - χ(s)) f(v, j v) + 2 χ'(s) (|∂_v α|² - |∂bar_v α|²)`

(`CovariantDerivative.IsHermitianLine.cutoffCurrent_apply_pair_apply`). For a nondecreasing `χ` the
gradient of `α` therefore contributes to `Θ(v, j v)` with a negative sign only through `∂bar_∇ α`.

**The lower bound.** If `0 ≤ χ(s) ≤ 1`, `0 ≤ χ'(s) ≤ K`, `f(v, j v) ≤ B |v|²` with `B ≥ 0`
and `|∂bar_∇ α| ≤ D`, then

`Θ(v, j v) ≥ -(B + 2 K D²) |v|²`

(`CovariantDerivative.IsHermitianLine.neg_mul_le_cutoffCurrent_apply_pair_apply`). No bound on
`∇α` enters, and no metric compatibility of `j`. On a pseudoholomorphic map `σ` from the plane this
bounds the density `Θ(∂ₛσ, ∂ₜσ)` of `σ^*Θ` below by `-(B + 2 K D²) |∂ₛσ|²`
(`CovariantDerivative.IsHermitianLine.neg_mul_le_cutoffCurrent_apply_mfderiv`).

For a solution of the Seiberg–Witten equations on a symplectic four-manifold at large parameter
`r`, the full gradient `|∇α|` may be of order `√r`, while `B` and `D` are the constants of Taubes's
estimates for the curvature and for `∂bar_∇ α`, which do not depend on `r`; the cutoff current is
then positive on complex lines up to a bounded error. Those estimates are hypotheses here. The case
of a connection form on a trivial line over a vector space is
`TauCeti.SeibergWitten.neg_mul_le_cutoffCurrent_apply_pair_apply`.

## Main results

* `CovariantDerivative.IsHermitianLine.cutoffCurrent_apply_pair_apply`: the cutoff current on a
  complex line.
* `CovariantDerivative.IsHermitianLine.neg_mul_le_cutoffCurrent_apply_pair_apply`: the lower bound
  on a complex line.
* `CovariantDerivative.IsHermitianLine.neg_mul_le_cutoffCurrent_apply_mfderiv`: the lower bound for
  the density of the cutoff current along a pseudoholomorphic map from the plane.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The cutoff current on a complex line.** Let `α` be a smooth section of a Hermitian line with
curvature `i F_∇ = -f`, and `χ` a cutoff vanishing near `0` and differentiable at `s = |α(x)|²`.
For an almost complex structure `j` on the base,

`Θ(v, j v) = -(1 - χ(s)) f(v, j v) + 2 χ'(s) (|∂_v α|² - |∂bar_v α|²)`,

where `∂_∇ α = ∇α - ∂bar_∇ α`. -/
theorem cutoffCurrent_apply_pair_apply (hL : cov.IsHermitianLine J)
    (j : SmoothAlmostComplexStructure I M) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    {x : M} (hχ : DifferentiableAt ℝ χ (‖α x‖ ^ 2)) (hχ₀ : χ =ᶠ[𝓝 0] 0) (v : TangentSpace I x) :
    cov.cutoffCurrent J χ α x ![v, j x v] =
      -(1 - χ (‖α x‖ ^ 2)) * cov.lineCurvatureForm J x ![v, j x v] +
        2 * deriv χ (‖α x‖ ^ 2) *
          (‖cov α x v - cov.covariantDBar J j α x v‖ ^ 2 -
            ‖cov.covariantDBar J j α x v‖ ^ 2) := by
  rw [hL.cutoffCurrent_apply_pair hα hχ hχ₀,
    cov.inner_apply_covariantDerivative_apply J j α (hL.inner_apply_left x)]

/-- **Lower bound for the cutoff current on a complex line.** For a cutoff `χ` vanishing near `0`
with `χ'(s) ≥ 0` at `s = |α(x)|²`, the cutoff current of a Hermitian line with curvature
`i F_∇ = -f` satisfies `Θ(v, j v) ≥ -(1 - χ(s)) f(v, j v) - 2 χ'(s) |∂bar_v α|²`. -/
theorem le_cutoffCurrent_apply_pair_apply (hL : cov.IsHermitianLine J)
    (j : SmoothAlmostComplexStructure I M) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    {x : M} (hχ : DifferentiableAt ℝ χ (‖α x‖ ^ 2)) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ' : 0 ≤ deriv χ (‖α x‖ ^ 2)) (v : TangentSpace I x) :
    -(1 - χ (‖α x‖ ^ 2)) * cov.lineCurvatureForm J x ![v, j x v] -
        2 * deriv χ (‖α x‖ ^ 2) * ‖cov.covariantDBar J j α x v‖ ^ 2 ≤
      cov.cutoffCurrent J χ α x ![v, j x v] := by
  rw [hL.cutoffCurrent_apply_pair_apply j hα hχ hχ₀]
  have := mul_nonneg hχ' (sq_nonneg ‖cov α x v - cov.covariantDBar J j α x v‖)
  linarith

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Uniform lower bound for the cutoff current on a complex line.** Suppose that `0 ≤ χ(s) ≤ 1`
and `0 ≤ χ'(s) ≤ K` at `s = |α(x)|²`, that the curvature `i F_∇ = -f` satisfies
`f(v, j v) ≤ B |v|²` with `B ≥ 0`, and that `|∂bar_∇ α| ≤ D` at `x`. Then

`Θ(v, j v) ≥ -(B + 2 K D²) |v|²`. -/
theorem neg_mul_le_cutoffCurrent_apply_pair_apply (hL : cov.IsHermitianLine J)
    {j : SmoothAlmostComplexStructure I M} {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    {x : M} (hχ : DifferentiableAt ℝ χ (‖α x‖ ^ 2)) (hχ₀ : χ =ᶠ[𝓝 0] 0) {B K D : ℝ}
    (hχ₁ : χ (‖α x‖ ^ 2) ∈ Icc 0 1) (hχ' : deriv χ (‖α x‖ ^ 2) ∈ Icc 0 K) (hB : 0 ≤ B)
    {v : TangentSpace I x} (hf : cov.lineCurvatureForm J x ![v, j x v] ≤ B * ‖v‖ ^ 2)
    (hD : ‖cov.covariantDBar J j α x‖ ≤ D) :
    -(B + 2 * K * D ^ 2) * ‖v‖ ^ 2 ≤ cov.cutoffCurrent J χ α x ![v, j x v] := by
  refine le_trans ?_ (hL.le_cutoffCurrent_apply_pair_apply j hα hχ hχ₀ hχ'.1 v)
  have hv : ‖cov.covariantDBar J j α x v‖ ^ 2 ≤ D ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    gcongr
    exact (cov.covariantDBar J j α x).le_of_opNorm_le hD v
  have h₁ : (1 - χ (‖α x‖ ^ 2)) * cov.lineCurvatureForm J x ![v, j x v] ≤ B * ‖v‖ ^ 2 :=
    calc _ ≤ (1 - χ (‖α x‖ ^ 2)) * (B * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hf (sub_nonneg.2 hχ₁.2)
      _ ≤ B * ‖v‖ ^ 2 := mul_le_of_le_one_left (by positivity) (sub_le_self 1 hχ₁.1)
  have h₂ : deriv χ (‖α x‖ ^ 2) * ‖cov.covariantDBar J j α x v‖ ^ 2 ≤ K * (D ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul hχ'.2 hv (sq_nonneg _) (hχ'.1.trans hχ'.2)
  linarith

/-- **Lower bound for the cutoff current along a pseudoholomorphic map.** Let `σ : ℂ → M` be
pseudoholomorphic at `z`. Under the bounds of
`CovariantDerivative.IsHermitianLine.neg_mul_le_cutoffCurrent_apply_pair_apply` at `σ z`, the
curvature bound only for `v = ∂ₛσ`, the density of `σ^*Θ` at `z` satisfies
`Θ(∂ₛσ, ∂ₜσ) ≥ -(B + 2 K D²) |∂ₛσ|²`. -/
theorem neg_mul_le_cutoffCurrent_apply_mfderiv (hL : cov.IsHermitianLine J)
    {j : SmoothAlmostComplexStructure I M} {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    {σ : ℂ → M} {z : ℂ}
    (hσ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) j σ z)
    (hχ : DifferentiableAt ℝ χ (‖α (σ z)‖ ^ 2)) (hχ₀ : χ =ᶠ[𝓝 0] 0) {B K D : ℝ}
    (hχ₁ : χ (‖α (σ z)‖ ^ 2) ∈ Icc 0 1) (hχ' : deriv χ (‖α (σ z)‖ ^ 2) ∈ Icc 0 K) (hB : 0 ≤ B)
    (hf : cov.lineCurvatureForm J (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), j (σ z) (mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ))] ≤
      B * ‖mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ)‖ ^ 2)
    (hD : ‖cov.covariantDBar J j α (σ z)‖ ≤ D) :
    -(B + 2 * K * D ^ 2) * ‖mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ)‖ ^ 2 ≤
      cov.cutoffCurrent J χ α (σ z)
        ![mfderiv 𝓘(ℝ, ℂ) I σ z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I σ z Complex.I] := by
  have hI := hσ.mfderiv_apply_commute (1 : ℂ)
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul, mul_one] at hI
  rw [hI]
  exact hL.neg_mul_le_cutoffCurrent_apply_pair_apply hα hχ hχ₀ hχ₁ hχ' hB hf hD

end CovariantDerivative.IsHermitianLine
