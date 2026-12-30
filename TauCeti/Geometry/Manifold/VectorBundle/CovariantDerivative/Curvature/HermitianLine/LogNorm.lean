/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm

/-!
# The Laplacian of `log |α|²` for a section of a Hermitian line

Let `(V, J, ∇)` be a Hermitian line (`CovariantDerivative.IsHermitianLine`) over a Riemannian
manifold `M` of dimension `n` with an orthogonal almost complex structure `j`, and let `α` be a
section with `∂bar α = (∇α + J ∇α ∘ j) / 2` (`CovariantDerivative.covariantDBar`).

If `∂bar α = 0` then `∇_{j v} α = J ∇_v α`, and since `α`, `J α` span the fibre where `α ≠ 0`, the
gradient of `|α|²` satisfies `|∇|α|²|² = 2 |α|² |∇α|²`, which is half of the upper bound given by
the Cauchy–Schwarz inequality. In general,

`2 |α|² |∇α|² - 8 n |∇α| |∂bar α| |α|² ≤ |∇|α|²|²`

(`CovariantDerivative.IsHermitianLine.two_mul_norm_sq_mul_sub_le_norm_sq_mgradient_norm_sq`), with
the Hilbert–Schmidt norm of `∇α` in the first term and operator norms in the second.

The first term is exactly what cancels the gradient terms in `Δ log |α|²`. Where `α ≠ 0` this
leaves

`2 ⟪∇*∇α, α⟫ / |α|² - 8 n |∇α| |∂bar α| / |α|² ≤ -Δ log |α|²`

(`CovariantDerivative.IsHermitianLine.sub_le_laplaceBeltrami_neg_log_norm_sq`), where
`∇*∇` is the rough Laplacian. For `∂bar α = 0` the left side is the curvature term of the
Poincaré–Lelong formula. No integrability of `j` and no closed Kähler form are used.

For complex-valued functions on a flat space the corresponding gradient bound, with `|∂bar α|²` in
the error term, is `TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 3,
  Section 2 (the Poincaré–Lelong formula).
-/

public section

noncomputable section

open Bundle Module TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}
  {j : SmoothAlmostComplexStructure I M} {α : Π x : M, V x} {x : M}

/-- In a fibre of a Hermitian line, `⟪w, a⟫² + ⟪w, J a⟫² = |w|² |a|²`. -/
private theorem inner_sq_add_inner_apply_sq_eq_norm_sq_mul (hL : cov.IsHermitianLine J) (x : M)
    (w a : V x) : ⟪w, a⟫ ^ 2 + ⟪w, J x a⟫ ^ 2 = ‖w‖ ^ 2 * ‖a‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h := hL.inner_sq_add_inner_apply_sq_eq_norm_sq (a := ‖a‖⁻¹ • a)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]) w
  rw [map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_comm,
    real_inner_comm w (J x a)] at h
  rw [← h]
  field_simp

/-- One direction of the gradient bound: the sum of the squares of `⟪∇α, α⟫` along `v` and `j v`
is at least `|∇_v α|² |α|²`, up to an error linear in `∂bar α`. -/
private theorem norm_sq_mul_sub_le_inner_sq_add (hL : cov.IsHermitianLine J)
    (v : TangentSpace I x) :
    ‖cov α x v‖ ^ 2 * ‖α x‖ ^ 2 -
        4 * (‖cov α x v‖ * ‖cov.covariantDBar J j α x v‖) * ‖α x‖ ^ 2 ≤
      ⟪cov α x v, α x⟫ ^ 2 + ⟪cov α x (j x v), α x⟫ ^ 2 := by
  have h₁ := hL.inner_sq_add_inner_apply_sq_eq_norm_sq_mul x (cov α x v) (α x)
  have h₂ : ⟪cov α x (j x v), α x⟫ =
      2 * ⟪cov.covariantDBar J j α x v, J x (α x)⟫ - ⟪cov α x v, J x (α x)⟫ := by
    rw [cov.covariantDerivative_apply_eq_sub_covariantDBar J j α (hL.apply_apply x), inner_sub_left,
      real_inner_smul_left, hL.inner_apply_left, hL.inner_apply_left]
    ring
  have h₃ : ⟪cov α x v, J x (α x)⟫ * ⟪cov.covariantDBar J j α x v, J x (α x)⟫ ≤
      ‖cov α x v‖ * ‖cov.covariantDBar J j α x v‖ * ‖α x‖ ^ 2 := by
    have hb (w : V x) : |⟪w, J x (α x)⟫| ≤ ‖w‖ * ‖α x‖ := by
      simpa only [hL.norm_apply] using abs_real_inner_le_norm w (J x (α x))
    calc _ ≤ |⟪cov α x v, J x (α x)⟫| * |⟪cov.covariantDBar J j α x v, J x (α x)⟫| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ (‖cov α x v‖ * ‖α x‖) * (‖cov.covariantDBar J j α x v‖ * ‖α x‖) := by
          gcongr <;> exact hb _
      _ = _ := by ring
  rw [h₂]
  nlinarith [sq_nonneg ⟪cov.covariantDBar J j α x v, J x (α x)⟫]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The gradient of `|α|²` for a nearly holomorphic section of a Hermitian line.** Over a
Riemannian manifold of dimension `n` with an orthogonal almost complex structure `j`,
`2 |α|² |∇α|² - 8 n |∇α| |∂bar α| |α|² ≤ |∇|α|²|²` at every point where `α` is differentiable,
with the Hilbert–Schmidt norm of `∇α` in the first term and operator norms in the second. -/
theorem two_mul_norm_sq_mul_sub_le_norm_sq_mgradient_norm_sq (hL : cov.IsHermitianLine J)
    (hj : ∀ x (u w : TangentSpace I x), ⟪j x u, j x w⟫ = ⟪u, w⟫) (hα : MDiffAt (T% α) x) :
    2 * ‖α x‖ ^ 2 * cov.innerCovariantDerivative α α x -
        8 * finrank ℝ E * (‖cov α x‖ * ‖cov.covariantDBar J j α x‖) * ‖α x‖ ^ 2 ≤
      ‖Manifold.mgradient I (fun y ↦ ‖α y‖ ^ 2) x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let b' := b.map (j.tangentLinearIsometryEquiv hj x)
  -- The gradient, computed in the orthonormal bases `b` and `j b`.
  have hgrad {ι : Type} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x)) :
      ‖Manifold.mgradient I (fun y ↦ ‖α y‖ ^ 2) x‖ ^ 2 =
        4 * ∑ i, ⟪cov α x (e i), α x⟫ ^ 2 := by
    rw [← e.sum_sq_inner_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Manifold.inner_mgradient, hL.isMetricCompatible.mvfderiv_norm_sq hα]
    ring
  have h₁ := hgrad b
  have h₂ := hgrad b'
  simp only [b', OrthonormalBasis.map_apply, j.tangentLinearIsometryEquiv_apply] at h₂
  have hterm (i) : ‖cov α x (b i)‖ ^ 2 * ‖α x‖ ^ 2 -
      4 * (‖cov α x‖ * ‖cov.covariantDBar J j α x‖) * ‖α x‖ ^ 2 ≤
        ⟪cov α x (b i), α x⟫ ^ 2 + ⟪cov α x (j x (b i)), α x⟫ ^ 2 := by
    refine le_trans ?_ (norm_sq_mul_sub_le_inner_sq_add (j := j) hL (b i))
    gcongr
    · exact (cov α x).unit_le_opNorm _ (b.norm_eq_one i).le
    · exact (cov.covariantDBar J j α x).unit_le_opNorm _ (b.norm_eq_one i).le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hdim : (finrank ℝ (TangentSpace I x) : ℝ) = finrank ℝ E := by rw [finrank_tangentSpace]
  rw [hdim] at hsum
  have hHS : cov.innerCovariantDerivative α α x = ∑ i, ‖cov α x (b i)‖ ^ 2 := by
    simp only [cov.innerCovariantDerivative_eq_sum α α x b, real_inner_self_eq_norm_sq]
  rw [hHS]
  linarith

/-- **The Laplacian of `-log |α|²` for a section of a Hermitian line.** Over a Riemannian
manifold of dimension `n` with an orthogonal almost complex structure `j`, at a point where the
smooth section `α` does not vanish,
`2 ⟪∇*∇α, α⟫ / |α|² - 8 n |∇α| |∂bar α| / |α|² ≤ Δ (-log |α|²)`, where `Δ = div ∘ grad` and
`∇*∇` is the rough Laplacian. -/
theorem sub_le_laplaceBeltrami_neg_log_norm_sq [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [ContMDiffCovariantDerivative cov ∞]
    (hL : cov.IsHermitianLine J)
    (hj : ∀ x (u w : TangentSpace I x), ⟪j x u, j x w⟫ = ⟪u, w⟫) (hα : CMDiff ∞ (T% α))
    (hx : α x ≠ 0) :
    2 * ⟪cov.roughLaplacian (leviCivitaConnection I M) α x, α x⟫ / ‖α x‖ ^ 2 -
        8 * finrank ℝ E * (‖cov α x‖ * ‖cov.covariantDBar J j α x‖) / ‖α x‖ ^ 2 ≤
      Manifold.laplaceBeltrami I (fun y ↦ -Real.log (‖α y‖ ^ 2)) x := by
  have hq : 0 < ‖α x‖ ^ 2 := by positivity
  have hq2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖α y‖ ^ 2) x := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hα.inner_bundle hα).contMDiffAt.of_le (by simp)
  have hΔ := Manifold.laplaceBeltrami_comp_of_contMDiffAt (f := fun y ↦ ‖α y‖ ^ 2)
    (h := fun t ↦ -Real.log t)    (Real.contDiffAt_log.2 hq.ne').neg hq2
  have hd : deriv (fun t ↦ -Real.log t) = fun t ↦ -t⁻¹ := by
    funext t
    simp
  have hdd : deriv (fun t : ℝ ↦ -t⁻¹) (‖α x‖ ^ 2) = ((‖α x‖ ^ 2) ^ 2)⁻¹ := by
    simp
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [Function.comp_def, hd, hdd, hL.isMetricCompatible.laplaceBeltrami_norm_sq hα x b] at hΔ
  have hHS : cov.innerCovariantDerivative α α x = ∑ i, ‖cov α x (b i)‖ ^ 2 := by
    simp only [cov.innerCovariantDerivative_eq_sum α α x b, real_inner_self_eq_norm_sq]
  have hgrad := hL.two_mul_norm_sq_mul_sub_le_norm_sq_mgradient_norm_sq hj
    ((hα x).mdifferentiableAt (by simp))
  rw [hHS] at hgrad
  rw [hΔ, ← sub_nonneg]
  have hmul := mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ ((‖α x‖ ^ 2) ^ 2)⁻¹)
  refine (sub_nonneg.2 hmul).trans_eq ?_
  field_simp
  ring

end CovariantDerivative.IsHermitianLine
