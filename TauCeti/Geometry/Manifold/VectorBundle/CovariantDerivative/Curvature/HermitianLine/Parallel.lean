/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# Parallel sections of a Hermitian line

Let `(V, J, ∇)` be a Hermitian line (`CovariantDerivative.IsHermitianLine`), with real curvature
form `f`, so that `R(u, v) = f(u, v) J`. This file records what a parallel section says about the
connection.

* **A nonzero parallel section makes the connection flat.** If a section `σ` is smooth and
  parallel on an open set `U`, then `R(u, v) σ = 0` on `U`; since `R(u, v) σ = f(u, v) J σ` and
  `J σ ≠ 0` wherever `σ ≠ 0`, the curvature form vanishes at every point of `U` where `σ` does not
  (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_zero_of_cov_eq_zero`). A smooth
  parallel section vanishing nowhere therefore makes `f` vanish identically
  (`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_zero_of_forall_cov_eq_zero`).
* **In the frame of a parallel unit section the connection is `d`.** Let `a` be a section of unit
  length at `x` with `∇a = 0` at `x`. Every vector of the fibre is `⟪a, w⟫ a + ⟪J a, w⟫ J a`, and
  since `J a` is parallel at `x` too, metric compatibility gives
  `∇_v σ = d⟪a, σ⟫(v) a + d⟪J a, σ⟫(v) J a` at `x`
  (`CovariantDerivative.IsHermitianLine.apply_eq_mvfderiv_inner_smul_add_of_cov_eq_zero`): in the
  frame `a, J a`, covariant differentiation is differentiation of the coordinates. Informally, when
  `a` is a parallel section of unit length everywhere, the unitary trivialization
  `σ ↦ ⟪a, σ⟫ + i ⟪J a, σ⟫` of `V` (whose coordinates are `TauCeti.frameCoord`) carries `∇` to the
  trivial connection `d` of `M × ℂ` and `a` to the constant section `1`; no trivialization or
  gauge equivalence is formalized here, only the pointwise formula above.

In Taubes's analysis of the Seiberg–Witten equations on a symplectic four-manifold perturbed by a
large multiple of the symplectic form, `V` is the twisting line `E` and `a = α` is the `E`-component
of a solution of the equations for a label of nonpositive area. Taubes's integral argument
(`TauCeti.Analysis.PDE.SeibergWitten.VacuumRigidity`) shows that `α` is parallel of unit length.
The results here then say that the connection on `E` is flat and that, in the frame `α`,
covariant differentiation is differentiation of the coordinates. That the solution is then gauge
equivalent to the canonical pair, with connection `d` and `E`-component `1`, is an informal
consequence that is not formalized here.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, §9 (parallel sections and flat connections).
-/

public section

open Bundle
open scoped ContDiff Manifold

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

/-- **In the frame of a parallel unit section the connection is `d`.** Let `a` be a section of a
Hermitian line, differentiable at `x`, of unit length at `x` and parallel at `x`. Then for every
section `σ` differentiable at `x`,
`∇_v σ = d⟪a, σ⟫(v) a + d⟪J a, σ⟫(v) J a` at `x`: in the unitary frame `a`, whose coordinates are
`⟪a, ·⟫ + i ⟪J a, ·⟫`, covariant differentiation is differentiation of the coordinates. -/
theorem apply_eq_mvfderiv_inner_smul_add_of_cov_eq_zero (hL : cov.IsHermitianLine J)
    {a σ : Π x : M, V x} {x : M} (ha : MDiffAt (T% a) x) (hσ : MDiffAt (T% σ) x)
    (ha₁ : ‖a x‖ = 1) (ha₀ : cov a x = 0) (v : TangentSpace I x) :
    cov σ x v = mvfderiv I (fun y ↦ inner ℝ (a y) (σ y)) x v • a x +
      mvfderiv I (fun y ↦ inner ℝ (J y (a y)) (σ y)) x v • J x (a x) := by
  have hJa : MDiffAt (T% (fun y ↦ J y (a y))) x :=
    ((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply ha
  -- `J a` is parallel at `x` too, since `J` is parallel.
  have hJa₀ : cov (fun y ↦ J y (a y)) x v = 0 := by
    rw [hL.apply_comm ha v, ha₀]
    simp
  have h₁ := hL.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ v) ha hσ
  have h₂ := hL.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ v) hJa hσ
  beta_reduce at h₁ h₂
  rw [h₁, h₂, ha₀, hJa₀]
  simpa using (TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x)
    (hL.apply_apply x) ha₁).eq_inner_smul_add_inner_smul (hL.finrank_fiber x) (cov σ x v)

/-- **A nonzero parallel section makes the curvature form vanish.** If a section `σ` of a
Hermitian line is smooth and parallel on an open set `U`, then the curvature form vanishes at every
point of `U` where `σ` does not: there `0 = R(u, v) σ = f(u, v) J σ` with `J σ ≠ 0`. -/
theorem lineCurvatureForm_eq_zero_of_cov_eq_zero [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞]
    (hL : cov.IsHermitianLine J) {σ : Π x : M, V x} {U : Set M} (hU : IsOpen U) {x : M}
    (hx : x ∈ U) (hσ : CMDiff[U] ∞ (T% σ)) (hpar : ∀ y ∈ U, cov σ y = 0) (hσx : σ x ≠ 0) :
    cov.lineCurvatureForm J x = 0 := by
  have hJσ : J x (σ x) ≠ 0 := by
    rwa [← norm_ne_zero_iff, hL.norm_apply, norm_ne_zero_iff]
  ext v
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  have h := cov.curvatureTensor_apply_eq_zero_of_cov_eq_zero hU hx (hσ.of_le (by simp)) hpar
    (v 0) (v 1)
  rw [hL.curvatureTensor_eq_lineCurvatureForm_smul x (v 0) (v 1) (σ x), hv,
    smul_eq_zero] at h
  simpa [hJσ] using h

/-- **A parallel section vanishing nowhere makes the connection flat.** If a smooth section `σ` of
a Hermitian line is parallel and vanishes nowhere, the curvature form vanishes identically. -/
theorem lineCurvatureForm_eq_zero_of_forall_cov_eq_zero [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffCovariantDerivative cov ∞]
    (hL : cov.IsHermitianLine J) {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ))
    (hpar : ∀ x, cov σ x = 0) (hσ₀ : ∀ x, σ x ≠ 0) : cov.lineCurvatureForm J = 0 := by
  funext x
  exact hL.lineCurvatureForm_eq_zero_of_cov_eq_zero isOpen_univ (Set.mem_univ x)
    hσ.contMDiffOn (fun y _ ↦ hpar y) (hσ₀ x)

end CovariantDerivative.IsHermitianLine
