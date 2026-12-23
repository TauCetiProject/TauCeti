/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithGradient

/-!
# Metrics with a prescribed metric dual

Let `α` be a `C^n` real one-form and `V` a `C^n` vector field on a σ-compact Hausdorff manifold
modelled on a finite-dimensional space. If `α (V) > 0` everywhere, then `V` is the metric dual
`α♯` of `α` for some `C^n` Riemannian metric
(`TauCeti.IsSmoothForm.exists_contMDiffRiemannianMetric_metricDual_eq`). Conversely, for every
metric the dual of a nowhere-vanishing form satisfies `α (α♯) = ‖α♯‖² > 0`, so for such forms the
fields of the form `α♯` are exactly those on which `α` is positive
(`TauCeti.IsSmoothForm.exists_contMDiffRiemannianMetric_metricDual_eq_iff`).

The metric is obtained from any `C^n` metric `g₀` by the fibrewise modification
`g (w, z) = g₀ (P w, P z) + α w * α z / α V`, with `P w = w - (α w / α V) • V` the projection onto
`ker α` along `V` (`ContinuousLinearMap.withGradient`), carried out over all of `M` by
`Bundle.ContMDiffRiemannianMetric.withGradientOn`. It makes `V` the gradient of `α`, keeps `g₀` on
`ker α`, and is positive definite because `α V > 0`.

So the dynamics of a nowhere-vanishing closed one-form may be studied through any vector field on
which the form is positive. For instance, on a mapping torus the suspension field `∂_t` is the
metric dual of the time form `dt` for a suitable metric, and the negative dual flow of `dt` is then
the suspension flow run backwards.

## Main results

* `TauCeti.IsSmoothForm.exists_contMDiffRiemannianMetric_metricDual_eq`: if `α (V) > 0`
  everywhere, then `α♯ = V` for some `C^n` metric.
* `TauCeti.IsSmoothForm.exists_contMDiffRiemannianMetric_metricDual_eq_iff`: for a
  nowhere-vanishing form, `V` is the dual of `α` for some `C^n` metric exactly when `α (V) > 0`
  everywhere.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3
  (gradient-like vector fields are gradients for suitable metrics).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞} {α : RoughForm I M ℝ 1} {V : (x : M) → TangentSpace I x}

namespace IsSmoothForm

/-- **A field on which a one-form is positive is its metric dual for some metric.** Let `α` be a
`C^n` real one-form and `V` a `C^n` vector field on a σ-compact Hausdorff manifold modelled on a
finite-dimensional space, with `α (V) > 0` everywhere. Then there is a `C^n` Riemannian metric for
which `V` is the metric dual `α♯` of `α`. -/
theorem exists_contMDiffRiemannianMetric_metricDual_eq [T2Space M] [SigmaCompactSpace M]
    (hα : IsSmoothForm I n α)
    (hV : ContMDiff I I.tangent n (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hαV : ∀ x, 0 < α x ![V x]) :
    ∃ g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x),
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      α.metricDual = V := by
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := n) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  -- The form `α` as a field of covectors `a`, which is `C^n`.
  let a : (x : M) → TangentSpace I x →L[ℝ] ℝ := fun x ↦
    (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm (α x)
  have ha (x : M) (v : TangentSpace I x) : a x v = α x ![v] := by
    simp [a, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
      Matrix.vec_single_eq_const]
  have haC : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (a x)) :=
    isSmoothForm_ofSubsingleton_iff.mp (by simpa [a] using hα)
  have hpos (x : M) (_ : x ∈ Set.univ) : 0 < a x (V x) := (ha x (V x)).symm ▸ hαV x
  -- The metric `g₀` modified over all of `M` so that `V` is the gradient of `a`.
  let g := g₀.withGradientOn a V isOpen_univ isClosed_univ subset_rfl haC.contMDiffOn
    hV.contMDiffOn hpos fun _ hx ↦ (hx.2 trivial).elim
  refine ⟨g, ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  funext x
  refine (RoughForm.eq_metricDual_iff.2 fun v ↦ ?_).symm
  rw [g.inner_eq, ContMDiffRiemannianMetric.withGradientOn_inner_apply_left_self trivial, ha]

/-- **Metric duals of a nowhere-vanishing one-form.** Let `α` be a nowhere-vanishing `C^n` real
one-form and `V` a `C^n` vector field on a σ-compact Hausdorff manifold modelled on a
finite-dimensional space. Then `V` is the metric dual of `α` for some `C^n` Riemannian metric
exactly when `α (V) > 0` everywhere. -/
theorem exists_contMDiffRiemannianMetric_metricDual_eq_iff [T2Space M] [SigmaCompactSpace M]
    (hα : IsSmoothForm I n α)
    (hV : ContMDiff I I.tangent n (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hα₀ : ∀ x, α x ≠ 0) :
    (∃ g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x),
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      α.metricDual = V) ↔ ∀ x, 0 < α x ![V x] := by
  refine ⟨fun ⟨g, hg⟩ x ↦ ?_, hα.exists_contMDiffRiemannianMetric_metricDual_eq hV⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  -- `α (α♯) = ‖α♯‖²`, and `α♯` vanishes nowhere since `α` does.
  rw [← hg, RoughForm.apply_metricDual]
  exact pow_pos (norm_pos_iff.2 (mt RoughForm.metricDual_eq_zero_iff.1 (hα₀ x))) 2

end IsSmoothForm

end TauCeti
