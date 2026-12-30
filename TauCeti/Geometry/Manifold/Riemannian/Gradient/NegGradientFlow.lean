/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Descent
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Metric

/-!
# The negative gradient flow of a metric

Let `f` be a `C²` function on a compact boundaryless manifold. A Riemannian metric `g` of class at
least `C¹`, given as a `Bundle.ContMDiffRiemannianMetric`, makes the negative gradient of `f` a `C¹`
vector field, which is complete. Its flow is the *negative gradient flow*
`Bundle.ContMDiffRiemannianMetric.negGradientFlow` of `f` for `g`. As the metric is a term and not
an instance, the flows of one function for several metrics can be compared.

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.negGradientFlow`: the negative gradient flow of a function, for
  a given metric.
* `Bundle.ContMDiffRiemannianMetric.negGradientFlow_eq_globalFlow_of_inner_eq`: a field `X` with
  `g (X, ·) = -df` generates it.
* `Bundle.ContMDiffRiemannianMetric.negGradientFlow_ofLE`: the flow does not depend on the
  regularity recorded with the metric.
* `Bundle.ContMDiffRiemannianMetric.negGradientFlow_neg`: replacing the function by its negative
  reverses time.
* `Bundle.ContMDiffRiemannianMetric.forall_negGradientFlow_eq_self_iff`: its rest points are the
  critical points of the function.
* `Bundle.ContMDiffRiemannianMetric.apply_negGradientFlow_lt`: the function decreases strictly along
  the nonconstant orbits.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_negGradientFlow_apply`: the time maps are `C¹`.
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I 2 M] {f : M → ℝ} {m n : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
  (hf : ContMDiff I 𝓘(ℝ) 2 f)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
include hn hf in
/-- The negative gradient of a `C²` function is a `C¹` vector field, for a Riemannian metric of
class at least `C¹`. -/
theorem contMDiff_neg_mgradient_one :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  exact TauCeti.Manifold.contMDiff_neg_mgradient_one hf

/-- The flow of the negative gradient of a `C²` function `f`, for a Riemannian metric `g` of class
at least `C¹` on a compact boundaryless manifold. -/
noncomputable def negGradientFlow : Flow ℝ M :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  globalFlow (-mgradient I f) (g.contMDiff_neg_mgradient_one hn hf)
    (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient_one hn hf))

/-- The negative gradient flow of a metric is the global flow of its negative gradient field. -/
theorem negGradientFlow_eq_globalFlow :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∀ (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, (-mgradient I f) y⟩ : TangentBundle I M)))
      (hc : IsCompleteVectorField (-mgradient I f)),
      g.negGradientFlow hn hf = globalFlow (-mgradient I f) hv hc :=
  fun _ _ ↦ (rfl)

/-- A complete `C¹` field `X` with `g (X, ·) = -df` generates the negative gradient flow of `f`. -/
theorem negGradientFlow_eq_globalFlow_of_inner_eq {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField X) (hgX : ∀ y v, g.inner y (X y) v = -mvfderiv I f y v) :
    g.negGradientFlow hn hf = globalFlow X hX hc := by
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain rfl : -mgradient I f = X :=
    funext fun y ↦ g.neg_mgradient_eq_of_inner_eq_neg_mvfderiv (hgX y)
  exact g.negGradientFlow_eq_globalFlow hn hf hX hc

/-- Lowering the regularity of a metric does not change its negative gradient flow. -/
@[simp]
theorem negGradientFlow_ofLE (hm : 1 ≤ m) (hmn : m ≤ n) :
    (g.ofLE hmn).negGradientFlow hm hf = g.negGradientFlow (hm.trans hmn) hf := by
  ext t x
  rw [negGradientFlow, negGradientFlow, globalFlow_apply, globalFlow_apply]
  exact congrArg (fun r : RiemannianMetric (fun x : M ↦ TangentSpace I x) ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨r⟩
    maximalIntegralCurve (-mgradient I f) x t) (g.toRiemannianMetric_ofLE hmn)

/-- The negative gradient flow of `-f` is that of `f` run backwards. -/
theorem negGradientFlow_neg :
    g.negGradientFlow hn (f := -f) hf.neg = (g.negGradientFlow hn hf).reverse := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ext t y
  have hc := isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient_one hn hf)
  have hγ : IsMIntegralCurve (fun t ↦ g.negGradientFlow hn hf (-t) y) (-mgradient I (-f)) := by
    have h := (isMIntegralCurve_globalFlow (g.contMDiff_neg_mgradient_one hn hf) hc y).comp_neg
    rw [show mgradient I (-f) = -mgradient I f from funext fun _ ↦ mgradient_neg]
    exact h
  have h := globalFlow_eq_of_isMIntegralCurve (g.contMDiff_neg_mgradient_one hn hf.neg)
    (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient_one hn hf.neg)) hγ t
  simp only [neg_zero, Flow.map_zero_apply] at h
  exact h

/-- The rest points of the negative gradient flow of `f` are the critical points of `f`. -/
theorem forall_negGradientFlow_eq_self_iff (x : M) :
    (∀ t, g.negGradientFlow hn hf t x = x) ↔ x ∈ criticalPoints I f := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [mem_criticalPoints, ← mgradient_eq_zero_iff, ← neg_eq_zero]
  exact forall_globalFlow_eq_self_iff _ _ x

/-- The function `f` decreases strictly along the nonconstant orbits of its negative gradient
flow. -/
theorem apply_negGradientFlow_lt {t : ℝ} {x : M} (ht : 0 < t)
    (hx : g.negGradientFlow hn hf t x ≠ x) : f (g.negGradientFlow hn hf t x) < f x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ContMDiff.apply_globalFlow_lt_of_smul_neg_mgradient _ _
    (fun _ _ ↦ ⟨1, zero_le_one, (one_smul ℝ _).symm⟩) ht hx

/-- The time maps of the negative gradient flow of a `C¹` metric are `C¹`. -/
theorem contMDiff_negGradientFlow_apply (t : ℝ) : ContMDiff I I 1 (g.negGradientFlow hn hf t) := by
  have : IsManifold I ((1 : ℕ∞) : ℕ∞ω) M := inferInstanceAs (IsManifold I 1 M)
  exact contMDiff_globalFlow_apply _ (n := 1) le_rfl (g.contMDiff_neg_mgradient_one hn hf) t

end Bundle.ContMDiffRiemannianMetric
