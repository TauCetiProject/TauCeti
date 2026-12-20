/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Descent along nonnegative multiples of a negative gradient

Let `γ` be an integral curve of a vector field `V`. Suppose that along `γ` the field is a
nonnegative multiple of `-grad f` and is `C¹` at the zeros it reaches. A zero makes the entire
trajectory constant by uniqueness. At any other point of the curve, the nonvanishing gradient
forces differentiability of `f`, and its derivative along `V` is strictly negative. Thus `f` never
increases along `γ` and decreases strictly along any nonconstant trajectory.

In particular, `TauCeti.Manifold.apply_globalFlow_lt_of_smul_neg_mgradient` gives strict
descent along nonconstant orbits of a complete cut-off negative gradient field, even when
`f` lacks regularity away from the region where the field is nonzero.
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {V : (y : M) → TangentSpace I y}

namespace IsMIntegralCurve

variable {γ : ℝ → M}
  (hV : ∀ t, V (γ t) = 0 → ContMDiffAt I I.tangent 1
    (fun z ↦ (⟨z, V z⟩ : TangentBundle I M)) (γ t))
  (hVc : ∀ t, ∃ c : ℝ, 0 ≤ c ∧ V (γ t) = c • -mgradient I f (γ t))
include hV hVc

/-- If along an integral curve the field is a nonnegative multiple of `-grad f` and is
`C¹` at its zeros there, then `f` never increases along the curve. -/
theorem antitone_comp_of_smul_neg_mgradient (hγ : IsMIntegralCurve γ V) :
    Antitone (f ∘ γ) :=
  have h t := mdifferentiableAt_and_mvfderiv_neg_of_smul_neg_mgradient (hVc t)
  hγ.antitone_comp_of_ne_zero hV (fun u hu ↦ (h u hu).1) fun u hu ↦ (h u hu).2.le

/-- Under the hypotheses of `IsMIntegralCurve.antitone_comp_of_smul_neg_mgradient`,
if the field does not vanish at `γ s`, then `f (γ t) < f (γ s)` for every `t > s`. -/
theorem lt_of_smul_neg_mgradient_of_ne_zero (hγ : IsMIntegralCurve γ V)
    {s t : ℝ} (hs : V (γ s) ≠ 0) (hst : s < t) : f (γ t) < f (γ s) :=
  have h t := mdifferentiableAt_and_mvfderiv_neg_of_smul_neg_mgradient (hVc t)
  hγ.lt_of_mvfderiv_apply_lt_zero_of_ne_zero hV (fun u hu ↦ (h u hu).1)
    (fun u hu ↦ (h u hu).2.le) (h _ hs).2 hst

end IsMIntegralCurve

/-- If the global flow of a complete `C¹` vector field moves `y` in positive time, and along
that orbit the field is a nonnegative multiple of `-grad f`, then `f` decreases strictly. -/
theorem TauCeti.Manifold.apply_globalFlow_lt_of_smul_neg_mgradient [T2Space M]
    [BoundarylessManifold I M]
    (hV : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    (hVc : IsCompleteVectorField V) {y : M}
    (hVg : ∀ s, ∃ c : ℝ, 0 ≤ c ∧
      V (globalFlow V hV hVc s y) = c • -mgradient I f (globalFlow V hV hVc s y))
    {t : ℝ} (ht : 0 < t) (hty : globalFlow V hV hVc t y ≠ y) :
    f (globalFlow V hV hVc t y) < f y := by
  have hy : V (globalFlow V hV hVc 0 y) ≠ 0 := by
    rw [Flow.map_zero_apply]
    exact fun h ↦ hty ((forall_globalFlow_eq_self_iff hV hVc y).2 h t)
  have h := (isMIntegralCurve_globalFlow hV hVc y).lt_of_smul_neg_mgradient_of_ne_zero
    (fun s _ ↦ hV (globalFlow V hV hVc s y)) hVg hy ht
  rwa [Flow.map_zero_apply] at h
