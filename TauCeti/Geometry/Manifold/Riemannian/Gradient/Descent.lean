/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Descent along nonnegative multiples of a negative gradient

Let `γ` be an integral curve of a vector field `V` on an interval, possibly including either
endpoint. Suppose that along this part of `γ` the field is a nonnegative multiple of `-grad f`
and is `C¹` at the zeros it reaches. A zero makes the curve constant on the interval by
uniqueness. Otherwise the nonvanishing gradient forces differentiability of `f`, and its
derivative along `V` is strictly negative. Thus `f` never increases along `γ` and decreases
strictly along any nonconstant trajectory.

In particular, `ContMDiff.apply_globalFlow_lt_of_smul_neg_mgradient` gives strict descent
from time zero to time `t > 0` for a complete field that moves the initial point and satisfies
the multiple condition along this orbit only on `[0, t]`. This applies to cut-off gradient
fields even when `f` lacks regularity outside the region where the field is nonzero.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {V : (y : M) → TangentSpace I y}

namespace IsMIntegralCurveOn

variable {γ : ℝ → M} {s : Set ℝ}
  (hγ : IsMIntegralCurveOn γ V s)
  (hs : IsPreconnected s)
  (hV : ∀ t ∈ s, V (γ t) = 0 → ContMDiffAt I I.tangent 1
    (fun z ↦ (⟨z, V z⟩ : TangentBundle I M)) (γ t))
  (hVc : ∀ t ∈ s, ∃ c : ℝ, 0 ≤ c ∧ V (γ t) = c • -mgradient I f (γ t))
include hγ hs hV hVc

/-- On a preconnected set of times, suppose the field along an integral curve is a nonnegative
multiple of `-grad f` and is `C¹` at its zeros there. If the field is nonzero at one time, the
potential decreases strictly on the whole time set, including its endpoints. -/
theorem strictAntiOn_comp_of_smul_neg_mgradient
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hne : V (γ t₀) ≠ 0) : StrictAntiOn (f ∘ γ) s := by
  have hne' (t : ℝ) (ht : t ∈ s) : V (γ t) ≠ 0 := fun hz ↦ hne <| by
    rwa [hγ.apply_eq_of_eq_zero hs ht (hV t ht hz) hz ht₀]
  have h t (ht : t ∈ s) :=
    mdifferentiableAt_and_mvfderiv_neg_of_smul_neg_mgradient (hVc t ht) (hne' t ht)
  exact hγ.strictAntiOn_comp hs.ordConnected.convex (fun t ht ↦ (h t ht).1)
    fun t ht ↦ (h t (interior_subset ht)).2

/-- On a preconnected set of times, `f` never increases along an integral curve if the field
there is a nonnegative multiple of `-grad f` and is `C¹` at the zeros it reaches. -/
theorem antitoneOn_comp_of_smul_neg_mgradient :
    AntitoneOn (f ∘ γ) s := by
  intro a ha b hb hab
  by_cases h : V (γ a) = 0
  · simp only [Function.comp_apply, hγ.apply_eq_of_eq_zero hs ha (hV a ha h) h hb, le_refl]
  · exact (hγ.strictAntiOn_comp_of_smul_neg_mgradient hs hV hVc ha h).antitoneOn ha hb hab

end IsMIntegralCurveOn

/-- If the global flow of a complete `C¹` field moves `y` by time `t > 0`, then `f` decreases
strictly between these times provided the field is a nonnegative multiple of `-grad f` along
the orbit from time zero through `t`. -/
theorem ContMDiff.apply_globalFlow_lt_of_smul_neg_mgradient [T2Space M]
    [BoundarylessManifold I M]
    (hV : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    (hVc : IsCompleteVectorField V) {y : M} {t : ℝ}
    (hVg : ∀ u ∈ Icc 0 t, ∃ c : ℝ, 0 ≤ c ∧
      V (globalFlow V hV hVc u y) = c • -mgradient I f (globalFlow V hV hVc u y))
    (ht : 0 < t) (hty : globalFlow V hV hVc t y ≠ y) :
    f (globalFlow V hV hVc t y) < f y := by
  have hy : V (globalFlow V hV hVc 0 y) ≠ 0 := by
    rw [Flow.map_zero_apply]
    exact fun h ↦ hty ((forall_globalFlow_eq_self_iff hV hVc y).2 h t)
  have hγ := (isMIntegralCurve_globalFlow hV hVc y).isMIntegralCurveOn (Icc 0 t)
  have h₀ := left_mem_Icc.mpr ht.le
  have h := hγ.strictAntiOn_comp_of_smul_neg_mgradient isPreconnected_Icc
    (fun u _ _ ↦ hV (globalFlow V hV hVc u y)) hVg h₀ hy h₀ (right_mem_Icc.mpr ht.le) ht
  simpa only [Function.comp_apply, Flow.map_zero_apply] using h
