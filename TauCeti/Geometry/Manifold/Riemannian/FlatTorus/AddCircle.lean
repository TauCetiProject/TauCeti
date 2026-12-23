/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Riemannian.DotProduct
import TauCeti.Topology.Instances.AddCircle.Torus

/-!
# The flat metric of the torus `∀ i, AddCircle (p i)`

The dot-product metric `TauCeti.dotProductMetric` of `ι → ℝ` is invariant under translations, so it
descends along the covering map `(ι → ℝ) → ∀ i, AddCircle (p i)`, `t ↦ ([t i])ᵢ`, to the flat
metric of the torus with its product structure (`AddCircle.flatMetric`). The covering map has
derivative the identity of `ι → ℝ` in the product charts (`AddCircle.mfderiv_coe_pi`), so the flat
metric is again the dot product of the tangent vectors in these charts
(`AddCircle.flatMetric_inner`). The torus carries this metric by instance, and it is smooth, hence
continuous.

## Main definitions

* `AddCircle.flatMetric p`: the flat metric of the torus `∀ i, AddCircle (p i)`.

## Main results

* `AddCircle.flatMetric_inner`, `AddCircle.inner_tangentSpace`: the flat metric, and the metric
  that the torus carries by instance, are the dot product in the product charts.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapter 2 (Riemannian coverings and flat quotients of Euclidean space).
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace AddCircle

variable {ι : Type*} [Fintype ι] (p : ι → ℝ) [∀ i, Fact (0 < p i)]

/-- The dot-product metric is compatible with the covering map `(ι → ℝ) → ∀ i, AddCircle (p i)`:
the differential of the covering map is the identity at every point. -/
private theorem dotProductMetric_inner_eq_of_coe_pi_eq (x x' : ι → ℝ)
    (v w : TangentSpace 𝓘(ℝ, ι → ℝ) x) (v' w' : TangentSpace 𝓘(ℝ, ι → ℝ) x')
    (_ : (fun i ↦ (x i : AddCircle (p i))) = fun i ↦ (x' i : AddCircle (p i)))
    (hv : mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) x v =
      mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) x' v')
    (hw : mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) x w =
      mfderiv 𝓘(ℝ, ι → ℝ) (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (fun t : ι → ℝ ↦ fun i ↦ (t i : AddCircle (p i))) x' w') :
    (TauCeti.dotProductMetric ι).inner x v w = (TauCeti.dotProductMetric ι).inner x' v' w' := by
  simp only [mfderiv_coe_pi] at hv hw
  rw [TauCeti.dotProductMetric_inner, TauCeti.dotProductMetric_inner]
  -- `hv` and `hw` state `v = v'` and `w = w'`, through the identity map of `ι → ℝ`
  exact congrArg₂ (fun a b : ι → ℝ ↦ dotProduct a b) hv hw

/-- The **flat metric** of the torus `∀ i, AddCircle (p i)`: the dot-product metric of `ι → ℝ`,
descended along the covering map `t ↦ ([t i])ᵢ`. In the product charts of the torus it is the dot
product of the tangent vectors (`AddCircle.flatMetric_inner`). -/
def flatMetric :
    ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ (ι → ℝ)
      (fun x : ∀ i, AddCircle (p i) ↦ TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :=
  (TauCeti.dotProductMetric ι).descend (isLocalDiffeomorph_coe_pi p (∞ + 1)) (surjective_coe_pi p)
    (dotProductMetric_inner_eq_of_coe_pi_eq p)

/-- The flat metric of the torus is the dot product of the tangent vectors, read in `ι → ℝ` in the
product charts of the torus. -/
@[simp]
theorem flatMetric_inner (x : ∀ i, AddCircle (p i))
    (v w : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :
    (flatMetric p).inner x v w = dotProduct (v : ι → ℝ) w := by
  obtain ⟨t, rfl⟩ := surjective_coe_pi p x
  have h := (TauCeti.dotProductMetric ι).descend_inner_mfderiv
    (isLocalDiffeomorph_coe_pi p (∞ + 1)) (surjective_coe_pi p)
    (dotProductMetric_inner_eq_of_coe_pi_eq p) t v w
  rw [mfderiv_coe_pi] at h
  exact h.trans (TauCeti.dotProductMetric_inner ι t v w)

variable {p}

/-- The torus `∀ i, AddCircle (p i)` carries its flat metric `AddCircle.flatMetric`. -/
instance instRiemannianBundleFlatMetric :
    RiemannianBundle
      (fun x : ∀ i, AddCircle (p i) ↦ TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :=
  ⟨(flatMetric p).toRiemannianMetric⟩

/-- The flat metric of the torus is smooth. -/
instance instIsContMDiffRiemannianBundleFlatMetric :
    IsContMDiffRiemannianBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ (ι → ℝ)
      (fun x : ∀ i, AddCircle (p i) ↦ TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :=
  Bundle.instIsContMDiffRiemannianBundle (flatMetric p)

/-- The flat metric of the torus is continuous. -/
instance instIsContinuousRiemannianBundleFlatMetric :
    IsContinuousRiemannianBundle (ι → ℝ)
      (fun x : ∀ i, AddCircle (p i) ↦ TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :=
  Bundle.instIsContinuousRiemannianBundle (flatMetric p).toContinuousRiemannianMetric

/-- In the flat metric that the torus `∀ i, AddCircle (p i)` carries by instance, the inner product
of two tangent vectors is their dot product, read in `ι → ℝ` in the product charts. -/
@[simp]
theorem inner_tangentSpace (x : ∀ i, AddCircle (p i))
    (v w : TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) x) :
    inner ℝ v w = dotProduct (v : ι → ℝ) w :=
  flatMetric_inner p x v w

end AddCircle
