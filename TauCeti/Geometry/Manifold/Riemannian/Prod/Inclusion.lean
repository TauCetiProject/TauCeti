/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The factor inclusions of the tangent spaces of a Riemannian product

Let `M` and `N` be Riemannian manifolds and give `M × N` the product metric
(`TauCeti.Manifold.instRiemannianBundleProd`). At a point `p = (x, y)`, a tangent vector of one
factor is a tangent vector of the product, `v ↦ (v, 0)` and `w ↦ (0, w)`. This file records these
inclusions as linear isometries (`TauCeti.Manifold.tangentSpaceProdInl`,
`TauCeti.Manifold.tangentSpaceProdInr`), whose ranges are orthogonal
(`TauCeti.Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr`), and shows that vector fields
assembled from vector fields along the two factors are continuous on the total space of the tangent
bundle of `M × N` (`TauCeti.Manifold.continuous_mk_tangentSpaceProdEquiv_symm`).

On a product `(ℝ / ℤ)_s × Y` with a three-manifold `Y`, the first inclusion carries the unit
vector field `∂ₛ` of the circle and the second identifies the tangent spaces of `Y` with the
orthogonal complement of `∂ₛ`. This is the splitting `T X = ℝ ∂ₛ ⊕ pr₂^* T Y` along which the
canonical `Spinᶜ` structure of an almost complex structure on `X` is compared with a structure
pulled back from `Y` (`TauCeti.Geometry.Manifold.VectorBundle.SpinC.Product`).

## Main definitions

* `TauCeti.Manifold.tangentSpaceProdInl`, `TauCeti.Manifold.tangentSpaceProdInr`: the inclusions
  of the tangent spaces of the factors into the tangent space of the product, as linear isometries.

## Main results

* `TauCeti.Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr`: the two inclusions have
  orthogonal ranges.
* `TauCeti.Manifold.continuous_mk_tangentSpaceProdEquiv_symm`: a pair of continuous vector fields
  along the two factors gives a continuous vector field along `M × N`.
-/

public section

noncomputable section

open Bundle Manifold
open scoped Manifold TauCeti

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- **Vector fields along the two factors give a vector field along the product.** If
`z ↦ (x z, a z)` and `z ↦ (y z, b z)` are continuous maps into the tangent bundles of `M` and `N`,
then `z ↦ ((x z, y z), (a z, b z))` is continuous into the tangent bundle of `M × N`. -/
theorem continuous_mk_tangentSpaceProdEquiv_symm [IsManifold I 1 M] [IsManifold J 1 N]
    {Z : Type*} [TopologicalSpace Z] {f : Z → M × N} {a : ∀ z, TangentSpace I (f z).1}
    {b : ∀ z, TangentSpace J (f z).2}
    (ha : Continuous fun z ↦ (⟨(f z).1, a z⟩ : TangentBundle I M))
    (hb : Continuous fun z ↦ (⟨(f z).2, b z⟩ : TangentBundle J N)) :
    Continuous fun z ↦ (⟨f z, (tangentSpaceProdEquiv (f z)).symm (a z, b z)⟩ :
      TangentBundle (I.prod J) (M × N)) := by
  simp_rw [mk_tangentSpaceProdEquiv_symm]
  exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp (ha.prodMk hb)

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The inclusion `v ↦ (v, 0)` of the tangent space of the first factor into the tangent space of
the product `M × N`, a linear isometry for the product metric. -/
def tangentSpaceProdInl (p : M × N) : TangentSpace I p.1 →ₗᵢ[ℝ] TangentSpace (I.prod J) p where
  toLinearMap := (tangentSpaceProdEquiv p).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  norm_map' := norm_tangentSpaceProdEquiv_symm_mk_zero p

/-- The inclusion `w ↦ (0, w)` of the tangent space of the second factor into the tangent space of
the product `M × N`, a linear isometry for the product metric. -/
def tangentSpaceProdInr (p : M × N) : TangentSpace J p.2 →ₗᵢ[ℝ] TangentSpace (I.prod J) p where
  toLinearMap := (tangentSpaceProdEquiv p).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  norm_map' := norm_tangentSpaceProdEquiv_symm_zero_mk p

@[simp]
theorem tangentSpaceProdInl_apply (p : M × N) (v : TangentSpace I p.1) :
    tangentSpaceProdInl (J := J) p v = (tangentSpaceProdEquiv p).symm (v, 0) :=
  (rfl)

@[simp]
theorem tangentSpaceProdInr_apply (p : M × N) (w : TangentSpace J p.2) :
    tangentSpaceProdInr (I := I) p w = (tangentSpaceProdEquiv p).symm (0, w) :=
  (rfl)

/-- **The tangent spaces of the two factors are orthogonal** in the product metric. -/
theorem inner_tangentSpaceProdInl_tangentSpaceProdInr (p : M × N) (v : TangentSpace I p.1)
    (w : TangentSpace J p.2) :
    inner ℝ (tangentSpaceProdInl p v) (tangentSpaceProdInr p w) = 0 := by
  rw [inner_tangentSpace_prod]
  simp only [tangentSpaceProdInl_apply, tangentSpaceProdInr_apply,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, inner_zero_right, add_zero]

/-- **The tangent spaces of the two factors are orthogonal** in the product metric, in the other
order. -/
theorem inner_tangentSpaceProdInr_tangentSpaceProdInl (p : M × N) (w : TangentSpace J p.2)
    (v : TangentSpace I p.1) :
    inner ℝ (tangentSpaceProdInr p w) (tangentSpaceProdInl p v) = 0 := by
  rw [inner_tangentSpace_prod]
  simp only [tangentSpaceProdInl_apply, tangentSpaceProdInr_apply,
    ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, inner_zero_right, add_zero]

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **A vector field along the first factor is a vector field along the product.** If
`x ↦ (x, τ x)` is continuous into the tangent bundle of `M`, then `p ↦ (p, (τ p.1, 0))` is
continuous into the tangent bundle of `M × N`. -/
theorem continuous_mk_tangentSpaceProdInl {τ : ∀ x, TangentSpace I x}
    (hτ : Continuous fun x ↦ (⟨x, τ x⟩ : TangentBundle I M)) :
    Continuous fun p : M × N ↦
      (⟨p, tangentSpaceProdInl p (τ p.1)⟩ : TangentBundle (I.prod J) (M × N)) :=
  continuous_mk_tangentSpaceProdEquiv_symm (f := id) (hτ.comp continuous_fst)
    ((Trivialization.continuous_zeroSection ℝ (E := TangentSpace J)).comp continuous_snd)

/-- **The tangent bundle of the second factor, pulled back to `M × N`, includes continuously into
the tangent bundle of `M × N`**: `(p, w) ↦ (p, (0, w))` is continuous on the total space of
`pr₂^* T N`. -/
theorem continuous_mk_tangentSpaceProdInr :
    Continuous fun v : TotalSpace F (⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace J)) ↦
      (⟨v.proj, tangentSpaceProdInr v.proj v.snd⟩ : TangentBundle (I.prod J) (M × N)) :=
  continuous_mk_tangentSpaceProdEquiv_symm (f := TotalSpace.proj)
    ((Trivialization.continuous_zeroSection ℝ (E := TangentSpace I)).comp
      (continuous_fst.comp (Pullback.continuous_proj F _ _)))
    (Pullback.continuous_lift F (TangentSpace J) (ContinuousMap.snd : C(M × N, N)))

end TauCeti.Manifold
