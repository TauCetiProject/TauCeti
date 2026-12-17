/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Continuous

/-!
# Vector fields along the factors of a Riemannian product

Let `M` and `N` be Riemannian manifolds and give `M × N` the product metric
(`TauCeti.Manifold.instRiemannianBundleProd`). The inclusions `v ↦ (v, 0)` and `w ↦ (0, w)` of the
tangent spaces of the factors are linear isometries with orthogonal ranges
(`TauCeti.Manifold.tangentSpaceProdInl`, `TauCeti.Manifold.tangentSpaceProdInr`,
`TauCeti.Manifold.inner_tangentSpaceProdInl_tangentSpaceProdInr`). This file adds the orthogonality
in the other order, shows that a unit vector field `τ` on `M` gives the unit vector field `(τ, 0)`
on `M × N`, and that both inclusions are continuous on total spaces
(`TauCeti.Manifold.continuous_mk_tangentSpaceProdInl`,
`TauCeti.Manifold.continuous_mk_tangentSpaceProdInr`), the second on the total space of
`pr₂^* T N`.

On a product `(ℝ / ℤ)_s × Y` with a three-manifold `Y`, the first inclusion carries the unit
vector field `∂ₛ` of the circle and the second identifies the tangent spaces of `Y` with the
orthogonal complement of `∂ₛ`. This is the splitting `T X = ℝ ∂ₛ ⊕ pr₂^* T Y` along which the
canonical `Spinᶜ` structure of an almost complex structure on `X` is compared with a structure
pulled back from `Y`.

## Main results

* `TauCeti.Manifold.inner_tangentSpaceProdInr_tangentSpaceProdInl`: the two inclusions have
  orthogonal ranges, in the order `(0, w)`, `(v, 0)`.
* `TauCeti.Manifold.norm_tangentSpaceProdInl_eq_one`: `(τ, 0)` is a unit field when `τ` is.
* `TauCeti.Manifold.continuous_mk_tangentSpaceProdInl`,
  `TauCeti.Manifold.continuous_mk_tangentSpaceProdInr`: the two inclusions are continuous on total
  spaces, the second on the total space of `pr₂^* T N`.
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

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- **The tangent spaces of the two factors are orthogonal** in the product metric, in the other
order. -/
theorem inner_tangentSpaceProdInr_tangentSpaceProdInl (p : M × N) (w : TangentSpace J p.2)
    (v : TangentSpace I p.1) :
    inner ℝ (tangentSpaceProdInr p w) (tangentSpaceProdInl p v) = 0 := by
  rw [real_inner_comm]
  exact inner_tangentSpaceProdInl_tangentSpaceProdInr p v w

/-- A unit vector field `τ` along the first factor gives the unit vector field `(τ, 0)` along the
product. -/
theorem norm_tangentSpaceProdInl_eq_one {τ : ∀ x, TangentSpace I x} (hτ₁ : ∀ x, ‖τ x‖ = 1)
    (p : M × N) : ‖tangentSpaceProdInl (J := J) p (τ p.1)‖ = 1 :=
  ((tangentSpaceProdInl p).norm_map (τ p.1)).trans (hτ₁ p.1)

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- **A vector field along the first factor is a vector field along the product.** If
`x ↦ (x, τ x)` is continuous into the tangent bundle of `M`, then `p ↦ (p, (τ p.1, 0))` is
continuous into the tangent bundle of `M × N`. -/
theorem continuous_mk_tangentSpaceProdInl {τ : ∀ x, TangentSpace I x}
    (hτ : Continuous fun x ↦ (⟨x, τ x⟩ : TangentBundle I M)) :
    Continuous fun p : M × N ↦
      (⟨p, tangentSpaceProdInl p (τ p.1)⟩ : TangentBundle (I.prod J) (M × N)) := by
  simp only [tangentSpaceProdInl_apply]
  exact continuous_mk_tangentSpaceProdEquiv_symm (f := id) (hτ.comp continuous_fst)
    ((Trivialization.continuous_zeroSection ℝ (E := TangentSpace J)).comp continuous_snd)

/-- **The tangent bundle of the second factor, pulled back to `M × N`, includes continuously into
the tangent bundle of `M × N`**: `(p, w) ↦ (p, (0, w))` is continuous on the total space of
`pr₂^* T N`. -/
theorem continuous_mk_tangentSpaceProdInr :
    Continuous fun v : TotalSpace F (⇑(ContinuousMap.snd : C(M × N, N)) *ᵖ (TangentSpace J)) ↦
      (⟨v.proj, tangentSpaceProdInr v.proj v.snd⟩ : TangentBundle (I.prod J) (M × N)) :=
  -- `tangentSpaceProdInr` is not unfolded here, so rewrite it with `tangentSpaceProdInr_apply`
  -- pointwise: the fibre of `pr₂^* T N` at `v.proj` is `T N` at `v.proj.2` only after unfolding
  -- the pullback, so `simp` cannot rewrite it under the binder.
  (continuous_mk_tangentSpaceProdEquiv_symm (f := TotalSpace.proj)
    ((Trivialization.continuous_zeroSection ℝ (E := TangentSpace I)).comp
      (continuous_fst.comp (Pullback.continuous_proj F _ _)))
    (Pullback.continuous_lift F (TangentSpace J) (ContinuousMap.snd : C(M × N, N)))).congr
    fun v ↦ congrArg (TotalSpace.mk v.proj) (tangentSpaceProdInr_apply (I := I) v.proj v.snd).symm

end TauCeti.Manifold
