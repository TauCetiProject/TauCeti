/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Embedded images meet transverse affine subspaces in isolated points

Let `f : M → E'` be a topological embedding of a real or complex manifold into a
finite-dimensional normed space, and let `S ⊆ E'` be a linear subspace meeting the image of the
derivative of `f` at `x` only in `0`, and only through `0`: `df_x(v) ∈ S` forces `v = 0`. Then,
near `f(x)`, the image of `f` meets the affine subspace `f(x) + S` only at `f(x)`
(`Topology.IsEmbedding.eventually_eq_of_sub_mem`).

Composed with a linear map `r` with kernel `S`, the map `r ∘ f` has injective derivative at `x`,
so `x` is isolated in its fibre (`TauCeti.eventually_ne_of_mfderiv_injective`); as `f` is an
embedding, the points of its image near `f(x)` are images of points near `x`. If `f` is not
differentiable at `x`, its derivative there is `0` by convention, and the hypothesis on `S` forces
the model space, hence `M` near `x`, to be a point. The manifold may have boundary or corners.

The embedding hypothesis cannot be dropped: an injectively immersed open curve in the plane shaped
like the digit `6`, whose end runs into a point of its loop along the normal line there, meets that
normal line at points arbitrarily close to the point. Nor can the finite dimension of `E'`: a
smooth embedded curve `t ↦ t e₀ + ∑ₖ bₖ(t) eₖ` in `ℓ²`, with bumps `bₖ` supported near points
`tₖ → 0`, meets the non-closed span `S` of the vectors `f(tₖ) - f(0)` at every `f(tₖ)`, although
`S` does not contain the velocity `e₀`.

## Main results

* `Topology.IsEmbedding.eventually_eq_of_sub_mem`: an embedded image meets a transverse affine
  subspace through one of its points only at that point, near it.
-/

public section

open Set Function Filter Topology
open scoped Manifold

namespace Topology.IsEmbedding

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] {E E' H M : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [FiniteDimensional 𝕜 E'] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {f : M → E'} {x : M}

/-- **An embedded image meets a transverse affine subspace in an isolated point.** Let `f` be a
topological embedding of a real or complex manifold into a finite-dimensional normed space, and let
`S` be a subspace such that `df_x(v) ∈ S` only for `v = 0`. Then the points `y` of the image of
`f` near `f x` with `y - f x ∈ S` are just `f x`. -/
theorem eventually_eq_of_sub_mem (hf : IsEmbedding f) {S : Submodule 𝕜 E'}
    (hS : ∀ v, mvfderiv I f x v ∈ S → v = 0) :
    ∀ᶠ y in 𝓝 (f x), y ∈ range f → y - f x ∈ S → y = f x := by
  let := IsRCLikeNormedField.rclike 𝕜
  -- A continuous linear map `r` with kernel `S`: the projection along `S` onto a complement.
  obtain ⟨T, hT⟩ := S.exists_isCompl
  let r : E' →L[𝕜] E' := LinearMap.toContinuousLinearMap (T.projection S hT.symm)
  have hr (y : E') : r y = 0 ↔ y ∈ S := by
    simp [r, Submodule.projection_apply_eq_zero_iff]
  -- Near `x`, only `x` itself has image in `f x + S`.
  have hloc : ∀ᶠ a in 𝓝 x, f a - f x ∈ S → a = x := by
    by_cases hfx : MDifferentiableAt I 𝓘(𝕜, E') f x
    · -- The composite `r ∘ f` has injective derivative `r ∘ df_x`, so `x` is isolated in its
      -- fibre.
      have hderiv (v : TangentSpace I x) : mvfderiv I (r ∘ f) x v = r (mvfderiv I f x v) := by
        rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt r.differentiableAt hfx, r.fderiv]
      have hinj : Injective (mfderiv I 𝓘(𝕜, E') (r ∘ f) x) := fun v w hvw ↦ by
        have h : mvfderiv I (r ∘ f) x v = mvfderiv I (r ∘ f) x w := by
          rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
            mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hvw]
        rw [hderiv, hderiv, ← sub_eq_zero, ← map_sub, ← map_sub, hr] at h
        exact sub_eq_zero.1 (hS _ h)
      have : FiniteDimensional 𝕜 E :=
        FiniteDimensional.of_injective (mfderiv I 𝓘(𝕜, E') (r ∘ f) x).toLinearMap hinj
      filter_upwards [eventually_nhdsWithin_iff.1
        (TauCeti.eventually_ne_of_mfderiv_injective hinj)] with a ha haS
      by_contra hne
      exact ha hne (by rw [comp_apply, comp_apply, ← sub_eq_zero, ← map_sub, hr]; exact haS)
    · -- Otherwise `df_x = 0`, so the model space, hence `M` near `x`, is a point.
      have h0 (v : TangentSpace I x) : v = 0 := hS v <| by
        simp [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          mfderiv_zero_of_not_mdifferentiableAt hfx]
      have : Subsingleton E := ⟨fun v w ↦ (h0 v).trans (h0 w).symm⟩
      have : Subsingleton H := I.injective.subsingleton
      filter_upwards [chart_source_mem_nhds H x] with a ha _
      exact (chartAt H x).injOn ha (mem_chart_source H x) (Subsingleton.elim _ _)
  -- As `f` is an embedding, the neighbourhoods of `f x` in its image are images of neighbourhoods
  -- of `x`.
  rw [← eventually_nhdsWithin_iff, ← hf.isInducing.map_nhds_eq, eventually_map]
  exact hloc.mono fun a ha h ↦ by rw [ha h]

end Topology.IsEmbedding
