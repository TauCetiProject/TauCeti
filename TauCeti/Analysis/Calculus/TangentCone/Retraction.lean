/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Derivatives of a retraction onto a set

Let `r : E → E` be a retraction onto a set `s`: it fixes every point of `s` and maps a
neighbourhood of a point `x ∈ s` into `s`. This file computes the first and second derivatives
of `r` at `x` in terms of the tangent cone of `s` at `x`.

* The derivative `Dr(x)` is a projection (`TauCeti.isIdempotentElem_fderiv`) whose range is the
  tangent cone of `s` at `x` (`TauCeti.tangentConeAt_eq_range_fderiv`); in particular that tangent
  cone is a linear subspace.
* The second derivative maps pairs of tangent vectors into the kernel of `Dr(x)`
  (`TauCeti.fderiv_apply_fderiv_fderiv_eq_zero`). If `φ` is a map into `s`, then
  `D²r(φ b)(Dφ v, Dφ w) = D²φ(v, w) - Dr(φ b)(D²φ(v, w))`
  (`TauCeti.fderiv_fderiv_apply_fderiv_apply_eq_sub`): the second derivative of `r` on the
  velocities of `φ` is the part of the acceleration of `φ` that `Dr` discards.

In a real inner product space, suppose moreover that `Dr(x)` is self-adjoint, as it is for the
nearest-point retraction onto a compact submanifold. Then `Dr(x)` is the orthogonal projection onto
the tangent space (`TauCeti.fderiv_eq_starProjection_of_isSelfAdjoint`), its kernel consists of the
normal vectors (`TauCeti.fderiv_apply_eq_zero_iff_forall_inner_eq_zero`), and on tangent vectors
the second derivative of `r` is the second fundamental form of `s`: for a parametrisation `φ` of
`s` near `φ b`, `D²r(φ b)(Dφ v, Dφ w)` is the normal part of `D²φ(v, w)`
(`TauCeti.fderiv_fderiv_apply_fderiv_apply_eq_secondFundamentalForm`).

This is how a smooth retraction turns an equation for maps into a submanifold `N ⊆ ℝᵐ` that
involves the second fundamental form of `N` into an equation on all of `ℝᵐ`, as for wave maps and
harmonic maps.

## References

* J. Shatah, M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes 2 (1998), p. 4.
* D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. 41 (2004), 185–204, p. 187.
-/

public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace TauCeti

section General

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A map that sends a neighbourhood of `x` into `s` has derivative at `x` with values in the
tangent cone of `s` at `r x`. -/
theorem fderiv_apply_mem_tangentConeAt_of_eventually_mem {s : Set F} {r : E → F} {x : E}
    (hr : DifferentiableAt 𝕜 r x) (hrs : ∀ᶠ y in 𝓝 x, r y ∈ s) (v : E) :
    fderiv 𝕜 r x v ∈ tangentConeAt 𝕜 s (r x) := by
  have hv : v ∈ tangentConeAt 𝕜 {y | r y ∈ s} x := by
    rw [tangentConeAt_of_mem_nhds hrs]
    trivial
  exact tangentConeAt_mono (image_subset_iff.2 fun _ hy ↦ hy)
    (hr.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv)

variable {s : Set E} {r : E → E} {x : E}

/-- **The tangent cone of a retract.** If `r` fixes every point of `s`, maps a neighbourhood of
`x ∈ s` into `s` and is differentiable at `x`, then the tangent cone of `s` at `x` is the range of
`Dr(x)`. In particular it is a linear subspace. -/
theorem tangentConeAt_eq_range_fderiv (hr : DifferentiableAt 𝕜 r x) (hrs : EqOn r id s)
    (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) :
    tangentConeAt 𝕜 s x = (fderiv 𝕜 r x).range := by
  ext v
  refine ⟨fun hv ↦ ⟨v, fderiv_apply_eq_self_of_mem_tangentConeAt hr hrs hx hv⟩, ?_⟩
  rintro ⟨w, rfl⟩
  have hx' : r x = x := hrs hx
  simpa [hx'] using fderiv_apply_mem_tangentConeAt_of_eventually_mem hr hr' w

/-- **The derivative of a retraction is a projection.** If `r` fixes every point of `s`, maps a
neighbourhood of `x ∈ s` into `s` and is differentiable at `x`, then `Dr(x) ∘ Dr(x) = Dr(x)`. -/
theorem isIdempotentElem_fderiv (hr : DifferentiableAt 𝕜 r x) (hrs : EqOn r id s) (hx : x ∈ s)
    (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) : IsIdempotentElem (fderiv 𝕜 r x) :=
  ContinuousLinearMap.ext fun v ↦ fderiv_apply_eq_self_of_mem_tangentConeAt hr hrs hx <| by
    rw [tangentConeAt_eq_range_fderiv hr hrs hx hr']
    exact ⟨v, rfl⟩

/-- **The second derivative of a retraction on tangent vectors.** If `r` fixes every point of `s`,
maps a neighbourhood of `x ∈ s` into `s` and is `C²` at `x`, then for tangent vectors `v, w` of
`s` at `x`, the vector `D²r(x)(v, w)` lies in the kernel of `Dr(x)`. -/
theorem fderiv_apply_fderiv_fderiv_eq_zero (hr : ContDiffAt 𝕜 2 r x) (hrs : EqOn r id s)
    (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) {v w : E} (hv : v ∈ tangentConeAt 𝕜 s x)
    (hw : w ∈ tangentConeAt 𝕜 s x) :
    fderiv 𝕜 r x (fderiv 𝕜 (fderiv 𝕜 r) x v w) = 0 := by
  have hx' : r x = x := hrs hx
  have hd : DifferentiableAt 𝕜 r x := hr.differentiableAt (by norm_num)
  -- Differentiate `r ∘ r = r` twice at `x`.
  have hrr : r ∘ r =ᶠ[𝓝 x] r := hr'.mono fun _ hy ↦ hrs hy
  have h := fderiv_fderiv_comp_apply (by rwa [hx']) hr v w
  rw [hrr.fderiv.fderiv_eq, hx', fderiv_apply_eq_self_of_mem_tangentConeAt hd hrs hx hv,
    fderiv_apply_eq_self_of_mem_tangentConeAt hd hrs hx hw] at h
  simpa using h.symm

/-- **Second derivatives of a retraction along a map into the retract.** If `r` fixes every point
of `s` and is `C²` at `φ b`, and `φ` is `C²` at `b` and maps a neighbourhood of `b` into `s`, then
`D²r(φ b)(Dφ v, Dφ w) = D²φ(v, w) - Dr(φ b)(D²φ(v, w))`. -/
theorem fderiv_fderiv_apply_fderiv_apply_eq_sub {φ : F → E} {b : F} (hr : ContDiffAt 𝕜 2 r (φ b))
    (hrs : EqOn r id s) (hφ : ContDiffAt 𝕜 2 φ b) (hφs : ∀ᶠ y in 𝓝 b, φ y ∈ s) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 r) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) =
      fderiv 𝕜 (fderiv 𝕜 φ) b v w - fderiv 𝕜 r (φ b) (fderiv 𝕜 (fderiv 𝕜 φ) b v w) := by
  have hrφ : r ∘ φ =ᶠ[𝓝 b] φ := hφs.mono fun _ hy ↦ hrs hy
  have h := fderiv_fderiv_comp_apply hr hφ v w
  rw [hrφ.fderiv.fderiv_eq] at h
  exact eq_sub_of_add_eq h.symm

end General

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {s : Set E} {r : E → E} {x : E}

/-- **The derivative of a retraction with self-adjoint derivative is the orthogonal projection
onto the tangent space.** If `r` fixes every point of `s`, maps a neighbourhood of `x ∈ s` into
`s`, is differentiable at `x` with self-adjoint derivative, and the tangent cone of `s` at `x` is
the subspace `K`, then `Dr(x)` is the orthogonal projection onto `K`. -/
theorem fderiv_eq_starProjection_of_isSelfAdjoint (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (hK : (K : Set E) = tangentConeAt ℝ s x) (hr : DifferentiableAt ℝ r x) (hrs : EqOn r id s)
    (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) (hsa : IsSelfAdjoint (fderiv ℝ r x)) :
    fderiv ℝ r x = K.starProjection := by
  refine (ContinuousLinearMap.IsStarProjection.ext_iff
    ⟨isIdempotentElem_fderiv hr hrs hx hr', hsa⟩ isStarProjection_starProjection).2 ?_
  rw [Submodule.range_starProjection]
  exact SetLike.coe_injective ((tangentConeAt_eq_range_fderiv hr hrs hx hr').symm.trans hK.symm)

/-- **The kernel of the derivative of a retraction is the normal space.** If `r` fixes every point
of `s`, maps a neighbourhood of `x ∈ s` into `s`, and is differentiable at `x` with self-adjoint
derivative, then `Dr(x) v = 0` exactly when `v` is orthogonal to the tangent cone of `s` at `x`. -/
theorem fderiv_apply_eq_zero_iff_forall_inner_eq_zero (hr : DifferentiableAt ℝ r x)
    (hrs : EqOn r id s) (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s)
    (hsa : IsSelfAdjoint (fderiv ℝ r x)) {v : E} :
    fderiv ℝ r x v = 0 ↔ ∀ w ∈ tangentConeAt ℝ s x, ⟪v, w⟫ = 0 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa
  refine ⟨fun h w hw ↦ ?_, fun h ↦ ?_⟩
  · rw [← fderiv_apply_eq_self_of_mem_tangentConeAt hr hrs hx hw, ← ContinuousLinearMap.coe_coe,
      ← hsym, ContinuousLinearMap.coe_coe, h, inner_zero_left]
  · rw [← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.coe_coe, hsym,
      ContinuousLinearMap.coe_coe]
    refine h _ ?_
    rw [tangentConeAt_eq_range_fderiv hr hrs hx hr']
    exact ⟨_, rfl⟩

/-- **The second derivative of a retraction is the second fundamental form.** Let `r` fix every
point of `s`, map a neighbourhood of `φ b` into `s`, and be `C²` at `φ b` with self-adjoint
derivative there. Let `φ : V → E` be `C²` at `b`, map a neighbourhood of `b` into `s`, and have
derivative at `b` with range the tangent cone of `s` at `φ b`, as for a local parametrisation of a
submanifold. Then `D²r(φ b)(Dφ v, Dφ w)` is the second fundamental form `II(v, w)` of `φ`, the
normal part of `D²φ(v, w)`. -/
theorem fderiv_fderiv_apply_fderiv_apply_eq_secondFundamentalForm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {φ : V → E} {b : V}
    (hr : ContDiffAt ℝ 2 r (φ b)) (hrs : EqOn r id s) (hr' : ∀ᶠ y in 𝓝 (φ b), r y ∈ s)
    (hsa : IsSelfAdjoint (fderiv ℝ r (φ b))) (hφ : ContDiffAt ℝ 2 φ b)
    (hφs : ∀ᶠ y in 𝓝 b, φ y ∈ s)
    (hrange : ((fderiv ℝ φ b).range : Set E) = tangentConeAt ℝ s (φ b)) (v w : V) :
    fderiv ℝ (fderiv ℝ r) (φ b) (fderiv ℝ φ b v) (fderiv ℝ φ b w) =
      secondFundamentalForm ℝ φ b v w := by
  rw [fderiv_fderiv_apply_fderiv_apply_eq_sub hr hrs hφ hφs, secondFundamentalForm_apply,
    Submodule.starProjection_orthogonal_val,
    fderiv_eq_starProjection_of_isSelfAdjoint _ hrange (hr.differentiableAt (by norm_num)) hrs
      hφs.self_of_nhds hr' hsa]

end InnerProductSpace

end TauCeti
