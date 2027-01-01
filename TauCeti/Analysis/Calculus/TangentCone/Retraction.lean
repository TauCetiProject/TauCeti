/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SecondFundamentalForm
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Derivatives of a retraction onto a set

Let `r : E → E` be a retraction onto a set `s`: it fixes every point of `s` and maps a
neighbourhood of a point `x ∈ s` into `s`. This file computes the first and second derivatives
of `r` at `x` in terms of the tangent cone of `s` at `x`.

* If `r` is differentiable at `x`, then the derivative `Dr(x)` is a projection
  (`DifferentiableAt.isIdempotentElem_fderiv`) whose range is the tangent cone of `s` at `x`
  (`DifferentiableAt.tangentConeAt_eq_range_fderiv`); in particular that tangent cone is a linear
  subspace.
* If `r` is `C²` at `x`, then the second derivative maps pairs of tangent vectors into the kernel
  of `Dr(x)` (`ContDiffAt.fderiv_apply_fderiv_fderiv_eq_zero`). If `φ` is a map into `s` that is
  `C²` at `b`, and `r` is `C²` at `φ b`, then
  `D²r(φ b)(Dφ v, Dφ w) = D²φ(v, w) - Dr(φ b)(D²φ(v, w))`
  (`ContDiffAt.fderiv_fderiv_apply_fderiv_apply_eq_sub`): the second derivative of `r` on the
  velocities of `φ` is the part of the acceleration of `φ` that `Dr` discards.

In a real or complex inner product space, suppose moreover that `r` is differentiable at `x` and
that `Dr(x)` is symmetric, as it is for the nearest-point retraction onto a compact submanifold.
Then `Dr(x)` is the orthogonal projection onto the tangent space
(`Submodule.fderiv_eq_starProjection_of_isSymmetric`) and its kernel consists of the normal vectors
(`DifferentiableAt.fderiv_apply_eq_zero_iff_forall_inner_eq_zero`). If `r` is also `C²` at `x`, then
on tangent vectors the second derivative of `r` is the second fundamental form of `s`: for a `C²`
parametrisation `φ` of `s` near `φ b`, `D²r(φ b)(Dφ v, Dφ w)` is the normal part of `D²φ(v, w)`
(`ContDiffAt.fderiv_fderiv_apply_fderiv_apply_eq_secondFundamentalForm`).

This is how a smooth retraction turns an equation for maps into a submanifold `N ⊆ ℝᵐ` that
involves the second fundamental form of `N` into an equation on all of `ℝᵐ`, as for wave maps and
harmonic maps.

## References

* J. Shatah, M. Struwe, *Geometric Wave Equations*, Courant Lecture Notes 2 (1998), p. 4.
* D. Tataru, *The wave maps equation*, Bull. Amer. Math. Soc. 41 (2004), 185–204, p. 187.
-/

public section

open Filter Set TauCeti
open scoped InnerProductSpace Topology

section General

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {r : E → E} {x : E}

/-- **The tangent cone of a retract.** If `r` fixes every point of `s`, maps a neighbourhood of
`x ∈ s` into `s` and is differentiable at `x`, then the tangent cone of `s` at `x` is the range of
`Dr(x)`. In particular it is a linear subspace. -/
theorem DifferentiableAt.tangentConeAt_eq_range_fderiv (hr : DifferentiableAt 𝕜 r x)
    (hrs : EqOn r id s) (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) :
    tangentConeAt 𝕜 s x = (fderiv 𝕜 r x).range := by
  ext v
  refine ⟨fun hv ↦ ⟨v, fderiv_apply_eq_self_of_mem_tangentConeAt hr hrs hx hv⟩, ?_⟩
  rintro ⟨w, rfl⟩
  have hx' : r x = x := hrs hx
  simpa [hx'] using hr.fderiv_apply_mem_tangentConeAt_of_eventually_mem hr' w

/-- **The derivative of a retraction is a projection.** If `r` fixes every point of `s`, maps a
neighbourhood of `x ∈ s` into `s` and is differentiable at `x`, then `Dr(x) ∘ Dr(x) = Dr(x)`. -/
theorem DifferentiableAt.isIdempotentElem_fderiv (hr : DifferentiableAt 𝕜 r x)
    (hrs : EqOn r id s) (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) :
    IsIdempotentElem (fderiv 𝕜 r x) :=
  ContinuousLinearMap.ext fun v ↦ fderiv_apply_eq_self_of_mem_tangentConeAt hr hrs hx <| by
    rw [hr.tangentConeAt_eq_range_fderiv hrs hx hr']
    exact ⟨v, rfl⟩

/-- **Second derivatives of a retraction along a map into the retract.** If `r` fixes every point
of `s` and is `C²` at `φ b`, and `φ` is `C²` at `b` and maps a neighbourhood of `b` into `s`, then
`D²r(φ b)(Dφ v, Dφ w) = D²φ(v, w) - Dr(φ b)(D²φ(v, w))`. -/
theorem ContDiffAt.fderiv_fderiv_apply_fderiv_apply_eq_sub {φ : F → E} {b : F}
    (hr : ContDiffAt 𝕜 2 r (φ b)) (hrs : EqOn r id s) (hφ : ContDiffAt 𝕜 2 φ b)
    (hφs : ∀ᶠ y in 𝓝 b, φ y ∈ s) (v w : F) :
    fderiv 𝕜 (fderiv 𝕜 r) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) =
      fderiv 𝕜 (fderiv 𝕜 φ) b v w - fderiv 𝕜 r (φ b) (fderiv 𝕜 (fderiv 𝕜 φ) b v w) := by
  have hrφ : r ∘ φ =ᶠ[𝓝 b] φ := hφs.mono fun _ hy ↦ hrs hy
  have h := fderiv_fderiv_comp_apply hr hφ v w
  rw [hrφ.fderiv.fderiv_eq] at h
  exact eq_sub_of_add_eq h.symm

/-- **The second derivative of a retraction on tangent vectors.** If `r` fixes every point of `s`,
maps a neighbourhood of `x ∈ s` into `s` and is `C²` at `x`, then for tangent vectors `v, w` of
`s` at `x`, the vector `D²r(x)(v, w)` lies in the kernel of `Dr(x)`. -/
theorem ContDiffAt.fderiv_apply_fderiv_fderiv_eq_zero (hr : ContDiffAt 𝕜 2 r x)
    (hrs : EqOn r id s) (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s) {v w : E}
    (hv : v ∈ tangentConeAt 𝕜 s x) (hw : w ∈ tangentConeAt 𝕜 s x) :
    fderiv 𝕜 r x (fderiv 𝕜 (fderiv 𝕜 r) x v w) = 0 := by
  have hx' : r x = x := hrs hx
  have hd : DifferentiableAt 𝕜 r x := hr.differentiableAt (by norm_num)
  -- `r` is itself a map into `s` near `x`, with `Dr(x) v = v` and `Dr(x) w = w`.
  have h := ContDiffAt.fderiv_fderiv_apply_fderiv_apply_eq_sub (φ := r) (by rwa [hx']) hrs hr hr'
    v w
  rw [hx', fderiv_apply_eq_self_of_mem_tangentConeAt hd hrs hx hv,
    fderiv_apply_eq_self_of_mem_tangentConeAt hd hrs hx hw] at h
  exact sub_eq_self.1 h.symm

end General

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {s : Set E} {r : E → E} {x : E}

/-- **The derivative of a retraction with symmetric derivative is the orthogonal projection onto
the tangent space.** If `r` fixes every point of `s`, maps a neighbourhood of `x ∈ s` into `s`, is
differentiable at `x` with symmetric derivative, and the tangent cone of `s` at `x` is the subspace
`K`, then `Dr(x)` is the orthogonal projection onto `K`. -/
theorem Submodule.fderiv_eq_starProjection_of_isSymmetric (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (hK : (K : Set E) = tangentConeAt 𝕜 s x)
    (hr : DifferentiableAt 𝕜 r x) (hrs : EqOn r id s) (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s)
    (hsymm : (fderiv 𝕜 r x).IsSymmetric) : fderiv 𝕜 r x = K.starProjection := by
  refine ContinuousLinearMap.coe_injective <| LinearMap.IsSymmetricProjection.ext
    ⟨ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2
      (hr.isIdempotentElem_fderiv hrs hx hr'), hsymm⟩
    K.isSymmetricProjection_starProjection ?_
  rw [Submodule.range_starProjection]
  exact SetLike.coe_injective ((hr.tangentConeAt_eq_range_fderiv hrs hx hr').symm.trans hK.symm)

/-- **The kernel of the derivative of a retraction is the normal space.** If `r` fixes every point
of `s`, maps a neighbourhood of `x ∈ s` into `s`, and is differentiable at `x` with symmetric
derivative, then `Dr(x) v = 0` exactly when `v` is orthogonal to the tangent cone of `s` at `x`. -/
theorem DifferentiableAt.fderiv_apply_eq_zero_iff_forall_inner_eq_zero
    (hr : DifferentiableAt 𝕜 r x) (hrs : EqOn r id s) (hx : x ∈ s) (hr' : ∀ᶠ y in 𝓝 x, r y ∈ s)
    (hsymm : (fderiv 𝕜 r x).IsSymmetric) {v : E} :
    fderiv 𝕜 r x v = 0 ↔ ∀ w ∈ tangentConeAt 𝕜 s x, ⟪v, w⟫_𝕜 = 0 := by
  simp only [hr.tangentConeAt_eq_range_fderiv hrs hx hr', SetLike.mem_coe]
  rw [← Submodule.mem_orthogonal', hsymm.orthogonal_range, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- **The second derivative of a retraction is the second fundamental form.** Let `r` fix every
point of `s`, map a neighbourhood of `φ b` into `s`, and be `C²` at `φ b` with symmetric
derivative there. Let `φ : V → E` be `C²` at `b`, map a neighbourhood of `b` into `s`, and have
derivative at `b` with range the tangent cone of `s` at `φ b`, as for a local parametrisation of a
submanifold. Then `D²r(φ b)(Dφ v, Dφ w)` is the second fundamental form `II(v, w)` of `φ`, the
normal part of `D²φ(v, w)`. -/
theorem ContDiffAt.fderiv_fderiv_apply_fderiv_apply_eq_secondFundamentalForm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] {φ : V → E} {b : V}
    (hr : ContDiffAt 𝕜 2 r (φ b)) (hrs : EqOn r id s) (hr' : ∀ᶠ y in 𝓝 (φ b), r y ∈ s)
    (hsymm : (fderiv 𝕜 r (φ b)).IsSymmetric) (hφ : ContDiffAt 𝕜 2 φ b)
    (hφs : ∀ᶠ y in 𝓝 b, φ y ∈ s)
    (hrange : ((fderiv 𝕜 φ b).range : Set E) = tangentConeAt 𝕜 s (φ b)) (v w : V) :
    fderiv 𝕜 (fderiv 𝕜 r) (φ b) (fderiv 𝕜 φ b v) (fderiv 𝕜 φ b w) =
      secondFundamentalForm 𝕜 φ b v w := by
  rw [hr.fderiv_fderiv_apply_fderiv_apply_eq_sub hrs hφ hφs, secondFundamentalForm_apply,
    Submodule.starProjection_orthogonal_val,
    Submodule.fderiv_eq_starProjection_of_isSymmetric _ hrange (hr.differentiableAt (by norm_num))
      hrs hφs.self_of_nhds hr' hsymm]

end InnerProductSpace
