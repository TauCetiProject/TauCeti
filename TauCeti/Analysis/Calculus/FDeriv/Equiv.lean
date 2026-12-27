/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Sets.Opens

import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.Determinant
import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Topology.DiscreteSubset

/-!
# Derivatives under local and linear equivalences

Mathlib's `OpenPartialHomeomorph.hasFDerivAt_symm` computes the derivative of the inverse from an
invertible derivative of the map. Without assuming that invertibility, this file records that when
both the map and its inverse are differentiable at corresponding points, their derivatives compose
to the identity. It does so for open partial homeomorphisms, and for a map `Φ` differentiable on an
open set `U` and mapping it into an open set `V`, with an inverse `Ψ` differentiable on `V`
(`Φ ∘ Ψ = id` on `V` and `Ψ ∘ Φ = id` on `U`).

## Main results

* `OpenPartialHomeomorph.fderiv_symm_comp_fderiv`: the derivative of the inverse is a left inverse
  of the derivative.
* `OpenPartialHomeomorph.fderiv_comp_fderiv_symm`: the derivative of the inverse is a right
  inverse of the derivative.
* `OpenPartialHomeomorph.fderiv_symm_apply_fderiv_apply`,
  `OpenPartialHomeomorph.fderiv_apply_fderiv_symm_apply`: the same identities evaluated at a
  vector.
* `OpenPartialHomeomorph.fderiv_symm_comp_fderiv_of_mem_source`,
  `OpenPartialHomeomorph.fderiv_comp_fderiv_symm_of_mem_source` and their evaluated forms
  `OpenPartialHomeomorph.fderiv_symm_apply_fderiv_apply_of_mem_source`,
  `OpenPartialHomeomorph.fderiv_apply_fderiv_symm_apply_of_mem_source`: the identities at a point
  `p` of the source and its image `e p`.
* `OpenPartialHomeomorph.isInvertible_fderiv`, `OpenPartialHomeomorph.inverse_fderiv`: hence the
  derivative at such a point is invertible, with inverse the derivative of `e.symm` at `e p`.
* `OpenPartialHomeomorph.isInvertible_fderiv_of_contDiffOn`: for an open partial homeomorphism
  that is `C^n`, `n ≠ 0`, in both directions, the derivative is invertible on the source.
* `OpenPartialHomeomorph.det_fderiv_ne_zero`: for an open partial homeomorphism of a space to
  itself, the derivative at such a point has nonzero determinant.
* `OpenPartialHomeomorph.det_fderiv_mul_det_fderiv_symm`: for an open partial homeomorphism of a
  space to itself, `det De(e⁻¹ p) · det De⁻¹(p) = 1` at a point `p` of the target.
* `OpenPartialHomeomorph.differentiableAt_and_differentiableAt_symm_of_contDiffOn`: an open
  partial homeomorphism that is `C^n`, `n ≠ 0`, in both directions is differentiable at each point
  `x` of its source, with inverse differentiable at `e x`.
* `OpenPartialHomeomorph.det_fderiv_ne_zero_of_contDiffOn`,
  `OpenPartialHomeomorph.det_fderiv_symm_apply_of_contDiffOn`: for an open partial homeomorphism
  that is `C^n`, `n ≠ 0`, in both directions, a nonzero Jacobian determinant on the source, and
  reciprocity of the Jacobian determinants of `e` and `e.symm`.
* `OpenPartialHomeomorph.contDiffOn_abs_det_fderiv_of_contDiffOn`: for a real open partial
  homeomorphism that is `C^n` in both directions, the absolute Jacobian determinant is `C^m` on
  the source when `m + 1 ≤ n`.
* `OpenPartialHomeomorph.adjoint_fderiv_apply_adjoint_fderiv_symm_apply`,
  `OpenPartialHomeomorph.adjoint_fderiv_symm_apply_adjoint_fderiv_apply` and their
  `_of_contDiffOn` forms: between inner product spaces over `ℝ` or `ℂ`, the transposes of the
  derivative of an open partial homeomorphism at a point of its source and of the derivative of
  its inverse at the image point are mutually inverse, when both are differentiable there, in
  particular when both are `C^n`.
* `OpenPartialHomeomorph.adjoint_apply_eq_adjoint_fderiv_symm_apply_iff`: in the coordinates of
  such an open partial homeomorphism `e`, the covector identity `(A ∘ De(x))ᵀ η = ξ` reads
  `Aᵀ η = De⁻¹(e x)ᵀ ξ`.
* `OpenPartialHomeomorph.hasFDerivAt_transHomeomorph_iff`: postcomposing charts with continuous
  linear equivalences conjugates the Fréchet derivative of a map read in those charts.
* `TauCeti.fderiv_comp_fderiv_eq_id_of_invOn`: `DΦ(y) ∘ DΨ(Φ y) = id`.
* `TauCeti.fderiv_comp_fderiv_eq_id_of_eqOn_comp_id`, `TauCeti.det_fderiv_ne_zero_of_eqOn_comp_id`:
  `Dg(f y) ∘ Df(y) = id` for a left inverse `g` of `f` on a set within which derivatives are
  unique, so `Df(y)` has nonzero determinant.
* `HasFDerivWithinAt.comp_eq_id_of_leftInvOn`: `Dg(f y) ∘ Df(y) = id` within sets, for a left
  inverse `g` of `f` on a set within which derivatives at `y` are unique.
* `HasFDerivWithinAt.isInvertible_of_invOn`, `HasFDerivWithinAt.eq_inverse_of_invOn`: maps between
  sets with unique derivatives, inverse to each other and differentiable within those sets, have
  invertible derivatives, and the derivative of the inverse is the inverse of the derivative.
* `HasFDerivWithinAt.isInvertible_of_eqOn_comp`: if `f ∘ g = h` on a set with unique derivatives
  and `h` has invertible derivative, then so does `g`, between spaces of equal finite dimension.
* `TauCeti.differentiableAt_of_det_fderiv_ne_zero`: in finite dimension, a map of a space to itself
  is differentiable wherever its totalized derivative has nonzero determinant.
* `TauCeti.exists_openPartialHomeomorph_comp_affine`: an open partial homeomorphism that is `C^n`
  with invertible derivative on an open set, read through an affine map `z ↦ ε⁻¹ L (z - c)`, is
  again one, with the chain-rule derivative.
* `TauCeti.fderiv_homeomorph_symm_eq_ringInverse`: the differential of the inverse of a
  homeomorphism `e` of a space to itself is `Ring.inverse ∘ De ∘ e⁻¹` when the differential of `e`
  is invertible everywhere.
* `Homeomorph.hasFDerivAt_symm_of_det_fderiv_ne_zero`: in finite dimension, the inverse of a
  homeomorphism `e` of a space to itself has derivative `De(e⁻¹ q)⁻¹` at every point `q` where
  `De(e⁻¹ q)` has nonzero determinant.
* `Equiv.det_fderiv_symm_mul_det_fderiv`: for a bijection `φ` differentiable at `φ⁻¹ y` with its
  inverse differentiable at `y`, the Jacobian determinants are reciprocal,
  `det Dφ⁻¹(y) · det Dφ(φ⁻¹ y) = 1`, so `det Dφ⁻¹(y) ≠ 0` (`Equiv.det_fderiv_symm_ne_zero`).
* `ContinuousLinearEquiv.comp_right_fderiv_apply`, `LinearIsometryEquiv.comp_right_fderiv_apply`:
  `D(f ∘ e)(x) v = Df(e x) (e v)` for a continuous linear or linear isometry equivalence `e`.
* `ContinuousLinearEquiv.image_vanishingFDeriv_comp`: precomposition by a continuous linear
  equivalence preserves the image of the vanishing-derivative locus.
* `ContinuousLinearEquiv.det_fderiv_symm_comp_comp`: conjugation by a continuous linear
  equivalence preserves the Jacobian determinant, `det D(e⁻¹ ∘ Φ ∘ e)(x) = det DΦ(e x)`.
* `ContinuousLinearEquiv.fderiv_comp_comp_symm_sub`: transporting a map along an affine change
  of variables `x ↦ e₁ x + c` and a linear equivalence `e₂` of the target conjugates its
  derivative, `D(e₂ ∘ u ∘ e₁⁻¹(· - c))(e₁ x + c) = e₂ ∘ Du(x) ∘ e₁⁻¹`.
* `ContinuousLinearEquiv.uniqueDiffWithinAt_image_add`,
  `ContinuousLinearEquiv.uniqueDiffOn_image_add` and
  `ContinuousLinearEquiv.fderivWithin_comp_symm_sub`: the affine change of variables
  `q ↦ L q + a` preserves unique differentiability, and the derivative of `r ↦ f (L⁻¹ (r - a))`
  within the image of `D` at `L q + a` is `Df(q) ∘ L⁻¹`, with `Df` taken within `D`.
* `ContinuousLinearEquiv.trace_fderiv_comp_comp_symm_sub`: for a self-map, this transport
  preserves the trace of the derivative, `tr D(e ∘ u ∘ e⁻¹(· - c))(e x + c) = tr Du(x)`.
* `LinearIsometryEquiv.fderiv_rigidMotion` and `LinearIsometryEquiv.trace_fderiv_rigidMotion`:
  for a linear isometric equivalence `O` and the rigid motion `T x = O x + c`, a vector field
  transported to `y ↦ O u(O⁻¹ (y - c))` has derivative `O Du(x) O⁻¹` at `T x`, written with
  `LinearIsometryEquiv.conjStarAlgEquiv`, and the same divergence `div u (x)`.

Precomposition by a continuous linear equivalence preserves the image of the vanishing-derivative
locus, with no differentiability premise. This follows the totalized derivative calculation in
[KLS](https://github.com/human-ai-mathematics/kls-lean), commit
`65810c73f9dd7945fc646ab484cb19d673f5291d`,
`formalization/FunctionalInequalities/Analysis/Sard/Basic.lean`.

A point where a map has an antilipschitz derivative, such as an invertible derivative between
finite-dimensional spaces, is isolated in its fibre (`HasFDerivAt.eventually_ne`). Hence a compact
fibre consisting of such points is finite (`IsCompact.finite_of_hasFDerivAt`); this is the
finiteness of the preimage of a regular value under a proper map. The same holds for a compact
part `s ∩ f⁻¹(y)` of a fibre (`IsCompact.finite_inter_preimage_of_hasFDerivAt`), as for the
fibre of a map defined on an open subset `s`. In particular, if `f` is continuous on a compact
set `K` and its derivative is invertible at every point of `K ∩ f⁻¹(y)`, then `K ∩ f⁻¹(y)` is
finite (`IsCompact.finite_inter_preimage_of_isInvertible_fderiv`): an invertible `fderiv` is a
genuine derivative.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of the inverse of an open partial homeomorphism at a point of its target is a
left inverse of the derivative at the corresponding point of its source. -/
theorem fderiv_symm_comp_fderiv (e : OpenPartialHomeomorph E F) {p : F} (hp : p ∈ e.target)
    (hd : DifferentiableAt 𝕜 e (e.symm p)) (hds : DifferentiableAt 𝕜 e.symm p) :
    (fderiv 𝕜 e.symm p).comp (fderiv 𝕜 e (e.symm p)) = ContinuousLinearMap.id 𝕜 E := by
  have hds' : HasFDerivAt e.symm (fderiv 𝕜 e.symm p) (e (e.symm p)) := by
    rw [e.right_inv hp]
    exact hds.hasFDerivAt
  refine (hds'.comp _ hd.hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq ?_)
  exact eventually_of_mem (e.open_source.mem_nhds (e.map_target hp)) fun r hr ↦ e.left_inv hr

/-- The derivative of the inverse of an open partial homeomorphism at a point of its target is a
right inverse of the derivative at the corresponding point of its source. -/
theorem fderiv_comp_fderiv_symm (e : OpenPartialHomeomorph E F) {p : F} (hp : p ∈ e.target)
    (hd : DifferentiableAt 𝕜 e (e.symm p)) (hds : DifferentiableAt 𝕜 e.symm p) :
    (fderiv 𝕜 e (e.symm p)).comp (fderiv 𝕜 e.symm p) = ContinuousLinearMap.id 𝕜 F :=
  (hd.hasFDerivAt.comp p hds.hasFDerivAt).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq
      (eventually_of_mem (e.open_target.mem_nhds hp) fun _ hr ↦ e.right_inv hr))

/-- Pointwise form of `OpenPartialHomeomorph.fderiv_symm_comp_fderiv`. -/
theorem fderiv_symm_apply_fderiv_apply (e : OpenPartialHomeomorph E F) {p : F}
    (hp : p ∈ e.target) (hd : DifferentiableAt 𝕜 e (e.symm p))
    (hds : DifferentiableAt 𝕜 e.symm p) (v : E) :
    fderiv 𝕜 e.symm p (fderiv 𝕜 e (e.symm p) v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (e.fderiv_symm_comp_fderiv hp hd hds) v

/-- Pointwise form of `OpenPartialHomeomorph.fderiv_comp_fderiv_symm`. -/
theorem fderiv_apply_fderiv_symm_apply (e : OpenPartialHomeomorph E F) {p : F}
    (hp : p ∈ e.target) (hd : DifferentiableAt 𝕜 e (e.symm p))
    (hds : DifferentiableAt 𝕜 e.symm p) (w : F) :
    fderiv 𝕜 e (e.symm p) (fderiv 𝕜 e.symm p w) = w := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (e.fderiv_comp_fderiv_symm hp hd hds) w

/-- Source-point form of `OpenPartialHomeomorph.fderiv_symm_comp_fderiv`: for `p` in the source,
`De⁻¹_{e p} ∘ De_p = id`. -/
theorem fderiv_symm_comp_fderiv_of_mem_source (e : OpenPartialHomeomorph E F) {p : E}
    (hp : p ∈ e.source) (hd : DifferentiableAt 𝕜 e p) (hds : DifferentiableAt 𝕜 e.symm (e p)) :
    (fderiv 𝕜 e.symm (e p)).comp (fderiv 𝕜 e p) = ContinuousLinearMap.id 𝕜 E := by
  have h := e.fderiv_symm_comp_fderiv (e.map_source hp) (by rwa [e.left_inv hp]) hds
  rwa [e.left_inv hp] at h

/-- Source-point form of `OpenPartialHomeomorph.fderiv_comp_fderiv_symm`: for `p` in the source,
`De_p ∘ De⁻¹_{e p} = id`. -/
theorem fderiv_comp_fderiv_symm_of_mem_source (e : OpenPartialHomeomorph E F) {p : E}
    (hp : p ∈ e.source) (hd : DifferentiableAt 𝕜 e p) (hds : DifferentiableAt 𝕜 e.symm (e p)) :
    (fderiv 𝕜 e p).comp (fderiv 𝕜 e.symm (e p)) = ContinuousLinearMap.id 𝕜 F := by
  have h := e.fderiv_comp_fderiv_symm (e.map_source hp) (by rwa [e.left_inv hp]) hds
  rwa [e.left_inv hp] at h

/-- Pointwise form of `OpenPartialHomeomorph.fderiv_symm_comp_fderiv_of_mem_source`: for `p` in
the source, `De⁻¹_{e p} (De_p v) = v`. -/
theorem fderiv_symm_apply_fderiv_apply_of_mem_source (e : OpenPartialHomeomorph E F) {p : E}
    (hp : p ∈ e.source) (hd : DifferentiableAt 𝕜 e p) (hds : DifferentiableAt 𝕜 e.symm (e p))
    (v : E) : fderiv 𝕜 e.symm (e p) (fderiv 𝕜 e p v) = v := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (e.fderiv_symm_comp_fderiv_of_mem_source hp hd hds) v

/-- Pointwise form of `OpenPartialHomeomorph.fderiv_comp_fderiv_symm_of_mem_source`: for `p` in
the source, `De_p (De⁻¹_{e p} w) = w`. -/
theorem fderiv_apply_fderiv_symm_apply_of_mem_source (e : OpenPartialHomeomorph E F) {p : E}
    (hp : p ∈ e.source) (hd : DifferentiableAt 𝕜 e p) (hds : DifferentiableAt 𝕜 e.symm (e p))
    (w : F) : fderiv 𝕜 e p (fderiv 𝕜 e.symm (e p) w) = w := by
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    DFunLike.congr_fun (e.fderiv_comp_fderiv_symm_of_mem_source hp hd hds) w

/-- An open partial homeomorphism which is differentiable at a point of its source, and whose
inverse is differentiable at the image point, has an invertible derivative there. -/
theorem isInvertible_fderiv (e : OpenPartialHomeomorph E F) {y : E} (hy : y ∈ e.source)
    (he : DifferentiableAt 𝕜 e y) (hes : DifferentiableAt 𝕜 e.symm (e y)) :
    (fderiv 𝕜 e y).IsInvertible :=
  .of_inverse (e.fderiv_comp_fderiv_symm_of_mem_source hy he hes)
    (e.fderiv_symm_comp_fderiv_of_mem_source hy he hes)

/-- Under the same hypotheses, the inverse of the derivative at a point of the source is the
derivative of the inverse at the image point. -/
theorem inverse_fderiv (e : OpenPartialHomeomorph E F) {y : E} (hy : y ∈ e.source)
    (he : DifferentiableAt 𝕜 e y) (hes : DifferentiableAt 𝕜 e.symm (e y)) :
    (fderiv 𝕜 e y).inverse = fderiv 𝕜 e.symm (e y) :=
  ContinuousLinearMap.inverse_eq (e.fderiv_comp_fderiv_symm_of_mem_source hy he hes)
    (e.fderiv_symm_comp_fderiv_of_mem_source hy he hes)

/-- An open partial homeomorphism of a space to itself which is differentiable at a point of its
source, and whose inverse is differentiable at the image point, has a derivative with nonzero
determinant there. -/
theorem det_fderiv_ne_zero (e : OpenPartialHomeomorph E E) {y : E} (hy : y ∈ e.source)
    (he : DifferentiableAt 𝕜 e y) (hes : DifferentiableAt 𝕜 e.symm (e y)) :
    (fderiv 𝕜 e y).det ≠ 0 := by
  obtain ⟨A, hA⟩ := e.isInvertible_fderiv hy he hes
  rw [← hA]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

/-- For an open partial homeomorphism of a space to itself, differentiable at `e⁻¹ p` with inverse
differentiable at a point `p` of its target, the Jacobian determinants of `e` at `e⁻¹ p` and of
`e⁻¹` at `p` are reciprocal. -/
theorem det_fderiv_mul_det_fderiv_symm (e : OpenPartialHomeomorph E E) {p : E}
    (hp : p ∈ e.target) (hd : DifferentiableAt 𝕜 e (e.symm p))
    (hds : DifferentiableAt 𝕜 e.symm p) :
    (fderiv 𝕜 e (e.symm p)).det * (fderiv 𝕜 e.symm p).det = 1 := by
  rw [← ContinuousLinearMap.det_comp, e.fderiv_comp_fderiv_symm hp hd hds,
    ContinuousLinearMap.det_id]

/-- An open partial homeomorphism that is `C^n`, `n ≠ 0`, on its source, with inverse `C^n` on
its target, is differentiable at each point `x` of its source, and its inverse is differentiable
at `e x`. -/
theorem differentiableAt_and_differentiableAt_symm_of_contDiffOn (e : OpenPartialHomeomorph E F)
    {n : WithTop ℕ∞} (he : ContDiffOn 𝕜 n e e.source) (hes : ContDiffOn 𝕜 n e.symm e.target)
    (hn : n ≠ 0) {x : E} (hx : x ∈ e.source) :
    DifferentiableAt 𝕜 e x ∧ DifferentiableAt 𝕜 e.symm (e x) :=
  ⟨(he.differentiableOn hn).differentiableAt (e.open_source.mem_nhds hx),
    (hes.differentiableOn hn).differentiableAt (e.open_target.mem_nhds (e.map_source hx))⟩

/-- An open partial homeomorphism that is `C^n`, `n ≠ 0`, on its source, with inverse `C^n` on its
target, has an invertible derivative at every point of its source. -/
theorem isInvertible_fderiv_of_contDiffOn (e : OpenPartialHomeomorph E F) {n : WithTop ℕ∞}
    (he : ContDiffOn 𝕜 n e e.source) (hes : ContDiffOn 𝕜 n e.symm e.target) (hn : n ≠ 0) {x : E}
    (hx : x ∈ e.source) : (fderiv 𝕜 e x).IsInvertible :=
  have hd := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn he hes hn hx
  e.isInvertible_fderiv hx hd.1 hd.2

/-- An open partial homeomorphism of a space to itself that is `C^n`, `n ≠ 0`, on its source,
with inverse `C^n` on its target, has a derivative with nonzero determinant at every point of its
source. -/
theorem det_fderiv_ne_zero_of_contDiffOn (e : OpenPartialHomeomorph E E) {n : WithTop ℕ∞}
    (he : ContDiffOn 𝕜 n e e.source) (hes : ContDiffOn 𝕜 n e.symm e.target) (hn : n ≠ 0) {x : E}
    (hx : x ∈ e.source) : (fderiv 𝕜 e x).det ≠ 0 :=
  have hd := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn he hes hn hx
  e.det_fderiv_ne_zero hx hd.1 hd.2

/-- For an open partial homeomorphism of a space to itself that is `C^n`, `n ≠ 0`, on its source,
with inverse `C^n` on its target, the Jacobian determinant of the inverse at `e x` is the
reciprocal of that of `e` at a point `x` of the source. -/
theorem det_fderiv_symm_apply_of_contDiffOn (e : OpenPartialHomeomorph E E) {n : WithTop ℕ∞}
    (he : ContDiffOn 𝕜 n e e.source) (hes : ContDiffOn 𝕜 n e.symm e.target) (hn : n ≠ 0) {x : E}
    (hx : x ∈ e.source) : (fderiv 𝕜 e.symm (e x)).det = (fderiv 𝕜 e x).det⁻¹ := by
  have h := e.det_fderiv_mul_det_fderiv_symm (e.map_source hx)
    ((he.differentiableOn hn).differentiableAt
      (e.open_source.mem_nhds (e.map_target (e.map_source hx))))
    ((hes.differentiableOn hn).differentiableAt (e.open_target.mem_nhds (e.map_source hx)))
  rw [e.left_inv hx] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Postcomposing charts `φ` and `χ` with continuous linear equivalences `L_E` and `L_F` conjugates
the Fréchet derivative of `χ ∘ f ∘ φ.symm`. -/
theorem hasFDerivAt_transHomeomorph_iff {M N G₁ G₂ : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁] [NormedAddCommGroup G₂]
    [NormedSpace 𝕜 G₂] (φ : OpenPartialHomeomorph M E) (χ : OpenPartialHomeomorph N F)
    (L_E : E ≃L[𝕜] G₁) (L_F : F ≃L[𝕜] G₂) {f : M → N} {x : M} {f' : E →L[𝕜] F} :
    HasFDerivAt
        ((χ.transHomeomorph L_F.toHomeomorph) ∘ f ∘ (φ.transHomeomorph L_E.toHomeomorph).symm)
        (L_F.toContinuousLinearMap ∘L f' ∘L L_E.symm.toContinuousLinearMap)
        ((φ.transHomeomorph L_E.toHomeomorph) x) ↔
      HasFDerivAt (χ ∘ f ∘ φ.symm) f' (φ x) := by
  have hcomp :
      (χ.transHomeomorph L_F.toHomeomorph) ∘ f ∘ (φ.transHomeomorph L_E.toHomeomorph).symm =
        L_F ∘ (χ ∘ f ∘ φ.symm) ∘ L_E.symm := by
    ext z
    simp
  rw [hcomp, L_F.comp_hasFDerivAt_iff, L_E.symm.comp_right_hasFDerivAt_iff]
  simp

/-- The chain rule for a chart with invertible derivative holds for every outer map.
If the outer map fails to be differentiable, both sides vanish. -/
theorem fderiv_comp_of_isInvertible {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (t : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ t.source) (hi : (fderiv 𝕜 t x).IsInvertible) (K : F → G) :
    fderiv 𝕜 (K ∘ t) x = (fderiv 𝕜 K (t x)).comp (fderiv 𝕜 t x) := by
  have ht := differentiableAt_of_isInvertible_fderiv hi
  by_cases h : DifferentiableAt 𝕜 K (t x)
  · exact fderiv_comp x h ht
  obtain ⟨A, hA⟩ := hi
  have hd : HasFDerivAt t (A : E →L[𝕜] F) (t.symm (t x)) := by
    rw [hA, t.left_inv hx]
    exact ht.hasFDerivAt
  have ht' := (t.hasFDerivAt_symm (t.map_source hx) hd).differentiableAt
  have hn : ¬ DifferentiableAt 𝕜 (K ∘ t) x := by
    intro hd
    apply h
    have hc : DifferentiableAt 𝕜 (K ∘ t) (t.symm (t x)) := by rwa [t.left_inv hx]
    exact (hc.comp (t x) ht').congr_of_eventuallyEq ((t.eventually_right_inverse' hx).mono
      fun y hy ↦ (congrArg K hy).symm)
  rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt h,
    ContinuousLinearMap.zero_comp]

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a real open partial homeomorphism of a space to itself that is `C^n` on its source, with
inverse `C^n` on its target, the absolute Jacobian determinant `x ↦ |det De(x)|` is `C^m` on the
source when `m + 1 ≤ n`. -/
theorem contDiffOn_abs_det_fderiv_of_contDiffOn (e : OpenPartialHomeomorph E E)
    {m : ℕ∞} {n : WithTop ℕ∞} (hmn : m + 1 ≤ n) (he : ContDiffOn ℝ n e e.source)
    (hes : ContDiffOn ℝ n e.symm e.target) :
    ContDiffOn ℝ m (fun x ↦ |(fderiv ℝ e x).det|) e.source := fun x hx ↦
  have hn : n ≠ 0 := fun h ↦ by simp [h] at hmn
  ((ContinuousLinearMap.contDiff_det.contDiffAt.comp x
    ((he.fderiv_of_isOpen e.open_source hmn).contDiffAt (e.open_source.mem_nhds hx))).abs
    (e.det_fderiv_ne_zero_of_contDiffOn he hes hn hx)).contDiffWithinAt

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

open scoped InnerProduct

/-- For an open partial homeomorphism differentiable at a point `x` of its source, with inverse
differentiable at `e x`, `De(x)ᵀ` is a left inverse of `De⁻¹(e x)ᵀ`:
`De(x)ᵀ (De⁻¹(e x)ᵀ ξ) = ξ`. -/
theorem adjoint_fderiv_apply_adjoint_fderiv_symm_apply (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hd : DifferentiableAt 𝕜 e x) (hds : DifferentiableAt 𝕜 e.symm (e x))
    (ξ : E) : ((fderiv 𝕜 e x)†) (((fderiv 𝕜 e.symm (e x))†) ξ) = ξ := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
    e.fderiv_symm_comp_fderiv_of_mem_source hx hd hds, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

/-- For an open partial homeomorphism differentiable at a point `x` of its source, with inverse
differentiable at `e x`, `De⁻¹(e x)ᵀ` is a left inverse of `De(x)ᵀ`:
`De⁻¹(e x)ᵀ (De(x)ᵀ η) = η`. -/
theorem adjoint_fderiv_symm_apply_adjoint_fderiv_apply (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hd : DifferentiableAt 𝕜 e x) (hds : DifferentiableAt 𝕜 e.symm (e x))
    (η : F) : ((fderiv 𝕜 e.symm (e x))†) (((fderiv 𝕜 e x)†) η) = η := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
    e.fderiv_comp_fderiv_symm_of_mem_source hx hd hds, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

/-- For an open partial homeomorphism that is `C^n`, `n ≠ 0`, on its source, with inverse `C^n` on
its target, `De(x)ᵀ` is a left inverse of `De⁻¹(e x)ᵀ` at a point `x` of the source:
`De(x)ᵀ (De⁻¹(e x)ᵀ ξ) = ξ`. -/
theorem adjoint_fderiv_apply_adjoint_fderiv_symm_apply_of_contDiffOn
    (e : OpenPartialHomeomorph E F) {n : WithTop ℕ∞} (he : ContDiffOn 𝕜 n e e.source)
    (hes : ContDiffOn 𝕜 n e.symm e.target) (hn : n ≠ 0) {x : E} (hx : x ∈ e.source) (ξ : E) :
    ((fderiv 𝕜 e x)†) (((fderiv 𝕜 e.symm (e x))†) ξ) = ξ :=
  have hd := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn he hes hn hx
  e.adjoint_fderiv_apply_adjoint_fderiv_symm_apply hx hd.1 hd.2 ξ

/-- For an open partial homeomorphism that is `C^n`, `n ≠ 0`, on its source, with inverse `C^n` on
its target, `De⁻¹(e x)ᵀ` is a left inverse of `De(x)ᵀ` at a point `x` of the source:
`De⁻¹(e x)ᵀ (De(x)ᵀ η) = η`. -/
theorem adjoint_fderiv_symm_apply_adjoint_fderiv_apply_of_contDiffOn
    (e : OpenPartialHomeomorph E F) {n : WithTop ℕ∞} (he : ContDiffOn 𝕜 n e e.source)
    (hes : ContDiffOn 𝕜 n e.symm e.target) (hn : n ≠ 0) {x : E} (hx : x ∈ e.source) (η : F) :
    ((fderiv 𝕜 e.symm (e x))†) (((fderiv 𝕜 e x)†) η) = η :=
  have hd := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn he hes hn hx
  e.adjoint_fderiv_symm_apply_adjoint_fderiv_apply hx hd.1 hd.2 η

/-- For an open partial homeomorphism differentiable at a point `x` of its source, with inverse
differentiable at `e x`, and a continuous linear map `A`, the covector identity
`(A ∘ De(x))ᵀ η = ξ` reads `Aᵀ η = De⁻¹(e x)ᵀ ξ` in the coordinates of `e`. -/
theorem adjoint_apply_eq_adjoint_fderiv_symm_apply_iff (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hd : DifferentiableAt 𝕜 e x) (hds : DifferentiableAt 𝕜 e.symm (e x))
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (A : F →L[𝕜] G) (η : G) (ξ : E) :
    (A†) η = ((fderiv 𝕜 e.symm (e x))†) ξ ↔ ((A.comp (fderiv 𝕜 e x))†) η = ξ := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  refine ⟨fun h ↦ by rw [h, e.adjoint_fderiv_apply_adjoint_fderiv_symm_apply hx hd hds], fun h ↦ ?_⟩
  rw [← h, e.adjoint_fderiv_symm_apply_adjoint_fderiv_apply hx hd hds]

end OpenPartialHomeomorph

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {U : Opens E} {V : Opens F}
  {Φ : E → F} {Ψ : F → E}

/-- **The derivative of the inverse.** If `Φ` is differentiable on `U` and maps it into `V`, and
`Ψ`, differentiable on `V`, is inverse to `Φ` (`Φ ∘ Ψ = id` on `V`, `Ψ ∘ Φ = id` on `U`), then
`DΦ(y) ∘ DΨ(Φ y) = id` at every `y ∈ U`. -/
theorem fderiv_comp_fderiv_eq_id_of_invOn (hΦ : DifferentiableOn 𝕜 Φ U) (hmaps : MapsTo Φ U V)
    (hΨ : DifferentiableOn 𝕜 Ψ V) (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U)
    {y : E} (hy : y ∈ (U : Set E)) :
    fderiv 𝕜 Φ y ∘L fderiv 𝕜 Ψ (Φ y) = ContinuousLinearMap.id 𝕜 F := by
  have hx : Φ y ∈ (V : Set F) := hmaps hy
  have hcomp : HasFDerivAt (Φ ∘ Ψ) (fderiv 𝕜 Φ y ∘L fderiv 𝕜 Ψ (Φ y)) (Φ y) := by
    have hΦd := ((hΦ y hy).differentiableAt (U.isOpen.mem_nhds hy)).hasFDerivAt
    rw [← hΨΦ hy] at hΦd
    have := hΦd.comp (Φ y) ((hΨ _ hx).differentiableAt (V.isOpen.mem_nhds hx)).hasFDerivAt
    rwa [hΨΦ hy] at this
  have hid : Φ ∘ Ψ =ᶠ[𝓝 (Φ y)] id :=
    Filter.eventually_of_mem (V.isOpen.mem_nhds hx) fun x hxV => hΦΨ hxV
  exact (hcomp.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (Φ y))

/-- **Left inverses on sets with unique derivatives.** If `g ∘ f` is the identity on a set `S`
containing `y`, within which derivatives at `y` are unique, and `f` and `g` are differentiable at
`y` and `f y`, then `Dg(f y) ∘ Df(y) = id`. The set `S` need not be open: a neighbourhood of `y` in
a closed half-space is allowed, as for the charts of a manifold with boundary. This is the
within-set form of `TauCeti.fderiv_comp_fderiv_eq_id_of_invOn`. -/
theorem fderiv_comp_fderiv_eq_id_of_eqOn_comp_id {f : E → F} {g : F → E} {S : Set E} {y : E}
    (hS : UniqueDiffWithinAt 𝕜 S y) (hf : DifferentiableAt 𝕜 f y)
    (hg : DifferentiableAt 𝕜 g (f y)) (hid : EqOn (g ∘ f) id S) (hy : y ∈ S) :
    fderiv 𝕜 g (f y) ∘L fderiv 𝕜 f y = ContinuousLinearMap.id 𝕜 E :=
  hS.eq (hg.hasFDerivAt.comp y hf.hasFDerivAt).hasFDerivWithinAt
    ((hasFDerivWithinAt_id y S).congr (fun _ hz ↦ hid hz) (hid hy))

/-- A local left inverse cancels the derivative of the original map on every vector. -/
theorem fderiv_apply_fderiv_of_eventually_leftInverse {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g (f x))
    (hi : g ∘ f =ᶠ[𝓝 x] id) (v : E) : fderiv 𝕜 g (f x) (fderiv 𝕜 f x v) = v :=
  DFunLike.congr_fun (fderiv_comp_fderiv_eq_id_of_eqOn_comp_id
    (uniqueDiffWithinAt_of_mem_nhds hi) hf hg (fun _ h ↦ h) hi.eq_of_nhds) v

/-- Under the hypotheses of `TauCeti.fderiv_comp_fderiv_eq_id_of_eqOn_comp_id` for a map of a
space to itself, the derivative of `f` at `y` has nonzero determinant. -/
theorem det_fderiv_ne_zero_of_eqOn_comp_id {f g : E → E} {S : Set E} {y : E}
    (hS : UniqueDiffWithinAt 𝕜 S y) (hf : DifferentiableAt 𝕜 f y)
    (hg : DifferentiableAt 𝕜 g (f y)) (hid : EqOn (g ∘ f) id S) (hy : y ∈ S) :
    (fderiv 𝕜 f y).det ≠ 0 := by
  refine right_ne_zero_of_mul_eq_one (a := (fderiv 𝕜 g (f y)).det) ?_
  rw [← ContinuousLinearMap.det_comp,
    fderiv_comp_fderiv_eq_id_of_eqOn_comp_id hS hf hg hid hy, ContinuousLinearMap.det_id]

/-- **Left inverses within sets.** Let `f` map `s` into `t` and `g` be a left inverse of `f` on
`s`. If `f` has derivative `A` within `s` at `y ∈ s`, `g` has derivative `B` within `t` at `f y`,
and derivatives within `s` at `y` are unique, then `B ∘ A = id`. This is the within-set form of
`TauCeti.fderiv_comp_fderiv_eq_id_of_eqOn_comp_id`. -/
theorem _root_.HasFDerivWithinAt.comp_eq_id_of_leftInvOn {f : E → F} {g : F → E}
    {A : E →L[𝕜] F} {B : F →L[𝕜] E} {s : Set E} {t : Set F} {y : E}
    (hA : HasFDerivWithinAt f A s y) (hB : HasFDerivWithinAt g B t (f y)) (hfs : MapsTo f s t)
    (hinv : LeftInvOn g f s) (hs : UniqueDiffWithinAt 𝕜 s y) (hy : y ∈ s) :
    B ∘L A = .id 𝕜 E :=
  hs.eq (hB.comp y hA hfs) ((hasFDerivWithinAt_id y s).congr (fun _ hz ↦ hinv hz) (hinv hy))

/-- **Mutually inverse maps on sets with unique derivatives.** Let `f` map `s` into `t` and `g` map
`t` into `s`, mutually inverse there. If `f` has derivative `A` within `s` at `y ∈ s`, `g` has
derivative `B` within `t` at `f y`, and derivatives within `s` at `y` and within `t` at `f y` are
unique, then `A` is invertible. Neither set need be open: closed strips and half-spaces are
allowed. -/
theorem _root_.HasFDerivWithinAt.isInvertible_of_invOn {f : E → F} {g : F → E}
    {A : E →L[𝕜] F} {B : F →L[𝕜] E} {s : Set E} {t : Set F} {y : E}
    (hA : HasFDerivWithinAt f A s y) (hB : HasFDerivWithinAt g B t (f y)) (hfs : MapsTo f s t)
    (hgt : MapsTo g t s) (hinv : InvOn g f s t) (hs : UniqueDiffWithinAt 𝕜 s y)
    (ht : UniqueDiffWithinAt 𝕜 t (f y)) (hy : y ∈ s) : A.IsInvertible := by
  -- Differentiate `f ∘ g = id` at `f y` within `t` and `g ∘ f = id` at `y` within `s`.
  have hA' : HasFDerivWithinAt f A s (g (f y)) := by rwa [hinv.1 hy]
  exact .of_inverse (hB.comp_eq_id_of_leftInvOn hA' hgt hinv.2 ht (hfs hy))
    (hA.comp_eq_id_of_leftInvOn hB hfs hinv.1 hs hy)

/-- **The derivative of an inverse within sets.** Under the hypotheses of
`HasFDerivWithinAt.isInvertible_of_invOn`, the derivative `B` of `g` within `t` at `f y` is the
inverse of the derivative `A` of `f` within `s` at `y`. -/
theorem _root_.HasFDerivWithinAt.eq_inverse_of_invOn {f : E → F} {g : F → E}
    {A : E →L[𝕜] F} {B : F →L[𝕜] E} {s : Set E} {t : Set F} {y : E}
    (hA : HasFDerivWithinAt f A s y) (hB : HasFDerivWithinAt g B t (f y)) (hfs : MapsTo f s t)
    (hgt : MapsTo g t s) (hinv : InvOn g f s t) (hs : UniqueDiffWithinAt 𝕜 s y)
    (ht : UniqueDiffWithinAt 𝕜 t (f y)) (hy : y ∈ s) : B = A.inverse :=
  (hA.isInvertible_of_invOn hB hfs hgt hinv hs ht hy).eq_inverse_of_comp_eq_id_left
    (hA.comp_eq_id_of_leftInvOn hB hfs hinv.1 hs hy)

/-- **Right factors of invertible derivatives.** Let `g` map `s` into `t`, and let `f ∘ g` agree
with `h` on `s`. If `g` has derivative `A` within `s` at `y ∈ s`, `f` has derivative `B` within `t`
at `g y`, `h` has invertible derivative `C` within `s` at `y`, and derivatives within `s` at `y` are
unique, then `B ∘ A = C`, so `A` is injective. Hence `A` is invertible when its codomain is
finite-dimensional of the same `finrank` as its domain. -/
theorem _root_.HasFDerivWithinAt.isInvertible_of_eqOn_comp [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : F → G} {g : E → F} {h : E → G} {A : E →L[𝕜] F} {B : F →L[𝕜] G} {C : E →L[𝕜] G}
    {s : Set E} {t : Set F} {y : E} (hA : HasFDerivWithinAt g A s y)
    (hB : HasFDerivWithinAt f B t (g y)) (hC : HasFDerivWithinAt h C s y) (hgs : MapsTo g s t)
    (heq : EqOn (f ∘ g) h s) (hs : UniqueDiffWithinAt 𝕜 s y) (hy : y ∈ s)
    (hCinv : C.IsInvertible) (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 F) :
    A.IsInvertible := by
  have hcomp : B ∘L A = C := hs.eq (hB.comp y hA hgs) (hC.congr (fun _ hz ↦ heq hz) (heq hy))
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2 fun v w hvw ↦ ?_
  apply hCinv.injective
  rw [← hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]

/-- A map of a finite-dimensional space to itself is differentiable wherever the determinant of
its totalized derivative does not vanish: where the map is not differentiable its derivative is
`0`, whose determinant is `0` in positive dimension. -/
theorem differentiableAt_of_det_fderiv_ne_zero [FiniteDimensional 𝕜 E] {f : E → E} {y : E}
    (h : (fderiv 𝕜 f y).det ≠ 0) : DifferentiableAt 𝕜 f y := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim (fun _ ↦ f y) f ▸ differentiableAt_const (f y)
  by_contra hnd
  rw [fderiv_zero_of_not_differentiableAt hnd] at h
  simp [ContinuousLinearMap.det, LinearMap.det_zero, Module.finrank_pos.ne'] at h

/-- **Reading an open partial homeomorphism through an affine map.** Let `φ` be `C^n`, `n ≠ 0`,
with invertible derivative on an open set `s`, and `e` an open partial homeomorphism with
`⇑e = φ`. For a continuous linear equivalence `L`, a scalar `ε ≠ 0` and a point `c`, the map
`z ↦ φ (ε⁻¹ L (z - c))`, defined where `ε⁻¹ L (z - c)` lies in `e.source ∩ s`, is an open partial
homeomorphism that is `C^n` on its source, with invertible derivative `Dφ ∘ ε⁻¹ L` there. -/
theorem exists_openPartialHomeomorph_comp_affine {φ : E → F} {e : OpenPartialHomeomorph E F}
    (he : ⇑e = φ) {s : Set E} (hs : IsOpen s) {n : WithTop ℕ∞} (hφ : ContDiffOn 𝕜 n φ s)
    (hn : n ≠ 0) (hinv : ∀ w ∈ s, (fderiv 𝕜 φ w).IsInvertible) (L : E ≃L[𝕜] E) {ε : 𝕜}
    (hε : ε ≠ 0) (c : E) :
    ∃ e' : OpenPartialHomeomorph E F, ⇑e' = (fun z ↦ φ (ε⁻¹ • L (z - c))) ∧
      (∀ z, z ∈ e'.source ↔ ε⁻¹ • L (z - c) ∈ e.source ∧ ε⁻¹ • L (z - c) ∈ s) ∧
      ContDiffOn 𝕜 n e' e'.source ∧ (∀ z ∈ e'.source, (fderiv 𝕜 e' z).IsInvertible) ∧
      ∀ z ∈ e'.source, fderiv 𝕜 e' z =
        (fderiv 𝕜 φ (ε⁻¹ • L (z - c))).comp (ε⁻¹ • (L : E →L[𝕜] E)) := by
  set T : E →L[𝕜] E := ε⁻¹ • (L : E →L[𝕜] E)
  have hT (z : E) : T z = ε⁻¹ • L z := by simp [T]
  have hTinv : T.IsInvertible := .of_inverse (g := ε • (L.symm : E →L[𝕜] E))
    (by ext; simp [T, smul_smul, hε]) (by ext; simp [T, smul_smul, hε])
  let R : E ≃ₜ E := (Homeomorph.subRight c).trans
    (L.toHomeomorph.trans (Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε)))
  set e' := R.toOpenPartialHomeomorph.trans (e.restrOpen s hs)
  have he' : ⇑e' = fun z ↦ φ (T (z - c)) := by
    ext z
    simp [e', R, he, hT]
  have he's (z : E) : z ∈ e'.source ↔ T (z - c) ∈ e.source ∧ T (z - c) ∈ s := by
    simp [e', R, hT]
  have hde' (z : E) (hz : z ∈ e'.source) : fderiv 𝕜 e' z = (fderiv 𝕜 φ (T (z - c))).comp T := by
    have hzs := ((he's z).mp hz).2
    have hφd : DifferentiableAt 𝕜 φ (T (z - c)) :=
      (hφ.differentiableOn hn _ hzs).differentiableAt (hs.mem_nhds hzs)
    rw [he']
    exact (hφd.hasFDerivAt.comp z (T.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c))).fderiv
  refine ⟨e', he', he's, ?_, fun z hz ↦ ?_, hde'⟩
  · rw [he']
    exact hφ.comp (T.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      fun z hz ↦ ((he's z).mp hz).2
  · rw [hde' z hz]
    exact (hinv _ ((he's z).mp hz).2).comp hTinv

/-- **The differential of an inverse as a ring inverse**: if `e` has the invertible differential
`L x` at every `x`, the differential of `e⁻¹` at `y` is the ring inverse of that of `e` at
`e⁻¹ y`. -/
theorem fderiv_homeomorph_symm_eq_ringInverse {e : E ≃ₜ E} {L : E → E ≃L[𝕜] E}
    (hL : ∀ x, HasFDerivAt e (L x : E →L[𝕜] E) x) :
    fderiv 𝕜 e.symm = Ring.inverse ∘ fderiv 𝕜 e ∘ e.symm := by
  funext y
  have hy : HasFDerivAt e.symm ((L (e.symm y)).symm : E →L[𝕜] E) y :=
    .of_local_left_inverse e.symm.continuous.continuousAt (hL (e.symm y))
      (Filter.Eventually.of_forall e.apply_symm_apply)
  rw [hy.fderiv, Function.comp_apply, Function.comp_apply, (hL _).fderiv,
    ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]

end TauCeti

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **The derivative of the inverse of a homeomorphism.** In finite dimension, if the totalized
derivative of a homeomorphism `e` of a space to itself has nonzero determinant at `e⁻¹ q`, then
`e⁻¹` has the inverse of that derivative as its derivative at `q`. -/
theorem hasFDerivAt_symm_of_det_fderiv_ne_zero (e : E ≃ₜ E) {q : E}
    (h : (fderiv 𝕜 e (e.symm q)).det ≠ 0) :
    HasFDerivAt e.symm
      (((fderiv 𝕜 e (e.symm q)).toContinuousLinearEquivOfDetNeZero h).symm : E →L[𝕜] E) q := by
  refine HasFDerivAt.of_local_left_inverse e.symm.continuous.continuousAt ?_
    (Eventually.of_forall e.apply_symm_apply)
  rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact (TauCeti.differentiableAt_of_det_fderiv_ne_zero h).hasFDerivAt

end Homeomorph

namespace Equiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (φ : E ≃ E)

/-- If a bijection `φ` is differentiable at `φ⁻¹ y` and its inverse is differentiable at `y`, the
Jacobian determinants of `φ⁻¹` at `y` and of `φ` at `φ⁻¹ y` are reciprocal. -/
theorem det_fderiv_symm_mul_det_fderiv {y : E} (hφ : DifferentiableAt 𝕜 φ (φ.symm y))
    (hψ : DifferentiableAt 𝕜 φ.symm y) :
    (fderiv 𝕜 φ.symm y).det * (fderiv 𝕜 φ (φ.symm y)).det = 1 := by
  rw [mul_comm, ← ContinuousLinearMap.det_comp, ← fderiv_comp y hφ hψ, φ.self_comp_symm,
    fderiv_id, ContinuousLinearMap.det_id]

/-- If a bijection `φ` is differentiable at `φ⁻¹ y` and its inverse is differentiable at `y`, the
Jacobian determinant of `φ⁻¹` at `y` is nonzero. -/
theorem det_fderiv_symm_ne_zero {y : E} (hφ : DifferentiableAt 𝕜 φ (φ.symm y))
    (hψ : DifferentiableAt 𝕜 φ.symm y) : (fderiv 𝕜 φ.symm y).det ≠ 0 :=
  left_ne_zero_of_mul_eq_one (φ.det_fderiv_symm_mul_det_fderiv hφ hψ)

end Equiv

/-- The derivative of `f ∘ e` for a continuous linear equivalence `e`, applied to a vector `v`, is
the derivative of `f` at `e x` applied to `e v`. No differentiability hypothesis is needed. -/
theorem ContinuousLinearEquiv.comp_right_fderiv_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : E ≃L[𝕜] F) (f : F → G)
    (x v : E) : fderiv 𝕜 (f ∘ e) x v = fderiv 𝕜 f (e x) (e v) := by
  rw [e.comp_right_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- The derivative of `f ∘ e` for a linear isometry equivalence `e`, applied to a vector `v`, is
the derivative of `f` at `e x` applied to `e v`. No differentiability hypothesis is needed. -/
theorem LinearIsometryEquiv.comp_right_fderiv_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : E ≃ₗᵢ[𝕜] F) (f : F → G)
    (x v : E) : fderiv 𝕜 (f ∘ e) x v = fderiv 𝕜 f (e x) (e v) :=
  e.toContinuousLinearEquiv.comp_right_fderiv_apply f x v

/-- Precomposition by a continuous linear equivalence preserves the image of the locus where
the totalized Fréchet derivative vanishes. No differentiability hypothesis is needed. -/
theorem ContinuousLinearEquiv.image_vanishingFDeriv_comp {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : E ≃L[𝕜] F) (u : F → G) :
    u '' {x | fderiv 𝕜 u x = 0} = (u ∘ e) '' {y | fderiv 𝕜 (u ∘ e) y = 0} := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e.symm x, ?_, by simp⟩
    have hx0 : fderiv 𝕜 u x = 0 := hx
    simp only [Set.mem_ofPred_eq, e.comp_right_fderiv, e.apply_symm_apply, hx0,
      ContinuousLinearMap.zero_comp]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e y, ?_, rfl⟩
    ext v
    have hzero : fderiv 𝕜 (u ∘ e) y = 0 := hy
    rw [e.comp_right_fderiv] at hzero
    have := congrArg (fun L : E →L[𝕜] G ↦ L (e.symm v)) hzero
    simpa using this

/-- Conjugating a map by a continuous linear equivalence `e` does not change its Jacobian
determinant: the derivative of `e⁻¹ ∘ Φ ∘ e` at `x` is the derivative of `Φ` at `e x` conjugated
by `e`. No differentiability hypothesis is needed. -/
theorem ContinuousLinearEquiv.det_fderiv_symm_comp_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (Φ : F → F) (x : E) :
    (fderiv 𝕜 (e.symm ∘ Φ ∘ e) x).det = (fderiv 𝕜 Φ (e x)).det := by
  rw [e.symm.comp_fderiv, e.comp_right_fderiv]
  exact LinearMap.det_conj (fderiv 𝕜 Φ (e x) : F →ₗ[𝕜] F) e.symm.toLinearEquiv

/-- Transporting a map `u` along the affine map `x ↦ e₁ x + c` of its source and the continuous
linear equivalence `e₂` of its target conjugates its derivative: the derivative of
`y ↦ e₂ (u (e₁⁻¹ (y - c)))` at `e₁ x + c` is `e₂ ∘ Du(x) ∘ e₁⁻¹`. No differentiability hypothesis
is needed. -/
theorem ContinuousLinearEquiv.fderiv_comp_comp_symm_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] (e₁ : E ≃L[𝕜] F) (e₂ : G ≃L[𝕜] H) (u : E → G) (c : F) (x : E) :
    fderiv 𝕜 (fun y => e₂ (u (e₁.symm (y - c)))) (e₁ x + c) =
      (e₂ : G →L[𝕜] H) ∘L fderiv 𝕜 u x ∘L (e₁.symm : F →L[𝕜] E) := by
  have h : (fun y => e₂ (u (e₁.symm (y - c)))) = fun y => (e₂ ∘ u ∘ e₁.symm) (y - c) := rfl
  rw [h, fderiv_comp_sub, e₂.comp_fderiv, e₁.symm.comp_right_fderiv, add_sub_cancel_right,
    e₁.symm_apply_apply]

section AffineWithin

open scoped Pointwise

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- An affine change of variables `q ↦ L q + a` preserves unique differentiability at a point. -/
theorem ContinuousLinearEquiv.uniqueDiffWithinAt_image_add (L : E ≃L[𝕜] F) (a : F) {D : Set E}
    {q : E} (hD : UniqueDiffWithinAt 𝕜 D q) :
    UniqueDiffWithinAt 𝕜 ((fun q ↦ L q + a) '' D) (L q + a) :=
  (L.hasFDerivWithinAt.add_const a).uniqueDiffWithinAt_of_continuousLinearEquiv L hD

/-- An affine change of variables `q ↦ L q + a` preserves sets of unique differentiability. -/
theorem ContinuousLinearEquiv.uniqueDiffOn_image_add (L : E ≃L[𝕜] F) (a : F) {D : Set E}
    (hD : UniqueDiffOn 𝕜 D) : UniqueDiffOn 𝕜 ((fun q ↦ L q + a) '' D) :=
  forall_mem_image.2 fun q hq ↦ L.uniqueDiffWithinAt_image_add a (hD q hq)

/-- **Affine change of variables for derivatives within sets.** The derivative of
`r ↦ f (L⁻¹ (r - a))` within the image of `D` under `q ↦ L q + a`, at `L q + a`, is the derivative
of `f` within `D` at `q` composed with `L⁻¹`. This is the form within sets of
`ContinuousLinearEquiv.fderiv_comp_comp_symm_sub` with `e₂ = id`. -/
theorem ContinuousLinearEquiv.fderivWithin_comp_symm_sub (L : E ≃L[𝕜] F) (a : F) (f : E → G)
    {D : Set E} {q : E} (hD : UniqueDiffWithinAt 𝕜 D q) :
    fderivWithin 𝕜 (fun r ↦ f (L.symm (r - a))) ((fun q ↦ L q + a) '' D) (L q + a) =
      (fderivWithin 𝕜 f D q).comp (L.symm : F →L[𝕜] E) := by
  have himage : -a +ᵥ ((fun q ↦ L q + a) '' D) = L.symm ⁻¹' D := by
    rw [← L.image_eq_preimage_symm, ← image_vadd, image_image]
    simp
  have hu : UniqueDiffWithinAt 𝕜 (L.symm ⁻¹' D) (L q) := by
    simpa [L.image_eq_preimage_symm] using L.uniqueDiffWithinAt_image_add 0 hD
  rw [fderivWithin_comp_sub (f := fun r ↦ f (L.symm r)), himage, add_sub_cancel_right]
  simpa [Function.comp_def] using L.symm.comp_right_fderivWithin (f := f) hu

end AffineWithin

/-- Transporting a self-map `u` along the affine map `x ↦ e x + c` preserves the trace of its
derivative: the derivative of `y ↦ e (u (e⁻¹ (y - c)))` at `e x + c` has the trace of `Du(x)`. No
differentiability hypothesis is needed. -/
theorem ContinuousLinearEquiv.trace_fderiv_comp_comp_symm_sub {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (u : E → E) (c : F) (x : E) :
    LinearMap.trace 𝕜 F (fderiv 𝕜 (fun y => e (u (e.symm (y - c)))) (e x + c)) =
      LinearMap.trace 𝕜 E (fderiv 𝕜 u x) := by
  have hconj : (fderiv 𝕜 (fun y => e (u (e.symm (y - c)))) (e x + c) : F →ₗ[𝕜] F) =
      e.toLinearEquiv.conj (fderiv 𝕜 u x) := by
    rw [e.fderiv_comp_comp_symm_sub e u c x]
    ext v
    simp [LinearEquiv.conj_apply]
  rw [hconj, LinearMap.trace_conj']

section RigidMotion

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

/-- **Covariance of the derivative under a rigid motion.** For a linear isometric equivalence `O`,
the transported field `y ↦ O u(O⁻¹ (y - c))` has derivative `O Du(x) O⁻¹` at `O x + c`. No
regularity of `u` is needed. -/
theorem LinearIsometryEquiv.fderiv_rigidMotion [CompleteSpace F] [CompleteSpace G]
    (O : F ≃ₗᵢ[ℝ] G) (u : F → F) (c : G) (x : F) :
    fderiv ℝ (fun y => O (u (O.symm (y - c)))) (O x + c) = O.conjStarAlgEquiv (fderiv ℝ u x) := by
  have h := O.toContinuousLinearEquiv.fderiv_comp_comp_symm_sub O.toContinuousLinearEquiv u c x
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm] at h
  rw [h, LinearIsometryEquiv.conjStarAlgEquiv_apply]

/-- **Invariance of the divergence under a rigid motion.** For a linear isometric equivalence `O`,
the transported field `y ↦ O u(O⁻¹ (y - c))` has divergence `div u (x)` at `O x + c`. No
regularity of `u` is needed. -/
theorem LinearIsometryEquiv.trace_fderiv_rigidMotion (O : F ≃ₗᵢ[ℝ] G) (u : F → F) (c : G)
    (x : F) :
    LinearMap.trace ℝ G (fderiv ℝ (fun y => O (u (O.symm (y - c)))) (O x + c)) =
      LinearMap.trace ℝ F (fderiv ℝ u x) :=
  O.toContinuousLinearEquiv.trace_fderiv_comp_comp_symm_sub u c x

end RigidMotion

/-- **A compact part of a fibre of regular points is finite.** If every point of `s ∩ f⁻¹(y)` is a
point where `f` has an antilipschitz derivative, for instance an invertible derivative between
spaces of the same finite dimension, then each of these points is isolated in the fibre, so
`s ∩ f⁻¹(y)` is finite as soon as it is compact. -/
theorem IsCompact.finite_inter_preimage_of_hasFDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} {f' : E → E →L[𝕜] F} {s : Set E} {y : F}
    (hK : IsCompact (s ∩ f ⁻¹' {y})) (hf : ∀ x ∈ s ∩ f ⁻¹' {y}, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ s ∩ f ⁻¹' {y}, ∃ C, AntilipschitzWith C (f' x)) : (s ∩ f ⁻¹' {y}).Finite :=
  hK.finite (isDiscrete_iff_nhdsNE.2 fun x hx ↦ inf_principal_eq_bot.2
    (((hf x hx).eventually_ne (hf' x hx)).mono fun _ hz hzK ↦ hz (hzK.2.trans hx.2.symm)))

/-- **The nondegenerate points of a fibre in a compact set are finite.** If `f` is continuous on
a compact set `K` and its derivative is invertible at every point of `K ∩ f⁻¹(y)`, then
`K ∩ f⁻¹(y)` is finite. By `differentiableAt_of_isInvertible_fderiv`, an invertible `fderiv` is a
genuine derivative, so this is `IsCompact.finite_inter_preimage_of_hasFDerivAt`. -/
theorem IsCompact.finite_inter_preimage_of_isInvertible_fderiv
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {K : Set E} {y : F}
    (hK : IsCompact K) (hc : ContinuousOn f K)
    (hinv : ∀ x ∈ K ∩ f ⁻¹' {y}, (fderiv 𝕜 f x).IsInvertible) : (K ∩ f ⁻¹' {y}).Finite := by
  have hclosed : IsClosed (K ∩ f ⁻¹' {y}) :=
    hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  refine (hK.of_isClosed_subset hclosed inter_subset_left).finite_inter_preimage_of_hasFDerivAt
    (fun x hx ↦ (differentiableAt_of_isInvertible_fderiv (hinv x hx)).hasFDerivAt) fun x hx ↦ ?_
  obtain ⟨L, hL⟩ := hinv x hx
  rw [← hL]
  exact ⟨_, L.antilipschitzWith⟩

/-- A fibre of a curve in a compact set is finite when the curve is continuous on the set
and its derivative is nonzero at every point of the fibre. -/
theorem IsCompact.finite_inter_preimage_of_deriv_ne_zero {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : 𝕜 → F} {K : Set 𝕜} {y : F}
    (hK : IsCompact K) (hc : ContinuousOn f K)
    (hne : ∀ x ∈ K ∩ f ⁻¹' {y}, deriv f x ≠ 0) : (K ∩ f ⁻¹' {y}).Finite := by
  have hclosed := hc.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := y))
  refine (hK.of_isClosed_subset hclosed inter_subset_left).finite (isDiscrete_iff_nhdsNE.2 ?_)
  intro x hx
  exact inf_principal_eq_bot.2
    (((differentiableAt_of_deriv_ne_zero (hne x hx)).hasDerivAt.eventually_ne (c := y)
      (hne x hx)).mono fun _ hz hzK ↦ hz hzK.2)

/-- **A compact fibre of regular points is finite.** If every point of the fibre of `f` over `y`
is a point where `f` has an antilipschitz derivative, for instance an invertible derivative between
spaces of the same finite dimension, then each of these points is isolated in the fibre, so a
compact fibre is finite. -/
theorem IsCompact.finite_of_hasFDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f' : E → E →L[𝕜] F} {y : F} (hK : IsCompact (f ⁻¹' {y}))
    (hf : ∀ x ∈ f ⁻¹' {y}, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ f ⁻¹' {y}, ∃ C, AntilipschitzWith C (f' x)) : (f ⁻¹' {y}).Finite := by
  simpa using IsCompact.finite_inter_preimage_of_hasFDerivAt (s := univ) (by simpa using hK)
    (by simpa using hf) (by simpa using hf')
