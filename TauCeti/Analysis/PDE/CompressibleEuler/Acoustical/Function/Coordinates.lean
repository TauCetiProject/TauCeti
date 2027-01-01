/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Function.Frame
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Acoustical coordinates

Let `u` be an acoustical function of a sound-cone field `(c, v)` on `W ⊆ ℝ × E`, with null generator
`L = ∂ₜ + v - c T̂` and transversal `T = κ T̂`. *Angular coordinates* for `u` are functions
`ϑ : ℝ × E → G` with `L ϑ = 0`, constant along the generators, such that `(u, ϑ)` are coordinates
of the time slices. Then `(t, u, ϑ)` are local coordinates of spacetime, the *acoustical
coordinates*, with

* `L = ∂ₜ`;
* `T = ∂ᵤ - Ξᴬ ∂_{ϑᴬ}`, where `Ξ = -T ϑ`;
* `X_A = ∂_{ϑᴬ}` tangent to the sections `S_{t,u} = {t = const, u = const}`;
* `g = -μ (dt ⊗ du + du ⊗ dt) + κ² du ⊗ du + h_AB (dϑᴬ + Ξᴬ du) ⊗ (dϑᴮ + Ξᴮ du)`, with `h` the
  metric induced on the sections.

The angular coordinates take values in any normed space `G`, for example `ℝⁿ⁻¹` for `E = ℝⁿ`, so
`Ξ` is a vector of `G`, the coordinate vector fields `X_A` are a linear map from `G` to spacetime
vectors, and `h` is a bilinear form on `G`. The coordinate vectors at a point are the values of the
inverse of the differential of `(t, u, ϑ)`; on an open set, this is the differential of the inverse
of the coordinate chart, by `exists_openPartialHomeomorph_acousticalCoordinates`.

## Main definitions

* `TauCeti.CompressibleEuler.IsAngularCoordinate`: angular coordinates for an acoustical function.
* `TauCeti.CompressibleEuler.acousticalCoordinates`: the map `(t, u, ϑ)`, and
  `TauCeti.CompressibleEuler.acousticalCoordinatesFDeriv`, its differential.
* `TauCeti.CompressibleEuler.angularField`, `TauCeti.CompressibleEuler.angularShift` and
  `TauCeti.CompressibleEuler.angularMetric`: the coordinate vectors `X`, the shift `Ξ` and the
  metric `h`.

## Main results

* `IsAngularCoordinate.inverse_acousticalCoordinatesFDeriv_eq_nullGenerator`: `∂ₜ = L`.
* `TauCeti.CompressibleEuler.transversal_eq_sub_angularField`: `T = ∂ᵤ - Ξᴬ X_A`.
* `TauCeti.CompressibleEuler.IsAngularCoordinate.acousticalForm_eq`: the metric in acoustical
  coordinates.
* `TauCeti.CompressibleEuler.exists_openPartialHomeomorph_acousticalCoordinates`: `(t, u, ϑ)` are
  local coordinates.
* `TauCeti.CompressibleEuler.isAngularCoordinate_const`: the coordinates of plane sound fronts.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, §2.1.
* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves I*, §2.1.
-/

public section

noncomputable section

open ContinuousLinearMap LinearMap.BilinForm
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

open Acoustical

/-! ### The coordinates and their differential -/

/-- The acoustical coordinates `(t, u, ϑ)`, for a function `u` and angular functions `ϑ`. -/
def acousticalCoordinates {E G : Type*} (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E) : ℝ × ℝ × G :=
  (p.1, u p, ϑ p)

@[simp]
theorem acousticalCoordinates_apply {E G : Type*} (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E) :
    acousticalCoordinates u ϑ p = (p.1, u p, ϑ p) :=
  (rfl)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The differential `(dt, du, dϑ)` within `W` of the acoustical coordinates at `p`. -/
def acousticalCoordinatesFDeriv (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E) :
    ℝ × E →L[ℝ] ℝ × ℝ × G :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod ((fderivWithin ℝ u W p).prod (fderivWithin ℝ ϑ W p))

@[simp]
theorem acousticalCoordinatesFDeriv_apply (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (ϑ : ℝ × E → G)
    (p X : ℝ × E) : acousticalCoordinatesFDeriv W u ϑ p X =
      (X.1, fderivWithin ℝ u W p X, fderivWithin ℝ ϑ W p X) :=
  (rfl)

variable {F : ℝ × E → ℝ × E} {W : Set (ℝ × E)} {u : ℝ × E → ℝ} {ϑ : ℝ × E → G} {p : ℝ × E}

/-- The differential of the acoustical coordinates is `(dt, du, dϑ)`. -/
theorem hasFDerivWithinAt_acousticalCoordinates (hu : DifferentiableWithinAt ℝ u W p)
    (hϑ : DifferentiableWithinAt ℝ ϑ W p) :
    HasFDerivWithinAt (acousticalCoordinates u ϑ) (acousticalCoordinatesFDeriv W u ϑ p) W p :=
  hasFDerivWithinAt_fst.prodMk (hu.hasFDerivWithinAt.prodMk hϑ.hasFDerivWithinAt)

/-- The differential of `(t, u, ϑ)` is invertible when that of `(u, ϑ)` along the time slice is. -/
theorem isInvertible_acousticalCoordinatesFDeriv
    (h : (((fderivWithin ℝ u W p).prod (fderivWithin ℝ ϑ W p)).comp (.inr ℝ ℝ E)).IsInvertible) :
    (acousticalCoordinatesFDeriv W u ϑ p).IsInvertible := by
  rw [acousticalCoordinatesFDeriv, isInvertible_iff_of_fst_comp_eq (fst_comp_prod _ _),
    ← comp_assoc, snd_comp_prod]
  exact h

variable (W u ϑ p) in
/-- The angular coordinate vectors `X_A = ∂_{ϑᴬ}` at `p` of the acoustical coordinates `(t, u, ϑ)`,
as a linear map: `angularField W u ϑ p θ = θᴬ X_A`. -/
def angularField : G →L[ℝ] ℝ × E :=
  (acousticalCoordinatesFDeriv W u ϑ p).inverse.comp
    ((ContinuousLinearMap.inr ℝ ℝ (ℝ × G)).comp (.inr ℝ ℝ G))

/-- The angular coordinate vectors are the values of the inverse differential on `(0, 0, θ)`. -/
theorem angularField_apply (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E) (θ : G) :
    angularField W u ϑ p θ = (acousticalCoordinatesFDeriv W u ϑ p).inverse (0, 0, θ) :=
  (rfl)

variable (W u ϑ p) in
/-- The metric `h` induced on the section `{t = const, u = const}` through `p`, in the angular
coordinates `ϑ`: `h θ θ' = θᴬ θ'ᴮ ⟪X_A, X_B⟫`. -/
def angularMetric : LinearMap.BilinForm ℝ G :=
  (innerₗ E).compl₁₂ ((LinearMap.snd ℝ ℝ E).comp (angularField W u ϑ p).toLinearMap)
    ((LinearMap.snd ℝ ℝ E).comp (angularField W u ϑ p).toLinearMap)

/-- The coefficients of `h` are the inner products of the spatial parts of the angular coordinate
vectors. By `acousticalForm_angularField` they are their products for the
acoustical metric. -/
theorem angularMetric_apply (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E)
    (θ θ' : G) : angularMetric W u ϑ p θ θ' =
      ⟪(angularField W u ϑ p θ).2, (angularField W u ϑ p θ').2⟫ :=
  (rfl)

/-- The induced metric `h` on the sections is symmetric. -/
theorem isSymm_angularMetric (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E) :
    (angularMetric W u ϑ p).IsSymm :=
  ⟨fun θ θ' ↦ by rw [angularMetric_apply, angularMetric_apply, real_inner_comm]⟩

/-! ### The coordinate vectors

These identities at a point need only the invertibility of `(dt, du, dϑ)` there. -/

section Pointwise

variable (h : (acousticalCoordinatesFDeriv W u ϑ p).IsInvertible)

include h

/-- The components of the angular coordinate vector `θᴬ X_A` are `(0, 0, θ)`. -/
theorem acousticalCoordinatesFDeriv_angularField (θ : G) :
    acousticalCoordinatesFDeriv W u ϑ p (angularField W u ϑ p θ) = (0, 0, θ) := by
  rw [angularField_apply, h.self_apply_inverse]

/-- The angular coordinate vectors are tangent to the time slices. -/
@[simp]
theorem angularField_fst (θ : G) : (angularField W u ϑ p θ).1 = 0 := by
  simpa using congr(($(acousticalCoordinatesFDeriv_angularField h θ)).1)

/-- The angular coordinate vectors are tangent to the levels of `u`. -/
@[simp]
theorem fderivWithin_angularField (θ : G) : fderivWithin ℝ u W p (angularField W u ϑ p θ) = 0 := by
  simpa using congr(($(acousticalCoordinatesFDeriv_angularField h θ)).2.1)

/-- The angular coordinate vectors are dual to the angular coordinates: `dϑ (θᴬ X_A) = θ`. -/
@[simp]
theorem fderivWithin_angular_angularField (θ : G) :
    fderivWithin ℝ ϑ W p (angularField W u ϑ p θ) = θ := by
  simpa using congr(($(acousticalCoordinatesFDeriv_angularField h θ)).2.2)

/-- A vector tangent to the section `{t = const, u = const}` is `dϑᴬ X_A`. -/
theorem angularField_fderivWithin {X : ℝ × E} (h₁ : X.1 = 0) (h₂ : fderivWithin ℝ u W p X = 0) :
    angularField W u ϑ p (fderivWithin ℝ ϑ W p X) = X := by
  rw [angularField_apply, h.inverse_apply_eq, acousticalCoordinatesFDeriv_apply, h₁, h₂]

/-- The acoustical metric restricts to `h` on the sections: `g(X_A, X_B) = h_AB`. This holds for
every sound speed `c` and velocity `v`. -/
theorem acousticalForm_angularField (c : ℝ) (v : E) (θ θ' : G) :
    acousticalForm (innerₗ E) c v (angularField W u ϑ p θ) (angularField W u ϑ p θ') =
      angularMetric W u ϑ p θ θ' := by
  simp [angularMetric_apply, angularField_fst h]

/-- The induced metric `h` on the sections is positive definite. -/
theorem angularMetric_self_pos {θ : G} (hθ : θ ≠ 0) : 0 < angularMetric W u ϑ p θ θ := by
  rw [angularMetric_apply, real_inner_self_pos]
  intro h0
  refine hθ ?_
  rw [← fderivWithin_angular_angularField h θ,
    show angularField W u ϑ p θ = 0 from Prod.ext (angularField_fst h θ) h0, map_zero]

end Pointwise

/-! ### The shift and the transversal -/

variable [CompleteSpace E]

variable (W u ϑ p) in
/-- The shift `Ξ = -T ϑ` of the acoustical coordinates `(t, u, ϑ)`, where `T` is the transversal. -/
def angularShift : G :=
  -fderivWithin ℝ ϑ W p (transversal W u p)

theorem angularShift_def (W : Set (ℝ × E)) (u : ℝ × E → ℝ) (ϑ : ℝ × E → G) (p : ℝ × E) :
    angularShift W u ϑ p = -fderivWithin ℝ ϑ W p (transversal W u p) :=
  (rfl)

/-- The shift vanishes where `T ϑ = 0`, for example on an initial slice where the angular
coordinates are chosen constant along the normals of the sections. -/
@[simp]
theorem angularShift_eq_zero_iff :
    angularShift W u ϑ p = 0 ↔ fderivWithin ℝ ϑ W p (transversal W u p) = 0 := by
  rw [angularShift_def, neg_eq_zero]

section Transversal

variable (h : (acousticalCoordinatesFDeriv W u ϑ p).IsInvertible)

include h

/-- **The transversal in acoustical coordinates**: `T = ∂ᵤ - Ξᴬ X_A`. -/
theorem transversal_eq_sub_angularField :
    transversal W u p = (acousticalCoordinatesFDeriv W u ϑ p).inverse (0, 1, 0) -
      angularField W u ϑ p (angularShift W u ϑ p) := by
  have hd : (fderivWithin ℝ u W p).comp (.inr ℝ ℝ E) ≠ 0 := fun h0 ↦ by
    obtain ⟨X, hX⟩ := h.surjective (0, 1, 0)
    simp only [acousticalCoordinatesFDeriv_apply, Prod.mk.injEq] at hX
    have h1 : fderivWithin ℝ u W p (0, X.2) = 0 := by simpa using congr($h0 X.2)
    rw [show ((0 : ℝ), X.2) = X from Prod.ext hX.1.symm rfl, hX.2.1] at h1
    exact one_ne_zero h1
  rw [angularField_apply, ← map_sub, eq_comm, h.inverse_apply_eq,
    acousticalCoordinatesFDeriv_apply, transversal_fst, Acoustical.fderivWithin_transversal hd,
    angularShift_def]
  simp

/-- The transversal is orthogonal to the sections: `g(T, X_A) = 0`. This holds for every sound
speed `c` and velocity `v`. -/
theorem acousticalForm_transversal_angularField (c : ℝ) (v : E) (θ : G) :
    acousticalForm (innerₗ E) c v (transversal W u p) (angularField W u ϑ p θ) = 0 := by
  have h1 : ((0 : ℝ), (angularField W u ϑ p θ).2) = angularField W u ϑ p θ :=
    Prod.ext (angularField_fst h θ).symm rfl
  simp [angularField_fst h, inner_waveNormal_fderivWithin, h1, fderivWithin_angularField h]

end Transversal

/-! ### Angular coordinates -/

/-- `ϑ : ℝ × E → G` are *angular coordinates* on `W` for the function `u` and the sound-cone field
`F = (c, v)`: they are `C¹`, they are constant along the null generators of `u`, `L ϑ = 0`, and
`(u, ϑ)` are coordinates of the time slices to first order. -/
structure IsAngularCoordinate (F : ℝ × E → ℝ × E) (W : Set (ℝ × E)) (u : ℝ × E → ℝ)
    (ϑ : ℝ × E → G) : Prop where
  /-- The angular functions are continuously differentiable on `W`. -/
  contDiffOn : ContDiffOn ℝ 1 ϑ W
  /-- The angular functions are transported by the null generator: `L ϑ = 0`. -/
  fderivWithin_apply_nullGenerator_eq_zero : ∀ p ∈ W,
    fderivWithin ℝ ϑ W p (nullGenerator F W u p) = 0
  /-- The spatial differential of `(u, ϑ)` is invertible. -/
  isInvertible_comp_inr : ∀ p ∈ W,
    (((fderivWithin ℝ u W p).prod (fderivWithin ℝ ϑ W p)).comp (.inr ℝ ℝ E)).IsInvertible

attribute [simp] IsAngularCoordinate.fderivWithin_apply_nullGenerator_eq_zero

namespace IsAngularCoordinate

variable (hϑ : IsAngularCoordinate F W u ϑ) (hp : p ∈ W)

include hϑ hp

/-- The differential `(dt, du, dϑ)` of the acoustical coordinates is invertible. -/
theorem isInvertible_acousticalCoordinatesFDeriv :
    (acousticalCoordinatesFDeriv W u ϑ p).IsInvertible :=
  CompressibleEuler.isInvertible_acousticalCoordinatesFDeriv (hϑ.isInvertible_comp_inr p hp)

variable (hu : IsAcousticalFunction F W u)

include hu

/-- **The generator is the coordinate vector of time**: `L = ∂ₜ` in acoustical coordinates. -/
theorem inverse_acousticalCoordinatesFDeriv_eq_nullGenerator :
    (acousticalCoordinatesFDeriv W u ϑ p).inverse (1, 0, 0) = nullGenerator F W u p := by
  rw [(hϑ.isInvertible_acousticalCoordinatesFDeriv hp).inverse_apply_eq,
    acousticalCoordinatesFDeriv_apply, nullGenerator_fst,
    hu.fderivWithin_apply_nullGenerator_eq_zero hp,
    hϑ.fderivWithin_apply_nullGenerator_eq_zero p hp]

/-- The section part `Y - dt(Y) L - du(Y) T` of a vector has angular components
`dϑᴬ(Y) + du(Y) Ξᴬ`. -/
theorem angularField_add_smul_angularShift (Y : ℝ × E) :
    angularField W u ϑ p (fderivWithin ℝ ϑ W p Y + fderivWithin ℝ u W p Y • angularShift W u ϑ p) =
      Y - Y.1 • nullGenerator F W u p - fderivWithin ℝ u W p Y • transversal W u p := by
  obtain ⟨h₁, h₂⟩ := hu.sub_smul_nullGenerator_sub_smul_transversal hp Y
  rw [← angularField_fderivWithin (hϑ.isInvertible_acousticalCoordinatesFDeriv hp) h₁ h₂]
  simp [hϑ.fderivWithin_apply_nullGenerator_eq_zero p hp, angularShift_def, sub_eq_add_neg]

/-- **The acoustical metric in acoustical coordinates**:

`g = -μ (dt ⊗ du + du ⊗ dt) + κ² du ⊗ du + h_AB (dϑᴬ + Ξᴬ du) ⊗ (dϑᴮ + Ξᴮ du)`. -/
theorem acousticalForm_eq (Y Z : ℝ × E) :
    acousticalForm (innerₗ E) (F p).1 (F p).2 Y Z =
      -mu F W u p * (Y.1 * fderivWithin ℝ u W p Z + fderivWithin ℝ u W p Y * Z.1) +
        frontSpacing W u p ^ 2 * fderivWithin ℝ u W p Y * fderivWithin ℝ u W p Z +
        angularMetric W u ϑ p
          (fderivWithin ℝ ϑ W p Y + fderivWithin ℝ u W p Y • angularShift W u ϑ p)
          (fderivWithin ℝ ϑ W p Z + fderivWithin ℝ u W p Z • angularShift W u ϑ p) := by
  rw [angularMetric_apply, hϑ.angularField_add_smul_angularShift hp hu,
    hϑ.angularField_add_smul_angularShift hp hu]
  exact hu.acousticalForm_eq_frame hp Y Z

end IsAngularCoordinate

/-- **`(t, u, ϑ)` are local coordinates.** Let `u` and `ϑ` be of class `C^m`, `m ≥ 1`, on an open
set `W`, and let the spatial differential of `(u, ϑ)` be invertible at `p ∈ W`, for example because
`ϑ` are angular coordinates for `u`. Near `p` the map `(t, u, ϑ)` is a homeomorphism of open sets
with inverse of class `C^m`, whose differential is the inverse of `(dt, du, dϑ)`. For angular
coordinates of an acoustical function its values on `(1, 0, 0)`, `(0, 1, 0)` and `(0, 0, θ)` are the
coordinate vectors of `IsAngularCoordinate.inverse_acousticalCoordinatesFDeriv_eq_nullGenerator`,
`transversal_eq_sub_angularField` and `angularField_apply`. -/
theorem exists_openPartialHomeomorph_acousticalCoordinates (hW : IsOpen W) (hp : p ∈ W) {m : ℕ∞ω}
    (hm : 1 ≤ m) (hum : ContDiffOn ℝ m u W) (hϑm : ContDiffOn ℝ m ϑ W)
    (hinv : (((fderivWithin ℝ u W p).prod (fderivWithin ℝ ϑ W p)).comp
      (.inr ℝ ℝ E)).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × ℝ × G), p ∈ e.source ∧ e.source ⊆ W ∧
      ⇑e = acousticalCoordinates u ϑ ∧ ContDiffOn ℝ m e.symm e.target ∧
      ∀ q ∈ e.source,
        HasFDerivAt e.symm (acousticalCoordinatesFDeriv W u ϑ q).inverse (e q) := by
  have hm0 : m ≠ 0 := (one_pos.trans_le hm).ne'
  have hd (q : ℝ × E) (hq : q ∈ W) :
      HasFDerivAt (acousticalCoordinates u ϑ) (acousticalCoordinatesFDeriv W u ϑ q) q :=
    (hasFDerivWithinAt_acousticalCoordinates (hum.differentiableOn hm0 q hq)
      (hϑm.differentiableOn hm0 q hq)).hasFDerivAt (hW.mem_nhds hq)
  have hsmooth : ContDiffOn ℝ m (acousticalCoordinates u ϑ) W :=
    contDiffOn_fst.prodMk (hum.prodMk hϑm)
  obtain ⟨A, hA⟩ := isInvertible_acousticalCoordinatesFDeriv hinv
  obtain ⟨e, hcoe, hpe, hes, hsymm⟩ := ContDiffOn.exists_openPartialHomeomorph
    hsmooth hW hp hm (hA.trans (hd p hp).fderiv.symm)
  refine ⟨e, hpe, hes, hcoe, hsymm, fun q hq ↦ ?_⟩
  have hdq : HasFDerivAt e (acousticalCoordinatesFDeriv W u ϑ q) q := hcoe ▸ hd q (hes hq)
  have hds : DifferentiableAt ℝ e.symm (e q) :=
    (hsymm.differentiableOn hm0).differentiableAt (e.open_target.mem_nhds (e.map_source hq))
  rw [← hdq.fderiv, e.inverse_fderiv hq hdq.differentiableAt hds]
  exact hds.hasFDerivAt

/-! ### Plane sound fronts -/

section Plane

variable (c₀ : ℝ) (v₀ : E) {e : E} (t₀ : ℝ)

omit [CompleteSpace E] in
/-- The position relative to the fluid, projected to the front, is a continuous linear map. -/
private theorem planeAngle_eq : (fun q : ℝ × E ↦
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (q.2 - q.1 • v₀)) =
    (ℝ ∙ e)ᗮ.orthogonalProjectionOnto.comp
      (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight v₀) := by
  ext q
  simp

omit [CompleteSpace E] in
/-- The differential within `W` of the angular coordinates of plane sound fronts, the projection of
`x - t v₀` to the hyperplane `eᗮ`, at a point of unique differentiability, is the projection of
`dx - v₀ dt`. -/
theorem fderivWithin_planeAngle_apply (hW : UniqueDiffWithinAt ℝ W p) (X : ℝ × E) :
    fderivWithin ℝ (fun q : ℝ × E ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (q.2 - q.1 • v₀)) W p X =
      (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (X.2 - X.1 • v₀) := by
  rw [planeAngle_eq, ContinuousLinearMap.fderivWithin _ hW, ← planeAngle_eq]

omit [CompleteSpace E] in
/-- For plane sound fronts the spatial differential of `(u, ϑ)` is `x ↦ (-⟪e, x⟫, x - ⟪e, x⟫ e)`, up
to a sign the splitting of `E` into the line of `e` and its orthogonal complement. -/
theorem isInvertible_planeFront_planeAngle_comp_inr (hW : UniqueDiffWithinAt ℝ W p)
    (he : ‖e‖ = 1) :
    (((fderivWithin ℝ (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫) W p).prod
      (fderivWithin ℝ (fun q : ℝ × E ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (q.2 - q.1 • v₀)) W
        p)).comp (.inr ℝ ℝ E)).IsInvertible := by
  refine ⟨(orthogonalLineEquiv e he).symm.trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ _))), ?_⟩
  ext x
  · simp [fderivWithin_planeFront_apply hW]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.prod_apply, fderivWithin_planeAngle_apply v₀ hW]
    simp [Submodule.starProjection_orthogonal,
      Submodule.starProjection_unit_singleton ℝ he]

/-- **Acoustical coordinates of plane sound fronts.** For the constant field `(c₀, v₀)` and the
acoustical function `(⟪v₀, e⟫ + c₀) (t - t₀) - ⟪e, x⟫`, `‖e‖ = 1`, of
`TauCeti.CompressibleEuler.isAcousticalFunction_const`, the orthogonal projection of `x - t v₀` to
the hyperplane `eᗮ` gives angular coordinates. -/
theorem isAngularCoordinate_const (hW : UniqueDiffOn ℝ W) (he : ‖e‖ = 1) :
    IsAngularCoordinate (fun _ ↦ (c₀, v₀)) W (fun q ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫)
      fun q ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (q.2 - q.1 • v₀) where
  contDiffOn := by
    rw [planeAngle_eq]
    exact (ContinuousLinearMap.contDiff _).contDiffOn
  fderivWithin_apply_nullGenerator_eq_zero p hp := by
    rw [nullGenerator_eq (g := -e) fun w ↦ by simp [fderivWithin_planeFront_apply (hW p hp)],
      fderivWithin_planeAngle_apply v₀ (hW p hp)]
    simp [he, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
  isInvertible_comp_inr p hp := isInvertible_planeFront_planeAngle_comp_inr c₀ v₀ t₀ (hW p hp) he

/-- The shift of the acoustical coordinates of plane sound fronts vanishes. -/
theorem angularShift_const (hW : UniqueDiffWithinAt ℝ W p) :
    angularShift W (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫)
      (fun q ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (q.2 - q.1 • v₀)) p = 0 := by
  set u : ℝ × E → ℝ := fun q ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫ with hu
  have hn : waveNormal (fderivWithin ℝ u W p) = -frontSpacing W u p • e :=
      ext_inner_right ℝ fun x ↦ by
    simp [inner_waveNormal_fderivWithin, hu, fderivWithin_planeFront_apply hW, real_inner_smul_left]
  rw [angularShift_eq_zero_iff, fderivWithin_planeAngle_apply v₀ hW]
  simp [hn, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]

omit [CompleteSpace E] in
/-- The sections of plane sound fronts are flat: in the angular coordinates of
`isAngularCoordinate_const` their metric is the inner product of the hyperplane `eᗮ`. -/
theorem angularMetric_const (hW : UniqueDiffWithinAt ℝ W p) (he : ‖e‖ = 1)
    (θ θ' : (ℝ ∙ e)ᗮ) :
    angularMetric W (fun q : ℝ × E ↦ (⟪v₀, e⟫ + c₀) * (q.1 - t₀) - ⟪e, q.2⟫)
      (fun q ↦ (ℝ ∙ e)ᗮ.orthogonalProjectionOnto (q.2 - q.1 • v₀)) p θ θ' = ⟪θ, θ'⟫ := by
  have h (θ : (ℝ ∙ e)ᗮ) := angularField_fderivWithin
    (isInvertible_acousticalCoordinatesFDeriv
      (isInvertible_planeFront_planeAngle_comp_inr c₀ v₀ t₀ hW he)) (X := (0, θ)) rfl (by
      rw [fderivWithin_planeFront_apply hW,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp θ.property]
      simp)
  simp only [fderivWithin_planeAngle_apply v₀ hW, zero_smul, sub_zero,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h
  rw [angularMetric_apply, h, h, Submodule.coe_inner]

end Plane

end TauCeti.CompressibleEuler
