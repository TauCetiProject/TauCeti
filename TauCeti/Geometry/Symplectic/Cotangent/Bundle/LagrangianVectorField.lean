/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Lagrangian vector field is second order and its motions solve the Euler–Lagrange equations

Let `L : TM → ℝ` be a smooth Lagrangian on a manifold `M`, with Legendre map `FL : TM → T*M`,
energy `E_L(v) = FL(v)(v) - L(v)` and Cartan two-form `ω_L = FL^*ω`
(`TauCeti.cartanTwoForm`), the pullback of the canonical symplectic form `ω = dλ` of `T*M`. The
**Lagrangian vector field** is the Hamiltonian vector field `X_E` of the energy for `ω_L`, that is
`ι_(X_E) ω_L = -dE_L`. This file proves that it is a *second-order* vector field: its base
component at a tangent vector `v` is `v` itself,

`dπ (X_E(v)) = v`,

where `π : TM → M` is the bundle projection
(`TauCeti.IsRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy`). Hence every
integral curve `γ` of `X_E` is the velocity lift `t ↦ (c t, c' t)` of its base curve
`c = π ∘ γ` (`TauCeti.IsRegularLagrangian.eq_curveVelocityLift_of_isMIntegralCurve`, and within
parameter sets `TauCeti.IsRegularLagrangian.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`):
the Lagrangian equations of motion are a second-order equation on `M`.

The proof pairs `X_E(v)` with the vertical vector `u^v` at `v` in a direction `u ∈ T_x M`. Along
the fibre `FL` is the fibre derivative of `L`, so its differential sends `u^v` to the vertical
covector `(Hess_v u)^v`, where `Hess_v` is the fibre Hessian (`TauCeti.fiberHessian`). The
canonical form pairs a tangent vector `ξ` of `T*M` with a vertical covector `β^v` by
`ω(ξ, β^v) = -β(dπ ξ)`, so

`ω_L(X_E(v), u^v) = -Hess_v(u, dπ X_E(v))`

(`TauCeti.eval₂_cartanTwoForm_vertical`), while differentiating `E_L` along the fibre gives
`dE_L(u^v) = Hess_v(u, v)` (`TauCeti.mvfderiv_lagrangianEnergy_vertical`). For a regular
Lagrangian the fibre Hessian is a nondegenerate symmetric form
(`TauCeti.fiberHessian_apply_comm`), so `dπ X_E(v) = v`. Only injectivity of the fibre Hessian
at `v` itself is used (`TauCeti.mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm`).

In every tangent-bundle chart, the integral curves of `X_E`, including local ones, solve the
**Euler–Lagrange equations**
(`TauCeti.IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt`). On a
boundaryless manifold, read the curve in the chart at any `w₀` whose source contains `γ t`, with
coordinates `(q, v)`, and let `ℓ = L ∘ (chart at w₀)⁻¹` be the local Lagrangian. Then `q' = v` and

`d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`.

The hypotheses on the curve and on the regularity of `L` are needed only at `t`, while `L` is still
assumed smooth on all of `TM`: the equations hold at `t` for any curve whose velocity `X` at `t`
satisfies `ι_X ω_L = -dE_L` at `γ t`, provided the fibre Hessian at `γ t` is injective
(`TauCeti.eulerLagrange_extChartAt_of_hasMFDerivAt`).

In the chart at `γ t` itself this is a computation at a single point. There the Legendre map reads
as the Legendre map `(q, u) ↦ (q, ∂_u ℓ(q, u))` of `ℓ`
(`TauCeti.mfderiv_legendreMap_eq_fderiv_linearLegendreMap`), `ω_L` as the pullback of the
canonical form of `E × E'` by its derivative
(`TauCeti.eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap`), and `dE_L` as the derivative of the
local energy (`TauCeti.mvfderiv_lagrangianEnergy_eq_fderiv`). Pairing `ι_(X_E) ω_L = -dE_L` with
horizontal directions then gives the equation
(`TauCeti.eulerLagrange_of_hasDerivAt_of_symplecticForm`). In any other chart it follows from the
invariance of the Euler–Lagrange equations under the change of base coordinates
(`TauCeti.eulerLagrange_of_comp`), whose tangent map is the change of tangent-bundle charts
(`TauCeti.Manifold.extChartAt_tangent_eq_fderiv`): along a curve in `TM`, the equations hold in one
tangent-bundle chart exactly when they hold in any other one around the same point
(`TauCeti.eulerLagrange_extChartAt_iff`).

Conversely, solutions of the Euler–Lagrange equations follow the Lagrangian vector field. If a
curve `γ` in `TM` with velocity `X` at `t` solves the Euler–Lagrange equations at `t` in some
tangent-bundle chart, then `ι_X ω_L = -dE_L` at `γ t`
(`TauCeti.eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt`); no
regularity of `L` is needed for this. The equations transfer to the chart at `γ t`, where pairing
`X` with a tangent vector `W` gives `ω_L(X, W) = -dE_L(W)` by the same computation as before, run
backwards (`TauCeti.symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange`). For a
regular Lagrangian `ω_L` is nondegenerate, so `X` is the value of the Lagrangian vector field at
`γ t` (`TauCeti.IsRegularLagrangian.hasMFDerivAt_of_eulerLagrange_extChartAt`). Hence the integral
curves of `X_E` are exactly the differentiable curves in `TM` solving the Euler–Lagrange equations
in every chart (`TauCeti.IsRegularLagrangian.isMIntegralCurve_iff_eulerLagrange_extChartAt`), and
the velocity lift of a `C²` curve `c` in `M` is an integral curve of `X_E` exactly when `c` solves
the Euler–Lagrange equations in every chart
(`TauCeti.IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange`).

For a hyperregular Lagrangian the Legendre diffeomorphism conjugates `X_E` with the Hamiltonian
vector field `X_H` of `H = E_L ∘ FL⁻¹` on `T*M`
(`TauCeti.IsHyperregularLagrangian.isMIntegralCurve_legendreMap_comp_iff`). So along every
integral curve `δ` of `X_H` the momentum is the Legendre transform of the velocity of the base
curve, `δ(t) = FL(c'(t))` for `c = π ∘ δ`
(`TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLift_of_isMIntegralCurve`, and
within parameter sets
`TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn`):
this is Hamilton's first equation `dq/dt = ∂H/∂p`, in intrinsic form. A `C²` curve `c` in `M`
solves the Euler–Lagrange equations in every chart exactly when its Legendre lift
`t ↦ FL(c t, c' t)` is an integral curve of `X_H`
(`isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange`, in the namespace
`TauCeti.IsHyperregularLagrangian`).

## Main results

* `TauCeti.mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm`: at a tangent vector where the fibre
  Hessian is injective, every vector `X` with `ι_X ω_L = -dE_L` there satisfies `dπ X = v`.
* `TauCeti.IsRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy`: the
  Lagrangian vector field of a smooth regular Lagrangian is second order.
* `TauCeti.IsRegularLagrangian.eq_curveVelocityLift_of_isMIntegralCurve`: its integral curves are
  velocity lifts of their base curves.
* `TauCeti.IsRegularLagrangian.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`: the same within
  parameter sets with unique derivatives.
* `TauCeti.eulerLagrange_extChartAt_iff`: along a curve in `TM`, the Euler–Lagrange equations hold
  in one tangent-bundle chart exactly when they hold in another one around the same point.
* `TauCeti.eulerLagrange_extChartAt_of_hasMFDerivAt`: a curve whose velocity at `t` solves
  `ι_X ω_L = -dE_L` where the fibre Hessian is injective solves the Euler–Lagrange equations at `t`
  in every tangent-bundle chart whose source contains `γ t`.
* `TauCeti.IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt`: local integral
  curves of the Lagrangian vector field solve the Euler–Lagrange equations in every tangent-bundle
  chart.
* `TauCeti.eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt`: the
  velocity `X` at `t` of a curve solving the Euler–Lagrange equations at `t` in some tangent-bundle
  chart satisfies `ι_X ω_L = -dE_L` at `γ t`.
* `TauCeti.IsRegularLagrangian.hasMFDerivAt_of_eulerLagrange_extChartAt`: for a regular
  Lagrangian, that velocity is the value of the Lagrangian vector field.
* `TauCeti.IsRegularLagrangian.isMIntegralCurve_iff_eulerLagrange_extChartAt`: the integral curves
  of the Lagrangian vector field are the differentiable curves in `TM` solving the Euler–Lagrange
  equations in every chart.
* `TauCeti.IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange`: the velocity
  lift of a `C²` curve is an integral curve exactly when the curve solves the Euler–Lagrange
  equations in every chart.
* `TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLift_of_isMIntegralCurve`: along
  a Hamiltonian trajectory of a hyperregular Lagrangian, the momentum is the Legendre transform of
  the base velocity.
* `TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn`:
  the same within parameter sets with unique derivatives.
* `isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange`, in the namespace
  `TauCeti.IsHyperregularLagrangian`: a `C²` curve solves the Euler–Lagrange equations in every
  chart exactly when its Legendre lift is an integral curve of `X_H`.

## References

* R. Abraham, J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.5 (the Lagrangian vector field of a regular Lagrangian is second order).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 7.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 20.10 (a curve solves the Euler–Lagrange equations exactly when its
  Legendre lift solves Hamilton's equations).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}

/-- **The Cartan two-form on vertical vectors.** For a smooth Lagrangian `L`, the Cartan two-form
pairs a tangent vector `X` of `TM` at `v` with the vertical vector `u^v` of direction `u` at `v`
by minus the fibre Hessian: `ω_L(X, u^v) = -Hess_v(u, dπ X)`. -/
theorem eval₂_cartanTwoForm_vertical (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (v : TangentBundle I M) (X : TangentSpace I.tangent v) (u : TangentSpace I v.proj) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X
        ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u) =
      -fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) := by
  -- Name the vertical vector, so that the rewrites below see a tangent vector of `TM`.
  let Y : TangentSpace I.tangent v :=
    ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u)
  -- `dFL` sends the vertical vector `Y` to the vertical covector of `Hess_v u`.
  have hY : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v Y =
      ((0 : E), (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
        ).continuousLinearMapAt ℝ v.proj (fiberHessian L v u)) :=
    mfderiv_legendreMap_vertical hL (by simp) v rfl u
  -- `FL` covers the identity of `M`, so `dFL` keeps the base component of `X`.
  have hX1 : (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v X).1 = X.1 :=
    DFunLike.congr_fun (fst_comp_mfderiv_legendreMap hL (by simp) v) X
  -- The canonical form pairs a tangent vector with a vertical covector by `-β(dπ ξ)`.
  have hω : ∀ a b : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L v),
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) (legendreMap L v) a b =
        a.2 b.1 - b.2 a.1 := fun a b ↦
    (CotangentBundle.eval₂_symplecticForm _ a b).trans
      (strongDualCotangentSymplecticForm_apply a b)
  have h : SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X Y =
      -fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) := by
    rw [← mpullback_legendreMap_symplecticForm hL,
      SmoothForm.eval₂_mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl), hω, hY,
      CotangentBundle.continuousLinearMapAt_trivializationAt_self, Bundle.mfderiv_proj]
    simp only [map_zero, zero_sub]
    -- `fst X` is the base component `X.1` of `X`, viewed in the model `E × E` of `TM`.
    exact congrArg (fun w ↦ -fiberHessian L v u w) hX1
  exact h

/-- **The Lagrangian vector field is second order, pointwise.** At a tangent vector `v` where the
fibre Hessian of a smooth Lagrangian `L` is injective, a tangent vector `X` of `TM` at `v` with
`ω_L(X, ·) = -dE_L` satisfies `dπ X = v`: its base component is `v` itself. -/
theorem mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {v : TangentBundle I M} (hv : Function.Injective (fiberHessian L v))
    {X : TangentSpace I.tangent v}
    (hX : ∀ w, SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X w =
      -mvfderiv I.tangent (lagrangianEnergy L) v w) :
    mfderiv I.tangent I (π E (TangentSpace I)) v X = v.snd := by
  -- Pair `X` with the vertical vector of direction `u`: both sides of `ι_X ω_L = -dE_L` give
  -- minus the fibre Hessian applied to `u`, on `dπ X` and on `v` respectively.
  have key : ∀ u : TangentSpace I v.proj,
      fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) =
        fiberHessian L v u v.snd := fun u ↦
    neg_injective <| (eval₂_cartanTwoForm_vertical hL v X u).symm.trans
      ((hX _).trans (congrArg Neg.neg (mvfderiv_lagrangianEnergy_vertical hL (by simp) v u)))
  -- The fibre Hessian is symmetric, so `Hess (dπ X) = Hess v`, and it is injective.
  refine hv ?_
  ext u
  rw [fiberHessian_apply_comm hL (by simp), key, fiberHessian_apply_comm hL (by simp)]

namespace IsRegularLagrangian

variable (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
  {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
include hreg

/-- **The Lagrangian vector field is second order.** For a smooth regular Lagrangian, every
Hamiltonian vector field `X` of the energy for the Cartan two-form satisfies `dπ (X v) = v`. -/
theorem mfderiv_proj_eq_snd_of_isHamiltonianVectorField
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I)) v (X v) = v.snd :=
  mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm hL (isRegularLagrangian_iff.1 hreg v).injective
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hX v)

/-- **Integral curves of the Lagrangian vector field are velocity lifts, within a parameter
set.** For a smooth regular Lagrangian, an integral curve `γ` on `s` of a Hamiltonian vector field
of the energy for the Cartan two-form is, at each `t ∈ s` where `s` has unique derivatives, the
within-`s` velocity lift of its base curve `c = π ∘ γ`. -/
theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : IsMIntegralCurveOn γ X s) (ht : t ∈ s) :
    γ t = Manifold.curveVelocityLiftWithin I (fun r ↦ (γ r).proj) s t :=
  Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt hs (hγ t ht)
    (hreg.mfderiv_proj_eq_snd_of_isHamiltonianVectorField hL hX (γ t))

/-- **Integral curves of the Lagrangian vector field are velocity lifts.** For a smooth regular
Lagrangian, an integral curve `γ` of a Hamiltonian vector field of the energy for the Cartan
two-form is the velocity lift `t ↦ (c t, c' t)` of its base curve `c = π ∘ γ`. -/
theorem eq_curveVelocityLift_of_isMIntegralCurve
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    γ t = Manifold.curveVelocityLift I (fun s ↦ (γ s).proj) t := by
  rw [← Manifold.curveVelocityLiftWithin_univ]
  exact hreg.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn hL hX uniqueDiffWithinAt_univ
    (hγ.isMIntegralCurveOn _) (Set.mem_univ t)

variable [FiniteDimensional ℝ E]
  [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- **The Lagrangian vector field is second order.** For a smooth regular Lagrangian on a
finite-dimensional boundaryless manifold, the Hamiltonian vector field `X_E` of the energy for the
symplectic Cartan two-form satisfies `dπ (X_E v) = v`. -/
theorem mfderiv_proj_hamiltonianVectorField_lagrangianEnergy (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I)) v
      ((cartanTwoForm L hL).hamiltonianVectorField (lagrangianEnergy L) v) = v.snd :=
  hreg.mfderiv_proj_eq_snd_of_isHamiltonianVectorField hL
    ((hreg.isSymplectic_cartanTwoForm hL).isNondegenerate
      |>.isHamiltonianVectorField_hamiltonianVectorField _) v

end IsRegularLagrangian

namespace IsHyperregularLagrangian

variable [FiniteDimensional ℝ E]
  [BoundarylessManifold I.tangent (TangentBundle I M)]
  (h : IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
include hL

/-- **Hamilton's first equation for a hyperregular Lagrangian, within a parameter set.** Along an
integral curve `δ` on `s` of the Hamiltonian vector field of `H = E_L ∘ FL⁻¹` on `T*M`, at each
`t ∈ s` where `s` has unique derivatives, the covector `δ t` is the Legendre transform of the
within-`s` velocity of the base curve `c = π ∘ δ`. -/
theorem eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian) s)
    (ht : t ∈ s) :
    δ t = legendreMap L (Manifold.curveVelocityLiftWithin I (fun r ↦ (δ r).proj) s t) := by
  -- Pull `δ` back to an integral curve `FL⁻¹ ∘ δ` of the Lagrangian vector field.
  have hγ := h.isMIntegralCurveOn_legendreDiffeomorph_symm_comp hL hδ
  have hproj : (fun r ↦ (((h.legendreDiffeomorph hL).symm ∘ δ) r).proj) = fun r ↦ (δ r).proj :=
    funext fun r ↦ h.proj_legendreDiffeomorph_symm_apply hL (δ r)
  rw [← hproj, ← Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt hs (hγ t ht)
    (h.isRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy hL _)]
  exact (h.legendreMap_legendreDiffeomorph_symm_apply hL (δ t)).symm

/-- **Hamilton's first equation for a hyperregular Lagrangian.** Along an integral curve `δ` of the
Hamiltonian vector field of `H = E_L ∘ FL⁻¹` on `T*M`, the covector `δ t` is the Legendre transform
`FL(c'(t))` of the velocity of the base curve `c = π ∘ δ`. -/
theorem eq_legendreMap_curveVelocityLift_of_isMIntegralCurve {δ : ℝ → CotangentBundle I M}
    (hδ : IsMIntegralCurve δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian))
    (t : ℝ) :
    δ t = legendreMap L (Manifold.curveVelocityLift I (fun s ↦ (δ s).proj) t) := by
  rw [← Manifold.curveVelocityLiftWithin_univ]
  exact h.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn hL uniqueDiffWithinAt_univ
    (hδ.isMIntegralCurveOn _) (Set.mem_univ t)

end IsHyperregularLagrangian

/-! ### The Euler–Lagrange equations in bundle charts -/

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}

variable [I.Boundaryless]

/-- The Euler–Lagrange equations at `t` pass from the tangent-bundle chart at `w₀` to the one at
`w₁`, for a curve continuous at `t` whose value lies in both chart sources. -/
private theorem eulerLagrange_extChartAt_of_eulerLagrange_extChartAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    (hγ : ContinuousAt γ t) {w₀ w₁ : TangentBundle I M}
    (h₀ : γ t ∈ (extChartAt I.tangent w₀).source) (h₁ : γ t ∈ (extChartAt I.tangent w₁).source)
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
      (extChartAt I.tangent w₀ (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₁ (γ s)).1) (extChartAt I.tangent w₁ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₁).symm
          ((extChartAt I.tangent w₁ (γ s)).1, u))) (extChartAt I.tangent w₁ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₁).symm
          (y, (extChartAt I.tangent w₁ (γ t)).2))) (extChartAt I.tangent w₁ (γ t)).1) t := by
  -- Near `t` the coordinates in the chart `Ψ` at `w₀` and in the chart `Φ` at `w₁` are related by
  -- the tangent map of the change of base charts, which carries the equations from `Ψ` to `Φ`.
  set Ψ := extChartAt I.tangent w₀
  set Φ := extChartAt I.tangent w₁
  -- The changes of base charts between the two tangent charts, in both directions.
  set φ := extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm
  set ψ := extChartAt I w₀.proj ∘ (extChartAt I w₁.proj).symm
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ Ψ.source ∧ γ s ∈ Φ.source :=
    hγ.eventually
      (Filter.inter_mem (extChartAt_source_mem_nhds' h₀) (extChartAt_source_mem_nhds' h₁))
  have hΦ : ∀ᶠ s in 𝓝 t, Φ (γ s) = (φ (Ψ (γ s)).1, fderiv ℝ φ (Ψ (γ s)).1 (Ψ (γ s)).2) :=
    hev.mono fun s hs ↦ Manifold.extChartAt_tangent_eq_fderiv hs.1 hs.2
  have hΨ : ∀ᶠ s in 𝓝 t, Ψ (γ s) = (ψ (Φ (γ s)).1, fderiv ℝ ψ (Φ (γ s)).1 (Φ (γ s)).2) :=
    hev.mono fun s hs ↦ Manifold.extChartAt_tangent_eq_fderiv hs.2 hs.1
  have hbase₀ : (γ t).proj ∈ (chartAt H w₀.proj).source :=
    extChartAt_source I w₀.proj ▸ ((Bundle.mem_extChartAt_source_iff w₀ (γ t)).1 h₀).2
  have hbase₁ : (γ t).proj ∈ (chartAt H w₁.proj).source :=
    extChartAt_source I w₁.proj ▸ ((Bundle.mem_extChartAt_source_iff w₁ (γ t)).1 h₁).2
  -- Both changes of base charts are smooth at the relevant points.
  have hψ : ContDiffAt ℝ ∞ ψ (Φ (γ t)).1 := contDiffAt_ext_coord_change_extChartAt hbase₀ hbase₁
  have hφ : ContDiffAt ℝ ∞ φ (Ψ (γ t)).1 := contDiffAt_ext_coord_change_extChartAt hbase₁ hbase₀
  -- The base coordinate in the chart at `w₁` has velocity the fibre coordinate there.
  have hq₁ : HasDerivAt (fun s ↦ (Φ (γ s)).1) (Φ (γ t)).2 t := by
    have h := (hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hq rfl
    rw [hΦ.self_of_nhds]
    exact h.congr_of_eventuallyEq (hΦ.mono fun s hs ↦ congrArg Prod.fst hs)
  refine ⟨hq₁, ?_⟩
  -- The local Lagrangians of the two charts are related by the tangent map of `ψ`.
  refine eulerLagrange_of_comp (L := fun _ ↦ L ∘ Φ.symm) (L' := fun _ ↦ L ∘ Ψ.symm) hq₁
    (hψ.of_le (by norm_num)) ?_ ?_ ?_
  · filter_upwards [hev] with s hs
    exact (Manifold.extChartAt_tangent_symm_eventuallyEq hs.2 hs.1).fun_comp L
  · filter_upwards [hev, hΨ] with s hs hs'
    rw [← hs']
    refine (ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target (n := ∞) ?_
      (Ψ.map_source hs.1)).differentiableAt (by simp)
    rw [Ψ.left_inv hs.1]
    exact hL (γ s)
  · have hEq : (fun s ↦ fderiv ℝ (fun u ↦ (L ∘ Ψ.symm) (ψ (Φ (γ s)).1, u))
        (fderiv ℝ ψ (Φ (γ s)).1 (Φ (γ s)).2)) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (fun u ↦ L (Ψ.symm ((Ψ (γ s)).1, u))) (Ψ (γ s)).2 :=
      hΨ.mono fun s hs ↦ by simp only [hs, Function.comp_apply]
    have ht' := hΨ.self_of_nhds
    rw [Prod.ext_iff] at ht'
    simp only [ht'.1, ht'.2] at hEL
    exact hEL.congr_of_eventuallyEq hEq

/-- **The Euler–Lagrange equations do not depend on the tangent-bundle chart.** Let `L` be a
smooth Lagrangian on a boundaryless manifold and `γ` a curve in `TM`, continuous at `t`, whose value
`γ t` lies in the sources of the tangent-bundle charts at `w₀` and at `w₁`. In the coordinates
`(q s, v s)` of either chart, with local Lagrangian `ℓ = L ∘ (chart)⁻¹`, consider the equations
`q'(t) = v(t)` and `d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`. They hold in the chart at `w₀` exactly
when they hold in the chart at `w₁`. -/
theorem eulerLagrange_extChartAt_iff (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : ContinuousAt γ t) {w₀ w₁ : TangentBundle I M}
    (h₀ : γ t ∈ (extChartAt I.tangent w₀).source) (h₁ : γ t ∈ (extChartAt I.tangent w₁).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t ↔
      HasDerivAt (fun s ↦ (extChartAt I.tangent w₁ (γ s)).1) (extChartAt I.tangent w₁ (γ t)).2 t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₁).symm
            ((extChartAt I.tangent w₁ (γ s)).1, u))) (extChartAt I.tangent w₁ (γ s)).2)
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₁).symm
            (y, (extChartAt I.tangent w₁ (γ t)).2))) (extChartAt I.tangent w₁ (γ t)).1) t :=
  ⟨fun h ↦ eulerLagrange_extChartAt_of_eulerLagrange_extChartAt hL hγ h₀ h₁ h.1 h.2,
    fun h ↦ eulerLagrange_extChartAt_of_eulerLagrange_extChartAt hL hγ h₁ h₀ h.1 h.2⟩

/-- The Euler–Lagrange equations in the tangent-bundle chart at `γ t`, for a curve whose velocity
`X` at `t` solves `ι_X ω_L = -dE_L` at a tangent vector where the fibre Hessian is injective. -/
private theorem eulerLagrange_extChartAt_self_of_hasMFDerivAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    (hv : Function.Injective (fiberHessian L (γ t))) {X : TangentSpace I.tangent (γ t)}
    (hX : ∀ W, SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      -mvfderiv I.tangent (lagrangianEnergy L) (γ t) W)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent (γ t) (γ s)).1)
        (extChartAt I.tangent (γ t) (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent (γ t)).symm
          ((extChartAt I.tangent (γ t) (γ s)).1, u))) (extChartAt I.tangent (γ t) (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent (γ t)).symm
          (y, (extChartAt I.tangent (γ t) (γ t)).2))) (extChartAt I.tangent (γ t) (γ t)).1) t := by
  set Φ := extChartAt I.tangent (γ t)
  have hchart : HasDerivAt (fun s ↦ ((Φ (γ s)).1, (Φ (γ s)).2)) X t :=
    Manifold.hasDerivAt_extChartAt_comp_curve hγ
  -- The base component of `X` is `γ t` itself, which is its own fibre coordinate.
  have hX₁ : X.1 = (Φ (γ t)).2 := by
    have h := mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm hL hv hX
    rw [Bundle.mfderiv_proj] at h
    rw [Manifold.extChartAt_tangent_self_snd, ← h]
    -- `dπ` is the first projection of `E × E`, read on the tangent space of `TM`.
    rfl
  exact eulerLagrange_of_hasDerivAt_of_symplecticForm (L := L ∘ Φ.symm)
    (((hL (γ t)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hX₁ fun W ↦
    (eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap hL (γ t) _ W).symm.trans
      ((hX W).trans (congrArg Neg.neg
        (DFunLike.congr_fun (mvfderiv_lagrangianEnergy_eq_fderiv hL (by simp) (γ t)) W)))

/-- **The Euler–Lagrange equations along a curve, in every tangent-bundle chart around `γ t`.**
Let `L` be a smooth Lagrangian on a boundaryless manifold, and let `γ` be a curve in `TM` whose
velocity `X` at `t` satisfies `ι_X ω_L = -dE_L` at `γ t`, where the fibre Hessian of `L` is
injective. Read `γ` in the tangent-bundle chart at any `w₀` whose source contains `γ t`, with
coordinates `(q s, v s)`, and let `ℓ = L ∘ (chart at w₀)⁻¹` be the local Lagrangian. Then
`q'(t) = v(t)` and `d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`. -/
theorem eulerLagrange_extChartAt_of_hasMFDerivAt (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hv : Function.Injective (fiberHessian L (γ t)))
    {X : TangentSpace I.tangent (γ t)}
    (hX : ∀ W, SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      -mvfderiv I.tangent (lagrangianEnergy L) (γ t) W)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (w₀ : TangentBundle I M) (ht : γ t ∈ (extChartAt I.tangent w₀).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
          ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
          (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t := by
  -- The equations hold in the chart at `γ t`, hence in every chart around `γ t`.
  obtain ⟨hq, hEL⟩ := eulerLagrange_extChartAt_self_of_hasMFDerivAt hL hv hX hγ
  exact (eulerLagrange_extChartAt_iff hL hγ.continuousAt (mem_extChartAt_source _) ht).1 ⟨hq, hEL⟩

/-- **Integral curves of the Lagrangian vector field solve the Euler–Lagrange equations in every
chart.** Let `L` be a smooth regular Lagrangian on a boundaryless manifold, and let `γ` be an
integral curve, defined near `t`, of a Hamiltonian vector field `X` of the energy for the Cartan
two-form. Read `γ` in the tangent-bundle chart at any `w₀` whose source contains `γ t`, with
coordinates `(q s, v s)`, and let `ℓ = L ∘ (chart at w₀)⁻¹` be the local Lagrangian. Then
`q'(t) = v(t)` and `d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`. -/
theorem IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : IsMIntegralCurveAt γ X t) (w₀ : TangentBundle I M)
    (ht : γ t ∈ (extChartAt I.tangent w₀).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
          ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
          (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t :=
  eulerLagrange_extChartAt_of_hasMFDerivAt hL (isRegularLagrangian_iff.1 hreg (γ t)).injective
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hX (γ t)) hγ.hasMFDerivAt w₀ ht

/-! ### Solutions of the Euler–Lagrange equations -/

/-- The Lagrangian equation `ι_X ω_L = -dE_L` at `γ t`, for a curve with velocity `X` at `t` that
solves the Euler–Lagrange equations in the tangent-bundle chart at `γ t`. -/
private theorem eval₂_cartanTwoForm_eq_of_eulerLagrange_extChartAt_self
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    {X : TangentSpace I.tangent (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent (γ t) (γ s)).1)
      (extChartAt I.tangent (γ t) (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent (γ t)).symm
        ((extChartAt I.tangent (γ t) (γ s)).1, u))) (extChartAt I.tangent (γ t) (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent (γ t)).symm
        (y, (extChartAt I.tangent (γ t) (γ t)).2))) (extChartAt I.tangent (γ t) (γ t)).1) t)
    (W : TangentSpace I.tangent (γ t)) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      -mvfderiv I.tangent (lagrangianEnergy L) (γ t) W := by
  set Φ := extChartAt I.tangent (γ t)
  have hchart : HasDerivAt (fun s ↦ ((Φ (γ s)).1, (Φ (γ s)).2)) X t :=
    Manifold.hasDerivAt_extChartAt_comp_curve hγ
  -- In the chart at `γ t`, `ω_L` and `dE_L` are those of the local Lagrangian `L ∘ Φ⁻¹`.
  rw [eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap hL (γ t) X W,
    mvfderiv_lagrangianEnergy_eq_fderiv hL (by simp) (γ t)]
  exact (symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange (L := L ∘ Φ.symm)
    (((hL (γ t)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hq hEL).2 W

/-- **Solutions of the Euler–Lagrange equations solve the Lagrangian equation.** Let `L` be a
smooth Lagrangian on a boundaryless manifold, and let `γ` be a curve in `TM` with velocity `X` at
`t`. Read `γ` in the tangent-bundle chart at any `w₀` whose source contains `γ t`, with coordinates
`(q s, v s)`, and let `ℓ = L ∘ (chart at w₀)⁻¹` be the local Lagrangian. If `q'(t) = v(t)` and
`d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`, then `ι_X ω_L = -dE_L` at `γ t`. No regularity of `L` is
needed. This is the converse of `TauCeti.eulerLagrange_extChartAt_of_hasMFDerivAt`. -/
theorem eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    {X : TangentSpace I.tangent (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (w₀ : TangentBundle I M) (ht : γ t ∈ (extChartAt I.tangent w₀).source)
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
      (extChartAt I.tangent w₀ (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t)
    (W : TangentSpace I.tangent (γ t)) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      -mvfderiv I.tangent (lagrangianEnergy L) (γ t) W := by
  -- The equations pass to the chart at `γ t`, where the Lagrangian equation is a computation at
  -- one point.
  obtain ⟨hq', hEL'⟩ :=
    (eulerLagrange_extChartAt_iff hL hγ.continuousAt ht (mem_extChartAt_source _)).1 ⟨hq, hEL⟩
  exact eval₂_cartanTwoForm_eq_of_eulerLagrange_extChartAt_self hL hγ hq' hEL' W

/-- **Solutions of the Euler–Lagrange equations follow the Lagrangian vector field.** Let `L` be a
smooth regular Lagrangian on a boundaryless manifold modelled on a Banach space, and let `X` be a
Hamiltonian vector field of the energy for the Cartan two-form. Let `γ` be a curve in `TM`,
differentiable at `t`, which solves the Euler–Lagrange equations at `t` in the tangent-bundle chart
at some `w₀` whose source contains `γ t`: in its coordinates `(q s, v s)`, with local Lagrangian
`ℓ = L ∘ (chart at w₀)⁻¹`, `q'(t) = v(t)` and `d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at `t`. Then the
velocity of `γ` at `t` is `X (γ t)`. -/
theorem IsRegularLagrangian.hasMFDerivAt_of_eulerLagrange_extChartAt [CompleteSpace E]
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent γ t)
    (w₀ : TangentBundle I M) (ht : γ t ∈ (extChartAt I.tangent w₀).source)
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
      (extChartAt I.tangent w₀ (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) := by
  have hvel := Manifold.hasMFDerivAt_curveVelocity hγ
  have hY := eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt hL
    hvel w₀ ht hq hEL
  -- The velocity and `X (γ t)` both solve `ι_Y ω_L = -dE_L` at `γ t`, and `ω_L` is nondegenerate.
  suffices h : Manifold.curveVelocity I.tangent γ t = X (γ t) from h ▸ hvel
  refine sub_eq_zero.1 (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
    (hreg.isSymplectic_cartanTwoForm hL).isNondegenerate (γ t) _ fun W ↦ ?_)
  rw [SmoothBundleForm.eval₂_sub_left, hY, SmoothTwoForm.isHamiltonianVectorField_iff.1 hX,
    sub_self]

/-- **The Lagrangian motions are the solutions of the Euler–Lagrange equations.** For a smooth
regular Lagrangian `L` on a boundaryless manifold modelled on a Banach space, and a Hamiltonian
vector field `X` of the energy for the Cartan two-form, a curve `γ` in `TM` is an integral curve of
`X` exactly when it is differentiable and solves the Euler–Lagrange equations in every
tangent-bundle chart: at every `t`, in the coordinates `(q s, v s)` of any chart whose source
contains `γ t`, with local Lagrangian `ℓ`, `q'(t) = v(t)` and `d/dt ∂_v ℓ(q, v) = ∂_q ℓ(q, v)` at
`t`. -/
theorem IsRegularLagrangian.isMIntegralCurve_iff_eulerLagrange_extChartAt [CompleteSpace E]
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} :
    IsMIntegralCurve γ X ↔ MDifferentiable 𝓘(ℝ, ℝ) I.tangent γ ∧
      ∀ (t : ℝ) (w₀ : TangentBundle I M), γ t ∈ (extChartAt I.tangent w₀).source →
        HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
          (extChartAt I.tangent w₀ (γ t)).2 t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t := by
  refine ⟨fun hγ ↦ ⟨fun t ↦ (hγ t).mdifferentiableAt, fun t w₀ ht ↦
      hreg.eulerLagrange_extChartAt_of_isMIntegralCurveAt hL hX (hγ.isMIntegralCurveAt t) w₀ ht⟩,
    fun ⟨hd, hEL⟩ t ↦ ?_⟩
  obtain ⟨hq, hEL⟩ := hEL t (γ t) (mem_extChartAt_source _)
  exact hreg.hasMFDerivAt_of_eulerLagrange_extChartAt hL hX (hd t) (γ t)
    (mem_extChartAt_source _) hq hEL

/-- **The Lagrangian motions are the velocity curves of the solutions of the Euler–Lagrange
equations.** Let `L` be a smooth regular Lagrangian on a boundaryless manifold modelled on a Banach
space, `X` a Hamiltonian vector field of the energy for the Cartan two-form, and `c` a `C²` curve in
`M`. The velocity lift `t ↦ (c t, c' t)` of `c` is an integral curve of `X` exactly when `c` solves
the Euler–Lagrange equations in every chart: for every `t` and every `w₀ ∈ TM` with `c t` in the
source of the chart at `w₀.proj`, the coordinate curve `q = (chart at w₀.proj) ∘ c` and the local
Lagrangian `ℓ = L ∘ (chart at w₀)⁻¹` satisfy `d/dt ∂_v ℓ(q, q') = ∂_q ℓ(q, q')` at `t`. -/
theorem IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange
    [CompleteSpace E] (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 c) :
    IsMIntegralCurve (Manifold.curveVelocityLift I c) X ↔
      ∀ (t : ℝ) (w₀ : TangentBundle I M), c t ∈ (extChartAt I w₀.proj).source →
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            (extChartAt I w₀.proj (c s), u))) (deriv (extChartAt I w₀.proj ∘ c) s))
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, deriv (extChartAt I w₀.proj ∘ c) t))) (extChartAt I w₀.proj (c t))) t := by
  have hcd : MDifferentiable 𝓘(ℝ, ℝ) I c := hc.mdifferentiable (by norm_num)
  rw [hreg.isMIntegralCurve_iff_eulerLagrange_extChartAt hL hX,
    and_iff_right ((hc.contMDiff_curveVelocityLift (m := 1) (by norm_num)).mdifferentiable
      one_ne_zero)]
  refine forall₂_congr fun t w₀ ↦ ?_
  rw [extChartAt_source, TangentBundle.mem_chart_source_iff, Manifold.curveVelocityLift_proj,
    ← extChartAt_source I]
  refine imp_congr_right fun ht ↦ ?_
  set Ψ := extChartAt I.tangent w₀
  set q := extChartAt I w₀.proj ∘ c
  -- Near `t`, the velocity lift reads `(q s, q' s)` in the chart at `w₀`.
  have hev : ∀ᶠ s in 𝓝 t, Ψ (Manifold.curveVelocityLift I c s) = (q s, deriv q s) := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' ht)] with s hs
    exact Manifold.extChartAt_tangent_curveVelocityLift (hcd s) w₀ hs
  have hpos : (fun s ↦ (Ψ (Manifold.curveVelocityLift I c s)).1) =ᶠ[𝓝 t] q :=
    hev.mono fun s hs ↦ congrArg Prod.fst hs
  have hmom : (fun s ↦ fderiv ℝ (fun u ↦ L (Ψ.symm ((Ψ (Manifold.curveVelocityLift I c s)).1, u)))
      (Ψ (Manifold.curveVelocityLift I c s)).2) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u ↦ L (Ψ.symm (q s, u))) (deriv q s) :=
    hev.mono fun s hs ↦ by simp only [hs]
  have hq : HasDerivAt q (deriv q t) t :=
    ((Manifold.hasMFDerivAt_curveVelocity (hcd t)).hasDerivAt_extChartAt_comp
      ht).differentiableAt.hasDerivAt
  rw [hev.self_of_nhds]
  exact ⟨fun h ↦ h.2.congr_of_eventuallyEq hmom.symm,
    fun h ↦ ⟨hq.congr_of_eventuallyEq hpos, h.congr_of_eventuallyEq hmom⟩⟩

namespace IsHyperregularLagrangian

/-- **A curve solves the Euler–Lagrange equations exactly when its Legendre lift solves Hamilton's
equations.** Let `L` be a smooth hyperregular Lagrangian on a finite-dimensional boundaryless
manifold, with Hamiltonian `H = E_L ∘ FL⁻¹` on `T*M`, and let `c` be a `C²` curve in `M`. The
Legendre lift `t ↦ FL(c t, c' t)` of `c` is an integral curve of the Hamiltonian vector field `X_H`
of the canonical symplectic form exactly when `c` solves the Euler–Lagrange equations in every
chart, in the sense of
`TauCeti.IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange`. -/
theorem isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange
    [FiniteDimensional ℝ E] (h : IsHyperregularLagrangian L)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 c) :
    IsMIntegralCurve (legendreMap L ∘ Manifold.curveVelocityLift I c)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian) ↔
      ∀ (t : ℝ) (w₀ : TangentBundle I M), c t ∈ (extChartAt I w₀.proj).source →
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            (extChartAt I w₀.proj (c s), u))) (deriv (extChartAt I w₀.proj ∘ c) s))
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, deriv (extChartAt I w₀.proj ∘ c) t))) (extChartAt I w₀.proj (c t))) t := by
  rw [h.isMIntegralCurve_legendreMap_comp_iff hL]
  exact h.isRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange hL
    ((h.isRegularLagrangian.isSymplectic_cartanTwoForm hL).isNondegenerate
      |>.isHamiltonianVectorField_hamiltonianVectorField _) hc

end IsHyperregularLagrangian

end Chart

end TauCeti
