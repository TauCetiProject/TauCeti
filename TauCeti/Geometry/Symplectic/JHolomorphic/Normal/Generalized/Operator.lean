/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Quotient
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann.GeneralizedTangent

/-!
# The normal Cauchy–Riemann operator of a pseudoholomorphic curve

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface
into a manifold with a smooth almost complex structure `J`, let `D_u` be its normalized
linearization (`TauCeti.normalizedManifoldCauchyRiemannLinearization`), acting on sections of
`u*TN`, and let `N_u = u*TN ⧸ T_u` be its generalized normal bundle, with the complex structure
`J_N [v] = [J v]` (`TauCeti.generalizedNormalComplexStructure`). The generalized tangent bundle
`T_u` is the image of `du` at regular points and the line of the leading factor of `du` at critical
points, so no immersion hypothesis is made.

This file constructs the *normal Cauchy–Riemann operator*

`D_u^N [ξ] = [D_u ξ]`

on the sections of the complex bundle `(N_u, J_N)`
(`TauCeti.generalizedNormalCauchyRiemannOperator`). It is computed by any lift: if `ξ` is a section
of `u*TN`, `C¹` near `x`, whose class is `ν` near `x`, then `D_u^N ν x = [D_u ξ x]`
(`TauCeti.fiberEquiv_generalizedNormalCauchyRiemannOperator_apply`). Two such lifts differ by a
`C¹` section of `T_u`, whose image under `D_u` takes values in `T_u`, also at critical points
(`TauCeti.normalizedManifoldCauchyRiemannLinearization_apply_mem_generalizedTangentSpace`).
The operator is a real Cauchy–Riemann operator on `(N_u, J_N)` in the sense of McDuff–Salamon,
Definition C.1.5 (`TauCeti.isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator`):
its values are `(0,1)`-forms because `D_u` is complex antilinear at a pseudoholomorphic point and
the quotient map is complex linear, and additivity and the Leibniz rule descend from those of
`D_u` through the quotient map. It is smooth: it sends smooth sections to smooth one-forms
(`TauCeti.contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator`), so on a closed
Riemann surface the Fredholm theory of smooth real Cauchy–Riemann operators applies to it
(`TauCeti.IsRealCauchyRiemannOperator.isFredholm_sobolevSuccL`).

To define the operator on every section, the lift is fixed near each point `x`: the quotient bundle
has fibrewise linear lifts `L y : N_u(y) → T_{u y} N` that are right inverse to the quotient map
near `x` and smooth as a map of total spaces
(`TauCeti.HasLocalContMDiffSubbundleFrames.exists_contMDiffAt_linearMap_mk_eq`), and
`D_u^N ν x` is the class of `D_u (L ν) x`. Since each `L y` is linear, `L (ν + ν') = L ν + L ν'`
and `L (g • ν) = g • L ν` hold exactly, and the lift of a section differentiable at `x` is
differentiable at `x`.

## Main definitions

* `TauCeti.generalizedNormalCauchyRiemannOperator`: the normal Cauchy–Riemann operator `D_u^N` on
  the sections of `(N_u, J_N)`.

## Main results

* `TauCeti.fiberEquiv_generalizedNormalCauchyRiemannOperator_apply`: `D_u^N ν x = [D_u ξ x]` for
  every lift `ξ` of `ν` that is `C¹` near `x`.
* `TauCeti.generalizedNormalProjection_comp_linearizedCauchyRiemannOperator`: the projection to
  `N_u` carries `D_u ξ` to `D_u^N` of the projection of `ξ`, for sections `ξ` of `u^*(TN, J)` that
  are `C¹` near the point.
* `TauCeti.isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator`: `D_u^N` is a real
  Cauchy–Riemann operator on `(N_u, J_N)`.
* `TauCeti.contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator`: `D_u^N` sends
  smooth sections to smooth one-forms.

## References

* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), §3.3 (the generalized normal bundle and its operator).
* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §2 (the normal Cauchy–Riemann operator).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real linear Cauchy–Riemann operators).
-/

public section

noncomputable section

open Bundle Filter Module ContinuousLinearMap
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

local notation "V" => ((u : S → N) *ᵖ (TangentSpace I))

/-- The fibres `T_{u x} N ⧸ T_u(x)` of the generalized normal bundle. -/
local notation "Q" =>
  fun x : S ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x

/-- The complex structure `J_N` of the generalized normal bundle. -/
local notation "K" => generalizedNormalComplexStructure hJu hne

/-- The model fibre `ℝ^(dim N - 2)` of the generalized normal bundle. -/
local notation "R" => Fin (finrank ℝ E - 2) → ℝ

/-- The domain of the linear lift of the generalized normal bundle chosen near `x`. -/
private def liftDomain (x : S) : Set S :=
  (exists_contMDiffAt_linearMap_mk_eq_generalizedNormalPrebundle hJu hne x).choose

/-- The linear lift of the generalized normal bundle chosen near `x`. -/
private def lift (x : S) : Π y, Q y →ₗ[ℝ] V y :=
  (exists_contMDiffAt_linearMap_mk_eq_generalizedNormalPrebundle hJu hne x).choose_spec.2.2.choose

private theorem lift_spec (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    IsOpen (liftDomain hJu hne x) ∧ x ∈ liftDomain hJu hne x ∧
      (∀ y ∈ liftDomain hJu hne x, ∀ w, Submodule.Quotient.mk (lift hJu hne x y w) = w) ∧
      ∀ p : TotalSpace R Q, p.proj ∈ liftDomain hJu hne x →
        ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
          (fun p ↦ (⟨p.proj, lift hJu hne x p.proj p.snd⟩ : TotalSpace E V)) p :=
  have h := (exists_contMDiffAt_linearMap_mk_eq_generalizedNormalPrebundle hJu hne x).choose_spec
  ⟨h.1, h.2.1, h.2.2.choose_spec⟩

/-- The lift of a section of the generalized normal bundle that is `C¹` at a point of the domain
of the lift is `C¹` there. -/
private theorem contMDiffAt_lift {x y : S} (hy : y ∈ liftDomain hJu hne x) {s : Π y, Q y}
    (hs : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) 1
        (fun y ↦ TotalSpace.mk' R (E := Q) y (s y)) y) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (lift hJu hne x y (s y))) y := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  exact ((lift_spec hJu hne x).2.2.2 ⟨y, s y⟩ hy).of_le (by simp) |>.comp y hs

/-- The lift of a section of the generalized normal bundle that is differentiable at a point of
the domain of the lift is differentiable there. -/
private theorem mdifferentiableAt_lift {x y : S} (hy : y ∈ liftDomain hJu hne x) {s : Π y, Q y}
    (hs : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R))
        (fun y ↦ TotalSpace.mk' R (E := Q) y (s y)) y) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (lift hJu hne x y (s y))) y := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  exact ((lift_spec hJu hne x).2.2.2 ⟨y, s y⟩ hy).mdifferentiableAt (by simp) |>.comp y hs

/-- **The normal Cauchy–Riemann operator** `D_u^N [ξ] = [D_u ξ]` of a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface, on the sections of its generalized
normal bundle `N_u = u*TN ⧸ T_u` with the complex structure `J_N [v] = [J v]`. At `x` it is the
class modulo `T_u` of the normalized linearization `D_u` of `u` in the direction of a lift of the
section to `u*TN`, fixed near `x`. On sections that are `C¹` near `x` its value is
`[D_u ξ x]` for every lift `ξ` that is `C¹` near `x`
(`TauCeti.fiberEquiv_generalizedNormalCauchyRiemannOperator_apply`), and it is a real
Cauchy–Riemann operator
(`TauCeti.isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator`). -/
def generalizedNormalCauchyRiemannOperator :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (Π x, (generalizedNormalComplexStructure hJu hne).Fiber x) →
      Π x : S, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (generalizedNormalComplexStructure hJu hne).Fiber x :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  fun ν x ↦ (((generalizedNormalComplexStructure hJu hne).fiberEquiv x).symm :
      Q x →L[ℝ] (generalizedNormalComplexStructure hJu hne).Fiber x).comp
    ((generalizedTangentSpace I u x).mkQL.comp
      (normalizedManifoldCauchyRiemannLinearization u J (fun y ↦ lift hJu hne x y
        ((generalizedNormalComplexStructure hJu hne).fiberEquiv y (ν y))) x))

/-- `D_u^N ν x` is the class of `D_u` in the direction of the lift of `ν` chosen near `x`. -/
private theorem fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift
    (ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (generalizedNormalComplexStructure hJu hne).Fiber x) (x : S)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (generalizedNormalComplexStructure hJu hne).fiberEquiv x
        (generalizedNormalCauchyRiemannOperator hJu hne ν x v) =
      Submodule.Quotient.mk (normalizedManifoldCauchyRiemannLinearization u J (fun y ↦
        lift hJu hne x y ((generalizedNormalComplexStructure hJu hne).fiberEquiv y (ν y))) x v) :=
  letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
  letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
  ((generalizedNormalComplexStructure hJu hne).fiberEquiv x).apply_symm_apply _

/-- **The normal operator is computed by any lift.** Let `ν` be a section of the generalized normal
bundle `N_u` and `ξ` a section of `u*TN` that is `C¹` near `x` and whose class modulo `T_u` is `ν`
near `x`. Then `D_u^N ν x = [D_u ξ x]`. -/
theorem fiberEquiv_generalizedNormalCauchyRiemannOperator_apply
    {ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (generalizedNormalComplexStructure hJu hne).Fiber x}
    {ξ : Π y, V y} {x : S}
    (hξ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ξ y)) y)
    (hξν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      ∀ᶠ y in 𝓝 x, Submodule.Quotient.mk (ξ y) =
        (generalizedNormalComplexStructure hJu hne).fiberEquiv y (ν y))
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (generalizedNormalComplexStructure hJu hne).fiberEquiv x
        (generalizedNormalCauchyRiemannOperator hJu hne ν x v) =
      Submodule.Quotient.mk (normalizedManifoldCauchyRiemannLinearization u J ξ x v) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  set s : Π y, Q y := fun y ↦ (K).fiberEquiv y (ν y)
  set ℓ : Π y, V y := fun y ↦ lift hJu hne x y (s y)
  obtain ⟨hU, hxU, hL, -⟩ := lift_spec hJu hne x
  -- Near `x`, the section `s = ν` of `N_u` is `C¹`, as the class of the `C¹` section `ξ`.
  have hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, R)) 1
      (fun y ↦ TotalSpace.mk' R (E := Q) y (s y)) y := by
    filter_upwards [hξ.eventually_nhds, hξν.eventually_nhds] with y hξy hξνy
    exact (((contMDiff_totalSpace_mkQ_generalizedNormalPrebundle hJu hne).of_le
      (mod_cast le_top)).contMDiffAt.comp y hξy.self_of_nhds).congr_of_eventuallyEq
        (hξνy.mono fun y' hy' ↦ by simp only [Function.comp_apply, hy', s])
  -- So its lift `ℓ` is `C¹` near `x`, and `ℓ - ξ` is a `C¹` section of `T_u` near `x`.
  have hℓ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y (ℓ y)) y := by
    filter_upwards [hs, hU.mem_nhds hxU] with y hsy hyU
    exact contMDiffAt_lift hJu hne hyU hsy
  have hη : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y ((ℓ - ξ) y)) y := by
    filter_upwards [hℓ, hξ] with y hℓy hξy
    exact hℓy.sub_section hξy
  have hηT : ∀ᶠ y in 𝓝 x, (ℓ - ξ) y ∈ generalizedTangentSpace I u y := by
    filter_upwards [hξν, hU.mem_nhds hxU] with y hξνy hyU
    exact (Submodule.Quotient.eq _).1 ((hL y hyU _).trans hξνy.symm)
  have hmem := normalizedManifoldCauchyRiemannLinearization_apply_mem_generalizedTangentSpace u J
    hJu hne hη hηT v
  -- `D_u ℓ = D_u ξ + D_u (ℓ - ξ)`, and the second term lies in `T_u`.
  have hsum : normalizedManifoldCauchyRiemannLinearization u J ℓ x =
      normalizedManifoldCauchyRiemannLinearization u J ξ x +
        normalizedManifoldCauchyRiemannLinearization u J (ℓ - ξ) x := by
    rw [← normalizedManifoldCauchyRiemannLinearization_add u J
      (hξ.self_of_nhds.mdifferentiableAt one_ne_zero)
      (hη.self_of_nhds.mdifferentiableAt one_ne_zero), add_sub_cancel]
  have hv : normalizedManifoldCauchyRiemannLinearization u J ℓ x v =
      normalizedManifoldCauchyRiemannLinearization u J ξ x v +
        normalizedManifoldCauchyRiemannLinearization u J (ℓ - ξ) x v :=
    DFunLike.congr_fun hsum v
  rw [fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift]
  exact (Submodule.Quotient.eq _).2 (by rw [sub_eq_iff_eq_add'.2 hv]; exact hmem)

/-- **The projection intertwines `D_u` and `D_u^N`.** For a section `ξ` of `u^*(TN, J)` that is
`C¹` near `x`, the projection of `D_u ξ x` to the generalized normal bundle is `D_u^N` of the
projection of `ξ`, at `x`. -/
theorem generalizedNormalProjection_comp_linearizedCauchyRiemannOperator
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {ξ : Π x, (J.pullbackComplexStructure u).Fiber x} {x : S}
    (hξ : letI := VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber
      ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) 1
        (fun y ↦ TotalSpace.mk' G y (ξ y)) y) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    ((generalizedNormalProjection hJu hne x).restrictScalars ℝ).comp
        (linearizedCauchyRiemannOperator u J ξ x) =
      generalizedNormalCauchyRiemannOperator hJu hne
        (fun y ↦ generalizedNormalProjection hJu hne y (ξ y)) x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (J.pullbackComplexStructure u).Fiber
  -- The underlying section of `u*TN` is `C¹` near `x`, and its class is the projection of `ξ`.
  have hξV : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) 1
      (fun y ↦ TotalSpace.mk' E (E := V) y ((J.pullbackComplexStructure u).fiberEquiv y (ξ y))) y :=
    hξ.mono fun y hy ↦ contMDiffWithinAt_univ.1
      ((J.pullbackComplexStructure u).contMDiffWithinAt_section_fiberEquiv G
        ((J.contMDiffAt_pullbackComplexStructure (u.contMDiff y)).of_le
          (by simp)).contMDiffWithinAt hy.contMDiffWithinAt)
  refine ContinuousLinearMap.ext fun v ↦ ((K).fiberEquiv x).injective ?_
  rw [fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne hξV
      (.of_forall fun y ↦ (fiberEquiv_generalizedNormalProjection hJu hne y (ξ y)).symm),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    fiberEquiv_generalizedNormalProjection, fiberEquiv_linearizedCauchyRiemannOperator_apply]

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G)]

/-- A section of `(N_u, J_N)` differentiable at `x` has a lift, chosen near `x`, that is
differentiable at `x`. -/
private theorem mdifferentiableAt_lift_fiberEquiv
    {ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (K).Fiber x} {x : S}
    (hν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E (E := V) y (lift hJu hne x y ((K).fiberEquiv y (ν y)))) x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  exact mdifferentiableAt_lift hJu hne (lift_spec hJu hne x).2.1
    ((K).mdifferentiableAt_section_fiberEquiv G
      ((contMDiff_generalizedNormalComplexStructure hJu hne x).mdifferentiableAt (by simp)) hν)

/-- The values of the normal operator are `(0,1)`-forms: `D_u` is complex antilinear at `x`, and
the quotient map is complex linear. -/
private theorem isZeroOneForm_generalizedNormalCauchyRiemannOperator
    (ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (K).Fiber x) (x : S) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (ofComplexManifold ℂ S).IsZeroOneForm (generalizedNormalCauchyRiemannOperator hJu hne ν x) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  rw [SmoothAlmostComplexStructure.isZeroOneForm_iff]
  intro v
  set ℓ : Π y, V y := fun y ↦ lift hJu hne x y ((K).fiberEquiv y (ν y))
  have h := (isComplexAntilinear_normalizedManifoldCauchyRiemannLinearization u J ℓ
    (hJu.isPseudoholomorphicAt x)).apply v
  have h' : normalizedManifoldCauchyRiemannLinearization u J ℓ x
      (ofComplexManifold ℂ S x v) = -J.toEndomorphism (u x)
        (normalizedManifoldCauchyRiemannLinearization u J ℓ x v) := by
    rw [ofComplexManifold_apply_tangentSpace]
    exact h
  apply ((K).fiberEquiv x).injective
  rw [map_neg, (K).fiberEquiv_I_smul,
    fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift,
    fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift,
    generalizedNormalComplexStructure_mk, h']
  exact Submodule.Quotient.mk_neg _

/-- The Leibniz rule of the normal operator: both sides are
`g x • D_u^N ν v + ½ (dg v • ν x + dg (i v) • J_N ν x)`, since `J_N² = -1`. -/
private theorem generalizedNormalCauchyRiemannOperator_smul
    {ν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      Π x, (K).Fiber x} {g : S → ℝ} {x : S}
    (hν : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, G)) (fun y ↦ TotalSpace.mk' G y (ν y)) x)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    generalizedNormalCauchyRiemannOperator hJu hne (g • ν) x =
      g x • generalizedNormalCauchyRiemannOperator hJu hne ν x +
        (ofComplexManifold ℂ S).dbarSMulRight g ν x := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  set ℓ : Π y, V y := fun y ↦ lift hJu hne x y ((K).fiberEquiv y (ν y))
  have hsmul : (fun y ↦ lift hJu hne x y ((K).fiberEquiv y ((g • ν) y))) =
      fun y ↦ g y • ℓ y :=
    funext fun y ↦ by rw [Pi.smul_apply', map_smul, map_smul]
  have hℓx : Submodule.Quotient.mk (ℓ x) = (K).fiberEquiv x (ν x) :=
    (lift_spec hJu hne x).2.2.1 x (lift_spec hJu hne x).2.1 _
  -- The quotient map `q`, typed on `T_{u x} N`, where `J` acts; through `q`, `J` becomes `J_N`.
  let q : TangentSpace I (u x) →ₗ[ℝ] Q x := (generalizedTangentSpace I u x).mkQ
  have hq (w : V x) : (Submodule.Quotient.mk w : Q x) = q w := rfl
  have hJN (w : TangentSpace I (u x)) : q (J.toEndomorphism (u x) w) = K x (q w) :=
    (generalizedNormalComplexStructure_mk hJu hne x w).symm
  have key (a w : TangentSpace I (u x)) (b c : ℝ) :
      q (g x • a + (2⁻¹ : ℝ) • (J.toEndomorphism (u x) (c • w) -
        J.toEndomorphism (u x) (b • J.toEndomorphism (u x) w))) =
      g x • q a + (2⁻¹ : ℝ) • (b • q w + c • K x (q w)) := by
    rw [map_add, map_smul, map_smul, map_sub, map_smul, map_smul, map_smul, map_smul, hJN, hJN,
      hJN, (K).apply_apply]
    module
  refine ContinuousLinearMap.ext fun v ↦ ((K).fiberEquiv x).injective ?_
  have hL := sub_eq_iff_eq_add'.1
    (normalizedManifoldCauchyRiemannLinearization_fun_smul u J hg
      (mdifferentiableAt_lift_fiberEquiv hJu hne G hν) v)
  rw [add_apply, smul_apply, map_add, map_smul,
    fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift,
    fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift, hsmul,
    Bundle.ContinuousComplexStructure.fiberEquiv_dbarSMulRight_apply,
    SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace, ← hℓx, hL]
  -- The sums in `hL` are formed in the pullback fibre `(u*TN)_x`, which is `T_{u x} N` by
  -- definition, so `key` applies to them up to that definitional identification.
  rw [hq, hq, hq]
  exact key _ _ _ _

/-- **The normal operator is a real Cauchy–Riemann operator.** For a nonconstant smooth
pseudoholomorphic curve `u` on a connected Riemann surface, into a boundaryless manifold with a
smooth almost complex structure `J`, the normal operator `D_u^N` on the sections of the
generalized normal bundle `(N_u, J_N)` takes values in `(0,1)`-forms, is additive on sections
differentiable at a point, and satisfies the Leibniz rule
`D_u^N (g • ν) = g • D_u^N ν + (∂bar g) ⊗ ν` for real functions `g` differentiable at that point.
The model fibre `G` is any complex space of complex dimension `m - 1`, where `dim N = 2m`. -/
theorem isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    IsRealCauchyRiemannOperator G (ofComplexManifold ℂ S)
      (generalizedNormalCauchyRiemannOperator hJu hne) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  refine ⟨isZeroOneForm_generalizedNormalCauchyRiemannOperator hJu hne,
    fun {ν ν' x} hν hν' ↦ ?_,
    fun hν hg ↦ generalizedNormalCauchyRiemannOperator_smul hJu hne G hν hg⟩
  -- The lift is linear in each fibre, so `D_u^N` inherits additivity from `D_u`.
  have hsum : (fun y ↦ lift hJu hne x y ((K).fiberEquiv y ((ν + ν') y))) =
      (fun y ↦ lift hJu hne x y ((K).fiberEquiv y (ν y))) +
        fun y ↦ lift hJu hne x y ((K).fiberEquiv y (ν' y)) :=
    funext fun y ↦ by rw [Pi.add_apply, map_add, map_add, Pi.add_apply]
  refine ContinuousLinearMap.ext fun v ↦ ((K).fiberEquiv x).injective ?_
  rw [add_apply, map_add, fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift,
    fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift,
    fiberEquiv_generalizedNormalCauchyRiemannOperator_apply_lift, hsum,
    normalizedManifoldCauchyRiemannLinearization_add u J
      (mdifferentiableAt_lift_fiberEquiv hJu hne G hν)
      (mdifferentiableAt_lift_fiberEquiv hJu hne G hν')]
  exact Submodule.Quotient.mk_add _

/-- **The normal operator is smooth.** For a nonconstant smooth pseudoholomorphic curve `u` on a
connected Riemann surface, into a boundaryless manifold with a smooth almost complex structure,
the normal operator `D_u^N` sends smooth sections of the generalized normal bundle `(N_u, J_N)` to
smooth `N_u`-valued one-forms. Near each point, `D_u^N ν` is the class of `D_u` in the direction
of a smooth local lift of `ν`, and taking classes and passing to the complex bundle are smooth
bundle maps. Together with
`TauCeti.isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator`, this is what the
Fredholm theory of smooth real Cauchy–Riemann operators on closed surfaces asks of `D_u^N`. -/
theorem contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    letI := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
    ContMDiffCovariantDerivativeOn G ∞ (generalizedNormalCauchyRiemannOperator hJu hne)
      Set.univ := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := VectorBundle.restrictScalars ℝ ℂ G (K).Fiber
  have := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  refine ⟨fun {ν} hν ↦ ?_⟩
  have hJN := contMDiff_generalizedNormalComplexStructure hJu hne
  -- The section `ν`, read in the real bundle `N_u`, is smooth.
  have hs := (K).contMDiff_section_fiberEquiv G hJN
    ((contMDiffOn_univ.1 hν).of_le le_self_add)
  refine fun b _ ↦ ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨hU, hbU, hL, hLn⟩ := lift_spec hJu hne b
  set ℓ : Π y, V y := fun y ↦ lift hJu hne b y ((K).fiberEquiv y (ν y))
  -- On the domain of the lift chosen near `b`, the lift `ℓ` of `ν` is smooth.
  have hℓ : ∀ y ∈ liftDomain hJu hne b, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E (E := V) y (ℓ y)) y :=
    fun y hy ↦ (hLn ⟨y, _⟩ hy).comp y (hs y)
  have hD := contMDiffAt_normalizedManifoldCauchyRiemannLinearization u J
    (Filter.Eventually.of_forall hJu.isPseudoholomorphicAt)
    (Filter.eventually_of_mem (hU.mem_nhds hbU) hℓ)
  -- Taking classes and passing to the complex bundle are smooth bundle maps.
  have hQ := (contMDiff_hom_bundle_iff (E₁ := V) (E₂ := Q)
    (fun y ↦ (generalizedTangentSpace I u y).mkQL)).2
    (contMDiff_totalSpace_mkQ_generalizedNormalPrebundle hJu hne)
  have hI := (K).contMDiff_hom_fiberEquiv_symm G hJN
  refine ((hI b).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ))
    ((hQ b).clm_bundle_comp (V₁ := TangentSpace 𝓘(ℝ, ℂ)) (V₂ := V) hD)).congr_of_eventuallyEq ?_
  -- Near `b`, `D_u^N ν` is computed by the lift `ℓ`.
  filter_upwards [hU.mem_nhds hbU] with y hy
  refine congrArg (TotalSpace.mk' (ℂ →L[ℝ] G)
    (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] (K).Fiber y) y)
    (ContinuousLinearMap.ext fun v ↦ ((K).fiberEquiv y).injective ?_)
  refine (fiberEquiv_generalizedNormalCauchyRiemannOperator_apply hJu hne
    (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ (hℓ z hz).of_le (by simp))
    (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ hL z hz _) v).trans ?_
  exact (((K).fiberEquiv y).apply_symm_apply _).symm

end TauCeti
