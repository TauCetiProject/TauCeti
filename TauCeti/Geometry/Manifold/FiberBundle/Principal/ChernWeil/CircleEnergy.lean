/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.ChernNumber
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Measure

/-!
# The curvature energy of a circle connection on a four-manifold

Let `P → M` be a principal circle bundle over a closed connected oriented four-manifold, `A` a
connection form on `P` with curvature `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), and `l = c₁(P ×_{U(1)} ℂ)`. This file
proves

`∫_M F ∧ F = 4π² ⟨l ⌣ l, [M]⟩`,

the case of the identity character of the circle in the Chern number formula of
`TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.ChernNumber`, and deduces, for a
Riemannian metric on `M`,

`∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨l ⌣ l, [M]⟩`,

where `F⁺` is the self-dual part of `F`. So an equation that prescribes `F⁺`, such as the curvature
equation of the Seiberg–Witten equations, controls the whole curvature energy in terms of the
topology of `P`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.integralTopForm_wedge_self_circleCurvature`:
  `∫_M F ∧ F = 4π² ⟨l ⌣ l, [M]⟩`.
* `TauCeti.PrincipalBundle.IsConnectionForm.integral_inner_circleCurvature_self`:
  `∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨l ⌣ l, [M]⟩`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2–§5.3.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University
  Press, 1990, §2.1.4.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Module MeasureTheory
open scoped ContDiff Manifold Real

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]
  {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}

/-- **The curvature square of a circle connection integrates to a Chern number.** Let `P` be a
principal circle bundle over a closed connected four-manifold `M` oriented by `o`, `A` a connection
form on `P` with curvature `F_A = i F`, and `l = c₁(P ×_{U(1)} ℂ)`. Then
`∫_M F ∧ F = 4π² ⟨l ⌣ l, [M]⟩`. -/
theorem integralTopForm_wedge_self_circleCurvature (hE : finrank ℝ E = 3 + 1)
    (o : Manifold.Orientation I M (Fin 4)) (hA : IsConnectionForm A) :
    integralTopForm o (RoughForm.wedge (k := 2) (l := 2)
        hA.circleCurvature.val hA.circleCurvature.val) =
      4 * π ^ 2 * ((TopCat.of M).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((o.toHomologicalOrientation hE).intFundamentalClass hE)
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ)))
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ))) : ℤ) := by
  rw [← SmoothForm.coe_wedge, circleCurvature_def, ← characterFirstChernClass_id]
  exact integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight hE o _ hA _ _

variable [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **The curvature energy of a circle connection from its self-dual part.** Let `P` be a principal
circle bundle over a closed connected Riemannian four-manifold `M` oriented by `o`, `A` a connection
form on `P` with curvature `F_A = i F`, and `l = c₁(P ×_{U(1)} ℂ)`. Then
`∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨l ⌣ l, [M]⟩`, against the Riemannian volume. -/
theorem integral_inner_circleCurvature_self (hE : finrank ℝ E = 3 + 1)
    (o : Manifold.Orientation I M (Fin (2 + 2))) (hA : IsConnectionForm A) :
    ∫ x, alternatingFormInner (TangentSpace I x) 2 (hA.circleCurvature.val x)
        (hA.circleCurvature.val x) ∂riemannianVolume I M =
      2 * ∫ x, alternatingFormInner (TangentSpace I x) 2
        ((SmoothForm.selfDualPart o hA.circleCurvature).val x)
        ((SmoothForm.selfDualPart o hA.circleCurvature).val x) ∂riemannianVolume I M -
      4 * π ^ 2 * ((TopCat.of M).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((o.toHomologicalOrientation hE).intFundamentalClass hE)
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ)))
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ))) : ℤ) := by
  have hc : hA.circleCurvature ∈ compactlySupportedForms I M 2 := by
    rw [compactlySupportedForms_eq_top]
    exact Submodule.mem_top
  rw [SmoothForm.integral_inner_self_eq_two_mul_sub o hc]
  exact congrArg _ (integralTopForm_wedge_self_circleCurvature hE o hA)

end TauCeti.PrincipalBundle.IsConnectionForm
