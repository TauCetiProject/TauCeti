/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.CircleEnergy
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SpinC
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass

/-!
# The curvature energy of the determinant connection of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure on a real vector bundle over a closed connected oriented
four-manifold `X`, with a smooth principal bundle, and let `A'` be a connection form on its
determinant circle bundle, with curvature `F_A = i F`. The determinant circle bundle has the first
Chern class `l = c₁(s)` of the `Spinᶜ` structure
(`TauCeti.SpinCStructure.firstChernClass_eq_lineFirstChernClass_extend`), so Chern–Weil for circle
connections gives

`∫_X F ∧ F = 4π² ⟨l ⌣ l, [X]⟩` and `∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨l ⌣ l, [X]⟩`,

the second for a Riemannian metric on `X`, with `F⁺` the self-dual part of `F`. The curvature
equation of the Seiberg–Witten equations prescribes `F⁺`, so the second identity bounds the whole
curvature of a solution.

## Main results

* `TauCeti.SpinCStructure.integralTopForm_wedge_self_circleCurvature`:
  `∫_X F ∧ F = 4π² ⟨l ⌣ l, [X]⟩`.
* `TauCeti.SpinCStructure.integral_inner_circleCurvature_self`:
  `∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨l ⌣ l, [X]⟩`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2–§5.3.
-/

public section

noncomputable section

open Bundle Manifold Module MeasureTheory CliffordAlgebra TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped ContDiff Manifold Real

namespace TauCeti.SpinCStructure

variable {n : ℕ} [NeZero n]

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [CompactSpace B] [ConnectedSpace B] [ChartedSpace EB B]
  {F : Type*} {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) s.P IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle
    (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero s.P))
      (EuclideanSpace ℝ (Fin 1)) 1}

/-- **The curvature square of a determinant connection integrates to a Chern number.** Let `s` be a
`Spinᶜ` structure over a closed connected four-manifold `X` oriented by `om`, and `A'` a connection
form on its determinant circle bundle with curvature `F_A = i F`. Then
`∫_X F ∧ F = 4π² ⟨c₁(s) ⌣ c₁(s), [X]⟩`. -/
theorem integralTopForm_wedge_self_circleCurvature (hE : finrank ℝ EB = 3 + 1)
    (om : Manifold.Orientation IB B (Fin 4)) (hA' : IsConnectionForm A') :
    integralTopForm om (RoughForm.wedge (k := 2) (l := 2)
        hA'.circleCurvature.val hA'.circleCurvature.val) =
      4 * π ^ 2 * ((TopCat.of B).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((om.toHomologicalOrientation hE).intFundamentalClass hE)
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 s.firstChernClass)
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 s.firstChernClass) : ℤ) := by
  rw [firstChernClass_eq_lineFirstChernClass_extend]
  exact hA'.integralTopForm_wedge_self_circleCurvature hE om

variable [MeasurableSpace B] [BorelSpace B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]

local instance : IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := 1) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

/-- **The curvature energy of a determinant connection.** Let `s` be a `Spinᶜ` structure over a
closed connected Riemannian four-manifold `X` oriented by `om`, and `A'` a connection form on its
determinant circle bundle with curvature `F_A = i F`. Then
`∫ |F|² = 2 ∫ |F⁺|² - 4π² ⟨c₁(s) ⌣ c₁(s), [X]⟩`, against the Riemannian volume. -/
theorem integral_inner_circleCurvature_self (hE : finrank ℝ EB = 3 + 1)
    (om : Manifold.Orientation IB B (Fin (2 + 2))) (hA' : IsConnectionForm A') :
    ∫ x, alternatingFormInner (TangentSpace IB x) 2 (hA'.circleCurvature.val x)
        (hA'.circleCurvature.val x) ∂riemannianVolume IB B =
      2 * ∫ x, alternatingFormInner (TangentSpace IB x) 2
        ((SmoothForm.selfDualPart om hA'.circleCurvature).val x)
        ((SmoothForm.selfDualPart om hA'.circleCurvature).val x) ∂riemannianVolume IB B -
      4 * π ^ 2 * ((TopCat.of B).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((om.toHomologicalOrientation hE).intFundamentalClass hE)
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 s.firstChernClass)
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 s.firstChernClass) : ℤ) := by
  rw [firstChernClass_eq_lineFirstChernClass_extend]
  exact hA'.integral_inner_circleCurvature_self hE om

end TauCeti.SpinCStructure
