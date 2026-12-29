/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntersectionForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.FirstChernClass
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PoincareDual

/-!
# The curvature form integrates over the Poincaré dual of the first Chern class

Let `P → X` be a smooth principal `G`-bundle over a closed connected oriented four-manifold, `A` a
connection form on `P`, and `χ : G → U(1)` a continuous character with real weight `L_χ`. For every
closed two-form `σ` on `X`, the central curvature form `c_χ(A) = ⟨L_χ, F_A⟩` satisfies

`∫_X c_χ(A) ∧ σ = -2π ∫_{PD(c₁(P ×_χ ℂ))} σ`

(`TauCeti.PrincipalBundle.IsConnectionForm.`
`integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight_eq_neg_mul_areaHom`). In particular,
for a circle bundle and the curvature `F_A = i F`, `∫_X F ∧ σ = -2π ∫_{PD(c₁)} σ`
(`TauCeti.PrincipalBundle.IsConnectionForm.`
`integralTopForm_wedge_circleCurvature_eq_neg_mul_areaHom`). The sign is that of
`c₁ = [(i / 2π) F_A] = -[F] / 2π`. Equivalently, the Poincaré pairing of `[-F]` with a closed
two-form `σ` is `⟨[-F], [σ]⟩ = 2π ∫_{PD(c₁)} σ`
(`TauCeti.PrincipalBundle.IsConnectionForm.poincarePairing_neg_circleCurvature_eq`).

The form `σ` need not have integral periods. For a symplectic form `σ` the integral on the right is
the symplectic area `TauCeti.areaHom σ` of the class of curves dual to the line `P ×_χ ℂ`. The left
side is the pairing through which a connection enters the wall coordinate of the Seiberg–Witten
equations, so this expresses that coordinate by a symplectic area. For the wedge product of two
curvature forms, both representing integral classes, see
`TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.ChernNumber`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight_eq_neg_mul_areaHom`:
  `∫_X c_χ(A) ∧ σ = -2π ∫_{PD(c₁(P ×_χ ℂ))} σ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.`
  `integralTopForm_wedge_circleCurvature_eq_neg_mul_areaHom`: the same for the curvature two-form of
  a circle connection.
* `TauCeti.PrincipalBundle.IsConnectionForm.poincarePairing_neg_circleCurvature_eq`: the same as a
  Poincaré pairing, `⟨[-F], [σ]⟩ = 2π ∫_{PD(c₁)} σ`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §6 and §20.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Module
open scoped ContDiff Manifold Real

namespace TauCeti.PrincipalBundle.IsConnectionForm

-- Cohomology with unit coefficients, in which Poincaré duality is stated, has the `ℤ`-linear
-- structure `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M]

/-- **Chern–Weil against a closed two-form.** Let `P` be a smooth principal `G`-bundle over a closed
connected four-manifold `X` oriented by `o`, `A` a connection form on `P`, and `χ : G → U(1)` a
continuous character. For every closed two-form `σ`, with arbitrary real periods,
`∫_X c_χ(A) ∧ σ = -2π ∫_{PD(c₁(P ×_χ ℂ))} σ`. -/
theorem integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight_eq_neg_mul_areaHom
    {G : Type} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {β : EG →L[ℝ] EG →L[ℝ] EG}
    {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
    [ContMDiffFiberBundle ∞ G P I IG]
    {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hE : finrank ℝ E = 3 + 1) (o : Manifold.Orientation I M (Fin 4))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle) (σ : closedForms I M 2) :
    integralTopForm o (RoughForm.wedge (k := 2) (l := 2)
        (hA.curvaturePairing hβ
          (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val σ.val.val) =
      -(2 * π * areaHom σ ((o.toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P χ)))) := by
  let c : closedForms I M 2 := ⟨hA.curvaturePairing hβ
    (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
    hA.isClosed_curvaturePairing.mem_closedForms⟩
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  -- The form `-c_χ(A) / 2π` represents the first Chern class.
  have h := integralTopForm_wedge_eq_areaHom_secondPoincareDualEquiv hE o (-(2 * π)⁻¹ • c) σ
    ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P χ)) fun y ↦ by
      rw [closedFormHomologyPeriod_smul, AddMonoidHom.smul_apply, smul_eq_mul,
        closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight hβ hA χ y, neg_mul_neg,
        inv_mul_cancel_left₀ h2π]
  rw [← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply, Submodule.coe_smul, map_smul,
    LinearMap.smul_apply, map_smul, smul_eq_mul, neg_mul, neg_eq_iff_eq_neg,
    inv_mul_eq_iff_eq_mul₀ h2π, mul_neg] at h
  rw [← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply]
  exact h

/-- **Chern–Weil for a circle connection against a closed two-form.** Let `P` be a principal circle
bundle over a closed connected four-manifold `X` oriented by `o`, `A` a connection form on `P` with
curvature `F_A = i F`, and `l = c₁(P ×_{U(1)} ℂ)`. For every closed two-form `σ`, with arbitrary
real periods, `∫_X F ∧ σ = -2π ∫_{PD(l)} σ`. -/
theorem integralTopForm_wedge_circleCurvature_eq_neg_mul_areaHom
    {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
    {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    (hE : finrank ℝ E = 3 + 1) (o : Manifold.Orientation I M (Fin 4)) (hA : IsConnectionForm A)
    (σ : closedForms I M 2) :
    integralTopForm o (RoughForm.wedge (k := 2) (l := 2) hA.circleCurvature.val σ.val.val) =
      -(2 * π * areaHom σ ((o.toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ))))) := by
  rw [circleCurvature_def, ← characterFirstChernClass_id]
  exact
    integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight_eq_neg_mul_areaHom hE o _ hA _ σ

/-- **The area of a label by Chern–Weil.** Let `P` be a principal circle bundle over a closed
connected four-manifold `X` oriented by `o`, `A` a connection form on `P` with curvature
`F_A = i F`, and `l = c₁(P ×_{U(1)} ℂ)`. For every closed two-form `σ`, the Poincaré pairing of the
closed form `-F` with `σ` is `⟨[-F], [σ]⟩ = 2π ∫_{PD(l)} σ`. -/
theorem poincarePairing_neg_circleCurvature_eq
    {P : M → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
    [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
    [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
    {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
    (hE : finrank ℝ E = 3 + 1) (o : Manifold.Orientation I M (Fin (2 + 2)))
    (hA : IsConnectionForm A) (σ : closedForms I M 2) :
    poincarePairing I M o
        (deRhamCohomology.mk I 2 ⟨_, neg_mem hA.isClosed_circleCurvature.mem_closedForms⟩)
        (compactlySupportedDeRhamCohomology.mk I 2 ⟨σ.val, (mem_compactlySupportedClosedForms I).2
          ⟨(mem_compactlySupportedForms I).2 (HasCompactSupport.of_compactSpace _), σ.property⟩⟩) =
      2 * π * areaHom σ ((o.toHomologicalOrientation hE).secondPoincareDualEquiv hE rfl
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ)))) := by
  have h := hA.integralTopForm_wedge_circleCurvature_eq_neg_mul_areaHom hE o σ
  rw [← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply] at h
  rw [poincarePairing_mk, ← SmoothForm.coe_wedge, ← SmoothForm.integralTopFormₗ_apply, map_neg,
    LinearMap.neg_apply, map_neg]
  exact neg_eq_iff_eq_neg.2 h

end TauCeti.PrincipalBundle.IsConnectionForm
