/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.FirstChernClass
public import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.CupProduct

/-!
# Chern numbers of lines on four-manifolds as curvature integrals

Let `P → M` be a smooth principal `G`-bundle over a compact manifold with a connection form `A`, and
let `χ, ψ : G → U(1)` be continuous characters. The central curvature forms `c_χ(A)` and `c_ψ(A)`
are closed two-forms on `M`. Rank-one Chern–Weil says that `c_χ(A) / 2π` has the periods of the
first Chern class of the line `P ×_χ ℂ`. This file proves the corresponding statement for products:
for every class `z ∈ H₄(M; ℤ)`,

`⟨[c_χ(A) ∧ c_ψ(A)], z⟩ = 4π² ⟨c₁(P ×_χ ℂ) ⌣ c₁(P ×_ψ ℂ), z⟩`

(`TauCeti.PrincipalBundle.IsConnectionForm.`
`closedFormHomologyPeriod_wedge_curvaturePairing_groupLieAlgebraWeight`). For a closed connected
oriented four-manifold `X` this is the Chern number formula

`∫_X c_χ(A) ∧ c_ψ(A) = 4π² ⟨c₁(P ×_χ ℂ) ⌣ c₁(P ×_ψ ℂ), [X]⟩`

(`TauCeti.PrincipalBundle.IsConnectionForm.`
`integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight`). The curvature of the connection
induced by `A` on the line `P ×_χ ℂ` is `F = i c_χ(A)`, so for `χ = ψ` and `l = c₁(P ×_χ ℂ)` it
reads `∫_X F ∧ F = -4π² ⟨l ⌣ l, [X]⟩`. This is the normalization used in Seiberg–Witten theory,
where `P` is a `Spinᶜ` structure and `χ` its determinant character.

Both sides are integral: `TauCeti.closedFormHomologyPeriod_wedge_eq_singularCupPairing` compares the
wedge product of closed two-forms representing integral classes with the cup product of the classes
themselves, torsion included.

The first Chern classes, whose coefficients are `ULift ℤ`, are read in unit coefficients through
`TopCat.uliftIntegralCohomologyEquiv`, where the cup pairing `TopCat.singularCupPairing` is defined.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §3 (Chern classes from curvature).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Module CategoryTheory MonoidalCategory AlgebraicTopology
open scoped ContDiff Manifold Real

-- Cohomology with unit coefficients, in which cup pairings are taken, has the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {G : Type} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {β : EG →L[ℝ] EG →L[ℝ] EG}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {P : M → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P I IG]
  {A : SmoothForm (I.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **Rank-one Chern–Weil, for periods.** For a connection form `A` on `P` and a continuous
character `χ : G → U(1)`, the period of the central curvature form `c_χ(A)` on `z ∈ H₂(M; ℤ)` is
`2π ⟨c₁(P ×_χ ℂ), z⟩`. There is no sign, because the period of a two-form is minus its integral
(`TauCeti.areaHom_apply`). -/
theorem closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle) (z : ((singularChains ℤ).obj (TopCat.of M)).homology 2) :
    closedFormHomologyPeriod ⟨hA.curvaturePairing hβ
        (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
        hA.isClosed_curvaturePairing.mem_closedForms⟩ z =
      2 * π * (((TopCat.of M).singularKronecker ℤ 2 ((TopCat.of M).uliftIntegralCohomologyEquiv 2
        (characterFirstChernClass P χ))).hom z : ℤ) := by
  obtain ⟨z, rfl⟩ := (uliftIntHomologyIso (TopCat.of M) 2).toLinearEquiv.surjective z
  have h := areaHom_curvaturePairing_groupLieAlgebraWeight hβ hA χ z
  refine (neg_injective ((areaHom_apply _ _).symm.trans h)).trans ?_
  exact congrArg (fun k : ℤ ↦ 2 * π * (k : ℝ))
    (TopCat.singularKronecker_uliftIntegralCohomologyEquiv (TopCat.of M) 2
      (characterFirstChernClass P χ) z).symm

/-- **Chern–Weil for the product of two first Chern classes.** For a connection form `A` on `P` and
continuous characters `χ, ψ : G → U(1)`, the period of `c_χ(A) ∧ c_ψ(A)` on `z ∈ H₄(M; ℤ)` is
`4π² ⟨c₁(P ×_χ ℂ) ⌣ c₁(P ×_ψ ℂ), z⟩`. -/
theorem closedFormHomologyPeriod_wedge_curvaturePairing_groupLieAlgebraWeight
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ ψ : G →ₜ* Circle) (z : ((singularChains ℤ).obj (TopCat.of M)).homology 4) :
    closedFormHomologyPeriod ⟨SmoothForm.wedge
        (hA.curvaturePairing hβ (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))
        (hA.curvaturePairing hβ (ψ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))),
        SmoothForm.wedge_mem_closedForms hA.isClosed_curvaturePairing.mem_closedForms
          hA.isClosed_curvaturePairing.mem_closedForms⟩ z =
      4 * π ^ 2 * ((TopCat.of M).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl z
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P χ))
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P ψ)) : ℤ) := by
  -- The forms `c_χ(A) / 2π` represent the first Chern classes.
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  let c (χ : G →ₜ* Circle) : closedForms I M 2 := ⟨hA.curvaturePairing hβ
    (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
    hA.isClosed_curvaturePairing.mem_closedForms⟩
  have hc (χ : G →ₜ* Circle) (z : ((singularChains ℤ).obj (TopCat.of M)).homology 2) :
      closedFormHomologyPeriod ((2 * π)⁻¹ • c χ) z =
        (((TopCat.of M).singularKronecker ℤ 2 ((TopCat.of M).uliftIntegralCohomologyEquiv 2
          (characterFirstChernClass P χ))).hom z : ℤ) := by
    rw [closedFormHomologyPeriod_smul]
    refine (congrArg ((2 * π)⁻¹ * ·)
      (closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight hβ hA χ z)).trans ?_
    exact inv_mul_cancel_left₀ h2π _
  rw [← closedFormHomologyPeriod_wedge_eq_singularCupPairing _ _ _ _ (hc χ) (hc ψ) z]
  have hw : (⟨SmoothForm.wedge (c χ).val (c ψ).val,
      SmoothForm.wedge_mem_closedForms (c χ).property (c ψ).property⟩ : closedForms I M 4) =
      (4 * π ^ 2) • ⟨SmoothForm.wedge ((2 * π)⁻¹ • c χ).val ((2 * π)⁻¹ • c ψ).val,
        SmoothForm.wedge_mem_closedForms ((2 * π)⁻¹ • c χ).property
          ((2 * π)⁻¹ • c ψ).property⟩ := Subtype.ext <| by
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_smul]
    rw [show 4 * π ^ 2 * ((2 * π)⁻¹ * (2 * π)⁻¹) = 1 by field_simp; ring, one_smul]
  refine (congrArg (fun φ ↦ closedFormHomologyPeriod φ z) hw).trans ?_
  rw [closedFormHomologyPeriod_smul]
  rfl

/-- **Chern numbers of a closed oriented four-manifold are curvature integrals.** For a connection
form `A` on a principal bundle over a closed connected four-manifold `M` oriented by `o`, and
continuous characters `χ, ψ : G → U(1)`,
`∫_M c_χ(A) ∧ c_ψ(A) = 4π² ⟨c₁(P ×_χ ℂ) ⌣ c₁(P ×_ψ ℂ), [M]⟩`. -/
theorem integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight [ConnectedSpace M]
    [ChartedSpace E M] (hE : finrank ℝ E = 3 + 1) (o : Manifold.Orientation I M (Fin 4))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ ψ : G →ₜ* Circle) :
    integralTopForm o (SmoothForm.wedge
        (hA.curvaturePairing hβ (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))
        (hA.curvaturePairing hβ
          (ψ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))).val =
      4 * π ^ 2 * ((TopCat.of M).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((o.toHomologicalOrientation hE).intFundamentalClass hE)
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P χ))
        ((TopCat.of M).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P ψ)) : ℤ) :=
  (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hE o ⟨_, _⟩).symm.trans
    (closedFormHomologyPeriod_wedge_curvaturePairing_groupLieAlgebraWeight hβ hA χ ψ _)

end TauCeti.PrincipalBundle.IsConnectionForm
