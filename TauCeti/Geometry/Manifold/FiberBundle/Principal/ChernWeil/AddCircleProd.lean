/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.ChernNumber
import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Orthogonal
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.CupProduct
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# Curvature integrals that detect pulled-back Chern classes on `(ℝ / pℤ) × Y`

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, oriented by the circle
direction followed by `Y`. A class `u ∈ H²(X; ℤ)` which is not pulled back from `Y` has a nonzero
cup pairing with a class pulled back from `Y`
(`TauCeti.HomologicalOrientation.`
`mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing`). This file states
that in terms of differential forms: there is a closed two-form `ζ` on `Y` and an integer `n ≠ 0`
such that

`∫_X φ ∧ pr₂^* ζ = n`

for every closed two-form `φ` on `X` that represents `u`
(`TauCeti.exists_integralTopForm_wedge_mpullback_snd_eq_of_notMem_range`). The form `ζ` and the
integer `n` only depend on `u`. For the curvature forms of a line on `X` whose first Chern class is
not pulled back from `Y` this gives an integral `∫_X c_χ(A) ∧ pr₂^* ζ = 2π n ≠ 0`, the same for
every connection `A`
(`TauCeti.PrincipalBundle.exists_integralTopForm_wedge_curvaturePairing_mpullback_snd_eq`).

Since `ι_{∂ₛ} pr₂^* ζ = 0` for the field `∂ₛ` of the circle factor, such an integral bounds the
component `ι_{∂ₛ} c_χ(A)` of the curvature below, uniformly in the connection.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Springer, 1982, §5 and §15.
-/

public section

noncomputable section

open Bundle CategoryTheory Manifold MonoidalCategory Module Real TauCeti.Manifold
open scoped ContDiff Manifold

-- Cohomology with unit coefficients, in which cup pairings are taken, has the `ℤ`-linear structure
-- `ModuleCat.instLinear`; instance search would find `Linear.preadditiveIntLinear`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [PathConnectedSpace Y] [IsManifold I ∞ Y] [ChartedSpace E Y]
  {p : ℝ} [Fact (0 < p)] [ChartedSpace (ℝ × E) (AddCircle p × Y)]

/-- **A class of `(ℝ / pℤ) × Y` which is not pulled back from `Y` is detected by a closed two-form
of `Y`.** Let `Y` be a closed connected three-manifold oriented by `o`, orient `X = (ℝ / pℤ) × Y` by
the circle direction followed by `o`, and let `u ∈ H²(X; ℤ)` be a class that is not pulled back from
`Y`. Then there are a closed two-form `ζ` on `Y` and an integer `n ≠ 0` such that
`∫_X φ ∧ pr₂^* ζ = n` for every closed two-form `φ` on `X` whose periods are the values of `u`. -/
theorem exists_integralTopForm_wedge_mpullback_snd_eq_of_notMem_range
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    {u : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hu : u ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom) :
    ∃ (ζ : closedForms I Y 2) (n : ℤ), n ≠ 0 ∧
      ∀ φ : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2,
        (∀ z, closedFormHomologyPeriod φ z =
          (((TopCat.of (AddCircle p × Y)).singularKronecker ℤ 2 u).hom z : ℤ)) →
        integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
          φ.val.val (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) =
            n := by
  have hY : finrank ℝ E = 2 + 1 := by
    rw [finrank_prod, finrank_self] at hE
    omega
  -- By Poincaré duality on `Y`, a class `v` of `Y` pairs nontrivially with `u`.
  obtain ⟨v, hv⟩ := not_forall.1 (mt ((o.toHomologicalOrientation hY
    ).mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing hY u).2 hu)
  -- A closed form `ζ` on `Y` represents `v`, and `pr₂^* ζ` represents `pr₂^* v`.
  obtain ⟨ζ, hζ⟩ := exists_closedFormHomologyPeriod_eq (I := I) (M := Y) (p := 2)
    ((Int.castAddHom ℝ).comp ((TopCat.of Y).singularKronecker ℤ 2 v).hom.toAddMonoidHom)
  replace hζ (z : ((singularChains ℤ).obj (TopCat.of Y)).homology 2) :
      closedFormHomologyPeriod ζ z = (((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ) :=
    DFunLike.congr_fun hζ z
  refine ⟨ζ, _, hv, fun φ hφ ↦ ?_⟩
  have hθ (z : ((singularChains ℤ).obj (TopCat.of (AddCircle p × Y))).homology 2) :
      closedFormHomologyPeriod
          (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ) z =
        (((TopCat.of (AddCircle p × Y)).singularKronecker ℤ 2
          (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
            (TopCat.of Y)) 2 v)).hom z : ℤ) := by
    rw [closedFormHomologyPeriod_mpullback, hζ,
      ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map]
    exact congrArg (fun g ↦ ((g.hom z : ℤ) : ℝ))
      (TopCat.singularKronecker_naturality (k := ℤ) (CartesianMonoidalCategory.snd
        (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v).symm
  have hX := AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod (p := p) hY o
    hE
  rw [even_two.neg_one_pow, one_zsmul] at hX
  rw [← SmoothForm.coe_wedge]
  refine (closedFormHomologyPeriod_intFundamentalClass_eq_integralTopForm hE
    ((AddCircle.orientation p).prod o) ⟨_, SmoothForm.wedge_mem_closedForms φ.property
      (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).property⟩).symm.trans
    ((closedFormHomologyPeriod_wedge_eq_singularCupPairing _ _ _ _ hφ hθ _).trans
      (congrArg (fun z ↦ (((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl z u (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd
          (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v) : ℤ) : ℝ)) hX))

namespace PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {G : Type} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {β : EG →L[ℝ] EG →L[ℝ] EG}
  {P : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P (𝓘(ℝ).prod I) IG]

/-- **A line on `(ℝ / pℤ) × Y` whose Chern class is not pulled back has a nonzero curvature integral
against `Y`, the same for every connection.** Let `Y` be a closed connected three-manifold oriented
by `o`, orient `X = (ℝ / pℤ) × Y` by the circle direction followed by `o`, and let `P` be a
principal `G`-bundle over `X` and `χ : G → U(1)` a continuous character. If `c₁(P ×_χ ℂ)` is not
pulled back from `Y`, then there are a closed two-form `ζ` on `Y` and an integer `n ≠ 0` such that
`∫_X c_χ(A) ∧ pr₂^* ζ = 2π n` for every connection form `A` on `P`. -/
theorem exists_integralTopForm_wedge_curvaturePairing_mpullback_snd_eq
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (χ : G →ₜ* Circle)
    (hχ : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
        (characterFirstChernClass P χ) ∉
      LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
        (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) 2).hom) :
    ∃ (ζ : closedForms I Y 2) (n : ℤ), n ≠ 0 ∧
      ∀ (A : SmoothForm ((𝓘(ℝ).prod I).prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA : IsConnectionForm A),
        integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
          (hA.curvaturePairing hβ
            (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val
          (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) =
            2 * π * n := by
  obtain ⟨ζ, n, hn, h⟩ := exists_integralTopForm_wedge_mpullback_snd_eq_of_notMem_range hE o hχ
  refine ⟨ζ, n, hn, fun A hA ↦ ?_⟩
  -- The form `c_χ(A) / 2π` represents the first Chern class.
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hA' := h ((2 * π)⁻¹ • ⟨hA.curvaturePairing hβ
    (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
      hA.isClosed_curvaturePairing.mem_closedForms⟩) fun z ↦ by
    rw [closedFormHomologyPeriod_smul, AddMonoidHom.smul_apply, smul_eq_mul,
      IsConnectionForm.closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight hβ hA χ z,
      inv_mul_cancel_left₀ h2π]
  rw [← hA', Submodule.coe_smul, Submodule.coe_smul, RoughForm.wedge_smul_left,
    integralTopForm_smul, mul_inv_cancel_left₀ h2π]

end PrincipalBundle

end TauCeti
