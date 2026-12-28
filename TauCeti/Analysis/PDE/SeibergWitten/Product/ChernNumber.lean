/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.Label
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.ChernNumber
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.SpinC
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass

/-!
# The curvature integral of the determinant line on `(ℝ / pℤ) × Y`

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, oriented by the circle
direction followed by `Y`. Consider a label `e ∈ H²(X; ℤ)` and a canonical class `κ` pulled back
from `Y`, so that the determinant class is `l = 2e - κ` and the dimension of the label is
`d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩`. Let the determinant line be the line `P ×_χ ℂ` of a character `χ` of
the structure group of a principal bundle `P → X`, for instance the determinant character of a
`Spinᶜ` structure, and let `F = c_χ(A)` be its real curvature form for a connection `A` on `P`, so
that the curvature of the line is `F_A = i F`. This file proves

`∫_X F ∧ F = 16 π² d(e)`

(`TauCeti.SeibergWitten.integralTopForm_wedge_self_curvaturePairing_eq_addCircle_prod`), and so
`∫_X F ∧ F ≥ 0` when `d(e) ≥ 0`
(`TauCeti.SeibergWitten.integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod`). The
latter is the topological hypothesis of the energy argument for the unperturbed equations on a
product, `TauCeti.SeibergWitten.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`. For a `Spinᶜ`
structure `s` on `X` with `c₁(s) = 2e - κ` it holds for the curvature of every connection on the
determinant circle bundle (`TauCeti.SpinCStructure.`
`integralTopForm_wedge_self_circleCurvature_nonneg_addCircle_prod`).

The proof is Chern–Weil, `∫_X F ∧ F = 4π² ⟨l ⌣ l, [X]⟩`, combined with `[X] = [ℝ / pℤ] × [Y]` and
the computation `l · l = 4 d(e)` for labels on a product.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.2.
-/

public section

noncomputable section

open Bundle CategoryTheory CliffordAlgebra Module MonoidalCategory MulOpposite
open TauCeti.PrincipalBundle TauCeti.PrincipalBundle.IsConnectionForm
open scoped ContDiff Manifold Real

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.SeibergWitten

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] [IsManifold I ∞ Y] [ChartedSpace E Y]
  {p : ℝ} [Fact (0 < p)] [ChartedSpace (ℝ × E) (AddCircle p × Y)]
  {G : Type} {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {β : EG →L[ℝ] EG →L[ℝ] EG}
  {P : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P (𝓘(ℝ).prod I) IG]
  {A : SmoothForm ((𝓘(ℝ).prod I).prod IG) (ManifoldTotalSpace G P) EG 1}
  {e κ : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

/-- **The curvature integral of the determinant line on `(ℝ / pℤ) × Y` is `16 π² d(e)`.** Let `Y` be
a closed connected three-manifold oriented by `o`, orient `X = (ℝ / pℤ) × Y` by the circle direction
followed by `o`, and let `κ ∈ H²(X; ℤ)` be pulled back from `Y`. If the line `P ×_χ ℂ` has first
Chern class `2e - κ`, then the real curvature form `F = c_χ(A)` of a connection `A` on `P` has
`∫_X F ∧ F = 16 π² ⟨e ⌣ e - κ ⌣ e, [X]⟩`. -/
theorem integralTopForm_wedge_self_curvaturePairing_eq_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
      (characterFirstChernClass P χ) = (2 : ℤ) • e - κ) :
    integralTopForm ((AddCircle.orientation p).prod o) (SmoothForm.wedge
        (hA.curvaturePairing hβ (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))
        (hA.curvaturePairing hβ
          (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))).val =
      16 * π ^ 2 * ((
        (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
          e e -
        (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
          κ e : ℤ) : ℝ) := by
  have hY : finrank ℝ E = 2 + 1 := by
    rw [finrank_prod, finrank_self] at hE
    omega
  have h := integralTopForm_wedge_curvaturePairing_groupLieAlgebraWeight hE
    ((AddCircle.orientation p).prod o) hβ hA χ χ
  -- The fundamental class of `X` is `[ℝ / pℤ] × [Y]`, on which `l · l = 4 (e · e - κ · e)`.
  have hX := AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod (p := p) hY o
    hE
  rw [even_two.neg_one_pow, one_zsmul] at hX
  -- The degrees `0 + 1` and `2 + 1` of `hX` are `1` and `3` by definition.
  replace hX := hX.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)
  have hd : (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        ((2 : ℤ) • e - κ) ((2 : ℤ) • e - κ) =
      4 * ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
          e e -
        (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
          κ e) := by
    rw [hX]
    -- The computation on cross products is stated for the space `TopCat.of (AddCircle p) ⊗
    -- TopCat.of Y`, which is by definition `TopCat.of (AddCircle p × Y)`.
    exact singularCupPairing_two_smul_sub_self_addCircle_singularHomologyCross (p := p)
      (Y := TopCat.of Y) (e := e) ((o.toHomologicalOrientation hY).intFundamentalClass hY) hκ
  rw [hl] at h
  rw [h, hd]
  push_cast
  ring

/-- **`∫ F ∧ F ≥ 0` on `(ℝ / pℤ) × Y` when `d(e) ≥ 0`.** In the situation of
`TauCeti.SeibergWitten.integralTopForm_wedge_self_curvaturePairing_eq_addCircle_prod`, if the
dimension `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩` of the label is nonnegative, then so is `∫_X F ∧ F`. This is
the topological hypothesis of `TauCeti.SeibergWitten.`
`interior_eq_zero_and_integralTopForm_wedge_eq_zero_of_diracOperator_eq_zero`. -/
theorem integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
      (characterFirstChernClass P χ) = (2 : ℤ) • e - κ)
    (hd : 0 ≤
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        e e -
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        κ e) :
    0 ≤ integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
        (hA.curvaturePairing hβ
          (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val
        (hA.curvaturePairing hβ
          (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val) := by
  rw [← SmoothForm.coe_wedge,
    integralTopForm_wedge_self_curvaturePairing_eq_addCircle_prod hE o hβ hA χ hκ hl]
  have := Int.cast_nonneg (R := ℝ) hd
  positivity

end TauCeti.SeibergWitten

namespace TauCeti.SpinCStructure

open TauCeti.CliffordAlgebra

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] [IsManifold I ∞ Y] [ChartedSpace E Y]
  {p : ℝ} [Fact (0 < p)] [ChartedSpace (ℝ × E) (AddCircle p × Y)]
  {n : ℕ} [NeZero n] {F : Type*} {V : AddCircle p × Y → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] (s : SpinCStructure F V n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (nondegenerate_realCliffordForm n 0).ne_zero) s.P (𝓘(ℝ).prod I)
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
  {A : SmoothForm ((𝓘(ℝ).prod I).prod (𝓡 1)) (ManifoldTotalSpace Circle
    (spinCDetCircleBundle n (nondegenerate_realCliffordForm n 0).ne_zero s.P))
      (EuclideanSpace ℝ (Fin 1)) 1}
  {e κ : (TopCat.of (AddCircle p × Y)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
    (𝟙_ (ModuleCat.{0} ℤ)) 2}

/-- **`∫ F ∧ F ≥ 0` for the determinant connections of a `Spinᶜ` structure on `(ℝ / pℤ) × Y` when
`d(e) ≥ 0`.** Let `Y` be a closed connected three-manifold oriented by `o`, orient
`X = (ℝ / pℤ) × Y` by the circle direction followed by `o`, and let `s` be a `Spinᶜ` structure over
`X` with `c₁(s) = 2e - κ`, where `κ` is pulled back from `Y` and `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩ ≥ 0`.
Then every connection form `A` on the determinant circle bundle of `s`, with curvature `F_A = i F`,
has `∫_X F ∧ F ≥ 0`. -/
theorem integralTopForm_wedge_self_circleCurvature_nonneg_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2 s.firstChernClass =
      (2 : ℤ) • e - κ)
    (hd : 0 ≤
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        e e -
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        κ e)
    (hA : IsConnectionForm A) :
    0 ≤ integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
      hA.circleCurvature.val hA.circleCurvature.val) := by
  -- `c₁(s)` is the class of the identity character on the determinant circle bundle.
  rw [firstChernClass_eq_lineFirstChernClass_extend, ← characterFirstChernClass_id] at hl
  rw [circleCurvature_def]
  exact SeibergWitten.integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod hE o _ hA _
    hκ hl hd

end TauCeti.SpinCStructure
