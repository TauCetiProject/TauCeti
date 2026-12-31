/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.ChernNumber
public import TauCeti.Analysis.PDE.SeibergWitten.Reducible
import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Loop
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods
import TauCeti.Geometry.Manifold.Topology

/-!
# The zero perturbation on `(ℝ / pℤ) × Y` is off the wall

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, with an arbitrary
Riemannian metric. Let `κ ∈ H²(X; ℤ)` be pulled back from `Y` and let `e ∈ H²(X; ℤ)` be a label,
with determinant class `l = 2e - κ` and dimension `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩`. This file proves
that if `e` is not pulled back from `Y` and `d(e) ≥ 0`, then the Seiberg–Witten equations have no
reducible solution for any perturbation `η` in an `L²` neighbourhood of zero.

As in `TauCeti.Analysis.PDE.SeibergWitten.Product.ChernNumber`, the determinant line is the line
`P ×_χ ℂ` of a character `χ` of the structure group of a principal bundle `P → X`, and
`F = c_χ(A)` is its real curvature form for a connection `A` on `P`. A reducible solution for the
perturbation `η` is a connection with `F⁺ = η`.

* If `F` is exact, then `l` vanishes on `H₂(X; ℤ)` by Chern–Weil theory, in particular on the tori
  over the loops of `Y`. So `l` is pulled back from `Y`, and with it `e`
  (in the namespace `TauCeti.SeibergWitten`,
  `curvaturePairing_notMem_exactForms_of_notMem_range_singularCohomologyMap_snd_addCircle`).
* Also `∫_X F ∧ F = 16 π² d(e) ≥ 0`. A nonzero class of nonnegative square is off the wall of every
  metric: `∫_X |F⁺|² vol` is bounded below by a positive constant for all connections `A`
  (in the namespace `TauCeti.SeibergWitten`,
  `exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing_addCircle_prod`),
  and perturbations of smaller energy have no reducible solutions
  (`TauCeti.SeibergWitten.exists_pos_forall_selfDualPart_curvaturePairing_ne_addCircle_prod`).
* When `d(e) > 0` the constant can be chosen independently of the metric:
  `16 π² d(e) ≤ ∫_X |F⁺|² vol` (in the namespace `TauCeti.SeibergWitten`,
  `mul_le_integralTopForm_inner_selfDualPart_curvaturePairing_addCircle_prod`).

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697, Theorem A.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory MulOpposite
open TauCeti.PrincipalBundle
open scoped ContDiff Manifold Real

-- As in `TauCeti.AlgebraicTopology.Cohomology.AddCircle`: for `k = ℤ`, instance search would
-- otherwise find the `ℤ`-linear structure `Linear.preadditiveIntLinear` of a preadditive category.
attribute [local instance 1100] ModuleCat.instLinear

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.SeibergWitten

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] [IsManifold I ∞ Y]
  {p : ℝ} [Fact (0 < p)]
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

/-- **The curvature form of a label that is not pulled back is not exact.** On `X = (ℝ / pℤ) × Y`,
let `κ ∈ H²(X; ℤ)` be pulled back from `Y` and let the line `P ×_χ ℂ` have first Chern class
`2e - κ`. If `e` is not pulled back from `Y`, then the real curvature form `F = c_χ(A)` of a
connection `A` on `P` is not exact. -/
theorem curvaturePairing_notMem_exactForms_of_notMem_range_singularCohomologyMap_snd_addCircle
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
      (characterFirstChernClass P χ) = (2 : ℤ) • e - κ)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom) :
    hA.curvaturePairing hβ (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) ∉
      exactForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2 := by
  intro hF
  have : PathConnectedSpace Y := I.pathConnectedSpace Y
  refine he <| (two_smul_sub_mem_range_singularCohomologyMap_snd_addCircle_iff hκ).1 <|
    (TopCat.mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularKronecker _).2
      fun γ ↦ ?_
  -- The periods of the exact form `F` vanish, and they are `-2π` times the values of `2e - κ`.
  have h := (IsConnectionForm.closedFormHomologyPeriod_curvaturePairing_groupLieAlgebraWeight
    hβ hA χ _).symm.trans (DFunLike.congr_fun
      ((mem_exactForms_iff_closedFormHomologyPeriod_eq_zero
        ⟨_, hA.isClosed_curvaturePairing.mem_closedForms⟩).1 hF)
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) (TopCat.of Y) 1 1 2 rfl
        (AddCircle.fundamentalClass p)
        (ContinuousMap.singularHomologyMap ℤ 1 γ (AddCircle.fundamentalClass 1))))
  rw [hl] at h
  exact Int.cast_eq_zero.1 ((mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left (by positivity))

variable [ChartedSpace E Y] [ChartedSpace (ℝ × E) (AddCircle p × Y)]
  [RiemannianBundle (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]

omit [ConnectedSpace Y] in
/-- **A metric-independent bound for the self-dual curvature energy on `(ℝ / pℤ) × Y`.** Let `Y` be
a closed oriented three-manifold, let `κ ∈ H²(X; ℤ)` be pulled back from `Y`, where
`X = (ℝ / pℤ) × Y` has any Riemannian metric, and let the line `P ×_χ ℂ` have first Chern class
`2e - κ`. The real curvature form `F` of every connection on `P` satisfies
`16 π² d(e) ≤ ∫_X |F⁺|² vol`, where `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩`. -/
theorem mul_le_integralTopForm_inner_selfDualPart_curvaturePairing_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
      (characterFirstChernClass P χ) = (2 : ℤ) • e - κ) :
    16 * π ^ 2 * ((
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        e e -
      (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        κ e : ℤ) : ℝ) ≤
      integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
          ((SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o)
            (hA.curvaturePairing hβ
              (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))).val x)
          ((SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o)
            (hA.curvaturePairing hβ
              (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))).val x) •
              riemannianVolumeForm ((AddCircle.orientation p).prod o) x) := by
  rw [← integralTopForm_wedge_self_curvaturePairing_eq_addCircle_prod hE o hβ hA χ hκ hl,
    SmoothForm.coe_wedge]
  -- `∫ F ∧ F = ∫ |F⁺|² vol - ∫ |F⁻|² vol`.
  exact (SmoothForm.integralTopForm_wedge_self (k := 2) _
    (by simp [compactlySupportedForms_eq_top])).trans_le <| sub_le_self _
      (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg _ _)

/-- **The self-dual curvature energy is bounded below on `(ℝ / pℤ) × Y`.** Let `Y` be a closed
connected three-manifold oriented by `o`, let `X = (ℝ / pℤ) × Y` have any Riemannian metric, let
`κ ∈ H²(X; ℤ)` be pulled back from `Y`, and let the line `P ×_χ ℂ` have first Chern class `2e - κ`.
If `e` is not pulled back from `Y` and `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩ ≥ 0`, then there is an `ε > 0`
such that `ε ≤ ∫_X |F⁺|² vol` for the real curvature form `F` of every connection on `P`. -/
theorem exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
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
        κ e)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom) :
    ∃ ε > 0, ∀ (A : SmoothForm ((𝓘(ℝ).prod I).prod IG) (ManifoldTotalSpace G P) EG 1)
      (hA : IsConnectionForm A),
      ε ≤ integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
          ((SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o)
            (hA.curvaturePairing hβ
              (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))).val x)
          ((SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o)
            (hA.curvaturePairing hβ
              (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)))).val x) •
              riemannianVolumeForm ((AddCircle.orientation p).prod o) x) := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := 𝓘(ℝ).prod I) (IG := IG) (G := G) (P := P)
  exact exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing hβ
    (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) _ hA₀
    (curvaturePairing_notMem_exactForms_of_notMem_range_singularCohomologyMap_snd_addCircle
      hβ hA₀ χ hκ hl he)
    (integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod hE o hβ hA₀ χ hκ hl hd)

/-- **A neighbourhood of the zero perturbation without reducible solutions on `(ℝ / pℤ) × Y`.** In
the situation of
`exists_pos_forall_le_integralTopForm_inner_selfDualPart_curvaturePairing_addCircle_prod`, let `e`
be a label with `d(e) ≥ 0` that is not pulled back from `Y`. There is an `ε > 0` such that for every
perturbation `η` with `∫_X |η|² vol < ε` no connection on `P` has `F⁺ = η`. For `η = 0`, the
unperturbed equations have no reducible solution. -/
theorem exists_pos_forall_selfDualPart_curvaturePairing_ne_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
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
        κ e)
    (he : e ∉ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom) :
    ∃ ε > 0, ∀ η : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) ℝ 2,
      integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2 (η.val x) (η.val x) •
          riemannianVolumeForm ((AddCircle.orientation p).prod o) x) < ε →
      ∀ (A : SmoothForm ((𝓘(ℝ).prod I).prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA : IsConnectionForm A),
        SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o) (hA.curvaturePairing hβ
          (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))) ≠ η := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := 𝓘(ℝ).prod I) (IG := IG) (G := G) (P := P)
  exact exists_pos_forall_selfDualPart_curvaturePairing_ne hβ
    (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) _ hA₀
    (curvaturePairing_notMem_exactForms_of_notMem_range_singularCohomologyMap_snd_addCircle
      hβ hA₀ χ hκ hl he)
    (integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod hE o hβ hA₀ χ hκ hl hd)

end TauCeti.SeibergWitten
