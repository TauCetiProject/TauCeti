/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Product.ChernNumber
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.LightCone
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing
import TauCeti.Geometry.Manifold.SmoothSingular.AddCircleProd.CupPairing
import TauCeti.Geometry.Manifold.SmoothSingular.AddCircleProd.IntersectionForm
import TauCeti.Geometry.Manifold.Topology

/-!
# The chamber of the zero perturbation on `(ℝ / pℤ) × Y` when `b₁(Y) = 1`

Let `Y` be a closed connected oriented three-manifold with `b₁(Y) = 1`, and let `X = (ℝ / pℤ) × Y`,
with an arbitrary Riemannian metric. Then `b₂⁺(X) = 1`
(`TauCeti.deRhamCohomology.sigPos_intersectionForm_addCircle_prod`), so the Seiberg–Witten
invariants of `X` depend on a chamber. This file determines the chamber of the perturbations near
zero.

**The wall coordinate.** As in `TauCeti.Analysis.PDE.SeibergWitten.Product.ChernNumber`, the
determinant line is the line `P ×_χ ℂ` of a character `χ` of the structure group of a principal
bundle `P → X`, its class is `l = 2e - κ` with `κ` pulled back from `Y`, and
`d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩`. A connection `A` on `P` has the real curvature form `F = c_χ(A)`,
with `F_A = i F`, and a real two-form `η` stands for the perturbation `i η`. For a closed self-dual
form `γ` the wall coordinate of `η` is

`w(g, η) = ∫_X ⟨F - η, γ⟩ vol`.

This is the wall coordinate of `TauCeti.Analysis.PDE.SeibergWitten.WallCoordinate`, where the
curvature and the perturbation are represented by the real forms `i F_A = -F` and `-η`. Its value at
`η = 0` is `-2π ⟨l ⌣ [γ], [X]⟩`. The chambers `C₊` and `C₋` are given by `w > 0` and `w < 0`, once
`γ` is chosen in one of the two halves of the cone of classes of positive square.

**The half of the positive cone.** Let `v ∈ H²(Y; ℤ)`, and let `ζ` be a closed two-form on `Y` with
`∫_S ζ = v(S)` for closed oriented surfaces `S`. Since `TauCeti.closedFormHomologyPeriod` is minus
the integral, this says that the periods of `ζ` are the values of `-v`. The half of the cone is
fixed by the condition `∫_X γ ∧ pr₂^* ζ > 0`. If `Y` fibres over the circle `ℝ / ℤ` with closed
fibre and `v` has value one on the fibre, this half contains the class of the symplectic form
`ds ∧ dt + ω` of `X`, whose product with `pr₂^* v` is `p > 0`. Here `s` is the coordinate of
`ℝ / pℤ`, `dt` is the pullback to `Y` of the period-one form on the base `ℝ / ℤ`, and `ω` is a
closed two-form on `Y` that is positive on the fibres.

**The result.** Put `c = ⟨e ⌣ pr₂^* v, [X]⟩`. If `d(e) ≥ 0` and `c ≠ 0`, then for all perturbations
`η` of small `L²` norm the sign of `w(g, η)` is the opposite of the sign of `c`: these perturbations
lie in `C₋` if `c > 0`, and in `C₊` if `c < 0`. A class `v` with `c ≠ 0` exists exactly when `e` is
not pulled back from `Y` (in the namespace `TauCeti.HomologicalOrientation`,
`mem_range_singularCohomologyMap_snd_addCircle_iff_forall_singularCupPairing`).

**The proof.** Chern–Weil theory gives `∫_X F ∧ pr₂^* ζ = -4π c`, as `κ ⌣ pr₂^* v = 0`, and
`∫_X F ∧ F = 16 π² d(e) ≥ 0`. The class of `pr₂^* ζ` has square zero. So `[F]` and `[pr₂^* ζ]` have
nonnegative square, and as `b₂⁺(X) = 1` the sign of `[F] · [γ]` is that of `[F] · [pr₂^* ζ]`. The
estimates of `TauCeti.Geometry.Manifold.DeRham.Harmonic.LightCone` extend this to small `η`.

## Main results

All are in the namespace `TauCeti.SeibergWitten`.

* `integralTopForm_wedge_curvaturePairing_mpullback_snd_eq_addCircle_prod`:
  `∫_X F ∧ pr₂^* ζ = -4π ⟨e ⌣ pr₂^* v, [X]⟩`.
* `sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod`: `sign w(g, η) = -sign c` if
  `d(e) ≥ 0` and `∫ |η|² vol * ∫ |(pr₂^* ζ)⁺|² vol < (2π c)²`.
* `sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod_of_lt`: `sign w(g, η) = -sign c`
  if `∫ |η|² vol < 16 π² d(e)`. The bound `16 π² d(e)` does not depend on the metric.
* `exists_pos_forall_sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod`: if `d(e) ≥ 0`
  and `c ≠ 0`, one `L²` ball about zero lies in the chamber of sign `-sign c`.

## References

* S. Baldridge, *Seiberg–Witten invariants, orbifolds, and circle actions*, Trans. Amer. Math.
  Soc. 355 (2003), 1669–1697.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *The Seiberg–Witten and Gromov invariants*, Math. Res. Lett. 2 (1995), 221–238.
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
  {v : (TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2}
  {ζ : closedForms I Y 2} {γ : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2}
  {η : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) ℝ 2}

/-- Subtracting a class pulled back from `Y` does not change the pairing with a class pulled back
from `Y`: `⟨(2e - κ) ⌣ pr₂^*(-v), [X]⟩ = -2 ⟨e ⌣ pr₂^* v, [X]⟩`. -/
private theorem singularCupPairing_two_smul_sub_snd_neg_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom) :
    (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        ((2 : ℤ) • e - κ) (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd
          (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 (-v)) =
      -(2 * (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE) e
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) 2 v)) := by
  have : PathConnectedSpace Y := I.pathConnectedSpace Y
  have hY : finrank ℝ E = 3 := by
    rw [finrank_prod, finrank_self] at hE
    omega
  -- `hcup` is linear algebra. It is stated for an arbitrary bilinear form `B` so that the rewriting
  -- does not have to unfold the cup pairing and the fundamental class.
  have hcup (B : LinearMap.BilinForm ℤ ((TopCat.of (AddCircle p × Y)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2)) (w) (hw : B κ w = 0) :
      B ((2 : ℤ) • e - κ) w = 2 * B e w := by
    rw [map_sub, LinearMap.sub_apply, hw, sub_zero, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  refine (hcup _ _ ?_).trans ?_
  · obtain ⟨κ', rfl⟩ := hκ
    -- On `[X] = [ℝ / pℤ] × [Y]` classes pulled back from `Y` pair to zero.
    rw [AddCircle.intFundamentalClass_toHomologicalOrientation_orientation_prod_of_finrank_eq_three
      p hY o hE]
    -- The vanishing is stated for the space `TopCat.of (AddCircle p) ⊗ TopCat.of Y`, which is by
    -- definition `TopCat.of (AddCircle p × Y)`.
    exact TopCat.singularCupPairing_snd_snd_addCircle_singularHomologyCross _ κ' (-v)
  · rw [map_neg, ← mul_neg]
    -- A second `rw [map_neg]` fails: the pulled-back class lives on
    -- `TopCat.of (AddCircle p) ⊗ TopCat.of Y`, and the pairing expects a class on
    -- `TopCat.of (AddCircle p × Y)`, which is the same space only by unfolding definitions.
    exact congrArg (2 * ·) (map_neg _ _)

/-- **The curvature paired with a two-form of `Y`.** Let `X = (ℝ / pℤ) × Y`, oriented by the circle
direction followed by the orientation `o` of `Y`, and let the line bundle `P ×_χ ℂ` over `X` have
class `2e - κ`, with `κ` pulled back from `Y`. Let `F = c_χ(A)` be its real curvature form for a
connection `A`, and let `ζ` be a closed two-form on `Y` whose periods are the values of
`-v ∈ H²(Y; ℤ)`, so that its integral over a closed oriented surface is the value of `v`. Then
`∫_X F ∧ pr₂^* ζ = -4π ⟨e ⌣ pr₂^* v, [X]⟩`. -/
theorem integralTopForm_wedge_curvaturePairing_mpullback_snd_eq_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
      (characterFirstChernClass P χ) = (2 : ℤ) • e - κ)
    (hζ : ∀ z, closedFormHomologyPeriod ζ z =
      -(((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ)) :
    integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
        (hA.curvaturePairing hβ
          (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG))).val
        (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) =
      -(4 * π * ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE) e
        (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) 2 v) : ℤ)) := by
  have : PathConnectedSpace Y := I.pathConnectedSpace Y
  have hF := fun z ↦
    hA.closedFormHomologyPeriod_inv_two_pi_smul_curvaturePairing_groupLieAlgebraWeight hβ χ z
  rw [hl] at hF
  -- The forms `F / 2π` and `ζ` represent `2e - κ` and `-v`.
  have h := integralTopForm_wedge_mpullback_snd_eq_singularCupPairing hE o (ζ := ζ) (v := -v) hF
    fun z ↦ (hζ z).trans (by rw [map_neg]; exact (Int.cast_neg _).symm)
  rw [singularCupPairing_two_smul_sub_snd_neg_addCircle_prod hE o hκ,
    ← deRhamCohomology.intersectionForm_mk (k := 2) ((AddCircle.orientation p).prod o),
    (deRhamCohomology.mk _ 2).map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    deRhamCohomology.intersectionForm_mk, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
  rw [h]
  push_cast
  ring

omit [ConnectedSpace Y] [ChartedSpace E Y] [ChartedSpace (ℝ × E) (AddCircle p × Y)] in
/-- The square of a two-form pulled back from the three-manifold `Y` has integral zero. -/
private theorem integralTopForm_wedge_self_mpullback_snd_eq_zero_addCircle_prod
    (o : Manifold.Orientation I Y (Fin 3)) (ζ : closedForms I Y 2) :
    integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
      (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val
      (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) = 0 := by
  rw [← deRhamCohomology.intersectionForm_mk (k := 2), ← deRhamCohomology.map_mk]
  have hE : finrank ℝ E = 3 := o.card_eq.symm.trans (Fintype.card_fin 3)
  exact deRhamCohomology.intersectionForm_map_map_eq_zero_of_finrank_lt _ _ (by omega) _ _

/-- The factor `-4π` between `⟨e ⌣ pr₂^* v, [X]⟩` and `∫_X F ∧ pr₂^* ζ` reverses the sign. -/
private theorem sign_neg_four_pi_mul (c : ℤ) :
    SignType.sign (-(4 * π * (c : ℝ))) = -SignType.sign c := by
  rw [Left.sign_neg, sign_mul, sign_pos (by positivity : 0 < 4 * π), one_mul, sign_intCast]

variable [RiemannianBundle (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod I) ∞ (ℝ × E)
    (fun x : AddCircle p × Y ↦ TangentSpace (𝓘(ℝ).prod I) x)]

/-- **The chamber of a small perturbation when `d(e) ≥ 0`.** Let `Y` be a closed connected
three-manifold with `b₁(Y) = 1`, oriented by `o`, and let `X = (ℝ / pℤ) × Y` carry any Riemannian
metric. Let `F` be the real curvature form of a connection on a line bundle of class `2e - κ`, with
`κ` pulled back from `Y`, and suppose `d(e) = ⟨e ⌣ e - κ ⌣ e, [X]⟩ ≥ 0`. Let `ζ` be a closed
two-form on `Y` whose periods are the values of `-v`, and put `c = ⟨e ⌣ pr₂^* v, [X]⟩`. If the
closed self-dual form `γ` satisfies `∫_X γ ∧ pr₂^* ζ > 0` and the perturbation `η` satisfies
`∫_X |η|² vol * ∫_X |(pr₂^* ζ)⁺|² vol < (2π c)²`, then the wall coordinate `∫_X ⟨F - η, γ⟩ vol` has
the sign of `-c`. -/
theorem sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hY : finrank ℝ (deRhamCohomology I Y 1) = 1)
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
        κ e)
    (hζ : ∀ z, closedFormHomologyPeriod ζ z =
      -(((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ))
    (hγ : γ.val ∈ SmoothForm.selfDualForms (k := 2) ((AddCircle.orientation p).prod o))
    (hγζ : 0 < integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
      γ.val.val (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val))
    (hη : integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
      alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2 (η.val x) (η.val x) •
        riemannianVolumeForm ((AddCircle.orientation p).prod o) x) *
      integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
          ((SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o)
            (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val).val x)
          ((SmoothForm.selfDualPart (k := 2) ((AddCircle.orientation p).prod o)
            (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val).val x) •
          riemannianVolumeForm ((AddCircle.orientation p).prod o) x) <
      (2 * π * ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        e (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) 2 v) : ℤ)) ^ 2) :
    SignType.sign (integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
          ((hA.curvaturePairing hβ
            (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) - η).val x)
          (γ.val.val x) • riemannianVolumeForm ((AddCircle.orientation p).prod o) x)) =
      -SignType.sign ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE
          ).intFundamentalClass hE) e (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd
            (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v)) := by
  have hFζ := integralTopForm_wedge_curvaturePairing_mpullback_snd_eq_addCircle_prod hE o hβ hA χ hκ
    hl hζ
  rw [← sign_neg_four_pi_mul, ← hFζ]
  have hF := integralTopForm_wedge_self_curvaturePairing_nonneg_addCircle_prod hE o hβ hA χ hκ hl hd
  have h := deRhamCohomology.sign_integralTopForm_inner_sub_eq_of_four_mul_lt (k := 2)
    (o := (AddCircle.orientation p).prod o) (φ := ⟨hA.curvaturePairing hβ
      (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
      hA.isClosed_curvaturePairing.mem_closedForms⟩)
    (θ := closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ) (γ := γ) (η := η) even_two
    ((deRhamCohomology.sigPos_intersectionForm_addCircle_prod (q := 1) even_two o _).trans hY).le
  simp only [deRhamCohomology.intersectionForm_mk] at h
  refine h hF (integralTopForm_wedge_self_mpullback_snd_eq_zero_addCircle_prod o ζ).ge hγ hγζ ?_
  rw [hFζ]
  linarith

/-- **A neighbourhood of metric-independent `L²` radius when `d(e) > 0`.** In the situation of
`TauCeti.SeibergWitten.sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod`, if the
perturbation satisfies `∫_X |η|² vol < 16 π² d(e)`, then the wall coordinate `∫_X ⟨F - η, γ⟩ vol`
has the sign of `-c`, where `c = ⟨e ⌣ pr₂^* v, [X]⟩`. The hypothesis on `η` forces `d(e) > 0`, and
its right-hand side does not depend on the metric. -/
theorem sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod_of_lt
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hY : finrank ℝ (deRhamCohomology I Y 1) = 1)
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (χ : G →ₜ* Circle)
    (hκ : κ ∈ LinearMap.range (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℤ)) (k := ℤ)
      (M := 𝟙_ (ModuleCat.{0} ℤ)) (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
        (TopCat.of Y)) 2).hom)
    (hl : (TopCat.of (AddCircle p × Y)).uliftIntegralCohomologyEquiv 2
      (characterFirstChernClass P χ) = (2 : ℤ) • e - κ)
    (hζ : ∀ z, closedFormHomologyPeriod ζ z =
      -(((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ))
    (hγ : γ.val ∈ SmoothForm.selfDualForms (k := 2) ((AddCircle.orientation p).prod o))
    (hγζ : 0 < integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
      γ.val.val (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val))
    (hη : integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
      alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2 (η.val x) (η.val x) •
        riemannianVolumeForm ((AddCircle.orientation p).prod o) x) <
      16 * π ^ 2 * ((
        (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
          e e -
        (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
          ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
          κ e : ℤ) : ℝ)) :
    SignType.sign (integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
          ((hA.curvaturePairing hβ
            (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) - η).val x)
          (γ.val.val x) • riemannianVolumeForm ((AddCircle.orientation p).prod o) x)) =
      -SignType.sign ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE
          ).intFundamentalClass hE) e (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd
            (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v)) := by
  have hFζ := integralTopForm_wedge_curvaturePairing_mpullback_snd_eq_addCircle_prod hE o hβ hA χ hκ
    hl hζ
  rw [← sign_neg_four_pi_mul, ← hFζ]
  have hF := integralTopForm_wedge_self_curvaturePairing_eq_addCircle_prod hE o hβ hA χ hκ hl
  rw [SmoothForm.coe_wedge] at hF
  have h := deRhamCohomology.sign_integralTopForm_inner_sub_eq_of_lt (k := 2)
    (o := (AddCircle.orientation p).prod o) (φ := ⟨hA.curvaturePairing hβ
      (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)),
      hA.isClosed_curvaturePairing.mem_closedForms⟩)
    (θ := closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ) (γ := γ) (η := η) even_two
    ((deRhamCohomology.sigPos_intersectionForm_addCircle_prod (q := 1) even_two o _).trans hY).le
  simp only [deRhamCohomology.intersectionForm_mk] at h
  exact h (integralTopForm_wedge_self_mpullback_snd_eq_zero_addCircle_prod o ζ).ge hγ hγζ
    (hη.trans_eq hF.symm)

/-- **The chamber of the zero perturbation.** Let `Y` be a closed connected oriented three-manifold
with `b₁(Y) = 1`, and let `X = (ℝ / pℤ) × Y` carry any Riemannian metric. Let `e` be a label with
`d(e) ≥ 0`, let `ζ` be a closed two-form on `Y` whose periods are the values of `-v`, and suppose
that `c = ⟨e ⌣ pr₂^* v, [X]⟩` is not zero. Then there is an `ε > 0` such that for every perturbation
`η` with `∫_X |η|² vol < ε`, every connection and every closed self-dual form `γ` with
`∫_X γ ∧ pr₂^* ζ > 0`, the wall coordinate `∫_X ⟨F - η, γ⟩ vol` has the sign of `-c`. So the
perturbations near zero lie in the chamber `C₋` if `c > 0`, and in `C₊` if `c < 0`. -/
theorem exists_pos_forall_sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod
    (hE : finrank ℝ (ℝ × E) = 3 + 1) (o : Manifold.Orientation I Y (Fin 3))
    (hY : finrank ℝ (deRhamCohomology I Y 1) = 1)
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
    (hζ : ∀ z, closedFormHomologyPeriod ζ z =
      -(((TopCat.of Y).singularKronecker ℤ 2 v).hom z : ℤ))
    (hc : (TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2) (n := 4) rfl
        ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE).intFundamentalClass hE)
        e (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd (TopCat.of (AddCircle p))
          (TopCat.of Y)) 2 v) ≠ 0) :
    ∃ ε > 0, ∀ η : SmoothForm (𝓘(ℝ).prod I) (AddCircle p × Y) ℝ 2,
      integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
      alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2 (η.val x) (η.val x) •
        riemannianVolumeForm ((AddCircle.orientation p).prod o) x) < ε →
      ∀ (A : SmoothForm ((𝓘(ℝ).prod I).prod IG) (ManifoldTotalSpace G P) EG 1)
        (hA : IsConnectionForm A) (γ : closedForms (𝓘(ℝ).prod I) (AddCircle p × Y) 2),
        γ.val ∈ SmoothForm.selfDualForms (k := 2) ((AddCircle.orientation p).prod o) →
        0 < integralTopForm ((AddCircle.orientation p).prod o) (RoughForm.wedge (k := 2) (l := 2)
          γ.val.val (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val.val) →
        SignType.sign (integralTopForm ((AddCircle.orientation p).prod o) (fun x ↦
        alternatingFormInner (TangentSpace (𝓘(ℝ).prod I) x) 2
          ((hA.curvaturePairing hβ
            (χ.groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IG)) - η).val x)
          (γ.val.val x) • riemannianVolumeForm ((AddCircle.orientation p).prod o) x)) =
      -SignType.sign ((TopCat.of (AddCircle p × Y)).singularCupPairing ℤ (p := 2) (q := 2)
        (n := 4) rfl ((((AddCircle.orientation p).prod o).toHomologicalOrientation hE
          ).intFundamentalClass hE) e (TopCat.singularCohomologyMap (CartesianMonoidalCategory.snd
            (TopCat.of (AddCircle p)) (TopCat.of Y)) 2 v)) := by
  have hT := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg (m := 2 + 2)
    ((AddCircle.orientation p).prod o) (SmoothForm.selfDualPart (k := 2)
      ((AddCircle.orientation p).prod o)
        (closedForms.mpullback Prod.snd (contMDiff_snd (I := 𝓘(ℝ))) 2 ζ).val).val
  refine ⟨_, div_pos (sq_pos_of_ne_zero (mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.2 hc)))
    (add_pos_of_nonneg_of_pos hT one_pos), fun η hη A hA γ hγ hγζ ↦ ?_⟩
  refine sign_integralTopForm_inner_curvaturePairing_sub_addCircle_prod hE o hY hβ hA χ hκ hl hd hζ
    hγ hγζ (lt_of_le_of_lt ?_ ((lt_div_iff₀ (add_pos_of_nonneg_of_pos hT one_pos)).1 hη))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg (m := 2 + 2) _ η.val)

end TauCeti.SeibergWitten
