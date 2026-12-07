/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.LieAlgebraValued
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Principal-bundle comparison for smooth matrix gauge fields

On an open subset `X` of a real normed space `E`, the pointwise gauge calculus of
`TauCeti.Analysis.PDE.YangMills.GaugeIdentities` represents a gauge field for a closed subgroup
`G ≤ U(n)` by a smooth `𝔤`-valued one-form `A : E → E →L[ℝ] Matrix n n 𝕜` (where
`𝔤 = G.matrixLieAlgebra`), its curvature by
`F[A]_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]` (`TauCeti.connectionCurvature`), and the action of a
smooth `G`-valued gauge transformation `O : E → Matrix n n 𝕜` by
`O·A = Ad(O) A - (∂O) O⁻¹` (`TauCeti.gaugeAction`).

This file specializes the trivial principal-bundle connection and gauge APIs of
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Trivial` and
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial`
(`TauCeti.PrincipalBundle.trivialConnectionForm`, `TauCeti.PrincipalBundle.trivialGauge`,
`TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm`,
`TauCeti.PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_trivialConnectionForm`, and
`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_trivialConnectionForm`) to `G` via
`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, identifying the coordinate gauge calculus
with the intrinsic geometry of principal connections on `Bundle.Trivial X G`:

* `A` determines a smooth `GroupLieAlgebra IG G`-valued one-form
  `ClosedSubgroup.smoothPotentialForm` on `X`, and hence a principal connection form
  `ClosedSubgroup.principalConnectionForm` on `Bundle.Trivial X G`
  (`ClosedSubgroup.isConnectionForm_principalConnectionForm`), defined as
  `PrincipalBundle.trivialConnectionForm _ G (G.smoothPotentialForm hA hAmem)`.
* Pulling `principalConnectionForm` back along the canonical unit section `x ↦ (x, 1)` recovers `A`
  under `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, and this uniquely characterizes
  `principalConnectionForm` among principal connections on `Bundle.Trivial X G`
  (`IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`).
* Pulling the principal curvature `gaugeCurvature G.groupLieAlgebraBracketCLM` of
  `principalConnectionForm` back along the unit section recovers `connectionCurvature ℝ A`
  (`coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_gaugeCurvature`).
* A smooth `G`-valued map `O` on `X` lifts via `ClosedSubgroup.liftOfMemOn` to a gauge
  transformation `u` in `PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)`
  (`ClosedSubgroup.principalGaugeOfContDiffOn`, defined as `PrincipalBundle.trivialGauge` of the
  lift) whose left action `(Φ_{u⁻¹})^*` sends the principal connection of `A` to that of `O·A`
  (`ClosedSubgroup.mpullback_gaugeMap_inv_principalConnectionForm`), acts on the unit-section
  potential by `A ↦ O·A`, and conjugates the unit-section curvature by `Ad(O)`.

Derivatives of matrix-valued maps use the `L∞` operator norm `Matrix.Norms.Operator`, whose
topology is `Matrix.linftyOpTopologicalSpace`, matching the canonical Lie-group structure on `G`.

## Main definitions

* `ClosedSubgroup.smoothPotentialForm`: the smooth `GroupLieAlgebra IG G`-valued one-form on `X`
  corresponding to a smooth `G.matrixLieAlgebra`-valued potential `A`.
* `ClosedSubgroup.principalConnectionForm`: the principal connection form on `Bundle.Trivial X G`
  determined by `A`.
* `ClosedSubgroup.principalGaugeOfContDiffOn`: lifts a smooth `G`-valued matrix map `O` on `X` to
  an element of `PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)`.

## Main results

* `ClosedSubgroup.isConnectionForm_principalConnectionForm`: `principalConnectionForm` is a
  principal connection form on `Bundle.Trivial X G`.
* `coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm`:
  its local potential in the section `x ↦ (x, 1)` is `A`.
* `IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`:
  a principal connection on `Bundle.Trivial X G` whose unit-section potential reads as `A` equals
  `principalConnectionForm`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm`: the
  exterior derivative of `smoothPotentialForm` reads as `∂ᵥA_w - ∂_wA_v`.
* `coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_gaugeCurvature`:
  the curvature of `principalConnectionForm` in the unit section is `connectionCurvature ℝ A`.
* `coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_mpullback_gaugeMap_inv`:
  the gauge transformation `u = principalGaugeOfContDiffOn` acts on the unit-section potential by
  `A ↦ O·A`.
* `ClosedSubgroup.mpullback_gaugeMap_inv_principalConnectionForm`: `(Φ_{u⁻¹})^*` maps the
  principal connection of `A` to the principal connection of `O·A`.
* `coe_groupLieAlgebraEquivMatrixLieAlgebra_unitSection_gaugeCurvature_mpullback_gaugeMap_inv`:
  `(Φ_{u⁻¹})^*` conjugates the unit-section curvature by `Ad(O)`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, Sections 1 and 5.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set TopologicalSpace TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator Ring Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-! ### Smooth local potential and principal connection form -/

/-- **The smooth `GroupLieAlgebra IG G`-valued one-form** on an open subset `X ⊆ E` determined by a
smooth `G.matrixLieAlgebra`-valued potential `A : E → E →L[ℝ] Matrix n n 𝕜`. At each `(x, v)` its
value is the canonical preimage of `A x v ∈ G.matrixLieAlgebra` under
`G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
def smoothPotentialForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm 𝓘(ℝ, E) X
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1 :=
  let e : G.matrixLieAlgebra.toSubmodule →L[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
    LinearMap.toContinuousLinearMap G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap
  let f : X → E →L[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
    fun x ↦ e.comp ((A x).codRestrict G.matrixLieAlgebra.toSubmodule (hAmem x x.property))
  ⟨(RoughForm.flatOneFormEquiv X).symm f, by
    have hmap : (RoughForm.flatOneFormEquiv X).symm f =
        (SmoothForm.mapCoeff
          (G := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          G.matrixLieAlgebraRetraction (smoothOneFormOfContDiffOn hA)).val := by
      funext x
      refine ContinuousAlternatingMap.ext fun u ↦ ?_
      have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
      rw [hu, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
      have hf : f x (u 0) =
          G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨A x (u 0), hAmem x x.property (u 0)⟩ :=
        congrFun (LinearMap.coe_toContinuousLinearMap'
          G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap) _
      exact (RoughForm.flatOneFormEquiv_symm_apply (U := X)
        (F := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        f x ![u 0]).trans <|
        hf.trans <|
        (G.matrixLieAlgebraRetraction_apply_of_mem (hAmem x x.property (u 0))).symm.trans
          (congrArg G.matrixLieAlgebraRetraction
            (smoothOneFormOfContDiffOn_apply hA x (u 0)).symm)
    exact hmap ▸ (SmoothForm.mapCoeff
      (G := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      G.matrixLieAlgebraRetraction (smoothOneFormOfContDiffOn hA)).property⟩

/-- Pointwise evaluation of `smoothPotentialForm`: at `(x, v)` it is the canonical preimage of
`A x v ∈ G.matrixLieAlgebra` under `G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem smoothPotentialForm_apply {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (x : X) (v : E) :
    (G.smoothPotentialForm hA hAmem).val x ![v] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨A x v, hAmem x x.property v⟩ :=
  RoughForm.flatOneFormEquiv_symm_apply (U := X)
    (F := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) _ x ![v]

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, `smoothPotentialForm` evaluates to `A x v`. -/
@[simp]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((G.smoothPotentialForm hA hAmem).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  rw [G.smoothPotentialForm_apply, LieEquiv.apply_symm_apply]

/-- `smoothPotentialForm` depends only on the values of `A` on `X`. -/
theorem smoothPotentialForm_congr {X : Opens E} {A A' : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (hA' : ContDiffOn ℝ ∞ A' X) (hAmem' : ∀ x ∈ X, ∀ v, A' x v ∈ G.matrixLieAlgebra)
    (heq : ∀ x ∈ X, A x = A' x) :
    G.smoothPotentialForm hA hAmem = G.smoothPotentialForm hA' hAmem' := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ G.groupLieAlgebraEquivMatrixLieAlgebra.injective <|
    Subtype.ext ?_
  calc
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((G.smoothPotentialForm hA hAmem).val x ![v]) : Matrix n n 𝕜)
      = A x v := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem x v
    _ = A' x v := congrArg (fun L ↦ L v) (heq x x.property)
    _ = (G.groupLieAlgebraEquivMatrixLieAlgebra
          ((G.smoothPotentialForm hA' hAmem').val x ![v]) : Matrix n n 𝕜) :=
        (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA' hAmem' x v).symm

/-- **The principal connection form on `Bundle.Trivial X G`** associated with a smooth
`G.matrixLieAlgebra`-valued potential `A` on an open subset `X ⊆ E`. -/
def principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm
      (𝓘(ℝ, E).prod
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule))
      (ManifoldTotalSpace G (Bundle.Trivial X G))
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1 :=
  PrincipalBundle.trivialConnectionForm
    𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
    G (G.smoothPotentialForm hA hAmem)

/-- `principalConnectionForm` is `PrincipalBundle.trivialConnectionForm` of
`G.smoothPotentialForm hA hAmem`. -/
theorem principalConnectionForm_eq_trivialConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    G.principalConnectionForm hA hAmem =
      PrincipalBundle.trivialConnectionForm
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        G (G.smoothPotentialForm hA hAmem) :=
  (rfl)

/-- `G.principalConnectionForm hA hAmem` is a principal connection form on `Bundle.Trivial X G`. -/
theorem isConnectionForm_principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    PrincipalBundle.IsConnectionForm (G.principalConnectionForm hA hAmem) :=
  PrincipalBundle.isConnectionForm_trivialConnectionForm _ G (G.smoothPotentialForm hA hAmem)

/-- Pulling `principalConnectionForm` back along the unit section `x ↦ (x, 1)` yields
`smoothPotentialForm`. -/
@[simp]
theorem mpullback_unitSection_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm.mpullback (PrincipalBundle.unitSection X G) PrincipalBundle.contMDiff_unitSection
        (G.principalConnectionForm hA hAmem) =
      G.smoothPotentialForm hA hAmem :=
  PrincipalBundle.mpullback_unitSection_trivialConnectionForm (G.smoothPotentialForm hA hAmem)

/-- **The local potential of `principalConnectionForm` in the section `x ↦ (x, 1)` is `A`.** -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (G.principalConnectionForm hA hAmem)).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  rw [G.mpullback_unitSection_principalConnectionForm,
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm]

/-! ### Curvature comparison -/

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, the exterior derivative of `smoothPotentialForm`
equals `∂ᵥA_w - ∂_wA_v`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (mextDeriv (G.smoothPotentialForm hA hAmem).val x ![v, w]) : Matrix n n 𝕜) =
      fderiv ℝ A x v w - fderiv ℝ A x w v := by
  let a := G.smoothPotentialForm hA hAmem
  let ι : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
      Matrix n n 𝕜 :=
    mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1
  have hmap : SmoothForm.mapCoeff ι a = smoothOneFormOfContDiffOn hA := by
    refine SmoothBundleForm.ext_eval₁ fun y u ↦ ?_
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply (a.val y ![u])).symm.trans <|
      (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem y u).trans
        (smoothOneFormOfContDiffOn_apply hA y u).symm
  have hderiv : RoughForm.mapCoeff ι (mextDeriv a.val) =
      mextDeriv (smoothOneFormOfContDiffOn hA).val := by
    rw [← mextDeriv_mapCoeff ι (a.isSmoothForm.of_le (by simp)), ← SmoothForm.coe_mapCoeff, hmap]
  calc
    (G.groupLieAlgebraEquivMatrixLieAlgebra (mextDeriv a.val x ![v, w]) : Matrix n n 𝕜)
      = RoughForm.mapCoeff ι (mextDeriv a.val) x ![v, w] := by
          rw [RoughForm.mapCoeff_apply]
          exact G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply (mextDeriv a.val x ![v, w])
    _ = mextDeriv (smoothOneFormOfContDiffOn hA).val x ![v, w] := by rw [hderiv]
    _ = fderiv ℝ A x v w - fderiv ℝ A x w v := mextDeriv_smoothOneFormOfContDiffOn_apply hA x v w

/-- **Curvature of the local potential**: under `groupLieAlgebraEquivMatrixLieAlgebra`, the
principal-bundle curvature formula `da + ½ [a ∧ a]` of `G.smoothPotentialForm hA hAmem` (using the
canonical Lie bracket `G.groupLieAlgebraBracketCLM`) equals `connectionCurvature ℝ A`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((gaugeCurvature
          (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          G.groupLieAlgebraBracketCLM
          (G.smoothPotentialForm hA hAmem)).val x ![v, w]) : Matrix n n 𝕜) =
      connectionCurvature ℝ A x v w := by
  let a := G.smoothPotentialForm hA hAmem
  have hskew : ∀ ξ η, G.groupLieAlgebraBracketCLM ξ η = -G.groupLieAlgebraBracketCLM η ξ :=
    fun ξ η ↦ (G.groupLieAlgebraBracketCLM_apply ξ η).trans <|
      (lie_skew (L := GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
        ξ η).symm.trans
        (congrArg Neg.neg (G.groupLieAlgebraBracketCLM_apply η ξ).symm)
  have hval := gaugeCurvature_val
    (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
    G.groupLieAlgebraBracketCLM hskew a x v w
  let ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G :=
    a.val x ![v]
  let η : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G :=
    a.val x ![w]
  have hbr : (G.groupLieAlgebraEquivMatrixLieAlgebra
        (G.groupLieAlgebraBracketCLM ξ η) : Matrix n n 𝕜) = ⁅A x v, A x w⁆ := by
    calc
      (G.groupLieAlgebraEquivMatrixLieAlgebra
          (G.groupLieAlgebraBracketCLM ξ η) : Matrix n n 𝕜)
        = (G.groupLieAlgebraEquivMatrixLieAlgebra ⁅ξ, η⁆ : Matrix n n 𝕜) :=
            congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
              (G.groupLieAlgebraBracketCLM_apply ξ η)
      _ = ⁅(G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜),
            (G.groupLieAlgebraEquivMatrixLieAlgebra η : Matrix n n 𝕜)⁆ :=
            congrArg Subtype.val (LieEquiv.map_lie G.groupLieAlgebraEquivMatrixLieAlgebra ξ η)
      _ = ⁅A x v, A x w⁆ := by
            rw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm,
              G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm]
  calc
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((gaugeCurvature
          (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          G.groupLieAlgebraBracketCLM a).val x ![v, w]) : Matrix n n 𝕜)
      = (G.groupLieAlgebraEquivMatrixLieAlgebra
          (mextDeriv a.val x ![v, w] +
            G.groupLieAlgebraBracketCLM ξ η) : Matrix n n 𝕜) :=
          congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜)) hval
    _ = (G.groupLieAlgebraEquivMatrixLieAlgebra (mextDeriv a.val x ![v, w]) : Matrix n n 𝕜) +
          (G.groupLieAlgebraEquivMatrixLieAlgebra
            (G.groupLieAlgebraBracketCLM ξ η) : Matrix n n 𝕜) :=
          congrArg Subtype.val (map_add G.groupLieAlgebraEquivMatrixLieAlgebra _ _)
    _ = (fderiv ℝ A x v w - fderiv ℝ A x w v) + ⁅A x v, A x w⁆ := by
          rw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm hA hAmem,
            hbr]
    _ = connectionCurvature ℝ A x v w := (connectionCurvature_apply A x v w).symm

/-- **The curvature of `principalConnectionForm` in the section `x ↦ (x, 1)` is `F[A]`.** -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_gaugeCurvature
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (gaugeCurvature
            (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
            G.groupLieAlgebraBracketCLM
            (G.principalConnectionForm hA hAmem))).val x ![v, w]) :
        Matrix n n 𝕜) =
      connectionCurvature ℝ A x v w := by
  rw [G.principalConnectionForm_eq_trivialConnectionForm,
    PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm]
  exact G.coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm hA hAmem x v w

/-! ### Gauge transformation comparison -/

/-- **The principal-bundle gauge transformation** in
`PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)` lifted from a smooth `G`-valued matrix map
`O : E → Matrix n n 𝕜` on `X`. -/
def principalGaugeOfContDiffOn {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    PrincipalBundle.gaugeGroup G (Bundle.Trivial X G) 𝓘(ℝ, E)
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) :=
  PrincipalBundle.trivialGauge (G.contMDiff_liftOfMemOn le_rfl hO hOmem)

/-- `principalGaugeOfContDiffOn` is `PrincipalBundle.trivialGauge` of `G.liftOfMemOn hOmem`. -/
theorem principalGaugeOfContDiffOn_eq_trivialGauge {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    G.principalGaugeOfContDiffOn hO hOmem =
      PrincipalBundle.trivialGauge (G.contMDiff_liftOfMemOn le_rfl hO hOmem) :=
  (rfl)

/-- Along the unit section `x ↦ (x, 1)`, `G.principalGaugeOfContDiffOn hO hOmem` evaluates to
`O x`. -/
@[simp]
theorem coe_principalGaugeOfContDiffOn_unitSection {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) :
    (((G.principalGaugeOfContDiffOn hO hOmem).val (PrincipalBundle.unitSection X G x) :
        Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O x := by
  simp [principalGaugeOfContDiffOn_eq_trivialGauge]

/-- **The gauge transformation `u = O` acts on the unit-section potential by `A ↦ O·A`.** Pulling
`principalConnectionForm` back along the inverse gauge automorphism `Φ_{u⁻¹}` and restricting to
the unit section `x ↦ (x, 1)` gives `gaugeAction ℝ O A` under
`groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_mpullback_gaugeMap_inv
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (SmoothForm.mpullback
            (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
            (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
              (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
            (G.principalConnectionForm hA hAmem))).val x ![v]) : Matrix n n 𝕜) =
      gaugeAction ℝ O A x v := by
  let O' := G.liftOfMemOn hOmem
  have hO' : ContMDiff 𝓘(ℝ, E) _ ∞ O' := G.contMDiff_liftOfMemOn le_rfl hO hOmem
  have htriv :=
    PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_trivialConnectionForm
      (G.smoothPotentialForm hA hAmem) hO' x v
  have hdO : mvfderiv 𝓘(ℝ, E)
        (fun y : X ↦ ((O' y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x v =
      fderiv ℝ O (x : E) v := by
    rw [G.coe_comp_liftOfMemOn hOmem, Manifold.mvfderiv_comp_subtype_val]
    exact TauCeti.mvfderiv_eq_fderiv_apply O (x : E) v
  have hinv : star (O x) = (O x)⁻¹ʳ :=
    (G.ringInverse_eq_star_of_mem_image (hOmem x x.property)).symm
  have had := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
    (O' x) ((G.smoothPotentialForm hA hAmem).val x ![v])
  rw [G.coe_liftOfMemOn, G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm,
    hinv] at had
  have hmc : (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (fun y : X ↦ (O' y)⁻¹) hO'.inv
          (leftMaurerCartanForm _ G)).val x ![v]) : Matrix n n 𝕜) =
      -(fderiv ℝ O (x : E) v * (O x)⁻¹ʳ) := by
    rw [SmoothForm.coe_mpullback]
    have h := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm
      ((hO' x).mdifferentiableAt (by simp)) v
    rwa [hdO, G.coe_liftOfMemOn, hinv] at h
  have hpull : (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (SmoothForm.mpullback
            (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
            (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
              (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
            (G.principalConnectionForm hA hAmem))).val x ![v]) : Matrix n n 𝕜) =
      (G.groupLieAlgebraEquivMatrixLieAlgebra
          (Lie.adjointContinuousLinearMap (O' x)
            ((G.smoothPotentialForm hA hAmem).val x ![v])) : Matrix n n 𝕜) +
        (G.groupLieAlgebraEquivMatrixLieAlgebra
          ((SmoothForm.mpullback (fun y : X ↦ (O' y)⁻¹) hO'.inv
            (leftMaurerCartanForm _ G)).val x ![v]) : Matrix n n 𝕜) := by
    rw [G.principalConnectionForm_eq_trivialConnectionForm,
      G.principalGaugeOfContDiffOn_eq_trivialGauge]
    exact (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
      htriv).trans (congrArg Subtype.val (map_add G.groupLieAlgebraEquivMatrixLieAlgebra _ _))
  rw [hpull, had, hmc, gaugeAction_apply, rightMaurerCartan_apply, sub_eq_add_neg]

open PrincipalBundle in
/-- **Curvature transforms by `Ad(O)` under the principal-bundle gauge action**: pulling back the
curvature of `(Φ_{u⁻¹})^* (G.principalConnectionForm hA hAmem)` along `x ↦ (x, 1)` yields
`O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_unitSection_gaugeCurvature_mpullback_gaugeMap_inv
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
          (gaugeCurvature
            (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
            G.groupLieAlgebraBracketCLM (SmoothForm.mpullback
              (gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
              (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
                (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
              (G.principalConnectionForm hA hAmem)))).val x ![v, w]) : Matrix n n 𝕜) =
      O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ := by
  let _ : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
    G.embeddedLieSubgroupData.finiteDimensional
  have htriv :=
    mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_trivialConnectionForm
      (G.groupLieAlgebraBracketCLM_apply) (G.smoothPotentialForm hA hAmem)
      (G.contMDiff_liftOfMemOn le_rfl hO hOmem) x v w
  have had := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
    (G.liftOfMemOn hOmem x)
    ((gaugeCurvature
      (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      G.groupLieAlgebraBracketCLM (G.smoothPotentialForm hA hAmem)).val x ![v, w])
  rw [G.coe_liftOfMemOn, ← G.ringInverse_eq_star_of_mem_image (hOmem x x.property),
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm hA hAmem] at had
  exact (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜)) htriv).trans
    had

end ClosedSubgroup

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Uniqueness**: any principal connection form on `Bundle.Trivial X G` whose local potential in
the section `x ↦ (x, 1)` reads as `A` through `groupLieAlgebraEquivMatrixLieAlgebra` equals
`G.principalConnectionForm hA hAmem`. -/
theorem eq_principalConnectionForm_of_mpullback_unitSection_eq
    {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    {φ : SmoothForm
      (𝓘(ℝ, E).prod
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule))
      (ManifoldTotalSpace G (Bundle.Trivial X G))
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1}
    (hφ : PrincipalBundle.IsConnectionForm φ)
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (hpot : ∀ (x : X) (v : E),
      (G.groupLieAlgebraEquivMatrixLieAlgebra
          ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
            PrincipalBundle.contMDiff_unitSection φ).val x ![v]) : Matrix n n 𝕜) = A x v) :
    φ = G.principalConnectionForm hA hAmem := by
  refine hφ.eq_trivialConnectionForm_of_mpullback_unitSection_eq ?_
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ G.groupLieAlgebraEquivMatrixLieAlgebra.injective <|
    Subtype.ext ?_
  exact (hpot x v).trans
    (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem x v).symm

end TauCeti.PrincipalBundle.IsConnectionForm

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- **Equality of principal connections under gauge transformation**: pulling back
`G.principalConnectionForm hA hAmem` along `Φ_{u⁻¹}` (for `u = G.principalGaugeOfContDiffOn hO
hOmem`) gives the principal connection form of `gaugeAction ℝ O A`. -/
theorem mpullback_gaugeMap_inv_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    SmoothForm.mpullback
        (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
        (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
          (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
        (G.principalConnectionForm hA hAmem) =
      G.principalConnectionForm
        (contDiffOn_gaugeAction_of_mem_unitary le_rfl X.isOpen hA hO
          fun x hx ↦ G.mem_unitary_of_mem_image (hOmem x hx))
        (fun x hx v ↦ gaugeAction_mem_matrixLieAlgebra
          (Filter.eventually_of_mem (X.isOpen.mem_nhds hx) hOmem) (hAmem x hx v)) := by
  have hisConn : PrincipalBundle.IsConnectionForm
      (SmoothForm.mpullback
        (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
        (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
          (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
        (G.principalConnectionForm hA hAmem)) :=
    (G.isConnectionForm_principalConnectionForm hA hAmem).mpullback_gaugeMap
      (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property
  exact hisConn.eq_principalConnectionForm_of_mpullback_unitSection_eq _ _ fun x v ↦
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_mpullback_gaugeMap_inv
      hA hAmem hO hOmem x v

end ClosedSubgroup
