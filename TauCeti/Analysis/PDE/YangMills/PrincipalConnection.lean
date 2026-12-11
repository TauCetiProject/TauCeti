/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.LieAlgebraValued
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Trivial
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Lie.MaurerCartan.Unitary.ClosedSubgroup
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
(`TauCeti.PrincipalBundle.unitSectionConnectionForm`, `TauCeti.PrincipalBundle.trivialGauge`,
`TauCeti.PrincipalBundle.mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm`,
`mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`, and
`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply`) via
`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, identifying the coordinate gauge calculus
with the intrinsic geometry of principal connections on `Bundle.Trivial X G`:

* `A` determines a smooth `GroupLieAlgebra IG G`-valued one-form
  `ClosedSubgroup.smoothPotentialForm` on `X` (whose pushforward along the differential of the
  matrix inclusion at `1` is `smoothOneFormOfContDiffOn hA`,
  `ClosedSubgroup.mapCoeff_mvfderiv_smoothPotentialForm`), and hence a principal connection form
  `ClosedSubgroup.principalConnectionForm` on `Bundle.Trivial X G`
  (`ClosedSubgroup.isConnectionForm_principalConnectionForm`), defined as
  `PrincipalBundle.unitSectionConnectionForm _ G (G.smoothPotentialForm hA hAmem)`.
* Pulling `principalConnectionForm` back along the canonical unit section `x ↦ (x, 1)` recovers `A`
  under `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, and this uniquely characterizes
  `principalConnectionForm` among principal connections on `Bundle.Trivial X G`
  (`IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`).
* By naturality of `gaugeCurvature` under coefficient maps (`TauCeti.mapCoeff_gaugeCurvature`),
  pulling the principal curvature of `principalConnectionForm`, computed with
  `GroupLieAlgebra.bracketCLM`, back along the unit section recovers `connectionCurvature ℝ A`
  (`ClosedSubgroup.mpullback_unitSection_gaugeCurvature_principalConnectionForm_apply`).
* A smooth `G`-valued map `O` on `X` lifts via `ClosedSubgroup.liftOfMemOn` to a gauge
  transformation `u` in `PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)`
  (`ClosedSubgroup.principalGaugeOfContDiffOn`, defined as `PrincipalBundle.trivialGauge` of the
  lift) whose left action `(Φ_{u⁻¹})^*` sends the principal connection of `A` to that of `O·A`
  (`ClosedSubgroup.mpullback_gaugeMap_inv_principalConnectionForm`), acts on the unit-section
  potential by `A ↦ O·A`
  (`ClosedSubgroup.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply`), and
  conjugates the unit-section curvature by `Ad(O)`
  (`mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply`).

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

* `ClosedSubgroup.mapCoeff_mvfderiv_smoothPotentialForm`: pushing `smoothPotentialForm` forward
  along the differential of the matrix inclusion at `1` recovers `smoothOneFormOfContDiffOn hA`.
* `ClosedSubgroup.isConnectionForm_principalConnectionForm`: `principalConnectionForm` is a
  principal connection form on `Bundle.Trivial X G`.
* `coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm`:
  its local potential in the section `x ↦ (x, 1)` is `A`.
* `IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`:
  a principal connection on `Bundle.Trivial X G` whose unit-section potential reads as `A` equals
  `principalConnectionForm`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm`: the
  exterior derivative of `smoothPotentialForm` reads as `∂ᵥA_w - ∂_wA_v`.
* `ClosedSubgroup.mpullback_unitSection_gaugeCurvature_principalConnectionForm_apply`:
  the curvature of `principalConnectionForm` in the unit section is `connectionCurvature ℝ A`.
* `ClosedSubgroup.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply`:
  the gauge transformation `u = principalGaugeOfContDiffOn` acts on the unit-section potential by
  `A ↦ O·A`.
* `ClosedSubgroup.mpullback_gaugeMap_inv_principalConnectionForm`: `(Φ_{u⁻¹})^*` maps the
  principal connection of `A` to the principal connection of `O·A`.
* `mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply`:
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
open TauCeti.ManifoldTotalSpace (contMDiff_unitSection unitSection)
open scoped ContDiff Manifold Matrix.Norms.Operator Ring Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ClosedSubgroup

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-! ### Smooth local potential and principal connection form -/

/-- A chosen continuous real-linear retraction from `Matrix n n 𝕜` onto `GroupLieAlgebra IG G`,
used privately to transport smoothness of `G.matrixLieAlgebra`-valued one-forms. -/
private def matrixLieAlgebraRetraction :
    Matrix n n 𝕜 →L[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
  (G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap.comp
    (G.matrixLieAlgebra.toSubmodule.projectionOnto _
      (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec)).toContinuousLinearMap

private theorem matrixLieAlgebraRetraction_apply_of_mem {M : Matrix n n 𝕜}
    (hM : M ∈ G.matrixLieAlgebra) :
    G.matrixLieAlgebraRetraction M =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨M, hM⟩ := by
  -- Unfold the retraction's continuous-linear-map and composition wrappers together. Separate
  -- coercion rewrites infer the product topology on matrices rather than the operator topology.
  change G.groupLieAlgebraEquivMatrixLieAlgebra.symm
      (G.matrixLieAlgebra.toSubmodule.projectionOnto _
        (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec M) = _
  rw [Submodule.projectionOnto_apply_of_mem_left
    (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec hM]

/-- **The smooth `GroupLieAlgebra IG G`-valued one-form** on an open subset `X ⊆ E` determined by a
smooth `G.matrixLieAlgebra`-valued potential `A : E → E →L[ℝ] Matrix n n 𝕜`. At each `(x, v)` its
value is the canonical preimage of `A x v ∈ G.matrixLieAlgebra` under
`G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
def smoothPotentialForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (_hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm 𝓘(ℝ, E) X
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1 :=
  SmoothForm.mapCoeff
    (G := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
    G.matrixLieAlgebraRetraction (smoothOneFormOfContDiffOn hA)

/-- Pointwise evaluation of `smoothPotentialForm`: at `(x, v)` it is the canonical preimage of
`A x v ∈ G.matrixLieAlgebra` under `G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem smoothPotentialForm_apply {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (x : X) (v : E) :
    (G.smoothPotentialForm hA hAmem).val x ![v] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨A x v, hAmem x x.property v⟩ := by
  rw [smoothPotentialForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    smoothOneFormOfContDiffOn_apply, G.matrixLieAlgebraRetraction_apply_of_mem]

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, `smoothPotentialForm` evaluates to `A x v`. -/
@[simp]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((G.smoothPotentialForm hA hAmem).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  rw [G.smoothPotentialForm_apply, LieEquiv.apply_symm_apply]

/-- Pushing `G.smoothPotentialForm hA hAmem` forward along the differential of the matrix inclusion
at `1` recovers `smoothOneFormOfContDiffOn hA`. -/
theorem mapCoeff_mvfderiv_smoothPotentialForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm.mapCoeff
        (mvfderiv
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 :
          (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
            Matrix n n 𝕜)
        (G.smoothPotentialForm hA hAmem) =
      smoothOneFormOfContDiffOn hA := by
  let ι : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
      Matrix n n 𝕜 :=
    mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1
  refine SmoothBundleForm.ext_eval₁ fun y u ↦ ?_
  erw [SmoothForm.coe_mapCoeff ι (G.smoothPotentialForm hA hAmem),
    RoughForm.mapCoeff_apply ι (G.smoothPotentialForm hA hAmem).val y ![u],
    ← G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply _,
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem y u,
    smoothOneFormOfContDiffOn_apply hA y u]

/-- `smoothPotentialForm` depends only on the values of `A` on `X`. -/
theorem smoothPotentialForm_congr {X : Opens E} {A A' : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (hA' : ContDiffOn ℝ ∞ A' X) (hAmem' : ∀ x ∈ X, ∀ v, A' x v ∈ G.matrixLieAlgebra)
    (heq : ∀ x ∈ X, A x = A' x) :
    G.smoothPotentialForm hA hAmem = G.smoothPotentialForm hA' hAmem' := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦
    G.groupLieAlgebraEquivMatrixLieAlgebra.injective <| Subtype.ext ?_
  simp only [LieEquiv.coe_toLieHom]
  erw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA hAmem x v,
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm hA' hAmem' x v,
    heq x x.property]

/-- **The principal connection form on `Bundle.Trivial X G`** associated with a smooth
`G.matrixLieAlgebra`-valued potential `A` on an open subset `X ⊆ E`. -/
def principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm
      (𝓘(ℝ, E).prod
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule))
      (ManifoldTotalSpace G (Bundle.Trivial X G))
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1 :=
  PrincipalBundle.unitSectionConnectionForm
    𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
    G (G.smoothPotentialForm hA hAmem)

/-- `principalConnectionForm` is `PrincipalBundle.unitSectionConnectionForm` of
`G.smoothPotentialForm hA hAmem`. -/
theorem principalConnectionForm_eq_unitSectionConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    G.principalConnectionForm hA hAmem =
      PrincipalBundle.unitSectionConnectionForm
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        G (G.smoothPotentialForm hA hAmem) :=
  (rfl)

/-- `G.principalConnectionForm hA hAmem` is a principal connection form on `Bundle.Trivial X G`. -/
theorem isConnectionForm_principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    PrincipalBundle.IsConnectionForm (G.principalConnectionForm hA hAmem) :=
  PrincipalBundle.isConnectionForm_unitSectionConnectionForm _ G (G.smoothPotentialForm hA hAmem)

/-- Pulling `principalConnectionForm` back along the unit section `x ↦ (x, 1)` yields
`smoothPotentialForm`. -/
@[simp]
theorem mpullback_unitSection_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (G.principalConnectionForm hA hAmem) =
      G.smoothPotentialForm hA hAmem :=
  PrincipalBundle.mpullback_unitSection_unitSectionConnectionForm (G.smoothPotentialForm hA hAmem)

/-- **The local potential of `principalConnectionForm` in the section `x ↦ (x, 1)` is `A`.** -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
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
  have hderiv : RoughForm.mapCoeff ι (mextDeriv a.val) =
      mextDeriv (smoothOneFormOfContDiffOn hA).val := by
    rw [← mextDeriv_mapCoeff ι (a.isSmoothForm.of_le (by simp)), ← SmoothForm.coe_mapCoeff,
      G.mapCoeff_mvfderiv_smoothPotentialForm hA hAmem]
  erw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply (mextDeriv a.val x ![v, w]),
    ← RoughForm.mapCoeff_apply ι (mextDeriv a.val) x ![v, w], hderiv,
    mextDeriv_smoothOneFormOfContDiffOn_apply hA x v w]

/-- The differential of the matrix inclusion at `1` intertwines `GroupLieAlgebra.bracketCLM` with
the matrix commutator `continuousCommutator`. -/
private theorem mvfderiv_bracketCLM
    (ξ η : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) :
    (mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 :
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ] Matrix n n 𝕜)
        ((GroupLieAlgebra.bracketCLM
          (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G) ξ η) =
      continuousCommutator ℝ (R := Matrix n n 𝕜)
        ((mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 :
          (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
            Matrix n n 𝕜) ξ)
        ((mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 :
          (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
            Matrix n n 𝕜) η) := by
  let ξ' : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G := ξ
  let η' : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G := η
  refine (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply
      ((GroupLieAlgebra.bracketCLM
        (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
        ξ' η')).symm.trans ?_
  rw [GroupLieAlgebra.bracketCLM_apply, continuousCommutator_apply, ← Ring.lie_def,
    LieEquiv.map_lie, LieSubalgebra.coe_bracket]
  exact congrArg₂ (⁅·, ·⁆) (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply ξ')
    (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply η')

/-- **Curvature of the local potential**: under `groupLieAlgebraEquivMatrixLieAlgebra`, the
principal-bundle curvature formula `da + ½ [a ∧ a]` of `G.smoothPotentialForm hA hAmem` (using the
canonical Lie bracket `GroupLieAlgebra.bracketCLM`) equals `connectionCurvature ℝ A`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((gaugeCurvature
          (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          (GroupLieAlgebra.bracketCLM
            (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
          (G.smoothPotentialForm hA hAmem)).val x ![v, w]) : Matrix n n 𝕜) =
      connectionCurvature ℝ A x v w := by
  let ι : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
      Matrix n n 𝕜 :=
    mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1
  let F := gaugeCurvature
    (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
    (GroupLieAlgebra.bracketCLM
      (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
      (G.smoothPotentialForm hA hAmem)
  have hcurv :
      SmoothForm.mapCoeff ι F =
        gaugeCurvature (continuousCommutator ℝ (R := Matrix n n 𝕜))
          (smoothOneFormOfContDiffOn hA) :=
    (mapCoeff_gaugeCurvature
      (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      (GroupLieAlgebra.bracketCLM
        (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
      (continuousCommutator ℝ (R := Matrix n n 𝕜)) ι
      G.mvfderiv_bracketCLM (G.smoothPotentialForm hA hAmem)).trans
      (congrArg (gaugeCurvature (continuousCommutator ℝ (R := Matrix n n 𝕜)))
        (G.mapCoeff_mvfderiv_smoothPotentialForm hA hAmem))
  have heval : ι (F.val x ![v, w]) =
      (gaugeCurvature (continuousCommutator ℝ (R := Matrix n n 𝕜))
        (smoothOneFormOfContDiffOn hA)).val x ![v, w] := by
    rw [← RoughForm.mapCoeff_apply ι F.val x ![v, w], ← SmoothForm.coe_mapCoeff ι F, hcurv]
  erw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply (F.val x ![v, w]), heval,
    gaugeCurvature_val _ (fun X Y ↦ by simp [continuousCommutator_apply])]
  rw [mextDeriv_smoothOneFormOfContDiffOn_apply, smoothOneFormOfContDiffOn_apply,
    smoothOneFormOfContDiffOn_apply, continuousCommutator_apply, ← Ring.lie_def,
    connectionCurvature_apply]

/-- **The curvature of `principalConnectionForm` in the section `x ↦ (x, 1)` is `F[A]`.** -/
theorem mpullback_unitSection_gaugeCurvature_principalConnectionForm_apply
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (gaugeCurvature
          (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          (GroupLieAlgebra.bracketCLM
            (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
          (G.principalConnectionForm hA hAmem))).val x ![v, w] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm
        ⟨connectionCurvature ℝ A x v w,
          connectionCurvature_mem_matrixLieAlgebra
            (Filter.eventually_of_mem (X.isOpen.mem_nhds x.property) hAmem) v w⟩ := by
  refine G.groupLieAlgebraEquivMatrixLieAlgebra.eq_symm_apply.mpr (Subtype.ext ?_)
  erw [G.principalConnectionForm_eq_unitSectionConnectionForm,
    PrincipalBundle.mpullback_unitSection_gaugeCurvature_unitSectionConnectionForm
      _ (G.smoothPotentialForm hA hAmem)]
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
    (((G.principalGaugeOfContDiffOn hO hOmem).val (unitSection X G x) :
        Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O x := by
  exact (congrArg (fun g : G ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
    (PrincipalBundle.trivialGauge_apply_unitSection
      (G.contMDiff_liftOfMemOn le_rfl hO hOmem) x)).trans (G.coe_liftOfMemOn hOmem x)

/-- **The gauge transformation `u = O` acts on the unit-section potential by `A ↦ O·A`.** Pulling
`principalConnectionForm` back along the inverse gauge automorphism `Φ_{u⁻¹}` and restricting to
the unit section `x ↦ (x, 1)` gives `gaugeAction ℝ O A` under
`groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v : E) :
    (SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (SmoothForm.mpullback
          (PrincipalBundle.gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
          (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
            (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
          (G.principalConnectionForm hA hAmem))).val x ![v] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm
        ⟨gaugeAction ℝ O A x v,
          gaugeAction_mem_matrixLieAlgebra
            (Filter.eventually_of_mem (X.isOpen.mem_nhds x.property) hOmem)
            (hAmem x x.property v)⟩ := by
  refine G.groupLieAlgebraEquivMatrixLieAlgebra.eq_symm_apply.mpr (Subtype.ext ?_)
  dsimp only
  let O' := G.liftOfMemOn hOmem
  have hO' : ContMDiff 𝓘(ℝ, E) _ ∞ O' := G.contMDiff_liftOfMemOn le_rfl hO hOmem
  have htriv :=
    PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply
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
  refine (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
    htriv).trans ?_
  refine (congrArg Subtype.val (G.groupLieAlgebraEquivMatrixLieAlgebra.map_add _ _)).trans ?_
  rw [AddMemClass.coe_add]
  exact (congrArg₂ (· + ·) had hmc).trans <| by
    rw [gaugeAction_apply, rightMaurerCartan_apply, sub_eq_add_neg]

open PrincipalBundle in
/-- **Curvature transforms by `Ad(O)` under the principal-bundle gauge action**: pulling back the
curvature of `(Φ_{u⁻¹})^* (G.principalConnectionForm hA hAmem)` along `x ↦ (x, 1)` yields
`O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ`. -/
theorem mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_principalConnectionForm_apply
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v w : E) :
    (SmoothForm.mpullback (unitSection X G) contMDiff_unitSection
        (gaugeCurvature
          (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
          (GroupLieAlgebra.bracketCLM
            (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
          (SmoothForm.mpullback
            (gaugeMap (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.val)
            (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
              (G.principalGaugeOfContDiffOn hO hOmem)⁻¹.property))
            (G.principalConnectionForm hA hAmem)))).val x ![v, w] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm
        ⟨O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ,
          G.mul_mul_ringInverse_mem_matrixLieAlgebra (hOmem x x.property)
            (connectionCurvature_mem_matrixLieAlgebra
              (Filter.eventually_of_mem (X.isOpen.mem_nhds x.property) hAmem) v w)⟩ := by
  refine G.groupLieAlgebraEquivMatrixLieAlgebra.eq_symm_apply.mpr (Subtype.ext ?_)
  dsimp only
  have htriv :=
    mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_unitSectionConnectionForm_apply
      (G.smoothPotentialForm hA hAmem) (G.contMDiff_liftOfMemOn le_rfl hO hOmem) x v w
  have had := G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
    (G.liftOfMemOn hOmem x)
    ((gaugeCurvature
      (𝔨 := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      (GroupLieAlgebra.bracketCLM
        (E := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
      (G.smoothPotentialForm hA hAmem)).val x ![v, w])
  rw [G.coe_liftOfMemOn, ← G.ringInverse_eq_star_of_mem_image (hOmem x x.property),
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm hA hAmem] at had
  exact (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
    htriv).trans had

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
          ((SmoothForm.mpullback (unitSection X G) contMDiff_unitSection φ).val x ![v]) :
            Matrix n n 𝕜) = A x v) :
    φ = G.principalConnectionForm hA hAmem := by
  refine hφ.eq_unitSectionConnectionForm_of_mpullback_unitSection_eq ?_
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
  refine hisConn.eq_principalConnectionForm_of_mpullback_unitSection_eq _ _ fun x v ↦ ?_
  rw [G.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_apply
      hA hAmem hO hOmem,
    LieEquiv.apply_symm_apply]

end ClosedSubgroup
