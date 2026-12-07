/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.Analysis.PDE.YangMills.LieAlgebraValued
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Trivial
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Principal-bundle comparison for smooth matrix gauge fields

On an open subset `X` of a real normed space `E`, the pointwise gauge calculus of
`TauCeti.Analysis.PDE.YangMills.GaugeIdentities` represents a gauge field for a closed subgroup
`G ≤ U(n)` by a smooth `𝔤`-valued one-form `A : E → E →L[ℝ] Matrix n n 𝕜` (where
`𝔤 = G.matrixLieAlgebra`), its curvature by
`F[A]_{vw} = ∂ᵥA_w - ∂_wA_v + [A_v, A_w]` (`TauCeti.connectionCurvature`), and the action of a
smooth `G`-valued gauge transformation `O : E → Matrix n n 𝕜` by
`O·A = Ad(O) A - (∂O) O⁻¹` (`TauCeti.gaugeAction`).

This file identifies that coordinate description with the intrinsic geometry of a principal
connection on the trivial principal `G`-bundle `Bundle.Trivial X G`:

* `A` determines a smooth `GroupLieAlgebra IG G`-valued one-form `TauCeti.smoothPotentialForm` on
  `X`, and hence a principal connection form `TauCeti.principalConnectionForm` on
  `Bundle.Trivial X G` (`TauCeti.isConnectionForm_principalConnectionForm`).
* Pulling `principalConnectionForm` back along the canonical unit section `x ↦ (x, 1)` recovers `A`
  under `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, and this uniquely characterizes
  `principalConnectionForm` among principal connections on `Bundle.Trivial X G`.
* Pulling the principal curvature `gaugeCurvature` of `principalConnectionForm` back along the unit
  section recovers `connectionCurvature ℝ A`
  (`TauCeti.mpullback_unitSection_gaugeCurvature_principalConnectionForm_eq_connectionCurvature`).
* A smooth `G`-valued map `O` on `X` lifts to a gauge transformation `u` in
  `PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)` (`TauCeti.principalGaugeOfContDiffOn`) whose
  left action `(Φ_{u⁻¹})^*` sends the principal connection of `A` to that of `O·A`
  (`TauCeti.mpullback_gaugeMap_inv_principalConnectionForm`), acts on the unit-section potential by
  `A ↦ O·A`, and conjugates the unit-section curvature by `Ad(O)`.

Derivatives of matrix-valued maps use the `L∞` operator norm `Matrix.Norms.Operator`, whose
topology is `Matrix.linftyOpTopologicalSpace`, matching the canonical Lie-group structure on `G`.

## Main definitions

* `TauCeti.smoothPotentialForm`: the smooth `GroupLieAlgebra IG G`-valued one-form on `X`
  corresponding to a smooth `G.matrixLieAlgebra`-valued potential `A`.
* `TauCeti.principalConnectionForm`: the principal connection form on `Bundle.Trivial X G`
  determined by `A`.
* `TauCeti.liftToClosedSubgroup`: lifts a `G`-valued matrix map `O` on `X` to a map `X → G`.
* `TauCeti.principalGaugeOfContDiffOn`: lifts a smooth `G`-valued matrix map `O` on `X` to an
  element of `PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)`.

## Main results

* `TauCeti.contDiffOn_gaugeAction_of_mem_unitary`: regularity of the gauge action `O·A` for a
  unitary-valued map `O` in any normed real star-algebra.
* `TauCeti.isConnectionForm_principalConnectionForm`: `principalConnectionForm` is a principal
  connection form on `Bundle.Trivial X G`.
* `TauCeti.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm`:
  its local potential in the section `x ↦ (x, 1)` is `A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq`:
  a principal connection on `Bundle.Trivial X G` whose unit-section potential reads as `A` equals
  `principalConnectionForm`.
* `TauCeti.coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm`: the exterior
  derivative of `smoothPotentialForm` reads as `∂ᵥA_w - ∂_wA_v`.
* `TauCeti.mpullback_unitSection_gaugeCurvature_principalConnectionForm_eq_connectionCurvature`:
  the curvature of `principalConnectionForm` in the unit section is `connectionCurvature ℝ A`.
* `TauCeti.mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_eq_gaugeAction`:
  the gauge transformation `u = principalGaugeOfContDiffOn` acts on the unit-section potential by
  `A ↦ O·A`.
* `TauCeti.mpullback_gaugeMap_inv_principalConnectionForm`: `(Φ_{u⁻¹})^*` maps the principal
  connection of `A` to the principal connection of `O·A`.
* `TauCeti.mpullback_unitSection_gaugeCurvature_gaugeMap_inv_principalConnectionForm`:
  `(Φ_{u⁻¹})^*` conjugates the unit-section curvature by `Ad(O)`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, Sections 1 and 5.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Set TopologicalSpace TauCeti.Lie
open scoped ContDiff Manifold Ring Topology

namespace TauCeti

/-! ### Smooth one-forms and gauge-action regularity on an open subset of a normed space -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contMDiffAt_form_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {φ : RoughForm 𝓘(ℝ, E) E F k} {x : E} {m : WithTop ℕ∞}
    (hφ : ContDiffAt ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F) m φ x) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x := by
  refine contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  simp only [RoughForm.inChartAt_modelSpace, modelWithCornersSelf_coe, range_id]
  exact contDiffWithinAt_univ.mpr hφ

private def smoothOneFormOfContDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Opens E} {B : E → E →L[ℝ] F} (hB : ContDiffOn ℝ ∞ B (X : Set E)) :
    SmoothForm 𝓘(ℝ, E) X F 1 :=
  let e : (E →L[ℝ] F) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] F) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let φ : RoughForm 𝓘(ℝ, E) E F 1 := fun y ↦ e (B y)
  have hφ : ContDiffOn ℝ (E := E) (F := E [⋀^Fin 1]→L[ℝ] F) ∞ φ (X : Set E) :=
    e.contDiff.comp_contDiffOn hB
  have his : IsSmoothForm 𝓘(ℝ, E) ∞ (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : X → E) φ) := by
    rw [isSmoothForm_def]
    intro x
    exact (contMDiffAt_form_of_contDiffAt
      (hφ.contDiffAt (X.isOpen.mem_nhds x.property))).mpullback_form
      (contMDiff_subtypeVal (n := ∞) x) (by simp)
  ⟨mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : X → E) φ, his.mem_smoothBundleForms⟩

private theorem smoothOneFormOfContDiffOn_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Opens E} {B : E → E →L[ℝ] F} (hB : ContDiffOn ℝ ∞ B (X : Set E))
    (x : X) (v : E) :
    (smoothOneFormOfContDiffOn hB).val x ![v] = B x v := by
  let φ : RoughForm 𝓘(ℝ, E) E F 1 :=
    fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) (B y)
  exact (congrArg (fun f ↦ f ![v]) (mpullback_subtype_val_apply φ x)).trans
    (show (ContinuousAlternatingMap.ofSubsingleton ℝ E F 0 (B x)) ![v] = B x v by simp)

private theorem mextDeriv_smoothOneFormOfContDiffOn_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Opens E} {B : E → E →L[ℝ] F} (hB : ContDiffOn ℝ ∞ B (X : Set E))
    (x : X) (v w : E) :
    mextDeriv (smoothOneFormOfContDiffOn hB).val x ![v, w] =
      fderiv ℝ B (x : E) v w - fderiv ℝ B (x : E) w v := by
  let e : (E →L[ℝ] F) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] F) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let φ : RoughForm 𝓘(ℝ, E) E F 1 := fun y ↦ e (B y)
  have hφ : ContDiffAt ℝ (E := E) (F := E [⋀^Fin 1]→L[ℝ] F) ∞ φ (x : E) :=
    e.contDiff.contDiffAt.comp (x : E) (hB.contDiffAt (X.isOpen.mem_nhds x.property))
  have hBd : DifferentiableAt ℝ B (x : E) :=
    (hB.contDiffAt (X.isOpen.mem_nhds x.property)).differentiableAt (by simp)
  have h2 (u : E) : fderiv ℝ (fun y ↦ B y u) (x : E) =
      (ContinuousLinearMap.apply ℝ F u).comp (fderiv ℝ B (x : E)) :=
    ((ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp (x : E) hBd.hasFDerivAt).fderiv
  have hval : (smoothOneFormOfContDiffOn hB).val =
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : X → E) φ := rfl
  rw [hval, ← mpullback_mextDeriv_at (contMDiff_subtypeVal (n := 2) x)
      ((contMDiffAt_form_of_contDiffAt hφ).of_le (by simp)),
    mpullback_subtype_val_apply, mextDeriv_eq_extDeriv]
  exact (extDeriv_apply_pair_of_differentiableAt (hφ.differentiableAt (by simp)) v w).trans
    (congrArg₂ (· - ·)
      (congrArg (fun L ↦ L v) (h2 w))
      (congrArg (fun L ↦ L w) (h2 v)))

private def smoothFormOfMapCoeffEq {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {X : Opens E} (φ : RoughForm 𝓘(ℝ, E) X F' 1)
    (L : F →L[ℝ] F') (ψ : SmoothForm 𝓘(ℝ, E) X F 1)
    (heq : ∀ (x : X) (v : E), φ x ![v] = L (ψ.val x ![v])) :
    SmoothForm 𝓘(ℝ, E) X F' 1 :=
  ⟨φ, (show φ = (SmoothForm.mapCoeff L ψ).val by
    funext x
    refine ContinuousAlternatingMap.ext fun u ↦ ?_
    have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hu]
    exact heq x (u 0)) ▸ (SmoothForm.mapCoeff L ψ).property⟩

/-- Regularity of `gaugeAction ℝ O A` on an open set `X ⊆ E` when `O` takes unitary values on `X`:
if `A` is `C^m` on `X` and `O` is `C^r` on `X` with `m + 1 ≤ r`, then `O·A` is `C^m` on `X`. -/
theorem contDiffOn_gaugeAction_of_mem_unitary {𝔸 : Type*} [NormedRing 𝔸] [StarRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]
    {m r : WithTop ℕ∞} (hmr : m + 1 ≤ r) {X : Opens E}
    {A : E → E →L[ℝ] 𝔸} (hA : ContDiffOn ℝ m A X)
    {O : E → 𝔸} (hO : ContDiffOn ℝ r O X) (hOmem : ∀ x ∈ X, O x ∈ unitary 𝔸) :
    ContDiffOn ℝ m (gaugeAction ℝ O A) X := by
  have hm_le : m ≤ r := le_trans (by simp) hmr
  have hOm : ContDiffOn ℝ m O (X : Set E) := hO.of_le hm_le
  have hstar : ContDiffOn ℝ m (fun y ↦ star (O y)) (X : Set E) :=
    (starL' ℝ (A := 𝔸)).toContinuousLinearMap.contDiff.comp_contDiffOn hOm
  have hinv : EqOn (fun y ↦ (O y)⁻¹ʳ) (fun y ↦ star (O y)) (X : Set E) := fun y hy ↦ by
    change (O y)⁻¹ʳ = star (O y)
    exact Unitary.ringInverse_coe ⟨O y, hOmem y hy⟩
  have hinv_cd : ContDiffOn ℝ m (fun y ↦ (O y)⁻¹ʳ) (X : Set E) := hstar.congr hinv
  have hfderiv : ContDiffOn ℝ m (fderiv ℝ O) (X : Set E) :=
    hO.fderiv_of_isOpen X.isOpen hmr
  have hO_mul : ContDiffOn ℝ m (fun y ↦ mul ℝ 𝔸 (O y)) (X : Set E) :=
    (mul ℝ 𝔸).contDiff.comp_contDiffOn hOm
  have hinv_mul : ContDiffOn ℝ m (fun y ↦ (mul ℝ 𝔸).flip (O y)⁻¹ʳ) (X : Set E) :=
    (mul ℝ 𝔸).flip.contDiff.comp_contDiffOn hinv_cd
  have h1 : ContDiffOn ℝ m
      (fun y ↦ ((mul ℝ 𝔸).flip (O y)⁻¹ʳ).comp ((mul ℝ 𝔸 (O y)).comp (A y))) (X : Set E) :=
    hinv_mul.clm_comp (hO_mul.clm_comp hA)
  have h2 : ContDiffOn ℝ m
      (fun y ↦ ((mul ℝ 𝔸).flip (O y)⁻¹ʳ).comp (fderiv ℝ O y)) (X : Set E) :=
    hinv_mul.clm_comp hfderiv
  refine (h1.sub h2).congr fun y _ ↦ ?_
  ext v
  simp [gaugeAction_apply, rightMaurerCartan_apply]

end NormedSpace

/-! ### Principal-bundle comparison for a closed subgroup `G ≤ U(n)` -/

section PrincipalComparison

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section Lift

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace E]

/-- Lifts a matrix-valued map `O : E → Matrix n n 𝕜` taking values in `G` on an open set `X ⊆ E`
to a `G`-valued map `X → G`. -/
def liftToClosedSubgroup (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {X : Opens E}
    {O : E → Matrix n n 𝕜}
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) : G :=
  ⟨(hOmem x x.property).choose, (hOmem x x.property).choose_spec.1⟩

/-- The matrix underlying `liftToClosedSubgroup G hOmem x` is `O x`. -/
@[simp]
theorem coe_liftToClosedSubgroup (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {X : Opens E}
    {O : E → Matrix n n 𝕜}
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) :
    ((liftToClosedSubgroup G hOmem x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O x :=
  (hOmem x x.property).choose_spec.2

end Lift

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

private def matrixInclusionCLM (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
      Matrix n n 𝕜 :=
  mvfderiv
    𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
    (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1

private theorem matrixInclusionCLM_apply (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G) :
    matrixInclusionCLM G ξ = (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) :=
  (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply ξ).symm

private theorem coe_groupLieAlgebraEquiv_add (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (ξ η : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra (ξ + η) : Matrix n n 𝕜) =
      (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) +
        (G.groupLieAlgebraEquivMatrixLieAlgebra η : Matrix n n 𝕜) :=
  congrArg Subtype.val (map_add G.groupLieAlgebraEquivMatrixLieAlgebra ξ η)

/-- A continuous real-linear left inverse to `matrixInclusionCLM G`, sending every element of
`G.matrixLieAlgebra` to its preimage under `G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
private def matrixLieAlgebraRetraction (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    Matrix n n 𝕜 →L[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
  let hW := (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec
  let L : Matrix n n 𝕜 →ₗ[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
    G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap.comp
      (G.matrixLieAlgebra.toSubmodule.projectionOnto _ hW)
  L.toContinuousLinearMap

private theorem matrixLieAlgebraRetraction_apply_of_mem
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {M : Matrix n n 𝕜}
    (hM : M ∈ G.matrixLieAlgebra) :
    matrixLieAlgebraRetraction G M =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨M, hM⟩ := by
  let hW := (Submodule.exists_isCompl G.matrixLieAlgebra.toSubmodule).choose_spec
  change G.groupLieAlgebraEquivMatrixLieAlgebra.symm
      (G.matrixLieAlgebra.toSubmodule.projectionOnto _ hW M) = _
  rw [Submodule.projectionOnto_apply_of_mem_left hW hM]

variable (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- **The smooth `GroupLieAlgebra IG G`-valued one-form** on an open subset `X ⊆ E` determined by a
smooth `G.matrixLieAlgebra`-valued potential `A : E → E →L[ℝ] Matrix n n 𝕜`. At each `(x, v)` its
value is the canonical preimage of `A x v ∈ G.matrixLieAlgebra` under
`G.groupLieAlgebraEquivMatrixLieAlgebra`. -/
def smoothPotentialForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm 𝓘(ℝ, E) X
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1 :=
  smoothFormOfMapCoeffEq
    (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E _ (0 : Fin 1)
      (G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap.toContinuousLinearMap.comp
        ((A x).codRestrict G.matrixLieAlgebra.toSubmodule (hAmem x x.property))))
    (matrixLieAlgebraRetraction G) (smoothOneFormOfContDiffOn hA)
    fun x v ↦ by
      rw [smoothOneFormOfContDiffOn_apply hA x v,
        matrixLieAlgebraRetraction_apply_of_mem G (hAmem x x.property v)]
      exact (ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ E _ (0 : Fin 1) _ ![v]).trans
        (congrFun (LinearMap.coe_toContinuousLinearMap'
          G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap) _)

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, `smoothPotentialForm` evaluates to `A x v`. -/
@[simp]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((smoothPotentialForm G hA hAmem).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  have hval : (smoothPotentialForm G hA hAmem).val x ![v] =
      G.groupLieAlgebraEquivMatrixLieAlgebra.symm ⟨A x v, hAmem x x.property v⟩ :=
    (ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ E _ (0 : Fin 1) _ ![v]).trans
      (congrFun (LinearMap.coe_toContinuousLinearMap'
        G.groupLieAlgebraEquivMatrixLieAlgebra.symm.toLinearMap) _)
  exact (congrArg (fun ξ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜)) hval).trans
    (congrArg Subtype.val
      (LieEquiv.apply_symm_apply G.groupLieAlgebraEquivMatrixLieAlgebra
        ⟨A x v, hAmem x x.property v⟩))

/-- `smoothPotentialForm` depends only on the values of `A` on `X`. -/
theorem smoothPotentialForm_congr {X : Opens E} {A A' : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    (hA' : ContDiffOn ℝ ∞ A' X) (hAmem' : ∀ x ∈ X, ∀ v, A' x v ∈ G.matrixLieAlgebra)
    (heq : ∀ x ∈ X, A x = A' x) :
    smoothPotentialForm G hA hAmem = smoothPotentialForm G hA' hAmem' := by
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ G.groupLieAlgebraEquivMatrixLieAlgebra.injective <|
    Subtype.ext ?_
  exact (coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm G hA hAmem x v).trans <|
    (congrArg (fun L ↦ L v) (heq x x.property)).trans
      (coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm G hA' hAmem' x v).symm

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
    G (smoothPotentialForm G hA hAmem)

/-- `principalConnectionForm G hA hAmem` is a principal connection form on `Bundle.Trivial X G`. -/
theorem isConnectionForm_principalConnectionForm {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    PrincipalBundle.IsConnectionForm (principalConnectionForm G hA hAmem) :=
  PrincipalBundle.isConnectionForm_trivialConnectionForm _ G (smoothPotentialForm G hA hAmem)

/-- Pulling `principalConnectionForm` back along the unit section `x ↦ (x, 1)` yields
`smoothPotentialForm`. -/
@[simp]
theorem mpullback_unitSection_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) :
    SmoothForm.mpullback (PrincipalBundle.unitSection X G) PrincipalBundle.contMDiff_unitSection
        (principalConnectionForm G hA hAmem) =
      smoothPotentialForm G hA hAmem :=
  PrincipalBundle.mpullback_unitSection_trivialConnectionForm (smoothPotentialForm G hA hAmem)

/-- **The local potential of `principalConnectionForm` in the section `x ↦ (x, 1)` is `A`.** -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_unitSection_principalConnectionForm
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (principalConnectionForm G hA hAmem)).val x ![v]) : Matrix n n 𝕜) =
      A x v := by
  rw [mpullback_unitSection_principalConnectionForm,
    coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm]

/-- **Uniqueness**: any principal connection form on `Bundle.Trivial X G` whose local potential in
the section `x ↦ (x, 1)` reads as `A` through `groupLieAlgebraEquivMatrixLieAlgebra` equals
`principalConnectionForm G hA hAmem`. -/
theorem PrincipalBundle.IsConnectionForm.eq_principalConnectionForm_of_mpullback_unitSection_eq
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜}
    (hA : ContDiffOn ℝ ∞ A X) (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {φ : SmoothForm
      (𝓘(ℝ, E).prod
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule))
      (ManifoldTotalSpace G (Bundle.Trivial X G))
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule 1}
    (hφ : PrincipalBundle.IsConnectionForm φ)
    (hpot : ∀ (x : X) (v : E),
      (G.groupLieAlgebraEquivMatrixLieAlgebra
          ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
            PrincipalBundle.contMDiff_unitSection φ).val x ![v]) : Matrix n n 𝕜) = A x v) :
    φ = principalConnectionForm G hA hAmem := by
  refine hφ.eq_trivialConnectionForm_of_mpullback_unitSection_eq ?_
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ G.groupLieAlgebraEquivMatrixLieAlgebra.injective <|
    Subtype.ext ?_
  exact (hpot x v).trans
    (coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm G hA hAmem x v).symm

/-! ### Curvature comparison -/

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, the exterior derivative of `smoothPotentialForm`
equals `∂ᵥA_w - ∂_wA_v`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra) (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (mextDeriv (smoothPotentialForm G hA hAmem).val x ![v, w]) : Matrix n n 𝕜) =
      fderiv ℝ A x v w - fderiv ℝ A x w v := by
  let a := smoothPotentialForm G hA hAmem
  have hmap : RoughForm.mapCoeff (matrixInclusionCLM G) a.val =
      (smoothOneFormOfContDiffOn hA).val := by
    funext y
    refine ContinuousAlternatingMap.ext fun u ↦ ?_
    have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
    rw [RoughForm.mapCoeff_apply, hu]
    exact (matrixInclusionCLM_apply G _).trans <|
      (coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm G hA hAmem y (u 0)).trans
        (smoothOneFormOfContDiffOn_apply hA y (u 0)).symm
  have h1 : (G.groupLieAlgebraEquivMatrixLieAlgebra (mextDeriv a.val x ![v, w]) : Matrix n n 𝕜) =
      RoughForm.mapCoeff (matrixInclusionCLM G) (mextDeriv a.val) x ![v, w] := by
    rw [RoughForm.mapCoeff_apply]
    exact (matrixInclusionCLM_apply G _).symm
  have h2 : RoughForm.mapCoeff (matrixInclusionCLM G) (mextDeriv a.val) =
      mextDeriv (smoothOneFormOfContDiffOn hA).val := by
    rw [← mextDeriv_mapCoeff (matrixInclusionCLM G) (a.isSmoothForm.of_le (by simp)), hmap]
  exact h1.trans <| (congrArg (fun φ ↦ φ x ![v, w]) h2).trans
    (mextDeriv_smoothOneFormOfContDiffOn_apply hA x v w)

/-- **Curvature of the local potential**: under `groupLieAlgebraEquivMatrixLieAlgebra`, the
principal-bundle curvature formula `da + ½ [a ∧ a]` of `smoothPotentialForm` equals
`connectionCurvature ℝ A`. In particular, this applies to `β = G.groupLieAlgebraBracketCLM`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {β : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule}
    (hβ : ∀ ξ η : GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G,
      β ξ η = ⁅ξ, η⁆)
    (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((gaugeCurvature β (smoothPotentialForm G hA hAmem)).val x ![v, w]) : Matrix n n 𝕜) =
      connectionCurvature ℝ A x v w := by
  let a := smoothPotentialForm G hA hAmem
  have hskew : ∀ ξ η, β ξ η = -β η ξ := fun ξ η ↦
    (hβ ξ η).trans <|
      (@lie_skew (GroupLieAlgebra
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G)
          _ ξ η).symm.trans
        (congrArg Neg.neg (hβ η ξ).symm)
  have hbr : (G.groupLieAlgebraEquivMatrixLieAlgebra (β (a.val x ![v]) (a.val x ![w])) :
        Matrix n n 𝕜) = ⁅A x v, A x w⁆ := by
    let ξ : GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G :=
      a.val x ![v]
    let η : GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G :=
      a.val x ![w]
    have h1 : (G.groupLieAlgebraEquivMatrixLieAlgebra (β ξ η) : Matrix n n 𝕜) =
        ⁅(G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜),
          (G.groupLieAlgebraEquivMatrixLieAlgebra η : Matrix n n 𝕜)⁆ := by
      refine (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
        (hβ ξ η)).trans ?_
      exact congrArg Subtype.val (LieEquiv.map_lie G.groupLieAlgebraEquivMatrixLieAlgebra ξ η)
    exact h1.trans <| congrArg₂ (⁅·, ·⁆)
      (coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm G hA hAmem x v)
      (coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm G hA hAmem x w)
  exact (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
      (gaugeCurvature_val β hskew a x v w)).trans
    ((coe_groupLieAlgebraEquiv_add G _ _).trans <|
      (congrArg₂ (· + ·)
        (coe_groupLieAlgebraEquivMatrixLieAlgebra_mextDeriv_smoothPotentialForm G hA hAmem x v w)
        hbr).trans
        (connectionCurvature_apply A x v w).symm)

/-- **The curvature of `principalConnectionForm` in the section `x ↦ (x, 1)` is `F[A]`.**
In particular, this applies to `β = G.groupLieAlgebraBracketCLM`. -/
theorem mpullback_unitSection_gaugeCurvature_principalConnectionForm_eq_connectionCurvature
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {β : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule}
    (hβ : ∀ ξ η : GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G,
      β ξ η = ⁅ξ, η⁆)
    (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (gaugeCurvature β (principalConnectionForm G hA hAmem))).val x ![v, w]) :
        Matrix n n 𝕜) =
      connectionCurvature ℝ A x v w := by
  rw [principalConnectionForm,
    PrincipalBundle.mpullback_unitSection_gaugeCurvature_trivialConnectionForm]
  exact coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm G hA hAmem
    hβ x v w

/-! ### Gauge transformation comparison -/

/-- If `O : E → Matrix n n 𝕜` is smooth on `X` and takes values in `G`, its lift `X → G` is
smooth. -/
theorem contMDiff_liftToClosedSubgroup {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ContMDiff 𝓘(ℝ, E)
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule)
      ∞ (liftToClosedSubgroup G hOmem) := by
  rw [ClosedSubgroup.contMDiff_iff_matrixVal le_rfl]
  have hcomp : (fun x : X ↦
        ((liftToClosedSubgroup G hOmem x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) =
      O ∘ (Subtype.val : X → E) :=
    funext (coe_liftToClosedSubgroup G hOmem)
  rw [hcomp]
  exact hO.contMDiff_comp_subtypeVal

/-- **The principal-bundle gauge transformation** in
`PrincipalBundle.gaugeGroup G (Bundle.Trivial X G)` lifted from a smooth `G`-valued matrix map
`O : E → Matrix n n 𝕜` on `X`. -/
def principalGaugeOfContDiffOn {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    PrincipalBundle.gaugeGroup G (Bundle.Trivial X G) 𝓘(ℝ, E)
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) :=
  PrincipalBundle.trivialGauge (contMDiff_liftToClosedSubgroup G hO hOmem)

/-- Along the unit section `x ↦ (x, 1)`, `principalGaugeOfContDiffOn G hO hOmem` evaluates to
`O x`. -/
@[simp]
theorem coe_principalGaugeOfContDiffOn_unitSection {X : Opens E} {O : E → Matrix n n 𝕜}
    (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) :
    (((principalGaugeOfContDiffOn G hO hOmem).val (PrincipalBundle.unitSection X G x) :
        Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O x := by
  simp [principalGaugeOfContDiffOn]

/-- **The gauge transformation `u = O` acts on the unit-section potential by `A ↦ O·A`.** Pulling
`principalConnectionForm` back along the inverse gauge automorphism `Φ_{u⁻¹}` and restricting to
the unit section `x ↦ (x, 1)` gives `gaugeAction ℝ O A` under
`groupLieAlgebraEquivMatrixLieAlgebra`. -/
theorem mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_eq_gaugeAction
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (x : X) (v : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (SmoothForm.mpullback
            (PrincipalBundle.gaugeMap (principalGaugeOfContDiffOn G hO hOmem)⁻¹.val)
            (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
              (principalGaugeOfContDiffOn G hO hOmem)⁻¹.property))
            (principalConnectionForm G hA hAmem))).val x ![v]) : Matrix n n 𝕜) =
      gaugeAction ℝ O A x v := by
  have htriv :=
    PrincipalBundle.mpullback_unitSection_mpullback_gaugeMap_inv_trivialConnectionForm
      (smoothPotentialForm G hA hAmem) (contMDiff_liftToClosedSubgroup G hO hOmem) x v
  have hmc :=
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm
      (((contMDiff_liftToClosedSubgroup G hO hOmem) x).mdifferentiableAt (by simp)) v
  have hdO : mvfderiv 𝓘(ℝ, E)
        (fun y : X ↦
          ((liftToClosedSubgroup G hOmem y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
        x v = fderiv ℝ O (x : E) v := by
    have hcomp : (fun y : X ↦
          ((liftToClosedSubgroup G hOmem y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) =
        O ∘ (Subtype.val : X → E) := funext (coe_liftToClosedSubgroup G hOmem)
    rw [hcomp]
    exact (mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ, E)) _ x v).trans <|
      (Manifold.mfderiv_comp_subtype_val_apply (f := O) v).trans (by rw [mfderiv_eq_fderiv]; rfl)
  have hinv : star (O x) = (O x)⁻¹ʳ := by
    obtain ⟨g, _, hgx⟩ := hOmem x x.property
    rw [← hgx, Unitary.ringInverse_coe]
  have had :=
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
      (liftToClosedSubgroup G hOmem x) ((smoothPotentialForm G hA hAmem).val x ![v])
  rw [coe_liftToClosedSubgroup,
    coe_groupLieAlgebraEquivMatrixLieAlgebra_smoothPotentialForm, hinv] at had
  have hmc' : (G.groupLieAlgebraEquivMatrixLieAlgebra
      ((SmoothForm.mpullback (fun y : X ↦ (liftToClosedSubgroup G hOmem y)⁻¹)
        (contMDiff_liftToClosedSubgroup G hO hOmem).inv
        (leftMaurerCartanForm _ G)).val x ![v]) : Matrix n n 𝕜) =
      -(fderiv ℝ O (x : E) v * (O x)⁻¹ʳ) := by
    rw [SmoothForm.coe_mpullback]
    exact hmc.trans (by rw [hdO, coe_liftToClosedSubgroup, hinv])
  exact (congrArg (fun ζ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ζ : Matrix n n 𝕜))
      (eq_add_of_sub_eq htriv)).trans <|
    (coe_groupLieAlgebraEquiv_add G _ _).trans <|
      (congrArg₂ (· + ·) had hmc').trans
        (by rw [gaugeAction_apply, rightMaurerCartan_apply, sub_eq_add_neg])

/-- **Equality of principal connections under gauge transformation**: pulling back
`principalConnectionForm G hA hAmem` along `Φ_{u⁻¹}` (for `u = principalGaugeOfContDiffOn G hO
hOmem`) gives the principal connection form of `gaugeAction ℝ O A`. -/
theorem mpullback_gaugeMap_inv_principalConnectionForm {X : Opens E}
    {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    SmoothForm.mpullback
        (PrincipalBundle.gaugeMap (principalGaugeOfContDiffOn G hO hOmem)⁻¹.val)
        (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
          (principalGaugeOfContDiffOn G hO hOmem)⁻¹.property))
        (principalConnectionForm G hA hAmem) =
      principalConnectionForm G
        (contDiffOn_gaugeAction_of_mem_unitary le_rfl hA hO fun x hx ↦ by
          obtain ⟨g, _, hgx⟩ := hOmem x hx
          exact hgx ▸ g.property)
        (fun x hx v ↦ gaugeAction_mem_matrixLieAlgebra
          (Filter.eventually_of_mem (X.isOpen.mem_nhds hx) hOmem) (hAmem x hx v)) := by
  have hisConn : PrincipalBundle.IsConnectionForm
      (SmoothForm.mpullback
        (PrincipalBundle.gaugeMap (principalGaugeOfContDiffOn G hO hOmem)⁻¹.val)
        (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
          (principalGaugeOfContDiffOn G hO hOmem)⁻¹.property))
        (principalConnectionForm G hA hAmem)) :=
    (isConnectionForm_principalConnectionForm G hA hAmem).mpullback_gaugeMap
      (principalGaugeOfContDiffOn G hO hOmem)⁻¹.property
  exact hisConn.eq_principalConnectionForm_of_mpullback_unitSection_eq G _ _ fun x v ↦
    mpullback_unitSection_mpullback_gaugeMap_inv_principalConnectionForm_eq_gaugeAction
      G hA hAmem hO hOmem x v

/-- **Curvature transforms by `Ad(O)` under the principal-bundle gauge action**: pulling back the
curvature of `(Φ_{u⁻¹})^* (principalConnectionForm G hA hAmem)` along `x ↦ (x, 1)` yields
`O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ`. -/
theorem mpullback_unitSection_gaugeCurvature_gaugeMap_inv_principalConnectionForm
    {X : Opens E} {A : E → E →L[ℝ] Matrix n n 𝕜} (hA : ContDiffOn ℝ ∞ A X)
    (hAmem : ∀ x ∈ X, ∀ v, A x v ∈ G.matrixLieAlgebra)
    {O : E → Matrix n n 𝕜} (hO : ContDiffOn ℝ ∞ O X)
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    {β : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule}
    (hβ : ∀ ξ η : GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule) G,
      β ξ η = ⁅ξ, η⁆)
    (x : X) (v w : E) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((SmoothForm.mpullback (PrincipalBundle.unitSection X G)
          PrincipalBundle.contMDiff_unitSection
          (gaugeCurvature β (SmoothForm.mpullback
            (PrincipalBundle.gaugeMap (principalGaugeOfContDiffOn G hO hOmem)⁻¹.val)
            (PrincipalBundle.contMDiff_gaugeMap (PrincipalBundle.contMDiff_of_mem_gaugeGroup
              (principalGaugeOfContDiffOn G hO hOmem)⁻¹.property))
            (principalConnectionForm G hA hAmem)))).val x ![v, w]) : Matrix n n 𝕜) =
      O x * connectionCurvature ℝ A x v w * (O x)⁻¹ʳ := by
  let _ : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule :=
    G.embeddedLieSubgroupData.finiteDimensional
  open PrincipalBundle in
  have htriv := mpullback_unitSection_gaugeCurvature_mpullback_gaugeMap_inv_trivialConnectionForm
    hβ (smoothPotentialForm G hA hAmem) (contMDiff_liftToClosedSubgroup G hO hOmem) x v w
  have hinv : star (O x) = (O x)⁻¹ʳ := by
    obtain ⟨g, _, hgx⟩ := hOmem x x.property
    rw [← hgx, Unitary.ringInverse_coe]
  have had :=
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap
      (liftToClosedSubgroup G hOmem x)
      ((gaugeCurvature β (smoothPotentialForm G hA hAmem)).val x ![v, w])
  rw [coe_liftToClosedSubgroup, hinv,
    coe_groupLieAlgebraEquivMatrixLieAlgebra_gaugeCurvature_smoothPotentialForm G hA hAmem hβ]
    at had
  exact (congrArg (fun ξ ↦ (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜)) htriv).trans
    had

end PrincipalComparison

end TauCeti
