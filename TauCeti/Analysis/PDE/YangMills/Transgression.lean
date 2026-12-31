/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression
public import TauCeti.Topology.Algebra.Lie.Bracket
import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
import TauCeti.Geometry.Manifold.FiberBundle.Principal.ChernWeil.Trivial

/-!
# The transgression formula for a compact matrix structure group

Let `S` be a compact matrix structure group with Lie algebra `𝔤` (`S.NormedLieAlgebra`), let `f` be
a symmetric `Ad(G)`-invariant `k`-linear form on `𝔤`, and let `a` be a smooth `𝔤`-valued one-form
on a manifold, with curvature `F_a = da + ½ [a ∧ a]`. This file proves that `f(F_a ∧ ⋯ ∧ F_a)` is
closed and, for `k > 0`, that it is the exterior derivative of the transgression form `T_f(a)`
(`TauCeti.gaugeTransgression`).

The corresponding statements for the Lie algebra of an abstract Lie group are
`TauCeti.isClosed_multilinearWedgePow_gaugeCurvature` and `TauCeti.mextDerivₗ_gaugeTransgression`.
They are applied to `S.group`, whose Lie algebra is identified with `𝔤` by
`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.isClosed_multilinearWedgePow_gaugeCurvature`:
  `f(F_a ∧ ⋯ ∧ F_a)` is closed.
* `TauCeti.CompactMatrixStructureGroup.mextDerivₗ_gaugeTransgression`:
  `d T_f(a) = f(F_a ∧ ⋯ ∧ F_a)`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Lemma 6.7.
* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

open ContinuousMultilinearMap (symmetric)
open TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- The concrete submodule is written out, as in
-- `TauCeti.Analysis.PDE.YangMills.PrincipalConnection`: instance search through
-- `ClosedSubgroup.modelSpace` exhausts its budget.
local notation "ModelSpace(" G ", " n ")" =>
  LieSubalgebra.toSubmodule
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n ℂ)) (ClosedSubgroup.toGL G))

variable {n : Type*} [Fintype n] [DecidableEq n]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}

namespace ClosedSubgroup

variable (G : ClosedSubgroup (Matrix.unitaryGroup n ℂ))

/-- The normed group structure of the model space that `ClosedSubgroup.instLieGroup` uses. -/
private local instance instNormedAddCommGroupModelSpace : NormedAddCommGroup ModelSpace(G, n) :=
  Submodule.normedAddCommGroup _

/-- The real normed space structure of the model space, stated directly since instance search for it
exhausts its budget. -/
private local instance instNormedSpaceModelSpace : NormedSpace ℝ ModelSpace(G, n) :=
  Submodule.normedSpace _

/-- `TauCeti.isClosed_multilinearWedgePow_gaugeCurvature` for a normed space `V` identified with the
matrix Lie algebra of `G`. The Lie group structure of `G` is stated for the operator-norm topology
of matrices, which agrees with the entrywise topology only by unfolding, so this is stated for `G`
and then applied to the group of a structure group. -/
private theorem isClosed_multilinearWedgePow_gaugeCurvature_of_equiv {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : G.matrixLieAlgebra ≃ₗ[ℝ] V)
    {β' : V →L[ℝ] V →L[ℝ] V} (hβ' : ∀ X Y, Λ ⁅X, Y⁆ = β' (Λ X) (Λ Y)) {f : V [×k]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ V W (Fin k))
    (hfAd : ∀ (g : G) (X : Fin k → G.matrixLieAlgebra),
      f (fun i ↦ Λ (G.matrixAdjointRepresentation g (X i))) = f fun i ↦ Λ (X i))
    (a : SmoothForm I M V 1) :
    (SmoothForm.multilinearWedgePow f (gaugeCurvature β' a)).IsClosed := by
  let Φ : ModelSpace(G, n) ≃ₗ[ℝ] V := G.groupLieAlgebraEquivMatrixLieAlgebra.toLinearEquiv.trans Λ
  have : FiniteDimensional ℝ V := Module.Finite.equiv Φ
  let L : ModelSpace(G, n) →L[ℝ] V := LinearMap.toContinuousLinearMap Φ.toLinearMap
  let L' : V →L[ℝ] ModelSpace(G, n) := LinearMap.toContinuousLinearMap Φ.symm.toLinearMap
  let β := GroupLieAlgebra.bracketCLM (E := ModelSpace(G, n)) 𝓘(ℝ, ModelSpace(G, n)) G
  have hβ (ξ η : GroupLieAlgebra 𝓘(ℝ, ModelSpace(G, n)) G) : β ξ η = ⁅ξ, η⁆ :=
    GroupLieAlgebra.bracketCLM_apply 𝓘(ℝ, ModelSpace(G, n)) G ξ η
  have hL (ξ η : ModelSpace(G, n)) : L (β ξ η) = β' (L ξ) (L η) :=
    (congrArg Φ (hβ ξ η)).trans ((congrArg Λ
      (G.groupLieAlgebraEquivMatrixLieAlgebra.map_lie ξ η)).trans (hβ' _ _))
  let f' : Lie.invariantPolynomials 𝓘(ℝ, ModelSpace(G, n)) G W k :=
    ⟨f.compContinuousLinearMap fun _ ↦ L, Lie.mem_invariantPolynomials_iff.2
      ⟨ContinuousMultilinearMap.mem_symmetric.2 fun v σ ↦
          ContinuousMultilinearMap.mem_symmetric.1 hf (fun i ↦ L (v i)) σ,
        fun g v ↦ (congrArg f (funext fun i ↦ congrArg Λ
          (G.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap g (v i)))).trans
            (hfAd g fun i ↦ G.groupLieAlgebraEquivMatrixLieAlgebra (v i))⟩⟩
  have ha : SmoothForm.mapCoeff L (SmoothForm.mapCoeff L' a) = a := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply]
    exact Φ.apply_symm_apply _
  have h := TauCeti.isClosed_multilinearWedgePow_gaugeCurvature hβ f' (SmoothForm.mapCoeff L' a)
  have h' : SmoothForm.multilinearWedgePow f'.val (gaugeCurvature β (SmoothForm.mapCoeff L' a)) =
      SmoothForm.multilinearWedgePow f (gaugeCurvature β' a) := by
    rw [← SmoothForm.multilinearWedgePow_mapCoeff, mapCoeff_gaugeCurvature β β' L hL, ha]
  rwa [h'] at h

end ClosedSubgroup

namespace TauCeti.CompactMatrixStructureGroup

variable {S : CompactMatrixStructureGroup n}

/-- **Invariant forms of a curvature are closed**: `d f(F_a ∧ ⋯ ∧ F_a) = 0` for a smooth one-form
`a` with values in the Lie algebra of a structure group and a symmetric `Ad(G)`-invariant form
`f`. -/
theorem isClosed_multilinearWedgePow_gaugeCurvature {f : S.NormedLieAlgebra [×k]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ S.NormedLieAlgebra W (Fin k))
    (hfAd : ∀ (g : S.group) (X : Fin k → S.NormedLieAlgebra), f (fun i ↦ S.Ad g (X i)) = f X)
    (a : SmoothForm I M S.NormedLieAlgebra 1) :
    (SmoothForm.multilinearWedgePow f
      (gaugeCurvature (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra) a)).IsClosed :=
  ClosedSubgroup.isClosed_multilinearWedgePow_gaugeCurvature_of_equiv S.group
    S.lieEquivMatrixLieAlgebra.symm.toLinearEquiv
    (fun X Y ↦ (S.lieEquivMatrixLieAlgebra.symm.map_lie X Y).trans (lieL_apply _ _).symm) hf
    (fun g X ↦ (congrArg f (funext fun i ↦ NormedLieAlgebra.ext (by simp))).trans
      (hfAd g fun i ↦ S.lieEquivMatrixLieAlgebra.symm (X i))) a

/-- **The transgression formula** `d T_f(a) = f(F_a ∧ ⋯ ∧ F_a)`, for a smooth one-form `a` with
values in the Lie algebra of a structure group and a symmetric `Ad(G)`-invariant form `f` of
positive degree. -/
theorem mextDerivₗ_gaugeTransgression [CompleteSpace W]
    {f : S.NormedLieAlgebra [×(k + 1)]→L[ℝ] W}
    (hf : f ∈ symmetric ℝ S.NormedLieAlgebra W (Fin (k + 1)))
    (hfAd : ∀ (g : S.group) (X : Fin (k + 1) → S.NormedLieAlgebra),
      f (fun i ↦ S.Ad g (X i)) = f X) (a : SmoothForm I M S.NormedLieAlgebra 1) :
    mextDerivₗ I (2 * k + 1)
        (gaugeTransgression (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra) f a) =
      SmoothForm.multilinearWedgePow f
        (gaugeCurvature (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra) a) :=
  mextDerivₗ_gaugeTransgression_of_isClosed _ f a
    (isClosed_multilinearWedgePow_gaugeCurvature hf hfAd a.rayForm)

end TauCeti.CompactMatrixStructureGroup
