/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.InvariantForm
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression
public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Transgression.Coordinates
public import TauCeti.Topology.Algebra.Lie.Bracket
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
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

For the bilinear form `f = -⟨·,·⟩` given by the inner product of `𝔤`, whose characteristic number
in dimension four is `-∫ ⟨F ∧ F⟩`, the transgression form is computed in the linear coordinates of
an open subset of a finite-dimensional space, such as `ℝ⁴`:
`T_f(a) = -∑ j k l, (⟨a_j, ∂_k a_l⟩ + ⅓ ⟨a_j, [a_k, a_l]⟩) dxʲ ∧ dxᵏ ∧ dxˡ`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.isClosed_multilinearWedgePow_gaugeCurvature`:
  `f(F_a ∧ ⋯ ∧ F_a)` is closed.
* `TauCeti.CompactMatrixStructureGroup.mextDerivₗ_gaugeTransgression`:
  `d T_f(a) = f(F_a ∧ ⋯ ∧ F_a)`.
* `TauCeti.CompactMatrixStructureGroup.mextDeriv_gaugeTransgression_negInner_apply`: the value of
  `d T_f(a) = -⟨F_a ∧ F_a⟩` on four vectors, for `f = -⟨·,·⟩`.
* `TauCeti.CompactMatrixStructureGroup.gaugeTransgression_negInner_eq_neg_sum`: the coordinate
  formula for `T_f(a)`, for `f = -⟨·,·⟩`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Lemma 6.7.
* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

open ContinuousMultilinearMap (symmetric)
open Module TauCeti TauCeti.Lie TopologicalSpace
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

/-! ### The form `-⟨·,·⟩` -/

/-- **The derivative of the transgression form for `f = -⟨·,·⟩`**: `d T_f(a) = -⟨F ∧ F⟩` takes on
four vectors the value
`-2 (⟨F(v₀, v₁), F(v₂, v₃)⟩ - ⟨F(v₀, v₂), F(v₁, v₃)⟩ + ⟨F(v₀, v₃), F(v₁, v₂)⟩)`, for the curvature
`F` of `a`. -/
theorem mextDeriv_gaugeTransgression_negInner_apply (a : SmoothForm I M S.NormedLieAlgebra 1)
    (x : M) (v₀ v₁ v₂ v₃ : E) :
    let F : E [⋀^Fin 2]→L[ℝ] S.NormedLieAlgebra :=
      (gaugeCurvature (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra) a).val x
    mextDeriv (gaugeTransgression (k := 1) (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)
        S.negInner a).val x ![v₀, v₁, v₂, v₃] =
      -(2 * (inner ℝ (F ![v₀, v₁]) (F ![v₂, v₃]) - inner ℝ (F ![v₀, v₂]) (F ![v₁, v₃]) +
        inner ℝ (F ![v₀, v₃]) (F ![v₁, v₂]))) := by
  intro F
  rw [← mextDerivₗ_apply, mextDerivₗ_gaugeTransgression S.negInner_mem_symmetric S.negInner_Ad,
    SmoothForm.multilinearWedgePow_apply]
  -- The curvature at `x` is a form on `TangentSpace I x`, which is `E` by definition. The pointwise
  -- formula uses the norm of `E`, so `rw` does not match and the two equalities are composed.
  refine (S.negInner.multilinearWedgePow_two_apply (E := E) F v₀ v₁ v₂ v₃).trans ?_
  simp only [negInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [real_inner_comm (F ![v₀, v₁]) (F ![v₂, v₃]),
    real_inner_comm (F ![v₀, v₂]) (F ![v₁, v₃]), real_inner_comm (F ![v₀, v₃]) (F ![v₁, v₂])]

/-- **The transgression form for `f = -⟨·,·⟩` in coordinates.** Let `a` be a smooth `𝔤`-valued
one-form on an open subset of a finite-dimensional space, with coefficients `a_j = a(b_j)` in the
linear coordinates `xʲ` of a basis `b`. Then
`T_f(a) = -∑ j k l, (⟨a_j, ∂_k a_l⟩ + ⅓ ⟨a_j, [a_k, a_l]⟩) dxʲ ∧ dxᵏ ∧ dxˡ`, the sum being over all
triples of indices. -/
theorem gaugeTransgression_negInner_eq_neg_sum [FiniteDimensional ℝ E] {U : Opens E} {ι : Type*}
    [Fintype ι] (b : Basis ι ℝ E) {a : E → E →L[ℝ] S.NormedLieAlgebra}
    (ha : ContDiffOn ℝ ∞ a U) (x : U) :
    (gaugeTransgression (k := 1) (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra) S.negInner
        (smoothOneFormOfContDiffOn ha)).val x =
      -∑ j, ∑ k, ∑ l, (inner ℝ (a x (b j)) (fderiv ℝ (fun y ↦ a y (b l)) x (b k)) +
          3⁻¹ * inner ℝ (a x (b j)) ⁅a x (b k), a x (b l)⁆) •
        ContinuousAlternatingMap.wedgeCovectors ![LinearMap.toContinuousLinearMap (b.coord j),
          LinearMap.toContinuousLinearMap (b.coord k),
          LinearMap.toContinuousLinearMap (b.coord l)] := by
  -- The form `-⟨·,·⟩` as a bilinear map.
  let B := continuousMultilinearCurryFin2 ℝ S.NormedLieAlgebra ℝ S.negInner
  have hB (X Y : S.NormedLieAlgebra) : B X Y = -inner ℝ X Y := by
    simp only [B, continuousMultilinearCurryFin2_apply, negInner_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  rw [gaugeTransgression_smoothOneFormOfContDiffOn_eq_sum _ b S.negInner_mem_symmetric
    (fun v ↦ by rw [S.negInner_apply, hB]) ha x]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [ContinuousAlternatingMap.smulRight_apply, _root_.neg_apply, _root_.smul_apply,
    hB, lieL_apply, smul_eq_mul]
  ring

end TauCeti.CompactMatrixStructureGroup
