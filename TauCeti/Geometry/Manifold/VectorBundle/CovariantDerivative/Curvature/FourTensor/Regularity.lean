/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.Basic
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ExteriorSquare.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Continuity and sectional-curvature bridges for `curvatureFourTensor`

Evaluated on four `C^n` vector fields, `CovariantDerivative.curvatureFourTensor cov x` (defined in
`FourTensor.Basic`) is a `C^n` function, and local `C^0` Gram–Schmidt frames give continuity of
`‖curvatureFourTensor ·‖`, of the full curvature norm `riemannCurvatureNorm`, and of `sectionalMin`,
`sectionalMax`, and `pic2Min`. Diagonal pairings recover
`sectionalCurvature`, and its values on pure bivectors are those of `curvatureEndomorphism` on the
exterior square.

For a metric-compatible torsion-free connection, `sectionalMin` and `sectionalMax` of the curvature
four-tensor at `x` bound the sectional curvatures of the tangent two-planes at `x`, and in dimension
at least two they are the sharp bounds. Their continuity therefore passes sectional curvature bounds
to limits: a bound on a dense set of points holds everywhere, and a sectional curvature taken at
every point near `x` other than `x` is also taken at `x`. This carries curvature computed away
from a point across that point, such as the tip of a rotationally symmetric metric, where polar
coordinates degenerate.

## Main definitions & statements

* `contMDiff_curvatureFourTensor_apply`, `continuous_norm_curvatureFourTensor`,
  `continuous_riemannCurvatureNorm`,
  `continuous_sectionalMin_curvatureFourTensor`, `continuous_sectionalMax_curvatureFourTensor`,
  `continuous_pic2Min_curvatureFourTensor`, `sectionalCurvature_eq_curvatureFourTensor_div`,
  `sectionalCurvature_eq_curvatureFourTensor_of_orthonormal`,
  `curvatureFourTensor_apply_eq_sectionalCurvature_mul`,
  `inner_curvatureEndomorphism_ιMulti_eq_curvatureFourTensor`.
* `sectionalMin_curvatureFourTensor_le_sectionalCurvature`,
  `sectionalCurvature_le_sectionalMax_curvatureFourTensor`,
  `le_sectionalMin_curvatureFourTensor_iff`, `sectionalMax_curvatureFourTensor_le_iff`: the
  pointwise bounds of sectional curvature by `sectionalMin` and `sectionalMax`.
* `isLeast_sectionalCurvature_image`, `isGreatest_sectionalCurvature_image`: these bounds
  are attained among the images of orthonormal pairs under any linear equivalence.
* `le_sectionalCurvature_of_dense`, `sectionalCurvature_le_of_dense`,
  `hasSectionalCurvatureAt_of_eventually_nhdsNE`: sectional curvature bounds and values pass to
  limits.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer (2018), Chapters 7–8.
* S. Brendle and R. Schoen, *Manifolds with 1/4-pinched curvature are space forms*, J. Amer.
  Math. Soc. 22 (2009), §2, for the convention `r(u, v, z, w) = ⟪R(u, v)w, z⟫`.
-/

public section

open Bundle Filter Set TauCeti TauCeti.FourTensor
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace CovariantDerivative

section FourTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Evaluated on four `C^n` vector fields, `n ≤ ∞`, the curvature four-tensor is a `C^n` function
on the manifold. -/
theorem contMDiff_curvatureFourTensor_apply {n : ℕ∞ω} (hn : n ≤ ∞)
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {X Y Z W : Π x : M, TangentSpace I x} (hX : CMDiff n (T% X)) (hY : CMDiff n (T% Y))
    (hZ : CMDiff n (T% Z)) (hW : CMDiff n (T% W)) :
    CMDiff n fun x ↦ cov.curvatureFourTensor x ![X x, Y x, Z x, W x] := by
  simp only [curvatureFourTensor_apply]
  -- The bundle argument of `ContMDiff.inner_bundle` is not inferred through `TangentSpace`.
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
    (cov.contMDiff_curvatureTensor (f := id) hn hX hY hW) hZ

section Continuity

variable [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

private theorem exists_continuousAt_pullback_curvatureFourTensor (x₀ : M) :
    let V₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    ∃ Φ : M → FourTensor V₀, ContinuousAt Φ x₀ ∧
      ∀ᶠ y in 𝓝 x₀, ∃ L : V₀ ≃ₗᵢ[ℝ] TangentSpace I y,
        Φ y = (cov.curvatureFourTensor y).compContinuousLinearMap fun _ ↦
          (L : V₀ →L[ℝ] TangentSpace I y) := by
  classical
  have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
  let _ : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  set n := Module.finrank ℝ E; let V₀ := EuclideanSpace ℝ (Fin n)
  let b₀ := EuclideanSpace.basisFun (Fin n) ℝ; let c := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let sec (k : Fin n) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ k else 0
  let basisTensor (i : Fin 4 → Fin n) : FourTensor V₀ :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin 4) (1 : ℝ)).compContinuousLinearMap
      fun s ↦ innerSL ℝ (b₀ (i s))
  let coeff (i : Fin 4 → Fin n) (y : M) : ℝ :=
    inner ℝ (cov.curvatureTensor y (sec (i 0) y) (sec (i 1) y) (sec (i 3) y)) (sec (i 2) y)
  refine ⟨fun y ↦ ∑ i : Fin 4 → Fin n, coeff i y • basisTensor i,
    tendsto_finsetSum Finset.univ fun i _ ↦ ?_, ?_⟩
  · have hsec (k : Fin n) :
        ContMDiffWithinAt I I.tangent 0 (fun y ↦ TotalSpace.mk' E y (sec k y)) e.baseSet x₀ :=
      e.contMDiffOn_orthonormalBasis c k x₀ hx₀
    have hR := cov.contMDiffWithinAt_curvatureTensor (F := E) (V := TangentSpace I)
      (by simp : (0 : ℕ∞ω) ≤ ∞) (hsec (i 0)) (hsec (i 1)) (hsec (i 3))
    have hc : ContinuousAt (coeff i) x₀ :=
      (continuousWithinAt_iff_continuousAt (e.open_baseSet.mem_nhds hx₀)).1
        (hR.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
          (b := fun y : M ↦ y) (h := (inferInstance : IsContMDiffRiemannianBundle I 0 E
            (fun y : M ↦ TangentSpace I y))) (hsec (i 2))).continuousWithinAt
    exact hc.smul continuousAt_const
  · filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    let d := e.orthonormalBasis c ⟨y, hy⟩
    refine ⟨d.repr.symm, ?_⟩; ext m
    have hm : m = fun s ↦ ∑ k : Fin n, ⟪b₀ k, m s⟫_ℝ • b₀ k :=
      funext fun s ↦ (b₀.sum_repr' (m s)).symm
    conv_rhs => rw [hm]
    rw [(cov.curvatureFourTensor y).compContinuousLinearMap
      (fun _ ↦ (d.repr.symm : V₀ →L[ℝ] TangentSpace I y)) |>.map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
    have hsec_eq (k : Fin n) : d.repr.symm (b₀ k) = sec k y := by simp [sec, hy, d, b₀]
    have htuple : (fun s : Fin 4 ↦ sec (i s) y) =
        ![sec (i 0) y, sec (i 1) y, sec (i 2) y, sec (i 3) y] := by funext s; fin_cases s <;> rfl
    simp [basisTensor, coeff, ContinuousMultilinearMap.mkPiRing_apply, hsec_eq, htuple, mul_comm]

private theorem continuous_of_pullback_invariant
    (F₀ : FourTensor (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ)
    (F : ∀ x : M, FourTensor (TangentSpace I x) → ℝ) (hcont : Continuous F₀)
    (hinv : ∀ (y : M) (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃ₗᵢ[ℝ] TangentSpace I y),
      F₀ ((cov.curvatureFourTensor y).compContinuousLinearMap
        fun _ ↦ (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] TangentSpace I y)) =
        F y (cov.curvatureFourTensor y)) :
    Continuous fun x : M ↦ F x (cov.curvatureFourTensor x) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ by
    obtain ⟨Φ, hΦ, heq⟩ := cov.exists_continuousAt_pullback_curvatureFourTensor x₀
    exact (hcont.continuousAt.comp hΦ).congr_of_eventuallyEq
      (heq.mono fun y ⟨L, hL⟩ ↦ ((congrArg F₀ hL).trans (hinv y L)).symm)

/-- The operator norm of `curvatureFourTensor` is continuous across `M`. -/
theorem continuous_norm_curvatureFourTensor :
    Continuous fun x : M ↦ ‖cov.curvatureFourTensor x‖ :=
  cov.continuous_of_pullback_invariant (fun r ↦ ‖r‖) (fun _ r ↦ ‖r‖) continuous_norm fun _ _ ↦
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv _ _

/-- The full (Hilbert–Schmidt) norm of the Riemann curvature tensor is continuous across `M`:
in an orthonormal frame it is the root of the sum of the squared frame coefficients. -/
theorem continuous_riemannCurvatureNorm : Continuous cov.riemannCurvatureNorm := by
  let b₀ := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  -- `F₀` lists the last two slots as `l, k` because `curvatureFourTensor` is
  -- `riemannCurvatureTensor` with its last two slots swapped.
  refine cov.continuous_of_pullback_invariant
    (fun r ↦ √(∑ i, ∑ j, ∑ k, ∑ l, (r ![b₀ i, b₀ j, b₀ l, b₀ k]) ^ 2))
    (fun y _ ↦ cov.riemannCurvatureNorm y) ?_ fun y L ↦ ?_
  · exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
        (continuous_eval_const _).pow 2).sqrt
  · rw [← Real.sqrt_sq (cov.riemannCurvatureNorm_nonneg y),
      cov.riemannCurvatureNorm_sq_eq_sum y (b₀.map L)]
    simp only [compContinuousLinearMap_apply_vec, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalBasis.map_apply,
      curvatureFourTensor_eq_riemannCurvatureTensor]

/-- `sectionalMin ∘ curvatureFourTensor` is continuous on `M`. -/
theorem continuous_sectionalMin_curvatureFourTensor :
    Continuous fun x : M ↦ sectionalMin (cov.curvatureFourTensor x) :=
  cov.continuous_of_pullback_invariant sectionalMin (fun _ ↦ sectionalMin) continuous_sectionalMin
    fun _ L ↦ sectionalMin_compContinuousLinearMap_linearIsometryEquiv L _

/-- `sectionalMax ∘ curvatureFourTensor` is continuous on `M`. -/
theorem continuous_sectionalMax_curvatureFourTensor :
    Continuous fun x : M ↦ sectionalMax (cov.curvatureFourTensor x) :=
  cov.continuous_of_pullback_invariant sectionalMax (fun _ ↦ sectionalMax) continuous_sectionalMax
    fun _ L ↦ sectionalMax_compContinuousLinearMap_linearIsometryEquiv L _

/-- `pic2Min ∘ curvatureFourTensor` is continuous on `M`. -/
theorem continuous_pic2Min_curvatureFourTensor :
    Continuous fun x : M ↦ pic2Min (cov.curvatureFourTensor x) :=
  cov.continuous_of_pullback_invariant pic2Min (fun _ ↦ pic2Min) continuous_pic2Min
    fun _ L ↦ pic2Min_compContinuousLinearMap_linearIsometryEquiv L _

end Continuity

section MetricCompatible

variable [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]

/-- Sectional curvature expressed through `curvatureFourTensor`. -/
theorem sectionalCurvature_eq_curvatureFourTensor_div
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (u v : TangentSpace I x) :
    cov.sectionalCurvature hcov x u v =
      cov.curvatureFourTensor x ![u, v, u, v] / (Matrix.gram ℝ ![u, v]).det := by
  rw [cov.sectionalCurvature_apply, cov.curvatureFourTensor_apply]

/-- On an orthonormal pair, sectional curvature equals `curvatureFourTensor x ![u, v, u, v]`. -/
theorem sectionalCurvature_eq_curvatureFourTensor_of_orthonormal
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) {u v : TangentSpace I x} (huv : Orthonormal ℝ ![u, v]) :
    cov.sectionalCurvature hcov x u v = cov.curvatureFourTensor x ![u, v, u, v] := by
  rw [cov.sectionalCurvature_eq_of_orthonormal hcov x u v huv, cov.curvatureFourTensor_apply]

/-- On a linearly independent pair `u, v`, `r(u, v, u, v)` is the sectional curvature of the
plane they span times the Gram determinant of `u, v`. -/
theorem curvatureFourTensor_apply_eq_sectionalCurvature_mul
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) {u v : TangentSpace I x} (huv : LinearIndependent ℝ ![u, v]) :
    cov.curvatureFourTensor x ![u, v, u, v] =
      cov.sectionalCurvature hcov x u v * (Matrix.gram ℝ ![u, v]).det := by
  rw [cov.sectionalCurvature_eq_curvatureFourTensor_div hcov,
    div_mul_cancel₀ _ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr huv)]

/-- The curvature operator on the exterior square pairs pure bivectors through the curvature
four-tensor: `⟪Rop(u₀ ∧ u₁), v₀ ∧ v₁⟫ = r(u₀, u₁, v₀, v₁)`. -/
theorem inner_curvatureEndomorphism_ιMulti_eq_curvatureFourTensor
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (x : M) (u v : Fin 2 → TangentSpace I x) :
    ⟪cov.curvatureEndomorphism hcov x (exteriorPower.ιMulti ℝ 2 u),
      exteriorPower.ιMulti ℝ 2 v⟫_ℝ = cov.curvatureFourTensor x ![u 0, u 1, v 0, v 1] := by
  rw [inner_curvatureEndomorphism_ιMulti, curvatureFourTensor_apply]

section Limits

variable (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
  (ht : cov.torsion = 0)

include ht in
/-- For a metric-compatible torsion-free connection, `sectionalMin` of the curvature four-tensor
at `x` bounds below the sectional curvature of every tangent two-plane at `x`. -/
theorem sectionalMin_curvatureFourTensor_le_sectionalCurvature (x : M) {u v : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalMin (cov.curvatureFourTensor x) ≤ cov.sectionalCurvature hcov x u v := by
  have hr := hcov.isAlgebraicCurvature_curvatureFourTensor cov ht x
  rw [cov.sectionalCurvature_eq_curvatureFourTensor_div hcov x]
  exact (le_div_iff₀ (Matrix.posDef_gram_of_linearIndependent huv).det_pos).2
    (hr.sectionalMin_mul_det_gram_le_and_le_sectionalMax u v).1

include ht in
/-- For a metric-compatible torsion-free connection, `sectionalMax` of the curvature four-tensor
at `x` bounds above the sectional curvature of every tangent two-plane at `x`. -/
theorem sectionalCurvature_le_sectionalMax_curvatureFourTensor (x : M) {u v : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) :
    cov.sectionalCurvature hcov x u v ≤ sectionalMax (cov.curvatureFourTensor x) := by
  have hr := hcov.isAlgebraicCurvature_curvatureFourTensor cov ht x
  rw [cov.sectionalCurvature_eq_curvatureFourTensor_div hcov x]
  exact (div_le_iff₀ (Matrix.posDef_gram_of_linearIndependent huv).det_pos).2
    (hr.sectionalMin_mul_det_gram_le_and_le_sectionalMax u v).2

private theorem sectionalCurvature_mem_image_of_orthonormal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : M) (A : V ≃ₗ[ℝ] TangentSpace I x) {u v : TangentSpace I x}
    (huv : Orthonormal ℝ ![u, v]) :
    cov.curvatureFourTensor x ![u, v, u, v] ∈
      (fun w : Fin 2 → V ↦ cov.sectionalCurvature hcov x (A (w 0)) (A (w 1))) ''
        {w | Orthonormal ℝ w} := by
  have h := A.symm.linearIndependent_pair_iff.mpr huv.linearIndependent
  obtain ⟨d, e, f, hd, he, hw⟩ := h.exists_orthonormal_normalization
  refine ⟨![d • A.symm u, e • (A.symm v + f • A.symm u)], hw, ?_⟩
  -- The normalized frame maps to the original plane by scaling and shear.
  change cov.sectionalCurvature hcov x (A (d • A.symm u)) (A (e • (A.symm v + f • A.symm u))) = _
  rw [map_smul, map_smul, map_add, map_smul, A.apply_symm_apply, A.apply_symm_apply,
    cov.sectionalCurvature_smul_smul hcov x _ _ d e hd he,
    cov.sectionalCurvature_add_smul_right hcov x u v f,
    cov.sectionalCurvature_eq_curvatureFourTensor_of_orthonormal hcov x huv]

include ht in
/-- In dimension at least two the sectional minimum is attained among the images of
orthonormal pairs under any linear equivalence onto the tangent space. -/
theorem isLeast_sectionalCurvature_image
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) (A : V ≃ₗ[ℝ] TangentSpace I x) :
    IsLeast ((fun w : Fin 2 → V ↦ cov.sectionalCurvature hcov x (A (w 0)) (A (w 1))) ''
      {w | Orthonormal ℝ w}) (sectionalMin (cov.curvatureFourTensor x)) := by
  have hdim : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa [TauCeti.finrank_tangentSpace] using hn
  obtain ⟨u, v, huv, heq⟩ := exists_orthonormal_eq_sectionalMin hdim (cov.curvatureFourTensor x)
  refine ⟨heq ▸ cov.sectionalCurvature_mem_image_of_orthonormal hcov x A huv, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact cov.sectionalMin_curvatureFourTensor_le_sectionalCurvature hcov ht x
    (A.linearIndependent_pair_iff.mpr (hw.pair zero_ne_one).linearIndependent)

include ht in
/-- In dimension at least two the sectional maximum is attained among the images of
orthonormal pairs under any linear equivalence onto the tangent space. -/
theorem isGreatest_sectionalCurvature_image
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hn : 2 ≤ Module.finrank ℝ E) (x : M) (A : V ≃ₗ[ℝ] TangentSpace I x) :
    IsGreatest ((fun w : Fin 2 → V ↦ cov.sectionalCurvature hcov x (A (w 0)) (A (w 1))) ''
      {w | Orthonormal ℝ w}) (sectionalMax (cov.curvatureFourTensor x)) := by
  have hdim : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    simpa [TauCeti.finrank_tangentSpace] using hn
  obtain ⟨u, v, huv, heq⟩ := exists_orthonormal_eq_sectionalMax hdim (cov.curvatureFourTensor x)
  refine ⟨heq ▸ cov.sectionalCurvature_mem_image_of_orthonormal hcov x A huv, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact cov.sectionalCurvature_le_sectionalMax_curvatureFourTensor hcov ht x
    (A.linearIndependent_pair_iff.mpr (hw.pair zero_ne_one).linearIndependent)

include ht in
/-- In dimension at least two, `c ≤ sectionalMin` of the curvature four-tensor at `x` exactly when
every tangent two-plane at `x` has sectional curvature at least `c`. -/
theorem le_sectionalMin_curvatureFourTensor_iff (hn : 2 ≤ Module.finrank ℝ E) (x : M) (c : ℝ) :
    c ≤ sectionalMin (cov.curvatureFourTensor x) ↔
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        c ≤ cov.sectionalCurvature hcov x u v := by
  refine ⟨fun h u v huv ↦
    h.trans (cov.sectionalMin_curvatureFourTensor_le_sectionalCurvature hcov ht x huv),
    fun h ↦ le_sectionalMin_of_forall_le ((TauCeti.nonempty_setOfPred_orthonormal_iff
      (ι := Fin 2)).2 (by simpa [TauCeti.finrank_tangentSpace] using hn)) fun u v huv ↦ ?_⟩
  rw [← cov.sectionalCurvature_eq_curvatureFourTensor_of_orthonormal hcov x huv]
  exact h u v huv.linearIndependent

include ht in
/-- In dimension at least two, `sectionalMax` of the curvature four-tensor at `x` is at most `c`
exactly when every tangent two-plane at `x` has sectional curvature at most `c`. -/
theorem sectionalMax_curvatureFourTensor_le_iff (hn : 2 ≤ Module.finrank ℝ E) (x : M) (c : ℝ) :
    sectionalMax (cov.curvatureFourTensor x) ≤ c ↔
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        cov.sectionalCurvature hcov x u v ≤ c := by
  refine ⟨fun h u v huv ↦
    (cov.sectionalCurvature_le_sectionalMax_curvatureFourTensor hcov ht x huv).trans h,
    fun h ↦ sectionalMax_le_of_forall_le ((TauCeti.nonempty_setOfPred_orthonormal_iff
      (ι := Fin 2)).2 (by simpa [TauCeti.finrank_tangentSpace] using hn)) fun u v huv ↦ ?_⟩
  rw [← cov.sectionalCurvature_eq_curvatureFourTensor_of_orthonormal hcov x huv]
  exact h u v huv.linearIndependent

omit [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)] in
/-- A tangent space containing a linearly independent pair has dimension at least two. -/
private theorem two_le_finrank_of_linearIndependent {x : M} {u v : TangentSpace I x}
    (huv : LinearIndependent ℝ ![u, v]) : 2 ≤ Module.finrank ℝ E := by
  simpa [TauCeti.finrank_tangentSpace] using huv.fintype_card_le_finrank

include ht in
/-- A lower bound for the sectional curvature on a dense set of points holds at every point, by
continuity of `sectionalMin` of the curvature four-tensor. -/
theorem le_sectionalCurvature_of_dense {s : Set M} (hs : Dense s) {c : ℝ}
    (h : ∀ y ∈ s, ∀ u v : TangentSpace I y, LinearIndependent ℝ ![u, v] →
      c ≤ cov.sectionalCurvature hcov y u v)
    (x : M) {u v : TangentSpace I x} (huv : LinearIndependent ℝ ![u, v]) :
    c ≤ cov.sectionalCurvature hcov x u v := by
  have hn := two_le_finrank_of_linearIndependent huv
  refine (cov.le_sectionalMin_curvatureFourTensor_iff hcov ht hn x c).1 ?_ u v huv
  exact le_on_closure (fun y hy ↦ (cov.le_sectionalMin_curvatureFourTensor_iff hcov ht hn y c).2
    (h y hy)) continuousOn_const cov.continuous_sectionalMin_curvatureFourTensor.continuousOn (hs x)

include ht in
/-- An upper bound for the sectional curvature on a dense set of points holds at every point, by
continuity of `sectionalMax` of the curvature four-tensor. -/
theorem sectionalCurvature_le_of_dense {s : Set M} (hs : Dense s) {c : ℝ}
    (h : ∀ y ∈ s, ∀ u v : TangentSpace I y, LinearIndependent ℝ ![u, v] →
      cov.sectionalCurvature hcov y u v ≤ c)
    (x : M) {u v : TangentSpace I x} (huv : LinearIndependent ℝ ![u, v]) :
    cov.sectionalCurvature hcov x u v ≤ c := by
  have hn := two_le_finrank_of_linearIndependent huv
  refine (cov.sectionalMax_curvatureFourTensor_le_iff hcov ht hn x c).1 ?_ u v huv
  exact le_on_closure (fun y hy ↦ (cov.sectionalMax_curvatureFourTensor_le_iff hcov ht hn y c).2
    (h y hy)) cov.continuous_sectionalMax_curvatureFourTensor.continuousOn continuousOn_const (hs x)

include ht in
/-- A sectional curvature taken at every point near `x`, except possibly `x` itself, is also
taken at `x`, by continuity of `sectionalMin` and `sectionalMax` of the curvature four-tensor. -/
theorem hasSectionalCurvatureAt_of_eventually_nhdsNE {x : M} [(𝓝[≠] x).NeBot] {k : ℝ}
    (h : ∀ᶠ y in 𝓝[≠] x, cov.HasSectionalCurvatureAt hcov y k) :
    cov.HasSectionalCurvatureAt hcov x k := by
  refine (cov.hasSectionalCurvatureAt_iff hcov x k).2 fun u v huv ↦ ?_
  have hn := two_le_finrank_of_linearIndependent huv
  have hmin : k ≤ sectionalMin (cov.curvatureFourTensor x) :=
    ge_of_tendsto (cov.continuous_sectionalMin_curvatureFourTensor.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (h.mono fun y hy ↦
        (cov.le_sectionalMin_curvatureFourTensor_iff hcov ht hn y k).2 fun u v huv ↦
          ((hy.sectionalCurvature_eq u v huv).ge))
  have hmax : sectionalMax (cov.curvatureFourTensor x) ≤ k :=
    le_of_tendsto (cov.continuous_sectionalMax_curvatureFourTensor.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) (h.mono fun y hy ↦
        (cov.sectionalMax_curvatureFourTensor_le_iff hcov ht hn y k).2 fun u v huv ↦
          ((hy.sectionalCurvature_eq u v huv).le))
  exact le_antisymm
    ((cov.sectionalCurvature_le_sectionalMax_curvatureFourTensor hcov ht x huv).trans hmax)
    (hmin.trans (cov.sectionalMin_curvatureFourTensor_le_sectionalCurvature hcov ht x huv))

end Limits

end MetricCompatible

end FourTensor

end CovariantDerivative
