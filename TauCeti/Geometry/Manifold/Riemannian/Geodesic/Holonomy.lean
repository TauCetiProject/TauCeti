/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Geometry.Manifold.Orientation.Cover.TangentCharacter
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Topology.VectorBundle.Frame.Periodic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Section
import TauCeti.Topology.VectorBundle.FiberCast
import TauCeti.Analysis.InnerProductSpace.Cast
import TauCeti.Topology.Path.Basic

/-!
# Holonomy of a closed geodesic

The holonomy (parallel transport) of an all-time geodesic `γ` with `γ 1 = γ 0` is an orthogonal
transformation of `T_{γ 0}`. It is defined here from a parallel orthonormal frame extending a
standard orthonormal basis at time `0`, and is characterized by the universal property
`IsGeodesicCurve.holonomy_apply_eq_parallel`: it maps `P 0` to the endpoint `hper ▸ P 1` of any
parallel field `P`.

If `M` is orientable, the tangent orientation character of every loop is trivial, so the holonomy
determinant is positive (`IsGeodesicCurve.det_holonomy_pos`). In general the sign of the
determinant is the orientation character of the tangent bundle along the loop
(`IsGeodesicCurve.det_holonomy_neg_iff_tangentOrientationCharacter_eq_neg_one`), computed from the
monodromy of the parallel frame.

A geodesic velocity is parallel, so the holonomy fixes the velocity when the transported endpoint
velocity equals the initial velocity (`IsGeodesicCurve.holonomy_curveVelocity_of_endpoint`).

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, §7 (holonomy of a closed geodesic and
  Synge's theorem).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (local coefficients
  and the orientation character).
-/

public section

open Bundle CovariantDerivative Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section


namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-! ### The standard parallel orthonormal frame and the holonomy isometry -/

/-- The standard orthonormal basis of `T_x M`, indexed by the dimension of the model space. -/
private noncomputable def baseONB (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (TauCeti.finrank_tangentSpace (I := I) x))

/-- The parallel orthonormal frame along an all-time geodesic extending `baseONB` at time `0`. -/
private noncomputable def stdParallelFrame (hγ : IsGeodesicCurve I γ) :
    Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t) :=
  Classical.choose (hγ.exists_parallel_orthonormalBasis 0 (baseONB (I := I) (γ 0)))

private theorem stdParallelFrame_spec (hγ : IsGeodesicCurve I γ) :
    (∀ i, stdParallelFrame hγ i 0 = baseONB (I := I) (γ 0) i) ∧
      (∀ i t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (stdParallelFrame hγ i t)) t ∧
        alongCurve (leviCivitaConnection I M) γ (stdParallelFrame hγ i) t = 0) ∧
      ∀ t, ∃ e' : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)),
        ∀ i, e' i = stdParallelFrame hγ i t :=
  Classical.choose_spec (hγ.exists_parallel_orthonormalBasis 0 (baseONB (I := I) (γ 0)))

/-- The parallel orthonormal basis at time `t` of the frame `stdParallelFrame`. -/
private noncomputable def IsGeodesicCurve.parallelFrameAt (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)) :=
  Classical.choose ((stdParallelFrame_spec hγ).2.2 t)

private theorem IsGeodesicCurve.parallelFrameAt_apply (hγ : IsGeodesicCurve I γ) (t : ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    hγ.parallelFrameAt t i = stdParallelFrame hγ i t :=
  Classical.choose_spec ((stdParallelFrame_spec hγ).2.2 t) i

private theorem IsGeodesicCurve.parallelFrameAt_zero (hγ : IsGeodesicCurve I γ) :
    hγ.parallelFrameAt 0 = baseONB (I := I) (γ 0) := by
  apply DFunLike.coe_injective
  funext i
  rw [hγ.parallelFrameAt_apply, (stdParallelFrame_spec hγ).1 i]

/-- The frame fields are smooth as sections of the tangent bundle. -/
private theorem IsGeodesicCurve.parallelFrameAt_smooth (hγ : IsGeodesicCurve I γ)
    (i : Fin (Module.finrank ℝ E)) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (hγ.parallelFrameAt t i)) t := by
  have h := ((stdParallelFrame_spec hγ).2.1 i t).1
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact congrArg (TotalSpace.mk' E (γ s)) (hγ.parallelFrameAt_apply s i)

/-- The frame fields are parallel. -/
private theorem IsGeodesicCurve.parallelFrameAt_parallel (hγ : IsGeodesicCurve I γ)
    (i : Fin (Module.finrank ℝ E)) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (fun s ↦ hγ.parallelFrameAt s i) t = 0 := by
  have h := ((stdParallelFrame_spec hγ).2.1 i t).2
  rw [alongCurve_congr (leviCivitaConnection I M) γ (fun s ↦ hγ.parallelFrameAt s i)
    (Eventually.of_forall fun s ↦ hγ.parallelFrameAt_apply s i)]
  exact h

/-- The frame fields are continuous as sections of the tangent bundle. -/
private theorem IsGeodesicCurve.parallelFrameAt_cont (hγ : IsGeodesicCurve I γ)
    (i : Fin (Module.finrank ℝ E)) :
    Continuous fun t ↦ (⟨γ t, hγ.parallelFrameAt t i⟩ : TangentBundle I M) :=
  continuous_iff_continuousAt.2 fun t ↦ (hγ.parallelFrameAt_smooth i t).continuousAt

/-- The **holonomy isometry** at `γ 0` of an all-time geodesic with `γ 1 = γ 0`: the parallel
transport from time `0` to time `1`, read as an isometry of `T_{γ 0}` via the endpoint
identification `hper : γ 1 = γ 0`. -/
noncomputable def IsGeodesicCurve.holonomy (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I (γ 0) :=
  (hγ.parallelFrameAt 0).equiv (hper ▸ hγ.parallelFrameAt 1) (Equiv.refl (Fin (Module.finrank ℝ E)))

/-- The holonomy isometry sends the initial frame vector to the transported endpoint frame
vector. (Internal basis-action lemma; the public interface is
`holonomy_apply_eq_parallel`.) -/
private theorem IsGeodesicCurve.holonomy_apply_basis (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (i : Fin (Module.finrank ℝ E)) :
    hγ.holonomy hper (hγ.parallelFrameAt 0 i) =
      (hper ▸ hγ.parallelFrameAt 1 i : TangentSpace I (γ 0)) := by
  simp only [IsGeodesicCurve.holonomy, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  exact TauCeti.cast_orthonormalBasis_apply hper (hγ.parallelFrameAt 1) i

/-- **Universal property of the holonomy**: it maps `P 0` to the transported endpoint `hper ▸ P 1`
of every field `P` whose lift is differentiable on `[0, 1]` and whose covariant derivative
vanishes there. -/
theorem IsGeodesicCurve.holonomy_apply_eq_parallel (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    {P : ∀ t, TangentSpace I (γ t)}
    (hP : MDifferentiableOn 𝓘(ℝ) I.tangent
        (fun t ↦ TotalSpace.mk' E (γ t) (P t)) (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        alongCurveWithin (leviCivitaConnection I M) γ P (Icc (0 : ℝ) 1) t = 0) :
    hγ.holonomy hper (P 0) = (hper ▸ P 1 : TangentSpace I (γ 0)) := by
  have hinner (i : Fin (Module.finrank ℝ E)) :
      inner ℝ (P 0) (hγ.parallelFrameAt 0 i) = inner ℝ (P 1) (hγ.parallelFrameAt 1 i) :=
    inner_eq_of_parallel_of_isPreconnected isPreconnected_Icc
      (P := P) (Q := fun t ↦ hγ.parallelFrameAt t i)
      hP.1
      (fun t _ ↦ ((hγ.parallelFrameAt_smooth i t).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt)
      hP.2
      (fun t ht => by
        rw [alongCurveWithin_eq_alongCurve (leviCivitaConnection I M) γ
          (fun s ↦ hγ.parallelFrameAt s i)
          (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
          (hγ.contMDiff_infty.mdifferentiable (by simp) t)
          (TauCeti.Manifold.differentiableAt_sectionCoord γ _
            ((hγ.parallelFrameAt_smooth i t).mdifferentiableAt (by simp))
            (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))]
        exact hγ.parallelFrameAt_parallel i t)
      (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ 0)) :=
    (hper ▸ hγ.parallelFrameAt 1).toBasis
  have hb (i : Fin (Module.finrank ℝ E)) :
      b i = (hper ▸ hγ.parallelFrameAt 1 i : TangentSpace I (γ 0)) := by
    dsimp only [b]
    simpa only [OrthonormalBasis.coe_toBasis] using
      TauCeti.cast_orthonormalBasis_apply hper (hγ.parallelFrameAt 1) i
  refine InnerProductSpace.ext_inner_right_basis b fun i ↦ ?_
  calc
    inner ℝ (hγ.holonomy hper (P 0)) (b i)
        = inner ℝ (hγ.holonomy hper (P 0)) (hγ.holonomy hper (hγ.parallelFrameAt 0 i)) := by
          rw [hb i, ← hγ.holonomy_apply_basis hper i]
    _ = inner ℝ (P 0) (hγ.parallelFrameAt 0 i) :=
      (hγ.holonomy hper).inner_map_map (P 0) (hγ.parallelFrameAt 0 i)
    _ = inner ℝ (P 1) (hγ.parallelFrameAt 1 i) := hinner i
    _ = inner ℝ (hper ▸ P 1) (hper ▸ hγ.parallelFrameAt 1 i) :=
      (TauCeti.inner_cast hper (P 1) (hγ.parallelFrameAt 1 i)).symm
    _ = inner ℝ (hper ▸ P 1) (b i) := by rw [hb i]

/-- **The holonomy fixes the velocity in endpoint form.** It suffices that the endpoint velocity
`γ'(1)`, transported along `hper`, equals the initial velocity `γ'(0)`. For the velocity-lift form
of the hypothesis, see `curveVelocity_cast_eq_of_curveVelocityLift_eq`. -/
theorem IsGeodesicCurve.holonomy_curveVelocity_of_endpoint (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0)
    (hvel : hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0) :
    hγ.holonomy hper (curveVelocity I γ 0) = curveVelocity I γ 0 := by
  have hvelmd : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ ((hγ.contMDiffAt_curveVelocity_and_alongCurve_eq_zero t).1.mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  have hvelpar : ∀ t ∈ Icc (0 : ℝ) 1,
      alongCurveWithin (leviCivitaConnection I M) γ (curveVelocity I γ) (Icc (0 : ℝ) 1) t = 0 := by
    intro t ht
    rw [alongCurveWithin_eq_alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
      (hγ.contMDiff_infty.mdifferentiable (by simp) t)
      (TauCeti.Manifold.differentiableAt_sectionCoord γ _
        ((hγ.contMDiffAt_curveVelocity_and_alongCurve_eq_zero t).1.mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))]
    exact (hγ.contMDiffAt_curveVelocity_and_alongCurve_eq_zero t).2
  have h := hγ.holonomy_apply_eq_parallel hper (P := curveVelocity I γ) ⟨hvelmd, hvelpar⟩
  rw [h, hvel]

/-! ### The loop path and its lift to the orientation cover -/

/-- The loop `t ↦ γ t` of an all-time geodesic with `γ 1 = γ 0`, as a path from `γ 0` to itself. -/
noncomputable def IsGeodesicCurve.loopPath (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    Path (γ 0) (γ 0) :=
  Path.ofLine (f := γ) hγ.contMDiff_infty.continuous.continuousOn rfl hper

omit [I.Boundaryless] [T2Space M] in
/-- The loop path evaluates to the geodesic at each time. -/
@[simp]
theorem IsGeodesicCurve.loopPath_apply (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (t : unitInterval) :
    hγ.loopPath hper t = γ t := by
  rw [IsGeodesicCurve.loopPath, Path.ofLine_apply]

/-- The loop of `γ` as a continuous map on `unitInterval`, definitionally `γ ∘ Subtype.val`. -/
private abbrev holonomyLoopMap (γ : ℝ → M) (hγ : IsGeodesicCurve I γ) : C(unitInterval, M) :=
  ⟨fun t : unitInterval => γ (t : ℝ), hγ.contMDiff_infty.continuous.comp continuous_subtypeVal⟩

omit [I.Boundaryless] [T2Space M] in
@[simp] private theorem holonomyLoopMap_zero (hγ : IsGeodesicCurve I γ) :
    holonomyLoopMap γ hγ 0 = γ 0 := by
  simp [holonomyLoopMap, Set.Icc.coe_zero]

omit [I.Boundaryless] [T2Space M] in
@[simp] private theorem holonomyLoopMap_one (hγ : IsGeodesicCurve I γ) :
    holonomyLoopMap γ hγ 1 = γ 1 := by
  simp [holonomyLoopMap, Set.Icc.coe_one]

omit [I.Boundaryless] [T2Space M] in
private theorem holonomyLoopMap_apply (hγ : IsGeodesicCurve I γ) (t : unitInterval) :
    holonomyLoopMap γ hγ t = γ (t : ℝ) := rfl

private noncomputable def holonomyFrame (hγ : IsGeodesicCurve I γ) (t : unitInterval) :
    E ≃L[ℝ] TangentSpace I (γ (t : ℝ)) :=
  ((Module.finBasis ℝ E).equiv ((hγ.parallelFrameAt (t : ℝ)).toBasis)
    (Equiv.refl _)).toContinuousLinearEquiv

private theorem holonomyFrame_basis (hγ : IsGeodesicCurve I γ) (t : unitInterval)
    (i : Fin (Module.finrank ℝ E)) :
    holonomyFrame hγ t (Module.finBasis ℝ E i) = hγ.parallelFrameAt (t : ℝ) i := by
  simp only [holonomyFrame]
  rw [LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equiv_apply, Equiv.refl_apply]
  simp [OrthonormalBasis.coe_toBasis]

private theorem holonomyFrame_apply (hγ : IsGeodesicCurve I γ) (t : unitInterval) (v : E) :
    holonomyFrame hγ t v = ∑ i, (Module.finBasis ℝ E).repr v i • hγ.parallelFrameAt (t : ℝ) i := by
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [holonomyFrame_basis]

private theorem continuous_holonomyFrame_coeff (i : Fin (Module.finrank ℝ E)) :
    Continuous fun q : unitInterval × E => (Module.finBasis ℝ E).repr q.2 i := by
  have h : Continuous fun q : unitInterval × E => ((Module.finBasis ℝ E).equivFun q.2) i :=
    (continuous_apply i).comp
      (((Module.finBasis ℝ E).equivFun.toLinearMap.continuous_of_finiteDimensional).comp
        continuous_snd)
  simpa only [Module.Basis.equivFun_apply] using h

private theorem continuous_holonomyFrame (hγ : IsGeodesicCurve I γ) :
    Continuous fun q : unitInterval × E =>
      TotalSpace.mk' E (γ (q.1 : ℝ)) (holonomyFrame hγ q.1 q.2) := by
  have hbase : Continuous fun q : unitInterval × E => γ (q.1 : ℝ) :=
    hγ.contMDiff_infty.continuous.comp (continuous_subtypeVal.comp continuous_fst)
  have hterm (i : Fin (Module.finrank ℝ E)) :
      Continuous fun q : unitInterval × E =>
        TotalSpace.mk' E (γ (q.1 : ℝ))
          ((Module.finBasis ℝ E).repr q.2 i • hγ.parallelFrameAt (q.1 : ℝ) i) :=
    (continuous_holonomyFrame_coeff i).smul_totalSpace
      ((hγ.parallelFrameAt_cont i).comp (continuous_subtypeVal.comp continuous_fst))
  have hsum := Continuous.sum_totalSpace ℝ Finset.univ
    (fun i q => (Module.finBasis ℝ E).repr q.2 i • hγ.parallelFrameAt (q.1 : ℝ) i)
    hbase (fun i _ => hterm i)
  refine hsum.congr fun q => ?_
  rw [holonomyFrame_apply]

/-- The determinant of the frame monodromy is the determinant of the holonomy, viewed through
the initial frame `φ 0`. -/
private lemma det_frameMonodromy_eq_det_holonomy (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hloop : holonomyLoopMap γ hγ 0 = holonomyLoopMap γ hγ 1)
    (φ : ∀ t : unitInterval, E ≃L[ℝ] TangentSpace I (holonomyLoopMap γ hγ t))
    (hφ0 : ∀ i : Fin (Module.finrank ℝ E),
      φ 0 (Module.finBasis ℝ E i) = hγ.parallelFrameAt 0 i)
    (hφ1 : ∀ i : Fin (Module.finrank ℝ E),
      φ 1 (Module.finBasis ℝ E i) = hγ.parallelFrameAt 1 i) :
    ((frameMonodromy hloop φ : E ≃L[ℝ] E) : E →L[ℝ] E).det =
      (hγ.holonomy hper).toLinearMap.det := by
  have hloop_symm : hloop.symm = hper := Subsingleton.elim _ _
  have hM_basis (i : Fin (Module.finrank ℝ E)) :
      frameMonodromy hloop φ (Module.finBasis ℝ E i) =
        (φ 0).symm (hγ.holonomy hper (φ 0 (Module.finBasis ℝ E i))) := by
    rw [frameMonodromy_apply, hloop_symm, hφ1 i, TauCeti.fiberCast_apply, hφ0 i,
      hγ.holonomy_apply_basis hper i]
  let e : TangentSpace I (γ 0) ≃ₗ[ℝ] E := (φ 0).toLinearEquiv.symm
  have hlin :
      (((frameMonodromy hloop φ : E ≃L[ℝ] E) : E →L[ℝ] E).toLinearMap) =
        e.toLinearMap ∘ₗ
          (hγ.holonomy hper).toLinearEquiv.toLinearMap ∘ₗ
          e.symm.toLinearMap := by
    refine (Module.finBasis ℝ E).ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    simpa [e, LinearEquiv.symm_symm] using hM_basis i
  rw [ContinuousLinearMap.det, hlin, LinearMap.det_conj]

/-- The holonomy determinant is positive exactly when the loop has trivial orientation character. -/
theorem IsGeodesicCurve.det_holonomy_pos_iff_tangentOrientationCharacter_eq_one
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    0 < (hγ.holonomy hper).toLinearMap.det ↔
      TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = 1 := by
  have hloop : holonomyLoopMap γ hγ 0 = holonomyLoopMap γ hγ 1 := by
    rw [holonomyLoopMap_zero hγ, holonomyLoopMap_one hγ]
    exact hper.symm
  have hφ : Continuous fun q : unitInterval × E =>
      TotalSpace.mk' E (holonomyLoopMap γ hγ q.1) (holonomyFrame hγ q.1 q.2) := by
    simpa only [holonomyLoopMap_apply hγ] using continuous_holonomyFrame hγ
  have hφ0_basis (i : Fin (Module.finrank ℝ E)) :
      holonomyFrame hγ 0 (Module.finBasis ℝ E i) = hγ.parallelFrameAt 0 i := by
    simpa only [Set.Icc.coe_zero] using holonomyFrame_basis hγ 0 i
  have hφ1_basis (i : Fin (Module.finrank ℝ E)) :
      holonomyFrame hγ 1 (Module.finBasis ℝ E i) = hγ.parallelFrameAt 1 i := by
    simpa only [Set.Icc.coe_one] using holonomyFrame_basis hγ 1 i
  -- The frame monodromy is the holonomy conjugated by the initial frame `holonomyFrame hγ 0`;
  -- after rewriting the local loop path to `hγ.loopPath`, the positive orientation-character
  -- criterion applies.
  have hdet := det_frameMonodromy_eq_det_holonomy hγ hper hloop (holonomyFrame hγ)
    hφ0_basis hφ1_basis
  have hchar := TauCeti.orientationCharacter_eq_one_iff_det_frameMonodromy_pos
    (F := E) (E := fun x : M => TangentSpace I x) (ι := Fin (Module.finrank ℝ E))
    (Fintype.card_fin (Module.finrank ℝ E)) hloop hφ
  have hpath : (⟨holonomyLoopMap γ hγ, holonomyLoopMap_zero hγ,
      hloop.symm.trans (holonomyLoopMap_zero hγ)⟩ : Path (γ 0) (γ 0)) =
      hγ.loopPath hper := by
    ext t
    -- The coercion of the anonymous `Path` constructor reduces definitionally to
    -- `holonomyLoopMap γ hγ t`; `holonomyLoopMap_apply` rewrites it to `γ t`.
    change holonomyLoopMap γ hγ t = hγ.loopPath hper t
    rw [holonomyLoopMap_apply hγ]
    exact (hγ.loopPath_apply hper t).symm
  have hchar' :
      TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
          (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = 1 ↔
        0 < ((frameMonodromy hloop (holonomyFrame hγ) : E ≃L[ℝ] E) : E →L[ℝ] E).det := by
    rw [← hpath]
    -- The frame-monodromy criterion lives at the loop base point `holonomyLoopMap γ hγ 0`,
    -- which is definitionally `γ 0` (recorded by `holonomyLoopMap_zero`);
    -- `tangentOrientationCharacter` is an abbrev for the orientation character of the tangent
    -- bundle. Both identifications are definitional, and `hchar` matches the goal under them.
    exact hchar
  rw [hdet] at hchar'
  exact hchar'.symm

/-- **The holonomy preserves orientation**: if `M` is orientable, the determinant of the holonomy
isometry of an all-time geodesic with `γ 1 = γ 0` is positive. -/
theorem IsGeodesicCurve.det_holonomy_pos [TauCeti.Orientable I M] (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    0 < (hγ.holonomy hper).toLinearMap.det := by
  exact (hγ.det_holonomy_pos_iff_tangentOrientationCharacter_eq_one hper).mpr
    (TauCeti.Manifold.OrientationCover.tangentOrientationCharacter_eq_one_of_orientable
      (I := I) (M := M) (‹TauCeti.Orientable I M› : TauCeti.Orientable I M) (γ 0)
      (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))))

/-- The holonomy determinant equals `1` exactly when the loop has trivial orientation character. -/
theorem IsGeodesicCurve.det_holonomy_eq_one_iff_tangentOrientationCharacter_eq_one
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    (hγ.holonomy hper).toLinearMap.det = 1 ↔
      TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = 1 := by
  constructor
  · intro h
    exact (hγ.det_holonomy_pos_iff_tangentOrientationCharacter_eq_one hper).mp
      (by rw [h]; norm_num)
  · intro h
    rcases LinearIsometryEquiv.det_eq_one_or_neg_one (hγ.holonomy hper) with hdet | hdet
    · exact hdet
    · exfalso
      have hpos := (hγ.det_holonomy_pos_iff_tangentOrientationCharacter_eq_one hper).mpr h
      linarith

/-! ### Corollaries for downstream use -/

/-- The holonomy determinant is negative exactly when the loop has orientation character `-1`. -/
theorem IsGeodesicCurve.det_holonomy_neg_iff_tangentOrientationCharacter_eq_neg_one
    (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    (hγ.holonomy hper).toLinearMap.det < 0 ↔
      TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = -1 := by
  rcases LinearIsometryEquiv.det_eq_one_or_neg_one (hγ.holonomy hper) with hdet | hdet
  · have hchar :=
      (hγ.det_holonomy_eq_one_iff_tangentOrientationCharacter_eq_one hper).mp hdet
    constructor
    · intro hneg; linarith
    · intro hneg
      rw [hchar] at hneg
      exact absurd hneg (by decide)
  · have hcharne : TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) ≠ 1 := by
      intro h1
      have hpos := (hγ.det_holonomy_pos_iff_tangentOrientationCharacter_eq_one hper).mpr h1
      linarith
    constructor
    · intro _; exact Int.units_ne_iff_eq_neg.mp hcharne
    · intro _; rw [hdet]; norm_num

/-- The holonomy determinant equals `-1` exactly when the loop has orientation character `-1`. -/
theorem IsGeodesicCurve.det_holonomy_eq_neg_one_iff_tangentOrientationCharacter_eq_neg_one
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    (hγ.holonomy hper).toLinearMap.det = -1 ↔
      TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = -1 := by
  constructor
  · intro h
    exact (hγ.det_holonomy_neg_iff_tangentOrientationCharacter_eq_neg_one hper).mp
      (by rw [h]; norm_num)
  · intro h
    have hneg := (hγ.det_holonomy_neg_iff_tangentOrientationCharacter_eq_neg_one hper).mpr h
    rcases LinearIsometryEquiv.det_eq_one_or_neg_one (hγ.holonomy hper) with hdet | hdet
    · linarith
    · exact hdet

end TauCeti.Manifold
