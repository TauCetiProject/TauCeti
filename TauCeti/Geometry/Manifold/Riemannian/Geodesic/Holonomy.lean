/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
public import TauCeti.Geometry.Manifold.Orientation.Cover.TangentCharacter
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Topology.VectorBundle.Frame.Periodic
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Section

/-!
# Holonomy of a closed geodesic

The holonomy (parallel transport) of a `1`-periodic all-time geodesic `γ` is an orthogonal
transformation of `T_{γ 0}`. It is defined here from a parallel orthonormal frame extending a
standard orthonormal basis at time `0`, and is characterized by the universal property
`holonomy_apply_eq_parallel`: it maps `P 0` to the endpoint `hper ▸ P 1` of any parallel field `P`.

If `M` is orientable, the tangent orientation character of every loop is trivial, so the holonomy
determinant is positive (`holonomy_det_pos`). In general the sign of the determinant is the
orientation character of the tangent bundle along the loop
(`holonomy_sign_eq_orientationCharacter`), computed from the monodromy of the parallel frame.

A geodesic velocity is parallel, so the holonomy fixes the velocity when the velocity is periodic
(`holonomy_curveVelocity`).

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

/-! ### Transport lemmas for the tangent spaces at equal base points -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting an orthonormal basis along an equality of base points commutes with applying it to
a basis vector. -/
private theorem cast_orthonormalBasis_apply {m : ℕ} {x y : M} (h : x = y)
    (b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x)) (i : Fin m) :
    (h ▸ b : OrthonormalBasis (Fin m) ℝ (TangentSpace I y)) i =
      (h ▸ b i : TangentSpace I y) := by
  cases h
  rfl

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
noncomputable def frameAt (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)) :=
  Classical.choose ((stdParallelFrame_spec hγ).2.2 t)

private theorem frameAt_apply (hγ : IsGeodesicCurve I γ) (t : ℝ)
    (i : Fin (Module.finrank ℝ E)) :
    frameAt hγ t i = stdParallelFrame hγ i t :=
  Classical.choose_spec ((stdParallelFrame_spec hγ).2.2 t) i

private theorem frameAt_zero (hγ : IsGeodesicCurve I γ) :
    frameAt hγ 0 = baseONB (I := I) (γ 0) := by
  apply DFunLike.coe_injective
  funext i
  rw [frameAt_apply, (stdParallelFrame_spec hγ).1 i]

/-- The frame fields are smooth as sections of the tangent bundle. -/
private theorem frameAt_smooth (hγ : IsGeodesicCurve I γ)
    (i : Fin (Module.finrank ℝ E)) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (frameAt hγ t i)) t := by
  have h := ((stdParallelFrame_spec hγ).2.1 i t).1
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact congrArg (TotalSpace.mk' E (γ s)) (frameAt_apply hγ s i)

/-- The frame fields are parallel. -/
private theorem frameAt_parallel (hγ : IsGeodesicCurve I γ)
    (i : Fin (Module.finrank ℝ E)) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (fun s ↦ frameAt hγ s i) t = 0 := by
  have h := ((stdParallelFrame_spec hγ).2.1 i t).2
  rw [alongCurve_congr (leviCivitaConnection I M) γ (fun s ↦ frameAt hγ s i)
    (Eventually.of_forall fun s ↦ frameAt_apply hγ s i)]
  exact h

/-- The frame fields are continuous as sections of the tangent bundle. -/
private theorem frameAt_cont (hγ : IsGeodesicCurve I γ)
    (i : Fin (Module.finrank ℝ E)) :
    Continuous fun t ↦ (⟨γ t, frameAt hγ t i⟩ : TangentBundle I M) :=
  continuous_iff_continuousAt.2 fun t ↦ (frameAt_smooth hγ i t).continuousAt

/-- The **holonomy isometry** at `γ 0` of a `1`-periodic all-time geodesic: the parallel
transport from time `0` to time `1`, read as an isometry of `T_{γ 0}` via the endpoint
identification `hper : γ 1 = γ 0`. -/
noncomputable def holonomy (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I (γ 0) :=
  (frameAt hγ 0).equiv (hper ▸ frameAt hγ 1) (Equiv.refl (Fin (Module.finrank ℝ E)))

/-- The holonomy isometry sends the initial frame vector to the transported endpoint frame
vector. (Internal basis-action lemma; the public interface is
`holonomy_apply_eq_parallel`.) -/
private theorem holonomy_apply_basis (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (i : Fin (Module.finrank ℝ E)) :
    holonomy hγ hper (frameAt hγ 0 i) = (hper ▸ frameAt hγ 1 i : TangentSpace I (γ 0)) := by
  simp only [holonomy, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
  exact cast_orthonormalBasis_apply hper (frameAt hγ 1) i

omit [I.Boundaryless] [T2Space M] in
/-- The inner product of two smooth parallel fields along `γ` is constant in the parameter. -/
theorem inner_eq_of_parallel_fields (hγ : IsGeodesicCurve I γ)
    {P Q : ∀ t, TangentSpace I (γ t)}
    (hPsmooth : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t)
    (hQsmooth : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (Q t)) t)
    (hPpar : ∀ t, alongCurve (leviCivitaConnection I M) γ P t = 0)
    (hQpar : ∀ t, alongCurve (leviCivitaConnection I M) γ Q t = 0)
    (t : ℝ) :
    inner ℝ (P t) (Q t) = inner ℝ (P 0) (Q 0) := by
  have hγd : ∀ s ∈ (univ : Set ℝ), MDifferentiableAt 𝓘(ℝ) I γ s :=
    fun s _ ↦ hγ.contMDiff_infty.mdifferentiable (by simp) s
  have hPcoord : ∀ s, DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ P (γ s)) s :=
    fun s ↦ TauCeti.Manifold.differentiableAt_sectionCoord γ P
      ((hPsmooth s).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
  have hQcoord : ∀ s, DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ Q (γ s)) s :=
    fun s ↦ TauCeti.Manifold.differentiableAt_sectionCoord γ Q
      ((hQsmooth s).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
  exact (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurve_eq_zero
    (s := univ) isPreconnected_univ hγd
    (fun s _ ↦ hPcoord s) (fun s _ ↦ hQcoord s)
    (fun s _ ↦ hPpar s) (fun s _ ↦ hQpar s) (mem_univ t) (mem_univ 0)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
private theorem inner_cast {x y : M} (h : x = y) (u v : TangentSpace I x) :
    inner ℝ (h ▸ u : TangentSpace I y) (h ▸ v : TangentSpace I y) = inner ℝ u v := by
  cases h
  rfl

/-- **Universal property of the holonomy**: it maps `P 0` to the transported endpoint `hper ▸ P 1`
of every smooth parallel field `P` along `γ`. -/
theorem holonomy_apply_eq_parallel (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    {P : ∀ t, TangentSpace I (γ t)}
    (hP : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
      alongCurve (leviCivitaConnection I M) γ P t = 0) :
    holonomy hγ hper (P 0) = (hper ▸ P 1 : TangentSpace I (γ 0)) := by
  have hinner (i : Fin (Module.finrank ℝ E)) :
      inner ℝ (P 0) (frameAt hγ 0 i) = inner ℝ (P 1) (frameAt hγ 1 i) :=
    (inner_eq_of_parallel_fields hγ (P := P) (Q := fun t ↦ frameAt hγ t i)
      (fun t ↦ (hP t).1) (frameAt_smooth hγ i) (fun t ↦ (hP t).2)
      (frameAt_parallel hγ i) 1).symm
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ 0)) :=
    (hper ▸ frameAt hγ 1).toBasis
  have hb (i : Fin (Module.finrank ℝ E)) :
      b i = (hper ▸ frameAt hγ 1 i : TangentSpace I (γ 0)) := by
    dsimp only [b]
    simpa only [OrthonormalBasis.coe_toBasis] using
      cast_orthonormalBasis_apply hper (frameAt hγ 1) i
  refine InnerProductSpace.ext_inner_right_basis b fun i ↦ ?_
  calc
    inner ℝ (holonomy hγ hper (P 0)) (b i)
        = inner ℝ (holonomy hγ hper (P 0)) (holonomy hγ hper (frameAt hγ 0 i)) := by
          rw [hb i, ← holonomy_apply_basis hγ hper i]
    _ = inner ℝ (P 0) (frameAt hγ 0 i) :=
      (holonomy hγ hper).inner_map_map (P 0) (frameAt hγ 0 i)
    _ = inner ℝ (P 1) (frameAt hγ 1 i) := hinner i
    _ = inner ℝ (hper ▸ P 1) (hper ▸ frameAt hγ 1 i) :=
      (inner_cast hper (P 1) (frameAt hγ 1 i)).symm
    _ = inner ℝ (hper ▸ P 1) (b i) := by rw [hb i]

omit [I.Boundaryless] [T2Space M] in
/-- A geodesic velocity field is smooth and parallel. -/
theorem curveVelocity_smooth_parallel (hγ : IsGeodesicCurve I γ) :
    ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) t ∧
      alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
  intro t
  refine ⟨?_, ?_⟩
  · have h := (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn_curveVelocityLiftWithin_infty
    have hC : ContMDiff 𝓘(ℝ) I.tangent ∞ (curveVelocityLift I γ) := by
      simpa only [curveVelocityLiftWithin_univ] using contMDiffOn_univ.mp h
    have hC' : ContMDiff 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) := by
      have hfun : curveVelocityLift I γ =
          fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t) := by
        funext t
        exact curveVelocityLift_apply (I := I) γ t
      rw [hfun] at hC
      exact hC
    exact hC'.contMDiffAt
  · simpa only [acceleration_def] using hγ.acceleration_eq_zero t

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A periodic velocity lift at the endpoints, for a geodesic loop with periodic velocity. -/
theorem curveVelocityLift_eq_of_periodic (hγ1 : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1) :
    curveVelocityLift I γ 0 = curveVelocityLift I γ 1 := by
  rw [TauCeti.Manifold.curveVelocityLift_apply, TauCeti.Manifold.curveVelocityLift_apply]
  have hc : curveVelocity I γ 1 = curveVelocity I γ 0 := hvel.eq
  apply TotalSpace.ext hγ1.symm
  exact (heq_of_eq hc).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Endpoint velocity matching from equality of the velocity lifts at `0` and `1`. -/
theorem curveVelocity_cast_eq_of_lift_eq (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1) :
    hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0 := by
  have h : (TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) : TangentBundle I M) =
      TotalSpace.mk' E (γ 1) (curveVelocity I γ 1) := by
    rw [← TauCeti.Manifold.curveVelocityLift_apply (I := I) γ 0,
      ← TauCeti.Manifold.curveVelocityLift_apply (I := I) γ 1]
    exact hvel
  exact eq_of_heq (rec_heq_of_heq hper (TotalSpace.ext_iff.mp h).2.symm)

/-- **The holonomy fixes the velocity in endpoint form.** Only the matching of the velocity lifts
at the endpoints is needed, not global periodicity of the velocity. -/
theorem holonomy_curveVelocity_of_endpoint (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0) :
    holonomy hγ hper (curveVelocity I γ 0) = curveVelocity I γ 0 := by
  have h := holonomy_apply_eq_parallel hγ hper (curveVelocity_smooth_parallel hγ)
  rw [h, hvel]

/-- **The holonomy fixes the velocity** of a periodic geodesic whose velocity is periodic. -/
theorem holonomy_curveVelocity (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1) :
    holonomy hγ hper (curveVelocity I γ 0) = curveVelocity I γ 0 := by
  exact holonomy_curveVelocity_of_endpoint hγ hper
    (curveVelocity_cast_eq_of_lift_eq hper (curveVelocityLift_eq_of_periodic hper hvel))

/-! ### The loop path and its lift to the orientation cover -/

/-- The loop `t ↦ γ t` of a `1`-periodic all-time geodesic, as a path from `γ 0` to itself. -/
noncomputable def loopPath (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    Path (γ 0) (γ 0) :=
  Path.ofLine (f := γ)
    (hγ.contMDiff_infty.continuous.continuousOn.mono (by intro t _; exact mem_univ t))
    rfl hper

omit [I.Boundaryless] [T2Space M] in
/-- The loop path evaluates to the geodesic at each time. -/
@[simp]
theorem loopPath_apply (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) (t : unitInterval) :
    loopPath hγ hper t = γ t := by
  rfl

private noncomputable def holonomyFrame (hγ : IsGeodesicCurve I γ) (t : unitInterval) :
    E ≃L[ℝ] TangentSpace I (γ (t : ℝ)) :=
  ((Module.finBasis ℝ E).equiv ((frameAt hγ (t : ℝ)).toBasis)
    (Equiv.refl _)).toContinuousLinearEquiv

private theorem holonomyFrame_basis (hγ : IsGeodesicCurve I γ) (t : unitInterval)
    (i : Fin (Module.finrank ℝ E)) :
    holonomyFrame hγ t (Module.finBasis ℝ E i) = frameAt hγ (t : ℝ) i := by
  simp only [holonomyFrame]
  rw [LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equiv_apply, Equiv.refl_apply]
  simp [OrthonormalBasis.coe_toBasis]

private theorem holonomyFrame_apply (hγ : IsGeodesicCurve I γ) (t : unitInterval) (v : E) :
    holonomyFrame hγ t v = ∑ i, (Module.finBasis ℝ E).repr v i • frameAt hγ (t : ℝ) i := by
  conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [holonomyFrame]
  rw [LinearEquiv.coe_toContinuousLinearEquiv', Module.Basis.equiv_apply, Equiv.refl_apply]
  simp [OrthonormalBasis.coe_toBasis]

private theorem continuous_holonomyFrame_coeff (i : Fin (Module.finrank ℝ E)) :
    Continuous fun q : unitInterval × E => (Module.finBasis ℝ E).repr q.2 i := by
  have h : Continuous fun q : unitInterval × E => ((Module.finBasis ℝ E).equivFun q.2) i :=
    (continuous_apply i).comp
      (((Module.finBasis ℝ E).equivFun.toLinearMap.continuous_of_finiteDimensional).comp
        continuous_snd)
  simpa only [Module.Basis.equivFun_apply] using h

omit [I.Boundaryless] [T2Space M] in
private theorem continuous_holonomyFrame_zero (hγ : IsGeodesicCurve I γ) :
    Continuous fun q : unitInterval × E =>
      TotalSpace.mk' E (γ (q.1 : ℝ)) (0 : TangentSpace I (γ (q.1 : ℝ))) :=
  (Trivialization.continuous_zeroSection ℝ (F := E)
    (E := fun x : M => TangentSpace I x)).comp
    (hγ.contMDiff_infty.continuous.comp (continuous_subtypeVal.comp continuous_fst))

private theorem continuous_holonomyFrame_sum (hγ : IsGeodesicCurve I γ)
    (s : Finset (Fin (Module.finrank ℝ E))) :
    Continuous fun q : unitInterval × E =>
      TotalSpace.mk' E (γ (q.1 : ℝ))
        (Finset.sum s fun i => (Module.finBasis ℝ E).repr q.2 i • frameAt hγ (q.1 : ℝ) i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_holonomyFrame_zero hγ
  | insert i s hi ih =>
      have hterm : Continuous fun q : unitInterval × E =>
          TotalSpace.mk' E (γ (q.1 : ℝ))
            ((Module.finBasis ℝ E).repr q.2 i • frameAt hγ (q.1 : ℝ) i) :=
        (continuous_holonomyFrame_coeff i).smul_totalSpace
          ((frameAt_cont hγ i).comp (continuous_subtypeVal.comp continuous_fst))
      refine (hterm.add_totalSpace ℝ ih).congr fun q => ?_
      rw [Finset.sum_insert hi]

private theorem continuous_holonomyFrame (hγ : IsGeodesicCurve I γ) :
    Continuous fun q : unitInterval × E =>
      TotalSpace.mk' E (γ (q.1 : ℝ)) (holonomyFrame hγ q.1 q.2) := by
  refine (continuous_holonomyFrame_sum hγ Finset.univ).congr fun q => ?_
  rw [holonomyFrame_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] in
private theorem fiberCast_apply_eq {a b : M} (h : a = b) (v : TangentSpace I a) :
    fiberCast (R := ℝ) (E := fun x : M => TangentSpace I x) h v = h ▸ v := by
  apply TotalSpace.mk_inj.mp
  rw [mk_fiberCast (F := E) h v]
  cases h
  rfl

/-- The holonomy determinant is positive exactly when the loop has trivial orientation character. -/
theorem holonomy_det_pos_iff_orientationCharacter_eq_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) ↔
      TauCeti.VectorBundleOrientationCover.orientationCharacter E (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = 1 := by
  let loopMap : C(unitInterval, M) :=
    ⟨fun t : unitInterval => γ (t : ℝ), hγ.contMDiff_infty.continuous.comp continuous_subtypeVal⟩
  have hloop : loopMap 0 = loopMap 1 := by
    change γ 0 = γ 1
    exact hper.symm
  have hloop0 : loopMap 0 = γ 0 := by
    simp [loopMap]
  have hloop_symm : hloop.symm = hper := Subsingleton.elim _ _
  let φ : ∀ t : unitInterval, E ≃L[ℝ] TangentSpace I (loopMap t) := holonomyFrame hγ
  have hφ : Continuous fun q : unitInterval × E =>
      TotalSpace.mk' E (loopMap q.1) (φ q.1 q.2) := by
    convert continuous_holonomyFrame hγ using 1
  have hφ0_basis (i : Fin (Module.finrank ℝ E)) :
      φ 0 (Module.finBasis ℝ E i) = frameAt hγ 0 i := by
    simpa [φ, loopMap] using holonomyFrame_basis hγ 0 i
  have hφ1_basis (i : Fin (Module.finrank ℝ E)) :
      φ 1 (Module.finBasis ℝ E i) = frameAt hγ 1 i := by
    simpa [φ, loopMap] using holonomyFrame_basis hγ 1 i
  have hM_basis (i : Fin (Module.finrank ℝ E)) :
      frameMonodromy hloop φ (Module.finBasis ℝ E i) =
        (φ 0).symm (holonomy hγ hper (φ 0 (Module.finBasis ℝ E i))) := by
    rw [frameMonodromy_apply, hloop_symm, hφ1_basis i, fiberCast_apply_eq,
      hφ0_basis i, holonomy_apply_basis]
  let e : TangentSpace I (γ 0) ≃ₗ[ℝ] E := (φ 0).toLinearEquiv.symm
  have hlin :
      (((frameMonodromy hloop φ : E ≃L[ℝ] E) : E →L[ℝ] E).toLinearMap) =
        e.toLinearMap ∘ₗ
          (holonomy hγ hper).toLinearEquiv.toLinearMap ∘ₗ
          e.symm.toLinearMap := by
    refine (Module.finBasis ℝ E).ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    simpa [e, LinearEquiv.symm_symm] using hM_basis i
  have hdet : ((frameMonodromy hloop φ : E ≃L[ℝ] E) : E →L[ℝ] E).det =
      LinearMap.det ((holonomy hγ hper).toLinearEquiv :
        TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
    rw [ContinuousLinearMap.det, hlin, LinearMap.det_conj]
  have hchar := TauCeti.orientationCharacter_eq_one_iff_det_frameMonodromy_pos
    (F := E) (E := fun x : M => TangentSpace I x) (ι := Fin (Module.finrank ℝ E))
    (Fintype.card_fin (Module.finrank ℝ E)) hloop hφ
  have hpath : (⟨loopMap, rfl, hloop.symm⟩ : Path (γ 0) (γ 0)) = loopPath hγ hper := by
    ext t; rfl
  have hchar' :
      TauCeti.VectorBundleOrientationCover.orientationCharacter E
          (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
          (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = 1 ↔
        0 < ((frameMonodromy hloop φ : E ≃L[ℝ] E) : E →L[ℝ] E).det := by
    simpa [hpath, loopMap, hloop0] using hchar
  rw [hdet] at hchar'
  exact hchar'.symm

/-- **The holonomy preserves orientation**: if `M` is orientable, the determinant of the holonomy
isometry of a `1`-periodic all-time geodesic is positive. -/
theorem holonomy_det_pos [TauCeti.Orientable I M] (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    0 < LinearMap.det
      ((holonomy hγ hper).toLinearEquiv :
        TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
  apply (holonomy_det_pos_iff_orientationCharacter_eq_one hγ hper).mpr
  simpa only [TauCeti.Manifold.OrientationCover.tangentOrientationCharacter_apply] using
    TauCeti.Manifold.OrientationCover.tangentOrientationCharacter_eq_one_of_orientable
      (I := I) (M := M) (‹TauCeti.Orientable I M› : TauCeti.Orientable I M) (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hper)))

/-- **The sign of the holonomy determinant is the orientation character of the tangent bundle
along the loop `t ↦ γ t`.** -/
theorem holonomy_sign_eq_orientationCharacter (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    (if 0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0))
      then (1 : ℤˣ) else -1) =
    TauCeti.VectorBundleOrientationCover.orientationCharacter E (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) := by
  have hchar := holonomy_det_pos_iff_orientationCharacter_eq_one hγ hper
  rcases Int.units_eq_one_or (TauCeti.VectorBundleOrientationCover.orientationCharacter E
      (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hper)))) with h | h
  · rw [ite_eq_left (hchar.mpr h), h]
  · have hnot : ¬ 0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
      intro hpos
      have hc := hchar.mp hpos
      rw [h] at hc
      exact absurd hc (neg_units_ne_self (1 : ℤˣ))
    rw [ite_eq_right hnot, h]

/-- **The holonomy of an orientation-reversing loop has negative determinant.** -/
theorem holonomy_det_neg_of_orientationCharacter_eq_neg_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0)
    (hchar : TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0 := by
  have h := holonomy_sign_eq_orientationCharacter hγ hper
  have hne : (1 : ℤˣ) ≠ -1 := units_ne_neg_self (1 : ℤˣ)
  have hnot : ¬ 0 < LinearMap.det
      ((holonomy hγ hper).toLinearEquiv :
        TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
    intro hpos
    rw [ite_eq_left hpos] at h
    exact hne (h.trans hchar)
  have hdet_ne : LinearMap.det
      ((holonomy hγ hper).toLinearEquiv :
        TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  exact lt_of_le_of_ne (le_of_not_gt hnot) hdet_ne

/-! ### Corollaries for downstream use -/

/-- The holonomy determinant is negative exactly when the loop has orientation character `-1`. -/
theorem holonomy_det_neg_iff_orientationCharacter_eq_neg_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0 ↔
      TauCeti.VectorBundleOrientationCover.orientationCharacter E (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1 := by
  have hpos := holonomy_det_pos_iff_orientationCharacter_eq_one hγ hper
  constructor
  · intro hneg
    rcases Int.units_eq_one_or (TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper)))) with h | h
    · exact absurd (hpos.mpr h) (not_lt.mpr hneg.le)
    · exact h
  · exact holonomy_det_neg_of_orientationCharacter_eq_neg_one hγ hper


end TauCeti.Manifold
