/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Orientation.OrthonormalFrame
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Orientation.Cover.Basic
public import TauCeti.Geometry.Manifold.Orientation.Cover.TangentCharacter
public import TauCeti.Topology.VectorBundle.Orientation.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic

/-!
# Holonomy of a closed geodesic

The holonomy (parallel transport) of a `1`-periodic all-time geodesic `γ` is an orthogonal
transformation of `T_{γ 0}`. It is defined here from a parallel orthonormal frame extending a
standard orthonormal basis at time `0`, and is characterized by the universal property
`holonomy_apply_eq_parallel`: it maps `P 0` to the endpoint `hper ▸ P 1` of any parallel field `P`.

If `M` is orientable, a continuous family of orthonormal frames has constant orientation with
respect to the manifold orientation
(`TauCeti.Manifold.orientation_eq_of_continuous_orthonormalBasis`),
so the endpoint frame is oriented like the initial one and the holonomy determinant is positive
(`holonomy_det_pos`). The general sign of the determinant is the orientation character of the
tangent bundle along the loop (`holonomy_sign_eq_orientationCharacter`).

A geodesic velocity is parallel, so the holonomy fixes the velocity when the velocity is periodic
(`holonomy_curveVelocity`).

The sign of the holonomy determinant is compared with the orientation character of the tangent
bundle (`holonomy_sign_eq_orientationCharacter`) and with the tangent orientation character
introduced in `TauCeti.Manifold.OrientationCover`
(`holonomy_sign_eq_tangentOrientationCharacter`).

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
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The tangent spaces at equal base points are definitionally the model space, but the transport
along the equality is not definitionally the identity; this records that transporting a vector
along an equality of base points does not change it. -/
private theorem cast_tangentSpace_eq_of_eq {x y : M} (h : x = y)
    {u : TangentSpace I x} {v : TangentSpace I y} (huv : u = v) :
    (h ▸ u : TangentSpace I y) = v := by
  cases h
  exact huv

omit [I.Boundaryless] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The orientation at a point transported along an equality of base points is the orientation at
the other point. -/
private theorem orientationAt_cast_eq {m : ℕ} {x y : M} (h : x = y)
    (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    (h ▸ o.orientationAt x : _root_.Orientation ℝ (TangentSpace I y) (Fin m)) =
      o.orientationAt y := by
  cases h
  rfl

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting an orthonormal basis along an equality of base points commutes with passing to the
underlying `Module.Basis`. -/
private theorem cast_orthonormalBasis_toBasis {m : ℕ} {x y : M} (h : x = y)
    (b : OrthonormalBasis (Fin m) ℝ (TangentSpace I x)) :
    (h ▸ b : OrthonormalBasis (Fin m) ℝ (TangentSpace I y)).toBasis =
      (h ▸ b.toBasis : Module.Basis (Fin m) ℝ (TangentSpace I y)) := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a basis along an equality of base points commutes with taking its orientation. -/
private theorem cast_basis_orientation {m : ℕ} {x y : M} (h : x = y)
    (b : Module.Basis (Fin m) ℝ (TangentSpace I x)) :
    (h ▸ b.orientation : _root_.Orientation ℝ (TangentSpace I y) (Fin m)) =
      (h ▸ b : Module.Basis (Fin m) ℝ (TangentSpace I y)).orientation := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a finite sum of tangent vectors along an equality of base points distributes over
the sum. -/
private theorem cast_finset_sum {x y : M} (h : x = y) {ι : Type*} [Fintype ι]
    (f : ι → TangentSpace I x) :
    (h ▸ ∑ i, f i : TangentSpace I y) =
      ∑ i, (h ▸ f i : TangentSpace I y) := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a scalar multiple of a tangent vector along an equality of base points commutes
with the scalar multiplication. -/
private theorem cast_smul {x y : M} (h : x = y) (c : ℝ) (v : TangentSpace I x) :
    (h ▸ (c • v) : TangentSpace I y) = c • (h ▸ v : TangentSpace I y) := by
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

/-- **Universal property of the holonomy**: it maps `P 0` to the transported endpoint `hper ▸ P 1`
of every smooth parallel field `P` along `γ`. -/
theorem holonomy_apply_eq_parallel (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    {P : ∀ t, TangentSpace I (γ t)}
    (hP : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
      alongCurve (leviCivitaConnection I M) γ P t = 0) :
    holonomy hγ hper (P 0) = (hper ▸ P 1 : TangentSpace I (γ 0)) := by
  have hγd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t ↦
    hγ.contMDiff_infty.mdifferentiable (by simp) t
  have hinner (i : Fin (Module.finrank ℝ E)) :
      inner ℝ (P 0) (frameAt hγ 0 i) = inner ℝ (P 1) (frameAt hγ 1 i) :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurve_eq_zero
      isPreconnected_univ (fun t _ ↦ hγd t)
      (fun t _ ↦ differentiableAt_sectionCoord γ P
        ((hP t).1.mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
      (fun t _ ↦ differentiableAt_sectionCoord γ (fun s ↦ frameAt hγ s i)
        ((frameAt_smooth hγ i t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
      (fun t _ ↦ (hP t).2) (fun t _ ↦ frameAt_parallel hγ i t) (mem_univ 0) (mem_univ 1)
  have hH : holonomy hγ hper (P 0) =
      ∑ i, inner ℝ (frameAt hγ 0 i) (P 0) •
        (hper ▸ frameAt hγ 1 i : TangentSpace I (γ 0)) := by
    conv_lhs => rw [← (frameAt hγ 0).sum_repr' (P 0)]
    simp only [map_sum, map_smul, holonomy_apply_basis]
  have hR : (hper ▸ P 1 : TangentSpace I (γ 0)) =
      ∑ i, inner ℝ (frameAt hγ 0 i) (P 0) •
        (hper ▸ frameAt hγ 1 i : TangentSpace I (γ 0)) := by
    conv_lhs => rw [← (frameAt hγ 1).sum_repr' (P 1)]
    rw [cast_finset_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cast_smul]
    congr 1
    rw [real_inner_comm, ← hinner i, real_inner_comm]
  rw [hH, hR]

/-- **The holonomy preserves orientation**: if `M` is orientable, the determinant of the holonomy
isometry of a `1`-periodic all-time geodesic is positive. -/
theorem holonomy_det_pos [TauCeti.Orientable I M] (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    0 < LinearMap.det
      ((holonomy hγ hper).toLinearEquiv :
        TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
  obtain ⟨o₀⟩ := (‹TauCeti.Orientable I M› : TauCeti.Orientable I M).nonempty_orientation
  have hcontγ : Continuous γ := hγ.contMDiff_infty.continuous
  have hcont : ∀ i, Continuous fun t ↦
      (⟨γ t, frameAt hγ t i⟩ : TangentBundle I M) := frameAt_cont hγ
  have hcard : Nat.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I (γ 0)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, TauCeti.finrank_tangentSpace]
  have hor := _root_.Orientation.eq_or_eq_neg
    ((frameAt hγ 0).toBasis.orientation) (o₀.orientationAt (γ 0)) hcard
  rcases hor with h0 | h0
  · -- `o₀` already has the orientation of the initial frame at `γ 0`.
    have h1 := orientation_eq_of_continuous_orthonormalBasis o₀ (frameAt hγ) hcontγ hcont h0 1
    have hcast : (hper ▸ frameAt hγ 1).toBasis.orientation =
        (frameAt hγ 0).toBasis.orientation := by
      rw [cast_orthonormalBasis_toBasis, ← cast_basis_orientation, h1,
        orientationAt_cast_eq hper o₀, h0]
    exact det_pos_of_orthonormalBasis_orientation_eq (frameAt hγ 0) (hper ▸ frameAt hγ 1) hcast
  · -- Reversing the orientation of `M` matches the initial frame at `γ 0`.
    let o : TauCeti.Manifold.Orientation I M (Fin (Module.finrank ℝ E)) := -o₀
    have h0' : (frameAt hγ 0).toBasis.orientation = o.orientationAt (γ 0) := by
      rw [show o.orientationAt (γ 0) = -o₀.orientationAt (γ 0) from
        TauCeti.Manifold.Orientation.orientationAt_neg o₀ (γ 0)]
      exact h0
    have h1 := orientation_eq_of_continuous_orthonormalBasis o (frameAt hγ) hcontγ hcont h0' 1
    have hcast : (hper ▸ frameAt hγ 1).toBasis.orientation =
        (frameAt hγ 0).toBasis.orientation := by
      rw [cast_orthonormalBasis_toBasis, ← cast_basis_orientation, h1,
        orientationAt_cast_eq hper o, h0']
    exact det_pos_of_orthonormalBasis_orientation_eq (frameAt hγ 0) (hper ▸ frameAt hγ 1) hcast

omit [I.Boundaryless] [T2Space M] in
/-- A geodesic velocity field is smooth and parallel. -/
private theorem curveVelocity_smooth_parallel (hγ : IsGeodesicCurve I γ) :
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

/-- **The holonomy fixes the velocity** of a periodic geodesic whose velocity is periodic. -/
theorem holonomy_curveVelocity (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1) :
    holonomy hγ hper (curveVelocity I γ 0) = curveVelocity I γ 0 := by
  have h := holonomy_apply_eq_parallel hγ hper (curveVelocity_smooth_parallel hγ)
  rw [h]
  have hv : curveVelocity I γ 1 = curveVelocity I γ 0 := by
    have h0 := hvel 0
    rw [zero_add] at h0
    exact h0
  exact cast_tangentSpace_eq_of_eq hper hv

/-! ### Continuity of frames and the sign of the holonomy -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A finite sum of continuous functions into the model space is continuous at a point. -/
private theorem continuousAt_finset_sum_E {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → E} {t₀ : ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : E)) t₀)
  | @insert i s hi ih =>
      have h1 := hf i (Finset.mem_insert_self i s)
      have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hi]
      have hsum : (fun t => f i t + ∑ j ∈ s, f j t) = f i + fun t => ∑ j ∈ s, f j t := by
        funext t
        rw [Pi.add_apply]
      rw [hsum]
      exact h1.add h2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A finite linear combination of continuous sections along a curve is continuous as a section of
the tangent bundle. -/
private theorem continuousAt_totalSpace_linearCombination (hγcont : Continuous γ)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) {w : ι → ∀ t, TangentSpace I (γ t)}
    (hw : ∀ i ∈ s, Continuous fun t ↦ (⟨γ t, w i t⟩ : TangentBundle I M)) (t₀ : ℝ) :
    ContinuousAt (fun t ↦ (⟨γ t, ∑ i ∈ s, c i • w i t⟩ : TangentBundle I M)) t₀ := by
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hγcont.continuousAt, ?_⟩
  let T := trivializationAt E (TangentSpace I) (γ t₀)
  have hmem : γ t₀ ∈ T.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t₀)
  have hU : ∀ᶠ t in 𝓝 t₀, γ t ∈ T.baseSet :=
    hγcont.continuousAt.preimage_mem_nhds (T.open_baseSet.mem_nhds hmem)
  have hcoord : ∀ᶠ t in 𝓝 t₀,
      (T (⟨γ t, ∑ i ∈ s, c i • w i t⟩ : TangentBundle I M)).2 =
        ∑ i ∈ s, c i • (T (⟨γ t, w i t⟩ : TangentBundle I M)).2 := by
    filter_upwards [hU] with t ht
    rw [← T.continuousLinearMapAt_apply_of_mem (R := ℝ) ht]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, T.continuousLinearMapAt_apply_of_mem (R := ℝ) ht]
  have hR : ContinuousAt
      (fun t ↦ ∑ i ∈ s, c i • (T (⟨γ t, w i t⟩ : TangentBundle I M)).2) t₀ := by
    apply continuousAt_finset_sum_E s
    intro i hi
    have hcoord_i : ContinuousAt
        (fun t ↦ (T (⟨γ t, w i t⟩ : TangentBundle I M)).2) t₀ := by
      have hsc : ContinuousAt (fun t ↦
          sectionCoord ℝ (F := E) (V := fun x : M => TangentSpace I x) γ (w i) (γ t₀) t) t₀ :=
        continuousAt_sectionCoord ℝ γ (w i) ((hw i hi).continuousAt)
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t₀))
      have hEq : (fun t ↦
          sectionCoord ℝ (F := E) (V := fun x : M => TangentSpace I x) γ (w i) (γ t₀) t) =ᶠ[𝓝 t₀]
          fun t ↦ (T (⟨γ t, w i t⟩ : TangentBundle I M)).2 := by
        filter_upwards [hU] with t ht
        rw [sectionCoord_apply, T.continuousLinearMapAt_apply_of_mem (R := ℝ) ht]
      exact (continuousAt_congr hEq).mp hsc
    exact hcoord_i.const_smul (c i)
  exact (continuousAt_congr hcoord).mpr hR

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A continuous family of orthonormal bases along a curve, read as a family of orthonormal frames,
is continuous in the orthonormal frame bundle. -/
private theorem continuous_frameBundle (hγcont : Continuous γ)
    (e : ∀ t, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)))
    (he : ∀ i, Continuous fun t ↦ (⟨γ t, e t i⟩ : TangentBundle I M)) :
    Continuous fun t ↦
      (⟨γ t, (e 0).equiv (e t) (Equiv.refl (Fin (Module.finrank ℝ E)))⟩ :
        OrthonormalFrameBundle ℝ E (fun x : M => TangentSpace I x) (TangentSpace I (γ 0))) := by
  refine OrthonormalFrameBundle.continuous_iff.2 fun v => ?_
  have hfun : (fun t ↦
        (⟨γ t, ((e 0).equiv (e t) (Equiv.refl (Fin (Module.finrank ℝ E)))) v⟩ :
          TangentBundle I M)) =
      fun t ↦ (⟨γ t, ∑ i, (e 0).repr v i • e t i⟩ : TangentBundle I M) := by
    funext t
    congr 1
    exact OrthonormalBasis.equiv_apply (b := e 0) (b' := e t) (e := Equiv.refl _) v
  rw [hfun]
  exact continuous_iff_continuousAt.2 fun t₀ ↦
    continuousAt_totalSpace_linearCombination hγcont Finset.univ (fun i => (e 0).repr v i)
      (fun i _ => he i) t₀

/-- The orientation of a frame `p` in the orientation cover, when the frame is the one associated
with an orthonormal basis at its base point: the frame transports the initial orientation to the
orientation of the basis at that point. -/
private theorem orientation_toOrientationCover_frame (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    _root_.Orientation.map (Fin (Module.finrank ℝ E))
      (((frameAt hγ 0).equiv (frameAt hγ t)
        (Equiv.refl (Fin (Module.finrank ℝ E)))).toLinearEquiv)
      ((frameAt hγ 0).toBasis.orientation) = (frameAt hγ t).toBasis.orientation := by
  have hmap : (frameAt hγ 0).toBasis.map
      (((frameAt hγ 0).equiv (frameAt hγ t)
        (Equiv.refl (Fin (Module.finrank ℝ E)))).toLinearEquiv) =
      (frameAt hγ t).toBasis := by
    ext i
    simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
    exact OrthonormalBasis.equiv_apply_basis (b := frameAt hγ 0) (b' := frameAt hγ t)
      (e := Equiv.refl (Fin (Module.finrank ℝ E))) i
  rw [← hmap, ← Module.Basis.orientation_map]

/-- The loop `t ↦ γ t` of a `1`-periodic all-time geodesic, as a path from `γ 0` to itself. -/
noncomputable def loopPath (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    Path (γ 0) (γ 0) where
  toFun := fun t => γ t
  continuous_toFun := hγ.contMDiff_infty.continuous.comp continuous_subtypeVal
  source' := rfl
  target' := hper

omit [I.Boundaryless] [T2Space M] in
/-- The loop path evaluates to the geodesic at each time. -/
@[simp]
theorem loopPath_apply (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) (t : unitInterval) :
    loopPath hγ hper t = γ t := by
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Recasting the base point of an orientation in the fibre of the orientation cover. -/
private theorem fiberEquiv_mk_cast {m : ℕ} {b b' : M} (h : b' = b)
    (o : _root_.Orientation ℝ (TangentSpace I b') (Fin m)) :
    TauCeti.VectorBundleOrientationCover.fiberEquiv E (fun x : M => TangentSpace I x) (Fin m) b
        ⟨⟨b', o⟩, h⟩ =
      (h ▸ o : _root_.Orientation ℝ (TangentSpace I b) (Fin m)) := by
  cases h
  exact TauCeti.VectorBundleOrientationCover.fiberEquiv_mk o

/-- The initial orientation of the holonomy frame: the orientation of the standard frame at time
`0`. -/
private noncomputable def initialOrientation (hγ : IsGeodesicCurve I γ) :
    _root_.Orientation ℝ (TangentSpace I (γ 0)) (Fin (Module.finrank ℝ E)) :=
  (frameAt hγ 0).toBasis.orientation

/-- The loop of orthonormal frames `t ↦ (γ t, frameAt hγ 0 → frameAt hγ t)`. -/
private noncomputable def frameLoop (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    OrthonormalFrameBundle ℝ E (fun x : M => TangentSpace I x) (TangentSpace I (γ 0)) :=
  ⟨γ t, (frameAt hγ 0).equiv (frameAt hγ t)
    (Equiv.refl (Fin (Module.finrank ℝ E)))⟩

/-- The loop of frames `frameLoop` is continuous. -/
private theorem continuous_frameLoop (hγ : IsGeodesicCurve I γ) : Continuous (frameLoop hγ) := by
  have h : Continuous (fun t : ℝ => frameLoop hγ t) := by
    simpa only [frameLoop] using
      continuous_frameBundle (hγ.contMDiff_infty.continuous) (frameAt hγ) (frameAt_cont hγ)
  exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The cardinality of `Fin (finrank ℝ E)` is the rank of a tangent space. -/
private theorem card_fin_finrank_tangentSpace (x : M) :
    Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I x) := by
  rw [Fintype.card_fin, TauCeti.finrank_tangentSpace]

/-- The continuous lift of `loopPath hγ hper` to the orientation cover, determined by the loop of
frames `frameLoop hγ` and the initial orientation. -/
private noncomputable def loopOrientationLift (hγ : IsGeodesicCurve I γ) :
    C(unitInterval, TauCeti.Manifold.OrientationCover I M) :=
  ⟨fun t ↦ OrthonormalFrameBundle.toOrientationCover (initialOrientation hγ)
      (frameLoop hγ (t : ℝ)), by
    have hsub : Continuous fun t : unitInterval => (t : ℝ) := continuous_subtypeVal
    have h := (OrthonormalFrameBundle.continuous_toOrientationCover (F := E)
        (E := fun x : M => TangentSpace I x) (V := TangentSpace I (γ 0))
        (card_fin_finrank_tangentSpace (I := I) (γ 0)) (initialOrientation hγ)).comp
        ((continuous_frameLoop hγ).comp hsub)
    simpa only [Function.comp_def] using h⟩

/-- The lift `loopOrientationLift` evaluates to the orientation cover point determined by the frame
loop. -/
private theorem loopOrientationLift_apply (hγ : IsGeodesicCurve I γ) (t : unitInterval) :
    loopOrientationLift hγ t = OrthonormalFrameBundle.toOrientationCover (initialOrientation hγ)
      (frameLoop hγ (t : ℝ)) :=
  rfl

/-- At time `0`, the lift `loopOrientationLift` is the initial orientation. -/
private theorem loopOrientationLift_zero_eq (hγ : IsGeodesicCurve I γ) :
    loopOrientationLift hγ 0 = (⟨γ 0, initialOrientation hγ⟩ :
      TauCeti.Manifold.OrientationCover I M) := by
  rw [loopOrientationLift_apply]
  change OrthonormalFrameBundle.toOrientationCover (initialOrientation hγ) (frameLoop hγ 0) =
    (⟨γ 0, initialOrientation hγ⟩ : TauCeti.Manifold.OrientationCover I M)
  unfold initialOrientation frameLoop
  rw [OrthonormalFrameBundle.toOrientationCover_eq_mk]
  exact TauCeti.VectorBundleOrientationCover.mk_eq_mk_iff.2
    (orientation_toOrientationCover_frame hγ 0)

/-- At time `1`, the lift `loopOrientationLift` is the orientation of the endpoint frame. -/
private theorem loopOrientationLift_one_eq (hγ : IsGeodesicCurve I γ) :
    loopOrientationLift hγ 1 = (⟨γ 1, (frameAt hγ 1).toBasis.orientation⟩ :
      TauCeti.Manifold.OrientationCover I M) := by
  rw [loopOrientationLift_apply]
  change OrthonormalFrameBundle.toOrientationCover (initialOrientation hγ) (frameLoop hγ 1) =
    (⟨γ 1, (frameAt hγ 1).toBasis.orientation⟩ : TauCeti.Manifold.OrientationCover I M)
  unfold initialOrientation frameLoop
  rw [OrthonormalFrameBundle.toOrientationCover_eq_mk]
  exact TauCeti.VectorBundleOrientationCover.mk_eq_mk_iff.2
    (orientation_toOrientationCover_frame hγ 1)

/-- The fibre orientation at the start of `loopOrientationLift` is the initial orientation. -/
private theorem fiberEquiv_loopOrientationLift_zero (hγ : IsGeodesicCurve I γ)
    (h0 : (loopOrientationLift hγ 0).proj = γ 0) :
    TauCeti.VectorBundleOrientationCover.fiberEquiv E (fun x : M => TangentSpace I x)
        (Fin (Module.finrank ℝ E)) (γ 0) ⟨loopOrientationLift hγ 0, h0⟩ =
      initialOrientation hγ := by
  rw [show (⟨loopOrientationLift hγ 0, h0⟩ :
      (TauCeti.VectorBundleOrientationCover.proj ⁻¹' {γ 0} : Set _)) =
      ⟨⟨γ 0, initialOrientation hγ⟩, rfl⟩ from
    Subtype.ext (loopOrientationLift_zero_eq hγ)]
  exact TauCeti.VectorBundleOrientationCover.fiberEquiv_mk _

/-- The fibre orientation at the end of `loopOrientationLift` is the endpoint frame orientation. -/
private theorem fiberEquiv_loopOrientationLift_one (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (h1 : (loopOrientationLift hγ 1).proj = γ 0) :
    TauCeti.VectorBundleOrientationCover.fiberEquiv E (fun x : M => TangentSpace I x)
        (Fin (Module.finrank ℝ E)) (γ 0) ⟨loopOrientationLift hγ 1, h1⟩ =
      (hper ▸ (frameAt hγ 1).toBasis.orientation :
        _root_.Orientation ℝ (TangentSpace I (γ 0)) (Fin (Module.finrank ℝ E))) := by
  rw [show (⟨loopOrientationLift hγ 1, h1⟩ :
      (TauCeti.VectorBundleOrientationCover.proj ⁻¹' {γ 0} : Set _)) =
      ⟨⟨γ 1, (frameAt hγ 1).toBasis.orientation⟩, hper⟩ from
    Subtype.ext (loopOrientationLift_one_eq hγ)]
  exact fiberEquiv_mk_cast hper _

/-- The orientation transported along the geodesic loop is the orientation of the endpoint frame. -/
private theorem orientationTransport_loopPath_eq (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    TauCeti.VectorBundleOrientationCover.orientationTransport
        (fun x : M => TangentSpace I x) (F := E)
        (card_fin_finrank_tangentSpace (I := I) (γ 0)) (loopPath hγ hper)
        (initialOrientation hγ) =
      (hper ▸ frameAt hγ 1).toBasis.orientation := by
  have h0 : (loopOrientationLift hγ 0).proj = γ 0 := by
    rw [loopOrientationLift_zero_eq hγ]
  have h1 : (loopOrientationLift hγ 1).proj = γ 0 := by
    rw [loopOrientationLift_one_eq hγ]
    exact hper
  have hlift : (TauCeti.VectorBundleOrientationCover.proj ∘ loopOrientationLift hγ) =
      (loopPath hγ hper : unitInterval → M) := by
    funext t
    simp only [Function.comp_apply, loopOrientationLift_apply, frameLoop,
      OrthonormalFrameBundle.proj_toOrientationCover, loopPath_apply]
  have htransport := TauCeti.VectorBundleOrientationCover.orientationTransport_eq_of_lift
    (F := E) (E := fun x : M => TangentSpace I x) (ι := Fin (Module.finrank ℝ E))
    (card_fin_finrank_tangentSpace (I := I) (γ 0)) (loopPath hγ hper)
    (loopOrientationLift hγ) hlift h0 h1
  have hleft := fiberEquiv_loopOrientationLift_zero hγ h0
  have hright := fiberEquiv_loopOrientationLift_one hγ hper h1
  have htransition : TauCeti.VectorBundleOrientationCover.orientationTransport
      (fun x : M => TangentSpace I x) (F := E)
      (card_fin_finrank_tangentSpace (I := I) (γ 0)) (loopPath hγ hper)
      (initialOrientation hγ) =
      (hper ▸ (frameAt hγ 1).toBasis.orientation :
        _root_.Orientation ℝ (TangentSpace I (γ 0)) (Fin (Module.finrank ℝ E))) := by
    rw [← hleft, ← hright]
    exact htransport
  have hcast_o1 : (hper ▸ (frameAt hγ 1).toBasis.orientation :
        _root_.Orientation ℝ (TangentSpace I (γ 0)) (Fin (Module.finrank ℝ E))) =
      (hper ▸ frameAt hγ 1).toBasis.orientation := by
    rw [cast_basis_orientation hper (frameAt hγ 1).toBasis,
      cast_orthonormalBasis_toBasis]
  exact htransition.trans hcast_o1

/-- The holonomy determinant is positive exactly when the endpoint frame has the initial
orientation. -/
private theorem holonomy_det_pos_iff_endpoint_orientation (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) ↔
      (hper ▸ frameAt hγ 1).toBasis.orientation = initialOrientation hγ := by
  have hmapH : (frameAt hγ 0).toBasis.map (holonomy hγ hper).toLinearEquiv =
      (hper ▸ frameAt hγ 1).toBasis := by
    ext i
    simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [holonomy_apply_basis]
    exact (cast_orthonormalBasis_apply hper (frameAt hγ 1) i).symm
  have h := Module.Basis.orientation_comp_linearEquiv_eq_iff_det_pos
    (frameAt hγ 0).toBasis (holonomy hγ hper).toLinearEquiv
  rw [hmapH] at h
  exact h.symm

/-- The tangent orientation character of the loop is trivial exactly when the holonomy determinant
is positive. -/
private theorem orientationCharacter_eq_one_iff_holonomy_det_pos (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = 1 ↔
      0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
  have h := TauCeti.VectorBundleOrientationCover.orientationCharacter_fromPath_eq_one_iff
    (F := E) (E := fun x : M => TangentSpace I x) (ι := Fin (Module.finrank ℝ E))
    (card_fin_finrank_tangentSpace (I := I) (γ 0)) (loopPath hγ hper)
    (initialOrientation hγ)
  rw [orientationTransport_loopPath_eq hγ hper] at h
  exact h.trans (holonomy_det_pos_iff_endpoint_orientation hγ hper).symm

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
  have hchar := orientationCharacter_eq_one_iff_holonomy_det_pos hγ hper
  rcases Int.units_eq_one_or (TauCeti.VectorBundleOrientationCover.orientationCharacter E
      (fun x : M => TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hper)))) with h | h
  · rw [ite_eq_left (hchar.mp h), h]
  · have hnot : ¬ 0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
      intro hpos
      have hc := hchar.mpr hpos
      rw [h] at hc
      have : (-1 : ℤˣ) ≠ 1 := by
        intro hEq
        have hv := congrArg Units.val hEq
        norm_num at hv
      exact absurd hc this
    rw [ite_eq_right hnot, h]

/-- The holonomy preserves orientation exactly when the loop has trivial orientation character. -/
theorem holonomy_det_pos_iff_orientationCharacter_eq_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) ↔
      TauCeti.VectorBundleOrientationCover.orientationCharacter E (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = 1 := by
  have h := holonomy_sign_eq_orientationCharacter hγ hper
  have hne : (-1 : ℤˣ) ≠ 1 := by
    intro hEq
    have hv := congrArg Units.val hEq
    norm_num at hv
  constructor
  · intro hpos
    rw [ite_eq_left hpos] at h
    exact h.symm
  · intro hchar
    by_contra hnot
    rw [ite_eq_right hnot] at h
    exact hne (h.trans hchar)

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
  have hne : (1 : ℤˣ) ≠ -1 := by
    intro hEq
    have hv := congrArg Units.val hEq
    norm_num at hv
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

/-- Variant of `holonomy_det_pos` with orientability as an explicit hypothesis. -/
theorem holonomy_det_pos_of_orientable (hO : TauCeti.Orientable I M)
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    0 < LinearMap.det
      ((holonomy hγ hper).toLinearEquiv :
        TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) := by
  have := hO
  exact holonomy_det_pos hγ hper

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


/-! ### The sign of the holonomy determinant is the orientation character -/

section HolonomyBridge

open TauCeti.Manifold.OrientationCover


/-- **The sign of the holonomy determinant is the tangent orientation character.** For a
`1`-periodic all-time geodesic `γ`, the sign of the determinant of its holonomy isometry
`T_{γ 0} → T_{γ 0}` equals the orientation character of the loop `t ↦ γ t`. -/
theorem holonomy_sign_eq_tangentOrientationCharacter (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    (if 0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0))
      then (1 : ℤˣ) else -1) =
      tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) := by
  simpa only [tangentOrientationCharacter_apply] using
    holonomy_sign_eq_orientationCharacter (I := I) (γ := γ) hγ hper

/-- The holonomy of a `1`-periodic all-time geodesic preserves orientation exactly when the
tangent orientation character of its loop is trivial. -/
theorem holonomy_det_pos_iff_tangentOrientationCharacter_eq_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    0 < LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) ↔
      tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = 1 := by
  simpa only [tangentOrientationCharacter_apply] using
    holonomy_det_pos_iff_orientationCharacter_eq_one (I := I) (γ := γ) hγ hper

/-- **An orientation-reversing geodesic loop has negative holonomy determinant.** -/
theorem holonomy_det_neg_of_tangentOrientationCharacter_eq_neg_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0)
    (hchar : tangentOrientationCharacter I (γ 0)
      (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0 :=
  holonomy_det_neg_of_orientationCharacter_eq_neg_one (I := I) (γ := γ) hγ hper
    (by simpa only [tangentOrientationCharacter_apply] using hchar)

/-- The holonomy determinant is negative exactly for loops of orientation character `-1`. -/
theorem holonomy_det_neg_iff_tangentOrientationCharacter_eq_neg_one (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0 ↔
      tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1 := by
  simpa only [tangentOrientationCharacter_apply] using
    holonomy_det_neg_iff_orientationCharacter_eq_neg_one (I := I) (γ := γ) hγ hper

end HolonomyBridge

end TauCeti.Manifold
