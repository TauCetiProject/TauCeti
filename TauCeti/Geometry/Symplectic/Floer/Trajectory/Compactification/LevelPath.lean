/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.CylinderAction.MoorePath
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactification
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.PathClass
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Contractible
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Equicontinuity
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Closure.ToNNReal
import TauCeti.Topology.Instances.AddCircle.Coe.Convergence
import TauCeti.Topology.Path.Extend.Homotopic
import TauCeti.Topology.PathSpace.Moore.Equicontinuous

/-!
# The Moore path of a broken Floer trajectory

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian whose
contractible one-periodic orbits are nondegenerate, and `J` a one-periodic family of `ω`-tame
almost complex structures. A Floer trajectory from `x₀` to `x₁`, parametrized by the action of its
loops, is a Moore path in the free loop space `C(AddCircle 1, M)` of length `A_H(x₀) - A_H(x₁)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath`). This file extends this to the points of
the compactified moduli space, the broken trajectories, and proves that the resulting evaluation

  `floerBrokenTrajectorySpace ω H J c x₀ x₁ → MoorePath C(AddCircle 1, M)`

is continuous (`TauCeti.SmoothTwoForm.floerLevelPath`) and takes the composition maps to
concatenations of Moore paths
(`TauCeti.SmoothTwoForm.floerLevelPath_floerBrokenTrajectorySpaceOrbitComp`). These are the
evaluation maps from which the twisting cocycle of Barraud and Cornea is built. No transversality is
assumed.

A broken trajectory is recorded by its loops on the levels `c i` of the action. When the levels are
dense between the actions of `x₁` and `x₀`, a Moore path of length `A_H(x₀) - A_H(x₁)` is determined
by its points at the times `A_H(x₀) - c i`, so the path of a broken trajectory is characterized by
its record (`TauCeti.SmoothTwoForm.eq_floerLevelPath`). It exists by induction on the number of
components.

**Continuity.** The topology of the compactified moduli space sees the loops on each level
separately, and gives the convergence of the paths at a dense set of times. Convergence of the paths
follows because they are uniformly equicontinuous
(`TauCeti.SmoothTwoForm.uniformEquicontinuous_floerLevelPath`): for single trajectories this is
`TauCeti.SmoothTwoForm.exists_pos_forall_liftCurry_mem_of_abs_contractibleLoopAction_sub_lt`, and it
passes to concatenations. So the argument does not follow a sequence of trajectories through its
breaking, and it does not need the set of levels to be countable.

## Main definitions

In the namespace `TauCeti.SmoothTwoForm`:

* `floerLevelPath`: the evaluation of the compactified moduli space into Moore paths in the free
  loop space.
* `Tames.autonomousLevelPath`: this evaluation for an autonomous Hamiltonian and a fixed almost
  complex structure.

## Main results

* `length_floerLevelPath`, `source_floerLevelPath`, `target_floerLevelPath`,
  `floerLevelPath_apply_level`: its length, its ends and its points on the levels.
* `eq_floerLevelPath`: it is characterized by its length and its points on the levels.
* `floerLevelPath_apply_sub`, `floerLevelPath_eq_floerMoorePath`: on an unbroken trajectory it runs
  through its loops, and it is the Moore path of the Floer cylinder.
* `uniformEquicontinuous_floerLevelPath`: the paths of all broken trajectories from `x₀` to `x₁` are
  uniformly equicontinuous.
* `floerLevelPath_floerBrokenTrajectorySpaceOrbitComp`: the path of a composite is the concatenation
  of the paths.
* `homotopic_toPath_floerLevelPath`: the level path of an unbroken trajectory is homotopic to the
  path `s ↦ u(s, ·)` of its loops.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.3.
-/

public section

open Filter Function Set Topology TopologicalSpace Uniformity
open scoped Manifold NNReal

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ q : ℝ → M}
  {ι : Type*} {c : ι → ℝ}

/-! ### Uniqueness -/

/-- `p` is a Moore path in the free loop space from `x₀` to `x₁`, of length the drop of the action,
which passes at the time `A_H(x₀) - c i` through the loop of the record `w` on the level `c i`. -/
private structure IsLevelPath (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) (c : ι → ℝ) (x₀ x₁ : ℝ → M)
    (w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)) (p : MoorePath C(AddCircle (1 : ℝ), M)) : Prop where
  length_eq : p.length =
    (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁).toNNReal
  source_eq : ∀ t : ℝ, p.source t = x₀ t
  target_eq : ∀ t : ℝ, p.target t = x₁ t
  apply_eq : ∀ (i : floerLevels ω H c x₀ x₁) (t : ℝ),
    p (contractibleLoopAction ω.val H x₀ - c i).toNNReal t = w i (0, t)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- A Moore path is determined by its length and its points at the times of dense levels. -/
private theorem moorePath_ext_of_dense
    (hlt : contractibleLoopAction ω.val H x₁ < contractibleLoopAction ω.val H x₀)
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) {p p' : MoorePath C(AddCircle (1 : ℝ), M)}
    (hp : p.length = (contractibleLoopAction ω.val H x₀ -
      contractibleLoopAction ω.val H x₁).toNNReal) (hp' : p'.length = p.length)
    (h : ∀ (i : floerLevels ω H c x₀ x₁) (t : ℝ),
      p (contractibleLoopAction ω.val H x₀ - c i).toNNReal t =
        p' (contractibleLoopAction ω.val H x₀ - c i).toNNReal t) : p = p' := by
  have hcl : IsClosed {t | p t = p' t} := isClosed_eq p.continuous p'.continuous
  refine MoorePath.ext hp'.symm fun t ↦ ?_
  rw [← p.apply_min_length t, ← p'.apply_min_length t, hp']
  refine closure_minimal (range_subset_iff.2 fun i ↦ ?_) hcl
    (Icc_subset_closure_range_toNNReal_sub hlt hdense ⟨zero_le, hp ▸ min_le_right _ _⟩)
  exact AddCircle.continuousMap_ext_coe (h i)

/-! ### Existence -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The Moore path of a trajectory is the level path of its record. -/
private theorem isLevelPath_of_forall_apply_sub {u : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x₀ x₁ u) {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : ∀ i, contractibleLoopAction ω.val H (fun t ↦ w i (0, t)) = c i ∧
      ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w i) {p : MoorePath C(AddCircle (1 : ℝ), M)}
    (hlen : p.length =
      (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁).toNNReal)
    (h₀ : ∀ t : ℝ, p.source t = x₀ t) (h₁ : ∀ t : ℝ, p.target t = x₁ t)
    (hp : ∀ s, p (contractibleLoopAction ω.val H x₀ -
          contractibleLoopAction ω.val H fun t ↦ u (s, t)).toNNReal =
        AddCircle.liftCurry u u.continuous hu.apply_add_one s) :
    IsLevelPath ω H c x₀ x₁ w p := by
  refine ⟨hlen, h₀, h₁, fun i t ↦ ?_⟩
  obtain ⟨ha, s, hs⟩ := hw i
  have hwi (t : ℝ) : w i (0, t) = u (s, t) := by simp [← hs]
  simp only [hwi] at ha ⊢
  rw [← ha, hp, AddCircle.liftCurry_apply_coe]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Level paths can be put end to end**, along the concatenation of the records. -/
private theorem IsLevelPath.trans (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))
    {w₁ : floerLevels ω H c x₀ q → C(ℝ × ℝ, M)} {w₂ : floerLevels ω H c q x₁ → C(ℝ × ℝ, M)}
    {p₁ p₂ : MoorePath C(AddCircle (1 : ℝ), M)} (h₁ : IsLevelPath ω H c x₀ q w₁ p₁)
    (h₂ : IsLevelPath ω H c q x₁ w₂ p₂) (h₁₂ : p₁.target = p₂.source) :
    IsLevelPath ω H c x₀ x₁ (concatLevelRecords c hq w₁ w₂) (p₁.trans p₂ h₁₂) where
  length_eq := by
    rw [MoorePath.length_trans, h₁.length_eq, h₂.length_eq,
      ← Real.toNNReal_add (sub_pos.2 h.2).le (sub_pos.2 h.1).le, sub_add_sub_cancel]
  source_eq t := by rw [MoorePath.source_trans, h₁.source_eq]
  target_eq t := by rw [MoorePath.target_trans, h₂.target_eq]
  apply_eq i t := by
    rcases lt_or_gt_of_ne (hq i) with hi | hi
    · rw [concatLevelRecords_of_gt _ _ _ hi, ← h₂.apply_eq ⟨i, i.property.1, hi⟩,
        ← sub_add_sub_cancel _ (contractibleLoopAction ω.val H q),
        Real.toNNReal_add (sub_pos.2 h.2).le (sub_pos.2 hi).le, ← h₁.length_eq,
        MoorePath.trans_apply_length_add]
    · rw [concatLevelRecords_of_lt _ _ _ hi, ← h₁.apply_eq ⟨i, hi, i.property.2⟩,
        MoorePath.trans_apply_of_le]
      rw [h₁.length_eq]
      exact Real.toNNReal_le_toNNReal (sub_le_sub_left hi.le _)

variable (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)

include hω hωe hH hHper hJ hJper hJt hJ₀

/-- The Moore path of a Floer trajectory, parametrized by the action. -/
private theorem exists_moorePath_of_isFloerTrajectory (hne : x₀ ≠ x₁) {u : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x₀ x₁ u) :
    ∃ p : MoorePath C(AddCircle (1 : ℝ), M),
      p.length = (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁).toNNReal ∧
      (∀ t : ℝ, p.source t = x₀ t) ∧ (∀ t : ℝ, p.target t = x₁ t) ∧
      ∀ s, p (contractibleLoopAction ω.val H x₀ -
          contractibleLoopAction ω.val H fun t ↦ u (s, t)).toNNReal =
        AddCircle.liftCurry u u.continuous hu.apply_add_one s := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  let y₀ := orbitCircleLoop
    ⟨x₀, hu.left_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt⟩
  let y₁ := orbitCircleLoop
    ⟨x₁, hu.right_mem_contractiblePeriodicSolutions hω hH hHper hJ hJper hJt⟩
  have hlim {l : Filter ℝ} {y : C(AddCircle (1 : ℝ), M)}
      (h : ∀ t : ℝ, Tendsto u (l ×ˢ 𝓝 t) (𝓝 (y t))) :
      Tendsto (AddCircle.liftCurry u u.continuous hu.apply_add_one) l (𝓝 y) :=
    AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ by simpa using h t
  exact ⟨hω.floerMoorePath (x₀ := y₀) (x₁ := y₁) hωe (hH.of_le (by norm_num)) hJt
      (fun α ↦ (hcyl α).1) (fun α ↦ (hcyl α).2) ((hu.contMDiff hω hH hJ).of_le (by simp))
      hu.apply_add_one hu.isComplexLinearMap hu.exists_isCap (hu.exists_apply_ne hne)
      (hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt hJ₀)
      (hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper hJt hJ₀)
      (hlim fun t ↦ by simpa [y₀] using hu.tendsto_atBot t)
      (hlim fun t ↦ by simpa [y₁] using hu.tendsto_atTop t),
    by simp, fun t ↦ by simp [y₀], fun t ↦ by simp [y₁], fun s ↦ by simp⟩

section Levels

variable (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    ∀ i, c i ≠ contractibleLoopAction ω.val H x)
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))

include hc hnd

/-- Every record of a broken trajectory has a level path. -/
private theorem exists_isLevelPath {w : floerLevels ω H c x₀ x₁ → C(ℝ × ℝ, M)}
    (hw : w ∈ floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    ∃ p, IsLevelPath ω H c x₀ x₁ w p := by
  refine hω.contractiblePeriodicSolutions_induction (hH.of_le (by norm_num)) hnd
    (contractibleLoopAction ω.val H)
    (P := fun x ↦ ∀ w ∈ floerBrokenTrajectorySpace ω H J c x x₁, ∃ p, IsLevelPath ω H c x x₁ w p)
    (fun x _ ih w hw ↦ ?_) x₀
    (left_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace hω hH hHper hJ hJper
      hJt hw) w hw
  have hun {y : ℝ → M} {w : floerLevels ω H c x y → C(ℝ × ℝ, M)}
      (hw : w ∈ floerTrajectoryRecords ω H J c x y) : ∃ p, IsLevelPath ω H c x y w p := by
    obtain ⟨hne, u, hu, hwu⟩ := mem_floerTrajectoryRecords.1 hw
    obtain ⟨p, hlen, h₀, h₁, hp⟩ := exists_moorePath_of_isFloerTrajectory hω hωe hH hHper hJ hJper
      hJt hJ₀ hne (mem_floerTrajectorySpace.1 hu)
    exact ⟨p, isLevelPath_of_forall_apply_sub (mem_floerTrajectorySpace.1 hu) hwu hlen h₀ h₁ hp⟩
  rcases mem_floerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem hω hωe hH hHper hJ hJper hJt
    hJ₀ hc hw with hw | ⟨q, hq, h, hw₁, hw₂⟩
  · exact hun hw
  · obtain ⟨p₁, hp₁⟩ := hun hw₁
    obtain ⟨p₂, hp₂⟩ := ih q hq h.2 _ hw₂
    have := hp₁.trans (hc q hq) h hp₂ (AddCircle.continuousMap_ext_coe fun t ↦
      (hp₁.target_eq t).trans (hp₂.source_eq t).symm)
    rw [concatLevelRecords_levelSplitHomeomorph] at this
    exact ⟨_, this⟩

/-- The level path of a point of the compactified moduli space. -/
private noncomputable def levelPathAux (w : floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    MoorePath C(AddCircle (1 : ℝ), M) :=
  (exists_isLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.property).choose

private theorem isLevelPath_levelPathAux (w : floerBrokenTrajectorySpace ω H J c x₀ x₁) :
    IsLevelPath ω H c x₀ x₁ w.val (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w) :=
  (exists_isLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.property).choose_spec

private theorem eq_levelPathAux
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) (w : floerBrokenTrajectorySpace ω H J c x₀ x₁)
    {p : MoorePath C(AddCircle (1 : ℝ), M)}
    (hlen : p.length =
      (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁).toNNReal)
    (hp : ∀ (i : floerLevels ω H c x₀ x₁) (t : ℝ),
      p (contractibleLoopAction ω.val H x₀ - c i).toNNReal t = w.val i (0, t)) :
    p = levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w :=
  have hw := isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w
  moorePath_ext_of_dense (contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace hω hωe hH
    hHper hJ hJper hJt hJ₀ w.property) hdense hlen (hw.length_eq.trans hlen.symm) fun i t ↦
      (hp i t).trans (hw.apply_eq i t).symm

/-- Consecutive level paths can be concatenated. -/
private theorem target_levelPathAux_eq_source (w₁ : floerBrokenTrajectorySpace ω H J c x₀ q)
    (w₂ : floerBrokenTrajectorySpace ω H J c q x₁) :
    (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₁).target =
      (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₂).source :=
  AddCircle.continuousMap_ext_coe fun t ↦
    ((isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₁).target_eq t).trans
      ((isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₂).source_eq t).symm

/-- The level path of a concatenation is the concatenation of the level paths. -/
private theorem levelPathAux_eq_trans
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) (hq : ∀ i, c i ≠ contractibleLoopAction ω.val H q)
    (h : contractibleLoopAction ω.val H q ∈
      Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀))
    (w₁ : floerBrokenTrajectorySpace ω H J c x₀ q) (w₂ : floerBrokenTrajectorySpace ω H J c q x₁)
    (w : floerBrokenTrajectorySpace ω H J c x₀ x₁)
    (hw : w.val = concatLevelRecords c hq w₁.val w₂.val) :
    levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w =
      (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₁).trans
        (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₂)
        (target_levelPathAux_eq_source hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₁ w₂) :=
  have ht := (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₁).trans hq h
    (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₂)
    (target_levelPathAux_eq_source hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w₁ w₂)
  (eq_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w ht.length_eq
    (hw ▸ ht.apply_eq)).symm

/-- On the record of an unbroken trajectory, the level path runs through its loops. -/
private theorem levelPathAux_apply_sub
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) (w : floerBrokenTrajectorySpace ω H J c x₀ x₁) {u : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hw : ∀ i, ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w.val i) (s : ℝ) :
    levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w (contractibleLoopAction ω.val H x₀ -
        contractibleLoopAction ω.val H fun t ↦ u (s, t)).toNNReal =
      AddCircle.liftCurry u u.continuous hu.apply_add_one s := by
  obtain ⟨p, hlen, h₀, h₁, hp⟩ := exists_moorePath_of_isFloerTrajectory hω hωe hH hHper hJ hJper hJt
    hJ₀ (mem_floerBrokenTrajectorySpace.1 w.property).1 hu
  obtain ⟨_, _, _, _, _, _, _, hrec⟩ := mem_floerBrokenTrajectorySpace.1 w.property
  rw [← eq_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hlen
    (isLevelPath_of_forall_apply_sub hu (fun i ↦ ⟨(hrec i).1, hw i⟩) hlen h₀ h₁ hp).apply_eq, hp]

/-! ### Equicontinuity and continuity -/

/-- The level paths of unbroken trajectories are uniformly equicontinuous. -/
private theorem uniformEquicontinuous_levelPathAux_of_unbroken {F : Type*} [UniformSpace F]
    (e : C(C(AddCircle (1 : ℝ), M), F))
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) :
    UniformEquicontinuous fun w : {w : floerBrokenTrajectorySpace ω H J c x₀ x₁ //
        w.val ∈ floerTrajectoryRecords ω H J c x₀ x₁} ↦
      ⇑((levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.val).map e) := by
  refine MoorePath.uniformEquicontinuous_of_forall_Ioo fun U hU ↦ ?_
  rcases eq_or_ne x₀ x₁ with hne | hne
  · exact ⟨1, one_pos, fun w ↦ ((mem_floerBrokenTrajectorySpace.1 w.val.property).1 hne).elim⟩
  obtain ⟨δ, hδ, hδU⟩ :=
    exists_pos_forall_liftCurry_mem_of_abs_contractibleLoopAction_sub_lt hω hωe hH hHper hJ hJper
      hJt hJ₀ hnd hne e hU
  refine ⟨δ, hδ, fun ⟨w, hw⟩ s hs t ht hst ↦ ?_⟩
  obtain ⟨-, u, hu, hwu⟩ := mem_floerTrajectoryRecords.1 hw
  have hu' := mem_floerTrajectorySpace.1 hu
  have hrange := hu'.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hne
  rw [MoorePath.length_map, (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
    w).length_eq] at hs ht
  -- Every interior time is the time of a loop of the trajectory.
  have key {r : ℝ≥0} (hr : r ∈ Ioo 0 (contractibleLoopAction ω.val H x₀ -
      contractibleLoopAction ω.val H x₁).toNNReal) :
      ∃ σ, contractibleLoopAction ω.val H x₀ -
        contractibleLoopAction ω.val H (fun t ↦ u (σ, t)) = r := by
    have h₁ := Real.lt_toNNReal_iff_coe_lt.1 hr.2
    have h₂ : (0 : ℝ) < r := NNReal.coe_pos.2 hr.1
    obtain ⟨σ, hσ⟩ := hrange.symm.subset (show contractibleLoopAction ω.val H x₀ - (r : ℝ) ∈ _ from
      ⟨by linarith, by linarith⟩)
    exact ⟨σ, by simp only at hσ; rw [hσ, sub_sub_cancel]⟩
  obtain ⟨σ, hσ⟩ := key hs
  obtain ⟨τ, hτ⟩ := key ht
  have happ := levelPathAux_apply_sub hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hu' fun i ↦
    (hwu i).2
  rw [MoorePath.map_apply, MoorePath.map_apply, ← Real.toNNReal_coe (r := s),
    ← Real.toNNReal_coe (r := t), ← hσ, ← hτ, happ, happ]
  refine hδU u hu' σ τ ?_
  rw [NNReal.dist_eq, ← hσ, ← hτ, sub_sub_sub_cancel_left, abs_sub_comm] at hst
  exact hst

/-- The level paths of all broken trajectories from `x₀` to `x₁` are uniformly equicontinuous. -/
private theorem uniformEquicontinuous_levelPathAux {F : Type*} [UniformSpace F]
    (e : C(C(AddCircle (1 : ℝ), M), F))
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) :
    UniformEquicontinuous fun w : floerBrokenTrajectorySpace ω H J c x₀ x₁ ↦
      ⇑((levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w).map e) := by
  rcases isEmpty_or_nonempty (floerBrokenTrajectorySpace ω H J c x₀ x₁) with hE | ⟨⟨w₀, hw₀⟩⟩
  · exact fun _ _ ↦ .of_forall fun _ w ↦ hE.elim w
  revert hdense
  refine hω.contractiblePeriodicSolutions_induction (hH.of_le (by norm_num)) hnd
    (contractibleLoopAction ω.val H)
    (P := fun x ↦
    Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x) ⊆ closure (range c) →
      UniformEquicontinuous fun w : floerBrokenTrajectorySpace ω H J c x x₁ ↦
        ⇑((levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w).map e))
    (fun x _ ih hdense ↦ ?_) x₀
    (left_mem_contractiblePeriodicSolutions_of_mem_floerBrokenTrajectorySpace hω hH hHper hJ hJper
      hJt hw₀)
  intro U hU
  have : Finite (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :=
    hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField (hH.of_le (by norm_num)) hnd
  have hunbroken := uniformEquicontinuous_levelPathAux_of_unbroken hω hωe hH hHper hJ hJper hJt hJ₀
    hc hnd e hdense U hU
  -- The trajectories breaking first at `q` are concatenations of two equicontinuous families.
  have hbroken : ∀ᶠ z in 𝓤 ℝ≥0,
      ∀ (q : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
        (_ : contractibleLoopAction ω.val H q ∈
          Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x))
        (w : {w : floerBrokenTrajectorySpace ω H J c x q //
          w.val ∈ floerTrajectoryRecords ω H J c x q} × floerBrokenTrajectorySpace ω H J c q x₁),
        (((levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.1.val).trans
            (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.2)
            (target_levelPathAux_eq_source hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd _ _)).map e z.1,
          ((levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.1.val).trans
            (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w.2)
            (target_levelPathAux_eq_source hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd _ _)).map e
              z.2) ∈ U := by
    refine eventually_all.2 fun q ↦ eventually_all.2 fun h ↦ ?_
    have h₁ := uniformEquicontinuous_levelPathAux_of_unbroken (x₀ := x) (x₁ := q.val) hω hωe hH
      hHper hJ hJper hJt hJ₀ hc hnd e ((Ioo_subset_Ioo_left h.1.le).trans hdense)
    have h₂ := ih q q.property h.2 ((Ioo_subset_Ioo_right h.2.le).trans hdense)
    simp only [MoorePath.map_trans]
    exact MoorePath.uniformEquicontinuous_trans _
      (h₁.comp (Prod.fst (β := floerBrokenTrajectorySpace ω H J c q x₁))) (h₂.comp Prod.snd) U hU
  filter_upwards [hunbroken, hbroken] with z hz₁ hz₂ w
  rcases mem_floerTrajectoryRecords_or_exists_levelSplitHomeomorph_mem hω hωe hH hHper hJ hJper hJt
    hJ₀ hc w.property with hw | ⟨q, hq, h, hw₁, hw₂⟩
  · exact hz₁ ⟨w, hw⟩
  · have := hz₂ ⟨q, hq⟩ h ⟨⟨⟨_, floerTrajectoryRecords_subset_floerBrokenTrajectorySpace hw₁⟩, hw₁⟩,
      ⟨_, hw₂⟩⟩
    rwa [← levelPathAux_eq_trans hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense (hc q hq) h _ _ w
      (concatLevelRecords_levelSplitHomeomorph h.1.le h.2.le (hc q hq) w.val).symm] at this

/-- The level path depends continuously on the broken trajectory. -/
private theorem continuous_levelPathAux
    (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
      closure (range c)) :
    Continuous (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (x₀ := x₀) (x₁ := x₁)) := by
  rcases isEmpty_or_nonempty (floerBrokenTrajectorySpace ω H J c x₀ x₁) with hE | ⟨⟨w₀⟩⟩
  · exact continuous_of_discreteTopology
  have hlt := contractibleLoopAction_lt_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper
    hJt hJ₀ w₀.property
  have hP w := isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd (x₀ := x₀)
    (x₁ := x₁) w
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  let := metrizableSpaceMetric C(AddCircle (1 : ℝ), M)
  have hequi := uniformEquicontinuous_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
    (.id _) hdense
  simp only [MoorePath.map_id] at hequi
  refine MoorePath.continuous_of_equicontinuous
    (continuous_const.congr fun w ↦ (hP w).length_eq.symm) hequi.equicontinuous fun t ↦ ?_
  rcases le_total (contractibleLoopAction ω.val H x₀ -
    contractibleLoopAction ω.val H x₁).toNNReal t with ht | ht
  · -- After the end the paths are constant, at the loop `x₁`.
    refine subset_closure ((continuous_const (y := (levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀
      hc hnd w₀).target)).congr fun w ↦ ?_)
    rw [MoorePath.apply_of_length_le _ ((hP w).length_eq.trans_le ht)]
    exact AddCircle.continuousMap_ext_coe fun t ↦
      ((hP w₀).target_eq t).trans ((hP w).target_eq t).symm
  · -- At the time of the level `c i` the loop is the one recorded.
    refine closure_mono (range_subset_iff.2 fun i ↦ ?_)
      (Icc_subset_closure_range_toNNReal_sub hlt hdense ⟨zero_le, ht⟩)
    refine continuous_iff_continuousAt.2 fun w ↦
      AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ ?_
    simp only [(hP _).apply_eq]
    have hc : Continuous fun z : floerBrokenTrajectorySpace ω H J c x₀ x₁ × ℝ ↦
        z.1.val i (0, z.2) :=
      continuous_eval.comp ((((continuous_apply i).comp continuous_subtypeVal).comp
        continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
    simpa [nhds_prod_eq] using hc.tendsto (w, t)

/-! ### The evaluation map -/

variable (hdense : Ioo (contractibleLoopAction ω.val H x₁) (contractibleLoopAction ω.val H x₀) ⊆
  closure (range c))

/-- **The evaluation of the compactified moduli space into Moore paths of loops.** Let the levels
avoid the actions of the orbits and be dense between the actions of `x₁` and `x₀`. A broken Floer
trajectory from `x₀` to `x₁`, parametrized by the action, is a Moore path in the free loop space of
length `A_H(x₀) - A_H(x₁)` from `x₀` to `x₁`, whose point at the time `A_H(x₀) - c i` is the loop of
the broken trajectory of action `c i`. This path depends continuously on the broken trajectory. -/
noncomputable def floerLevelPath :
    C(floerBrokenTrajectorySpace ω H J c x₀ x₁, MoorePath C(AddCircle (1 : ℝ), M)) where
  toFun := levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd
  continuous_toFun := continuous_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense

variable (w : floerBrokenTrajectorySpace ω H J c x₀ x₁)

/-- The length of the level path is the drop of the action from `x₀` to `x₁`. -/
@[simp]
theorem length_floerLevelPath :
    (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).length =
      (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁).toNNReal :=
  (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w).length_eq

/-- The level path starts at the loop `x₀`. -/
@[simp]
theorem source_floerLevelPath_coe (t : ℝ) :
    (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).source t = x₀ t :=
  (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w).source_eq t

/-- The level path ends at the loop `x₁`. -/
@[simp]
theorem target_floerLevelPath_coe (t : ℝ) :
    (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).target t = x₁ t :=
  (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w).target_eq t

/-- At the time `A_H(x₀) - c i` the level path is at the loop of the record on the level `c i`. -/
@[simp]
theorem floerLevelPath_apply_level (i : floerLevels ω H c x₀ x₁) (t : ℝ) :
    floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w
      (contractibleLoopAction ω.val H x₀ - c i).toNNReal t = w.val i (0, t) :=
  (isLevelPath_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd w).apply_eq i t

/-- **The level path is characterized by its length and its points on the levels.** A Moore path in
the free loop space of length `A_H(x₀) - A_H(x₁)` which passes at the time `A_H(x₀) - c i` through
the loop of the record `w` on the level `c i`, for every level, is the level path of `w`. -/
theorem eq_floerLevelPath {p : MoorePath C(AddCircle (1 : ℝ), M)}
    (hlen : p.length =
      (contractibleLoopAction ω.val H x₀ - contractibleLoopAction ω.val H x₁).toNNReal)
    (hp : ∀ (i : floerLevels ω H c x₀ x₁) (t : ℝ),
      p (contractibleLoopAction ω.val H x₀ - c i).toNNReal t = w.val i (0, t)) :
    p = floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w :=
  eq_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hlen hp

/-- **The level path of an unbroken trajectory runs through its loops.** If the record `w` consists
of translates of one Floer trajectory `u` from `x₀` to `x₁`, its level path is at the loop
`u(s, ·)` at the time `A_H(x₀) - A_H(u(s, ·))`, for every `s`, so that it is the Moore path of the
Floer cylinder `u` (`TauCeti.SmoothTwoForm.floerLevelPath_eq_floerMoorePath`). -/
theorem floerLevelPath_apply_sub {u : C(ℝ × ℝ, M)} (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hw : ∀ i, ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w.val i) (s : ℝ) :
    floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w
        (contractibleLoopAction ω.val H x₀ -
          contractibleLoopAction ω.val H fun t ↦ u (s, t)).toNNReal =
      AddCircle.liftCurry u u.continuous hu.apply_add_one s :=
  levelPathAux_apply_sub hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hu hw s

/-- **The level path of an unbroken trajectory is the Moore path of the Floer cylinder.** If the
record `w` consists of translates of one Floer trajectory `u` from `x₀` to `x₁`, as the records
`TauCeti.SmoothTwoForm.floerModuliSpaceRecord` of the classes of trajectories do, its level path is
`TauCeti.SmoothTwoForm.IsNondegenerate.floerMoorePath` of `u`, for any proofs of the hypotheses of
the latter. So the evaluation of the compactified moduli space extends that of the moduli space. -/
theorem floerLevelPath_eq_floerMoorePath {u : C(ℝ × ℝ, M)} (hu : IsFloerTrajectory ω H J x₀ x₁ u)
    (hw : ∀ i, ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w.val i)
    {y₀ y₁ : C(AddCircle (1 : ℝ), M)} (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    (hJ₁ : ∀ α, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hX : ∀ α, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hu₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (hcap : ∃ s w, IsCap I w fun t ↦ u (s, t))
    (hns : ∃ s t, u (s, t) ≠ u (0, t))
    (h₀ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atBot
      (𝓝 (contractibleLoopAction ω.val H x₀)))
    (h₁ : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) atTop
      (𝓝 (contractibleLoopAction ω.val H x₁)))
    (hy₀ : Tendsto (AddCircle.liftCurry u hu₂.continuous hu.apply_add_one) atBot (𝓝 y₀))
    (hy₁ : Tendsto (AddCircle.liftCurry u hu₂.continuous hu.apply_add_one) atTop (𝓝 y₁)) :
    floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w =
      hω.floerMoorePath hωe hH₁ hJt hJ₁ hX hu₂ hu.apply_add_one hu.isComplexLinearMap hcap hns h₀
        h₁ hy₀ hy₁ :=
  hω.eq_floerMoorePath hωe hH₁ hJt hJ₁ hX hu₂ hu.apply_add_one hu.isComplexLinearMap hcap hns h₀ h₁
    hy₀ hy₁ (length_floerLevelPath ..)
    (floerLevelPath_apply_sub hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hu hw)

/-- **The level paths are uniformly equicontinuous** after any continuous map `e` of the loop space
to a uniform space, for instance the identity for a uniform structure inducing its topology: broken
trajectories do not move far, in the space of loops, while the action drops little. -/
theorem uniformEquicontinuous_floerLevelPath {F : Type*} [UniformSpace F]
    (e : C(C(AddCircle (1 : ℝ), M), F)) :
    UniformEquicontinuous fun w : floerBrokenTrajectorySpace ω H J c x₀ x₁ ↦
      ⇑((floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).map e) :=
  uniformEquicontinuous_levelPathAux hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd e hdense

end Levels

section Orbits

/-! ### The evaluation maps between orbits, and concatenation -/

variable (hc : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    ∀ i, c i ≠ contractibleLoopAction ω.val H x)
  (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
  {x y z : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}

/-- The level path of a broken trajectory from the orbit `x` starts at the loop of `x`. -/
theorem source_floerLevelPath
    (hdense : Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c)) (w : floerBrokenTrajectorySpace ω H J c x y) :
    (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).source = orbitCircleLoop x :=
  AddCircle.continuousMap_ext_coe fun t ↦ by simp

/-- The level path of a broken trajectory to the orbit `y` ends at the loop of `y`. -/
theorem target_floerLevelPath
    (hdense : Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c)) (w : floerBrokenTrajectorySpace ω H J c x y) :
    (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).target = orbitCircleLoop y :=
  AddCircle.continuousMap_ext_coe fun t ↦ by simp

/-- **The evaluation into Moore paths takes composition to concatenation**: the level path of the
composite at the orbit `y` of broken trajectories from `x` to `y` and from `y` to `z` is the
concatenation of their level paths. -/
theorem floerLevelPath_floerBrokenTrajectorySpaceOrbitComp
    (hxz : Ioo (contractibleLoopAction ω.val H z) (contractibleLoopAction ω.val H x) ⊆
      closure (range c))
    (hxy : Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c))
    (hyz : Ioo (contractibleLoopAction ω.val H z) (contractibleLoopAction ω.val H y) ⊆
      closure (range c))
    (u : floerBrokenTrajectorySpace ω H J c x y) (v : floerBrokenTrajectorySpace ω H J c y z) :
    floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hxz
        (floerBrokenTrajectorySpaceOrbitComp hω hωe hH hHper hJ hJper hJt hJ₀ hc x y z (u, v)) =
      (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hxy u).trans
        (floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hyz v)
        ((target_floerLevelPath ..).trans (source_floerLevelPath ..).symm) :=
  levelPathAux_eq_trans hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hxz (hc y y.property)
    (contractibleLoopAction_mem_Ioo_of_mem_floerBrokenTrajectorySpace hω hωe hH hHper hJ hJper hJt
      hJ₀ u.property v.property) u v _ (by simp)

/-- **The level path of an unbroken trajectory traces the trajectory.** If the record `w` consists
of translates of one Floer trajectory `u` from `x` to `y`, its level path, read on the unit
interval, is homotopic to the path of loops of `u`. The two differ by the parametrization, by the
drop of the action for the level path and by `s` for the path of loops. -/
theorem homotopic_toPath_floerLevelPath
    (hdense : Ioo (contractibleLoopAction ω.val H y) (contractibleLoopAction ω.val H x) ⊆
      closure (range c)) (w : floerBrokenTrajectorySpace ω H J c x y) {u : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x y u)
    (hw : ∀ i, ∃ s, translationFlow ((1, 0) : ℝ × ℝ) s u = w.val i) :
    ((floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).toPath.cast
      (source_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).symm
      (target_floerLevelPath hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w).symm).Homotopic
        hu.isFreeLoopFloerTrajectory_orbitCircleLoop.loopPath := by
  have hne : x.val ≠ y.val := (mem_floerBrokenTrajectorySpace.1 w.property).1
  have hlt := hu.contractibleLoopAction_lt hω hωe hH hHper hJ hJper hJt hJ₀ hne
  have hL := sub_pos.2 hlt
  -- The action drops along `u`.
  have hdrop (s : ℝ) :
      0 ≤ contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H fun t ↦ u (s, t) :=
    sub_nonneg.2 ((hu.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hne).subset
      ⟨s, rfl⟩).2.le
  -- The drop of the action along `u`, as a fraction of the total drop.
  let δ : ℝ → ℝ := fun s ↦ (contractibleLoopAction ω.val H x -
    contractibleLoopAction ω.val H fun t ↦ u (s, t)) /
      (contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H y)
  have hδ (s : ℝ) : δ s ∈ Icc (0 : ℝ) 1 := by
    have hs := (hu.range_contractibleLoopAction hω hωe hH hHper hJ hJper hJt hJ₀ hne).subset
      ⟨s, rfl⟩
    exact ⟨div_nonneg (hdrop s) hL.le,
      (div_le_one hL).2 (sub_le_sub_left hs.1.le _)⟩
  have hcont : Continuous δ := (continuous_const.sub
    (hω.differentiable_contractibleLoopAction hωe (hH.of_le (by norm_num))
      ((hu.contMDiff hω hH hJ).of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2)
      hu.exists_isCap).continuous).div_const _
  have h₀ : Tendsto δ atBot (𝓝 0) := by
    simpa using ((hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt
      hJ₀).const_sub (contractibleLoopAction ω.val H x)).div_const
        (contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H y)
  have h₁ : Tendsto δ atTop (𝓝 1) := by
    simpa [div_self hL.ne'] using ((hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper
      hJt hJ₀).const_sub (contractibleLoopAction ω.val H x)).div_const
        (contractibleLoopAction ω.val H x - contractibleLoopAction ω.val H y)
  rw [IsFreeLoopFloerTrajectory.loopPath_def]
  refine Path.homotopic_ofTendstoAtBotAtTop _ (φ := fun s ↦ ⟨δ s, hδ s⟩) (hcont.subtype_mk _)
    (tendsto_subtype_rng.2 h₀) (tendsto_subtype_rng.2 h₁) _ _ _ fun s ↦ ?_
  rw [← floerLevelPath_apply_sub hω hωe hH hHper hJ hJper hJt hJ₀ hc hnd hdense w hu hw s]
  simp only [Path.cast_coe, MoorePath.toPath_apply, length_floerLevelPath]
  -- The fraction `δ s` of the length is the drop of the action.
  refine congrArg _ (NNReal.coe_injective ?_)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hL.le, unitInterval.coe_toNNReal,
    Real.coe_toNNReal _ (hdrop s)]
  exact (mul_div_cancel₀ _ hL.ne').symm

end Orbits

/-! ### The level paths of an autonomous Hamiltonian -/

/-- **The level paths for an autonomous Hamiltonian** `H` and a fixed almost complex structure `J₀`
tamed by `ω`: `TauCeti.SmoothTwoForm.floerLevelPath` for the constant families. -/
noncomputable abbrev Tames.autonomousLevelPath {H : M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) H)
    (hc : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      ∀ i, c i ≠ contractibleLoopAction ω.val (fun _ ↦ H) x)
    (hnd : ∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField H) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField H) 0 1) (x 0)) {x₀ x₁ : ℝ → M}
    (hdense : Ioo (contractibleLoopAction ω.val (fun _ ↦ H) x₁)
      (contractibleLoopAction ω.val (fun _ ↦ H) x₀) ⊆ closure (range c)) :
    C(floerBrokenTrajectorySpace ω (fun _ ↦ H) (fun _ ↦ J₀.almostComplexStructureAt) c x₀ x₁,
      MoorePath C(AddCircle (1 : ℝ), M)) :=
  floerLevelPath (H := fun _ ↦ H) (J := fun _ ↦ J₀.almostComplexStructureAt)
    hJ.isNondegenerate hωe (hH.comp contMDiff_snd)
    (fun _ ↦ rfl) (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_const J₀ α) (fun _ ↦ rfl)
    (fun _ ↦ (hJ.isNondegenerate.tames_iff).1 hJ)
    (fun _ ↦ ⟨J₀, J₀.almostComplexStructureAt_apply⟩) hc hnd hdense

end TauCeti.SmoothTwoForm
