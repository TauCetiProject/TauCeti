/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
public import TauCeti.Topology.Instances.AddCircle.Coe
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Basic
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.Levels
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Instances.AddCircle.Coe.Convergence
import TauCeti.Topology.Sequences

/-!
# Floer trajectories are equicontinuous in the action

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a one-periodic Hamiltonian whose
one-periodic orbits are nondegenerate, and `J` a one-periodic family of `ω`-tame almost complex
structures. The action `A_H` of the loops `u(s, ·)` decreases along a Floer trajectory `u`. This
file shows that the loops of a trajectory move little while the action drops little, uniformly in
the trajectory: for every uniform structure on the free loop space and every entourage `U` there is
`δ > 0` such that any two loops of any Floer trajectory from `x₀` to `x₁`, with actions differing by
less than `δ`, are `U`-close
(`TauCeti.SmoothTwoForm.exists_pos_forall_liftCurry_mem_of_abs_contractibleLoopAction_sub_lt`). So
Floer trajectories, parametrized by the action, form a uniformly equicontinuous family of paths in
the free loop space. This is what makes the evaluation of the moduli spaces into Moore paths
continuous up to the broken trajectories.

The heights of the two loops may be arbitrarily far apart, since a trajectory about to break stays
for a long time near an intermediate orbit. The proof is by compactness.

* The space of Floer trajectories from `x₀` to `x₁` has compact closure in `C(ℝ × ℝ, M)`
  (`TauCeti.SmoothTwoForm.isCompact_closure_floerTrajectorySpace`), by the compactness theorem for
  weakly exact manifolds. A limit of trajectories is stationary over a contractible orbit, or the
  action drops strictly along it
  (`TauCeti.SmoothTwoForm.stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace`).
* Let `u n` be trajectories whose action drops by an amount tending to `0` between the heights
  `a n ≤ b n`. If `b n - a n` stays bounded along a subsequence, the limits of the loops at `a n`
  and `b n` are two loops of one limit on which the action agrees, so they are equal.
* If `b n - a n` tends to infinity, every limit of translates by heights in `[a n, b n]` is
  stationary, so every limit of the loops at these heights is an orbit. If the limits of the loops
  at `a n` and at `b n` were two different orbits, the loops in between would cross a small sphere
  about the first one which contains no orbit, as there are finitely many orbits. Their limit would
  be an orbit on that sphere, a contradiction.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isCompact_closure_floerTrajectorySpace`: the space of Floer trajectories is relatively compact.
* `stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace`: the two kinds of limits.
* `exists_pos_forall_liftCurry_mem_of_abs_contractibleLoopAction_sub_lt`: Floer trajectories are
  uniformly equicontinuous in the action.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) **166** (2007), 657–722, on trajectories as paths parametrized by the action.
-/

public section

open Filter Function MeasureTheory Set Topology TopologicalSpace Uniformity
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ : ℝ → M}
  (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
    (univ ×ˢ (extChartAt I α).target))
  (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
  (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)

/-! ### Limits of Floer trajectories -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The limits of Floer trajectories have period one in `t`. -/
theorem apply_add_one_of_mem_closure_floerTrajectorySpace {v : C(ℝ × ℝ, M)}
    (hv : v ∈ closure (floerTrajectorySpace ω H J x₀ x₁)) (s t : ℝ) :
    v (s, t + 1) = v (s, t) :=
  closure_minimal (t := {v : C(ℝ × ℝ, M) | v (s, t + 1) = v (s, t)})
    (fun _ hu ↦ (mem_floerTrajectorySpace.1 hu).apply_add_one s t)
    (isClosed_eq (continuous_eval_const _) (continuous_eval_const _)) hv

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Limits of translates of Floer trajectories lie in the closure of the space of trajectories. -/
private theorem mem_closure_of_tendsto_translationFlow {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {σ : ℕ → ℝ} {v : C(ℝ × ℝ, M)}
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ n) (u n)) atTop (𝓝 v)) :
    v ∈ closure (floerTrajectorySpace ω H J x₀ x₁) :=
  mem_closure_of_tendsto hv (.of_forall fun n ↦
    isInvariant_translationFlow_floerTrajectorySpace (σ n) (mem_floerTrajectorySpace.2 (hu n)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- If the translates of Floer trajectories `u n` by `σ n` converge to `v`, the loops of `u n` at
the heights `σ n` converge to the loop of `v` at height `0`. -/
private theorem tendsto_liftCurry_of_tendsto_translationFlow {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {σ : ℕ → ℝ} {v : C(ℝ × ℝ, M)}
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ n) (u n)) atTop (𝓝 v)) :
    Tendsto (fun n ↦ AddCircle.liftCurry (u n) (u n).continuous (hu n).apply_add_one (σ n)) atTop
      (𝓝 (AddCircle.liftCurry v v.continuous (apply_add_one_of_mem_closure_floerTrajectorySpace
        (mem_closure_of_tendsto_translationFlow hu hv)) 0)) := by
  have hσ n := mem_floerTrajectorySpace.1 (isInvariant_translationFlow_floerTrajectorySpace (σ n)
    (mem_floerTrajectorySpace.2 (hu n)))
  refine (AddCircle.tendsto_liftCurry (fun n ↦ (hσ n).apply_add_one) _ hv
    tendsto_const_nhds).congr fun n ↦ AddCircle.continuousMap_ext_coe fun t ↦ ?_
  simp

include hω hωe hH hHper hJ hJper hJt hJ₀

/-- Along a subsequence, Floer trajectories from `x₀` to `x₁` converge in the compact-open topology.
The limit is a `C²` solution of the Floer equation with contractible loops, not necessarily between
the same orbits. -/
private theorem exists_subseq_tendsto_of_mem_floerTrajectorySpace {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) :
    ∃ (v : C(ℝ × ℝ, M)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap) ∧
      ∃ w, IsCap I w fun t ↦ v (0, t) := by
  obtain ⟨N, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hsm (k : ℕ) := (hu k).contMDiff hω hH hJ
  obtain ⟨φ, v, hφ, hv, hvper, hconv, -, hd, hvfl, -, -⟩ :=
    hω.exists_tendstoLocallyUniformly_comp_add_subseq_of_isWeaklyExact hωe
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hJ α).of_le (by norm_num)) hJper hJt hJ₀
      (he.of_le (by simp)) hemb.injective hsm (fun k ↦ (hu k).apply_add_one)
      (fun k ↦ (hu k).isComplexLinearMap) (fun k ↦ (hu k).integrableOn)
      (fun k ↦ ((hu k).setIntegral_floerEnergyDensity hω hωe hH hHper hJ hJper hJt hJ₀).le)
      fun _ ↦ 0
  refine ⟨⟨v, hv.continuous⟩, φ, hφ, ?_, hv, hvper, hvfl,
    (exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
      hH.continuous hemb.continuous hemb.injective (fun n ↦ (hsm (φ n)).of_le (by simp))
      (fun n ↦ (hu (φ n)).apply_add_one) (fun n ↦ (hu (φ n)).exists_isCap) hv hvper hconv hd
      0).1⟩
  -- Locally uniform convergence after `e` is convergence in the compact-open topology.
  let e' : C(M, EuclideanSpace ℝ (Fin N)) := ⟨e, hemb.continuous⟩
  rw [(ContinuousMap.isEmbedding_postcomp e' hemb.isEmbedding).tendsto_nhds_iff,
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  convert hconv using 3 with n <;> ext z <;> simp [e', Prod.mk_zero_zero]

/-- **The space of Floer trajectories is relatively compact** in `C(ℝ × ℝ, M)`: its closure, for the
compact-open topology, is compact. The points of the closure need not be trajectories from `x₀` to
`x₁`, since trajectories may break. -/
theorem isCompact_closure_floerTrajectorySpace :
    IsCompact (closure (floerTrajectorySpace ω H J x₀ x₁)) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  refine isCompact_closure_of_forall_exists_tendsto_subseq fun u hu ↦ ?_
  obtain ⟨v, φ, hφ, hlim, -⟩ :=
    exists_subseq_tendsto_of_mem_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ fun k ↦
      mem_floerTrajectorySpace.1 (hu k)
  exact ⟨v, φ, hφ, hlim⟩

/-- **Limits of Floer trajectories are stationary, or the action drops strictly along them.** Let
`v` be a limit of Floer trajectories from `x₀` to `x₁` in the compact-open topology. Then `v` is the
stationary cylinder over a contractible one-periodic orbit of `H`, or the action is strictly
antitone along `v`. -/
theorem stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace {v : C(ℝ × ℝ, M)}
    (hv : v ∈ closure (floerTrajectorySpace ω H J x₀ x₁)) :
    ((∀ s t, v (s, t) = v (0, t)) ∧
      (fun t ↦ v (0, t)) ∈
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∨
      StrictAnti fun s ↦ contractibleLoopAction ω.val H fun t ↦ v (s, t) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hv
  obtain ⟨v', φ, hφ, hv', hvC, hper, hfl, hcap⟩ :=
    exists_subseq_tendsto_of_mem_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ fun k ↦
      mem_floerTrajectorySpace.1 (hu k)
  obtain rfl := tendsto_nhds_unique hv' (hlim.comp hφ.tendsto_atTop)
  rw [or_iff_not_imp_right]
  intro hanti
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
      (n := 1) (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  rw [hω.strictAnti_contractibleLoopAction_iff hωe (hH.of_le (by norm_num)) hJt
    (fun α ↦ (hcyl α).1) (fun α ↦ (hcyl α).2) hvC hper hfl ⟨0, hcap⟩] at hanti
  push Not at hanti
  exact ⟨hanti, (mem_contractiblePeriodicSolutions_iff_exists_isCap
    (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hH)
    (mem_periodicSolutions_of_forall_apply_eq (hvC.mdifferentiable two_ne_zero) hper hfl
      hanti)).2 hcap⟩

/-! ### Equicontinuity in the action -/

/-- The action of the loops at height `r` passes to limits of the translates of trajectories. -/
private theorem tendsto_contractibleLoopAction_add {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {σ : ℕ → ℝ} {v : C(ℝ × ℝ, M)}
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ n) (u n)) atTop (𝓝 v)) (r : ℝ) :
    Tendsto (fun n ↦ contractibleLoopAction ω.val H fun t ↦ u n (σ n + r, t)) atTop
      (𝓝 (contractibleLoopAction ω.val H fun t ↦ v (r, t))) := by
  have h := (continuousWithinAt_contractibleLoopAction_floerTrajectorySpace hω hωe hH hHper hJ hJper
    hJt hJ₀ (x₀ := x₀) (x₁ := x₁) v r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hv,
      .of_forall fun n ↦ isInvariant_translationFlow_floerTrajectorySpace (σ n)
        (mem_floerTrajectorySpace.2 (hu n))⟩)
  simpa [Function.comp_def, add_comm r] using h

/-- **Where the action is almost constant for a long time, trajectories are close to orbits.** Let
the action of Floer trajectories `u n` drop by an amount tending to `0` on the intervals
`[a n, b n]`, of length at least two. Then a limit `v` of the translates by `σ n ∈ [a n, b n]` is
the stationary cylinder over a contractible orbit. -/
private theorem stationary_of_tendsto_translationFlow (hne : x₀ ≠ x₁) {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {a b σ : ℕ → ℝ} {v : C(ℝ × ℝ, M)}
    (hA : Tendsto (fun n ↦ contractibleLoopAction ω.val H (fun t ↦ u n (a n, t)) -
      contractibleLoopAction ω.val H fun t ↦ u n (b n, t)) atTop (𝓝 0))
    (hab : ∀ᶠ n in atTop, a n + 2 ≤ b n) (hσ : ∀ᶠ n in atTop, σ n ∈ Icc (a n) (b n))
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (σ n) (u n)) atTop (𝓝 v)) :
    (∀ s t, v (s, t) = v (0, t)) ∧
      (fun t ↦ v (0, t)) ∈
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  refine (stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀ (mem_closure_of_tendsto_translationFlow hu hv)).resolve_right fun hanti ↦ ?_
  set A : ℕ → ℝ → ℝ := fun n s ↦ contractibleLoopAction ω.val H fun t ↦ u n (s, t)
  have hAanti (n : ℕ) : Antitone (A n) :=
    ((hu n).strictAnti_contractibleLoopAction hω hωe hH hJ hJt hne).antitone
  have hlim (r : ℝ) := tendsto_contractibleLoopAction_add hω hωe hH hHper hJ hJper hJt hJ₀ hu hv r
  have h₁ := hanti (show (-1 : ℝ) < 0 by norm_num)
  have h₂ := hanti (show (0 : ℝ) < 1 by norm_num)
  -- One of the intervals `[σ n - 1, σ n]` and `[σ n, σ n + 1]` lies in `[a n, b n]`.
  refine (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)).not_ge (le_of_tendsto_of_tendsto
    (((hlim (-1)).sub (hlim 0)).min ((hlim 0).sub (hlim 1))) hA ?_)
  filter_upwards [hab, hσ] with n hn hσn
  rcases le_total (a n + 1) (σ n) with h | h
  · refine (min_le_left _ _).trans (sub_le_sub (hAanti n ?_) (hAanti n ?_)) <;>
      linarith [hσn.2]
  · refine (min_le_right _ _).trans (sub_le_sub (hAanti n ?_) (hAanti n ?_)) <;>
      linarith [hσn.1]

/-- Let the action of Floer trajectories `u n` drop by an amount tending to `0` between the heights
`a n ≤ b n`, and let the translates by `a n` and by `b n` converge to `v` and `v'`. If `b n - a n`
does not tend to infinity, then `v` and `v'` have the same loop at height `0`. -/
private theorem apply_zero_eq_of_frequently_sub_le {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n)
    (hA : Tendsto (fun n ↦ contractibleLoopAction ω.val H (fun t ↦ u n (a n, t)) -
      contractibleLoopAction ω.val H fun t ↦ u n (b n, t)) atTop (𝓝 0)) {v v' : C(ℝ × ℝ, M)}
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (a n) (u n)) atTop (𝓝 v))
    (hv' : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (b n) (u n)) atTop (𝓝 v')) {C : ℝ}
    (hC : ∃ᶠ n in atTop, b n - a n ≤ C) (t : ℝ) : v (0, t) = v' (0, t) := by
  -- Along a subsequence `b n - a n` converges to some `d`, and `v'` is the translate of `v`.
  obtain ⟨φ, hφ, hφd⟩ := extraction_of_frequently_atTop hC
  obtain ⟨d, -, ψ, hψ, hd⟩ := isCompact_Icc.tendsto_subseq (x := fun n ↦ b (φ n) - a (φ n))
    fun n ↦ (⟨sub_nonneg.2 (hab _), hφd n⟩ : _ ∈ Icc (0 : ℝ) C)
  have hφψ := (hφ.comp hψ).tendsto_atTop
  obtain rfl : v' = translationFlow ((1, 0) : ℝ × ℝ) d v := by
    refine tendsto_nhds_unique (hv'.comp hφψ) ((((translationFlow ((1, 0) : ℝ × ℝ)).continuous
      continuous_fst continuous_snd).tendsto (d, v)).comp (hd.prodMk_nhds (hv.comp hφψ)) |>.congr
        fun n ↦ ?_)
    simp [← Flow.map_add]
  rcases stationary_or_strictAnti_of_mem_closure_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀ (mem_closure_of_tendsto_translationFlow hu hv) with h | h
  · simpa using (h.1 d t).symm
  · have h₀ := tendsto_contractibleLoopAction_add hω hωe hH hHper hJ hJper hJt hJ₀ hu hv 0
    have h₁ := tendsto_contractibleLoopAction_add hω hωe hH hHper hJ hJper hJt hJ₀ hu hv' 0
    have hd0 : d = 0 := h.injective <| by
      have := tendsto_nhds_unique (h₀.sub h₁) (by simpa using hA)
      simpa using (sub_eq_zero.1 this).symm
    simp [hd0]

section Nondegenerate

variable (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
  IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))

include hnd

/-- **Loops between which the action does not drop have the same limits.** Let the action of Floer
trajectories `u n` drop by an amount tending to `0` between the heights `a n ≤ b n`, and let the
translates by `a n` and by `b n` converge to `v` and `v'`. Then `v` and `v'` have the same loop at
height `0`. -/
private theorem apply_zero_eq_of_tendsto_translationFlow (hne : x₀ ≠ x₁) {u : ℕ → C(ℝ × ℝ, M)}
    (hu : ∀ k, IsFloerTrajectory ω H J x₀ x₁ (u k)) {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n)
    (hA : Tendsto (fun n ↦ contractibleLoopAction ω.val H (fun t ↦ u n (a n, t)) -
      contractibleLoopAction ω.val H fun t ↦ u n (b n, t)) atTop (𝓝 0)) {v v' : C(ℝ × ℝ, M)}
    (hv : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (a n) (u n)) atTop (𝓝 v))
    (hv' : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (b n) (u n)) atTop (𝓝 v')) (t : ℝ) :
    v (0, t) = v' (0, t) := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  by_cases hfr : ∃ᶠ n in atTop, b n - a n ≤ 2
  · exact apply_zero_eq_of_frequently_sub_le hω hωe hH hHper hJ hJper hJt hJ₀ hu hab hA hv hv' hfr t
  -- Otherwise both limits are stationary, over two orbits.
  have hlong : ∀ᶠ n in atTop, a n + 2 ≤ b n := (not_frequently.1 hfr).mono fun n hn ↦ by linarith
  have hst := stationary_of_tendsto_translationFlow hω hωe hH hHper hJ hJper hJt hJ₀ hne hu hA hlong
    (.of_forall fun n ↦ left_mem_Icc.2 (hab n)) hv
  let := metrizableSpaceMetric C(AddCircle (1 : ℝ), M)
  let L (n : ℕ) := AddCircle.liftCurry (u n) (u n).continuous (hu n).apply_add_one
  have hLv := tendsto_liftCurry_of_tendsto_translationFlow hu hv
  have hLv' := tendsto_liftCurry_of_tendsto_translationFlow hu hv'
  set ℓ := AddCircle.liftCurry v v.continuous _ 0
  set ℓ' := AddCircle.liftCurry v' v'.continuous _ 0
  suffices ℓ' = ℓ by simpa [ℓ, ℓ'] using congr($this.symm (t : AddCircle (1 : ℝ)))
  by_contra hℓ
  -- Choose `ε` below the distance of the two orbits, and not the distance of `ℓ` to any orbit.
  set P := contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1
  have hP : P.Finite := hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField
    (hH.of_le (by norm_num)) fun x hx ↦ hnd x (contractiblePeriodicSolutions_subset hx)
  have hO : ((dist · ℓ) '' {q : C(AddCircle (1 : ℝ), M) | (fun t : ℝ ↦ q t) ∈ P}).Finite :=
    (hP.preimage fun q _ q' _ h ↦ AddCircle.continuousMap_ext_coe (congrFun h)).image _
  obtain ⟨ε, ⟨hε, hε'⟩, hεO⟩ := (Ioo_infinite (dist_pos.2 hℓ)).exists_notMem_finite hO
  -- Between `a n` and `b n` the loops of `u n` cross the sphere of radius `ε` about `ℓ`.
  have hcross : ∀ᶠ n in atTop, ∃ r ∈ Icc (a n) (b n), dist (L n r) ℓ = ε := by
    have h₀ := hLv.dist (tendsto_const_nhds (x := ℓ))
    have h₁ := hLv'.dist (tendsto_const_nhds (x := ℓ))
    rw [dist_self] at h₀
    filter_upwards [h₀.eventually (gt_mem_nhds hε), h₁.eventually (lt_mem_nhds hε')] with n h₀ h₁
    exact intermediate_value_Icc (hab n) (((L n).continuous.dist continuous_const).continuousOn)
      ⟨h₀.le, h₁.le⟩
  obtain ⟨r, hr⟩ := skolem.1 hcross
  obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closure_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt
    hJ₀).tendsto_subseq fun n ↦ subset_closure <|
      isInvariant_translationFlow_floerTrajectorySpace (r n) (mem_floerTrajectorySpace.2 (hu n))
  -- The limit at the crossing heights is an orbit at distance `ε` from `ℓ`.
  have hφ' := hφ.tendsto_atTop
  have hstw := stationary_of_tendsto_translationFlow hω hωe hH hHper hJ hJper hJt hJ₀ hne
    (fun n ↦ hu (φ n)) (hA.comp hφ') (hφ'.eventually hlong)
    (hφ'.eventually (hr.mono fun _ h ↦ h.1)) hw
  refine hεO ⟨_, ?_, tendsto_nhds_unique
    ((tendsto_liftCurry_of_tendsto_translationFlow (fun n ↦ hu (φ n)) hw).dist tendsto_const_nhds)
    (tendsto_const_nhds.congr' ((hφ'.eventually hr).mono fun _ h ↦ h.2.symm))⟩
  simpa only [mem_ofPred_eq, AddCircle.liftCurry_apply_coe] using hstw.2

/-- **Floer trajectories are uniformly equicontinuous in the action.** Let `e` be a continuous map
from the free loop space of `M` to a uniform space, for instance the identity for a metric on the
loop space. For every entourage `U` there is `δ > 0` such that `e` maps any two loops of any Floer
trajectory from `x₀` to `x₁ ≠ x₀` whose actions differ by less than `δ` to `U`-close points, however
far apart their heights are. -/
theorem exists_pos_forall_liftCurry_mem_of_abs_contractibleLoopAction_sub_lt (hne : x₀ ≠ x₁)
    {F : Type*} [UniformSpace F] (e : C(C(AddCircle (1 : ℝ), M), F)) {U : Set (F × F)}
    (hU : U ∈ 𝓤 F) :
    ∃ δ > 0, ∀ (u : C(ℝ × ℝ, M)) (hu : IsFloerTrajectory ω H J x₀ x₁ u) (s s' : ℝ),
      |contractibleLoopAction ω.val H (fun t ↦ u (s, t)) -
          contractibleLoopAction ω.val H fun t ↦ u (s', t)| < δ →
        (e (AddCircle.liftCurry u u.continuous hu.apply_add_one s),
          e (AddCircle.liftCurry u u.continuous hu.apply_add_one s')) ∈ U := by
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  -- By symmetry it is enough to treat `s ≤ s'`.
  suffices key : ∀ V ∈ 𝓤 F, ∃ δ > 0, ∀ (u : C(ℝ × ℝ, M)) (hu : IsFloerTrajectory ω H J x₀ x₁ u)
      (s s' : ℝ), s ≤ s' → |contractibleLoopAction ω.val H (fun t ↦ u (s, t)) -
          contractibleLoopAction ω.val H fun t ↦ u (s', t)| < δ →
        (e (AddCircle.liftCurry u u.continuous hu.apply_add_one s),
          e (AddCircle.liftCurry u u.continuous hu.apply_add_one s')) ∈ V by
    obtain ⟨V, hV, hVs, hVU⟩ := symm_of_uniformity hU
    obtain ⟨δ, hδ, h⟩ := key V hV
    refine ⟨δ, hδ, fun u hu s s' hs ↦ hVU ?_⟩
    rcases le_total s s' with hss | hss
    · exact h u hu s s' hss hs
    · exact hVs.symm _ _ (h u hu s' s hss (by rwa [abs_sub_comm]))
  intro V hV
  by_contra! hcon
  choose u hu a b hab hA hUn using fun n : ℕ ↦ hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hA' : Tendsto (fun n ↦ contractibleLoopAction ω.val H (fun t ↦ u n (a n, t)) -
      contractibleLoopAction ω.val H fun t ↦ u n (b n, t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ (hA n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  -- Along a subsequence the translates by `a n` and by `b n` converge, to the same loop.
  have hK := isCompact_closure_floerTrajectorySpace hω hωe hH hHper hJ hJper hJt hJ₀ (x₀ := x₀)
    (x₁ := x₁)
  have hinv (σ : ℕ → ℝ) (n : ℕ) := isInvariant_translationFlow_floerTrajectorySpace (σ n)
    (mem_floerTrajectorySpace.2 (hu n))
  obtain ⟨v, hv, φ, hφ, hφv⟩ := hK.tendsto_subseq fun n ↦ subset_closure (hinv a n)
  obtain ⟨v', _, ψ, hψ, hψv⟩ := hK.tendsto_subseq fun n ↦ subset_closure (hinv b (φ n))
  have heq := apply_zero_eq_of_tendsto_translationFlow hω hωe hH hHper hJ hJper hJt hJ₀ hnd hne
    (fun n ↦ hu (φ (ψ n))) (fun n ↦ hab _)
    (hA'.comp (hφ.comp hψ).tendsto_atTop) (hφv.comp hψ.tendsto_atTop) hψv
  have hL {w : C(ℝ × ℝ, M)} {σ : ℕ → ℝ} (hw : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ)
      (σ (φ (ψ n))) (u (φ (ψ n)))) atTop (𝓝 w)) :=
    (e.continuous.tendsto _).comp
      (tendsto_liftCurry_of_tendsto_translationFlow (fun n ↦ hu (φ (ψ n))) hw)
  have h₁ := hL (hφv.comp hψ.tendsto_atTop)
  have h₂ := hL hψv
  rw [show AddCircle.liftCurry v' v'.continuous _ 0 = AddCircle.liftCurry v v.continuous
    (apply_add_one_of_mem_closure_floerTrajectorySpace hv) 0 from
      AddCircle.continuousMap_ext_coe fun t ↦ by simp [heq t]] at h₂
  obtain ⟨n, hn⟩ := ((h₁.prodMk_nhds h₂).eventually_mem (nhds_le_uniformity _ hV)).exists
  exact hUn _ hn

end Nondegenerate

end TauCeti.SmoothTwoForm
