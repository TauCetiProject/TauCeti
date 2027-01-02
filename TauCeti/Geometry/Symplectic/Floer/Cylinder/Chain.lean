/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import Mathlib.Data.Finset.DenselyOrdered
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck.Compactness
import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.MetricSpace.DiagonalHeights
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Chains of Floer trajectories in long necks

Let `H` be a smooth one-periodic Hamiltonian on a symplectic vector space `(V, ω)` and `J` a smooth
one-periodic family of almost complex structures, tamed by `ω` on a compact set `K` in which all
one-periodic orbits of `H` are nondegenerate. Suppose also that the suspended Hamiltonian vector
field of `H` is globally Lipschitz, so that its evolution is defined on all of `V`. Let `u_n` be
Floer necks in `K` of energy at most `E` over open intervals `S_n`
(`TauCeti.SymplecticForm.IsFloerNeck`).

We say that the `u_n` *pass near* a one-periodic orbit `y` in `K` at the heights `τ_n` if
`u_n(τ_n, 0) → y(0)` and the actions of the loops `u_n(τ_n + r, ·)` tend to `A_H(y)` for every `r`;
the heights are required to move away from the ends of the `S_n`, that is, `τ_n + r ∈ S_n` for large
`n`. This file proves that, if the `u_n` pass near such orbits `y` and `x`, and `A_H(y) ≤ A_H(x)`,
then `y` and `x` are joined by a finite, possibly empty, chain of connecting trajectories in `K`,
along each of which the action increases strictly
(`TauCeti.SymplecticForm.IsFloerNeck.reflTransGen_isActionIncreasingConnection`, with the links
`TauCeti.SymplecticForm.IsActionIncreasingConnection`). For the necks along which two punctured
surfaces are plumbed, `y` and `x` are the ends of the two limits. For half-cylinders with a common
end, `x` is this end.

The chain is found one link at a time.

* **A link.** If `A_H(y) < A_H(x)`, take a value `c > A_H(y)` below the action of every orbit of
  larger action, and the heights `σ_n` at which the action of `u_n` is `c`. The translates of `u_n`
  by `σ_n` converge along a subsequence to a solution on the whole cylinder with finite energy, that
  is, to a connecting trajectory from an orbit `y₀` to an orbit `y₁`. By the choice of `c`, the
  action of `y₀` is that of `y`, and the action of `y₁` is larger.
* **No neck.** Between the heights `τ_n` and `σ_n` the action hardly changes, so `u_n` stays near a
  single orbit there and `y₀ = y`.
* **Induction.** The `u_n` pass near `y₁`, and fewer orbit actions are left in
  `(A_H(y₁), A_H(x)]`. The orbits in `K` are finite in number, so this ends, with
  `A_H(y) = A_H(x)`, and then `y = x` for the same reason as in the previous step.

## Main results

* `TauCeti.SymplecticForm.IsFloerNeck.eq_of_hamiltonianAction_eq`: necks do not pass near two
  different orbits of the same action.
* `TauCeti.SymplecticForm.IsFloerNeck.exists_subseq_isConnectingTrajectory_of_hamiltonianAction_lt`:
  the first link of the chain, as a limit of translates of the necks in `C¹`.
* `TauCeti.SymplecticForm.IsFloerNeck.reflTransGen_isActionIncreasingConnection`: the chain of
  connecting trajectories.
* `TauCeti.SymplecticForm.IsFloerNeck.reflTransGen_isActionIncreasingConnection_of_tendsto`: the
  chain between the ends of the limits at the two ends of necks of growing length.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the convergence of sequences of trajectories to broken trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on necks between punctured surfaces.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm.IsFloerNeck

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E : ℝ} {x y : ℝ → V} {L : ℝ≥0} {S : ℕ → Set ℝ} {u : ℕ → ℝ × ℝ → V} {τ ρ : ℕ → ℝ}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hS : ∀ n, IsOpen (S n)) [hSc : ∀ n, (S n).OrdConnected]
include hH hHper hJ hJper hK hJt hL hnd hS

/-- **A neck of vanishing action runs along one orbit.** Suppose that the necks `u_n` pass near the
orbit `y` at the heights `τ_n`. If for all `ε, r > 0` there are later heights `b_n` at which, for
infinitely many `n`, the action exceeds `A_H(y)` by less than `ε`, and `u_n(b_n - r, 0)` is within
`ε` of `z(0)` for an orbit `z`, then `z = y`. -/
private theorem eq_of_neck (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    {z : ℝ → V} (hzper : Periodic z 1)
    (hz : ∀ t, HasDerivAt z (ω.hamiltonianVectorField (H t) (z t)) t)
    (hb : ∀ ε > 0, ∀ r > 0, ∃ b : ℕ → ℝ, ∃ᶠ n in atTop, b n ∈ S n ∧ τ n ≤ b n - r ∧
      ω.hamiltonianAction H (fun t ↦ u n (b n, t)) < ω.hamiltonianAction H y + ε ∧
      dist (u n (b n - r, 0)) (z 0) < ε) : z = y := by
  obtain ⟨ε, hε, hiso⟩ :=
    ω.exists_pos_forall_eq_of_isNondegenerateFixedPt hL hy (hnd y hyper hy hyK)
  obtain ⟨δ, hδ, r, hr, η, hη, hneck⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le (hH.of_le (by simp)) hHper
      isOpen_univ (hJ.of_le (by simp)).contDiffOn hJper hK (subset_univ _) hJt hL hnd hyper hy hyK
      (half_pos hε)
  obtain ⟨b, hb⟩ := hb (min (δ / 2) (ε / 2)) (by positivity) r hr
  obtain ⟨n, ⟨hbS, hτb, hAb, hbz⟩, hτS, hyτ, hAτ⟩ := (hb.and_eventually ((hτ (-r)).and
    ((huy.eventually (Metric.ball_mem_nhds _ hη)).and ((hAy (-r)).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos hδ))))))).exists
  rw [← sub_eq_add_neg] at hτS hAτ
  have h := (hneck (hS n) (hSc n) ((hu n).contDiffOn_nat 3) (hu n).periodic (hu n).mem
    (fun w hw ↦ (hu n).isComplexLinearMap w ⟨hw.1, mem_univ _⟩) (a := τ n - r) (b := b n)
    ((hSc n).out hτS hbS) (by linarith)
    (by linarith [min_le_left (δ / 2) (ε / 2)]) (τ n)
    ⟨by linarith, hτb⟩ hyτ (c := b n - r) (d := b n - r) (by linarith) le_rfl).1
    (b n - r, 0) ⟨⟨le_rfl, le_rfl⟩, le_rfl, zero_le_one⟩
  refine hiso z hzper hz ?_
  rw [← dist_eq_norm] at h
  linarith [dist_triangle_left (z 0) (y 0) (u n (b n - r, 0)), min_le_right (δ / 2) (ε / 2)]

/-- **Necks do not pass near two orbits of the same action.** Let `H` be smooth and one-periodic,
with globally Lipschitz suspended Hamiltonian vector field, so that its evolution is defined, and
let `J` be smooth, one-periodic and tamed by `ω` on the compact set `K`, in which all one-periodic
orbits of `H` are nondegenerate. Let `u_n` be Floer necks in `K` over open intervals `S_n`, of
energy at most `E`, that pass near the one-periodic orbit `y` in `K` at the heights `τ_n` and near
the one-periodic orbit `x` in `K` at the heights `ρ_n`: the points `u_n(τ_n, 0)` tend to `y(0)`,
the actions of the loops `u_n(τ_n + r, ·)` to `A_H(y)` for every `r`, and `τ_n + r ∈ S_n` for large
`n`; similarly for `x`. If `A_H(y) = A_H(x)`, then `y = x`. -/
theorem eq_of_hamiltonianAction_eq (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxK : ∀ t, x t ∈ K) (hρ : ∀ r, ∀ᶠ n in atTop, ρ n + r ∈ S n)
    (hux : Tendsto (fun n ↦ u n (ρ n, 0)) atTop (𝓝 (x 0)))
    (hAx : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (heq : ω.hamiltonianAction H y = ω.hamiltonianAction H x) : y = x := by
  -- The heights `ρ_n` are above the `τ_n` infinitely often, or below them eventually.
  have key {x y : ℝ → V} {τ ρ : ℕ → ℝ} (hyper : Periodic y 1)
      (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
      (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
      (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
      (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
        (𝓝 (ω.hamiltonianAction H y)))
      (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
      (hρ : ∀ r, ∀ᶠ n in atTop, ρ n + r ∈ S n)
      (hux : Tendsto (fun n ↦ u n (ρ n, 0)) atTop (𝓝 (x 0)))
      (hAx : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + r, t))) atTop
        (𝓝 (ω.hamiltonianAction H x)))
      (heq : ω.hamiltonianAction H y = ω.hamiltonianAction H x) (h : ∃ᶠ n in atTop, τ n ≤ ρ n) :
      x = y := by
    refine eq_of_neck hH hHper hJ hJper hK hJt hL hnd hS hu hyper hy hyK hτ huy hAy hxper hx
      fun ε hε r _ ↦ ⟨fun n ↦ ρ n + r, ?_⟩
    refine (h.and_eventually ((hρ r).and (((hAx r).eventually
      (gt_mem_nhds (heq.symm.trans_lt (lt_add_of_pos_right _ hε)))).and
        (hux.eventually (Metric.ball_mem_nhds _ hε))))).mono fun n hn ↦ ?_
    simpa using ⟨hn.2.1, hn.1, hn.2.2.1, hn.2.2.2⟩
  by_cases h : ∃ᶠ n in atTop, τ n ≤ ρ n
  · exact (key hyper hy hyK hτ huy hAy hxper hx hρ hux hAx heq h).symm
  · refine key hxper hx hxK hρ hux hAx hyper hy hτ huy hAy heq.symm (Eventually.frequently ?_)
    exact (not_frequently.1 h).mono fun n hn ↦ (not_le.1 hn).le

omit hH hHper hJ hJper hJt hS hSc in
/-- **A level just above an orbit.** There is a value `c > A_H(y)` below the action of every orbit
in `K` whose action exceeds `A_H(y)`. -/
private theorem exists_lt_forall_lt_hamiltonianAction (y : ℝ → V) :
    ∃ c, ω.hamiltonianAction H y < c ∧ ∀ z : ℝ → V, Periodic z 1 →
      (∀ t, HasDerivAt z (ω.hamiltonianVectorField (H t) (z t)) t) → (∀ t, z t ∈ K) →
      ω.hamiltonianAction H y < ω.hamiltonianAction H z → c < ω.hamiltonianAction H z := by
  have hfin := (ω.finite_periodicOrbitsIn hL hK hnd).image (ω.hamiltonianAction H)
  obtain ⟨c, hyc, hc⟩ := (Set.finite_singleton (ω.hamiltonianAction H y)).exists_between'
    (hfin.inter_of_left (Ioi _)) (by rintro _ rfl b hb; exact hb.2)
  exact ⟨c, hyc _ rfl, fun z hzper hz hzK h ↦
    hc _ ⟨⟨z, mem_periodicOrbitsIn.2 ⟨hzper, hz, hzK⟩, rfl⟩, h⟩⟩

omit hnd hL hHper hJ hJper hK in
/-- **Heights of a given action.** If the necks `u_n` have actions near `A` in every bounded window
around the heights `τ_n` and near `A'` in every bounded window around the heights `ρ_n`, and
`A < c < A'`, then for large `n` they have action `c` at heights `σ_n` with `σ_n - τ_n → ∞` and
`ρ_n - σ_n → ∞`. -/
private theorem exists_eventually_hamiltonianAction_eq
    (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n)) (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
    (hρ : ∀ r, ∀ᶠ n in atTop, ρ n + r ∈ S n) {A A' c : ℝ}
    (hA : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop (𝓝 A))
    (hA' : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + r, t))) atTop (𝓝 A'))
    (hAc : A < c) (hcA' : c < A') :
    ∃ σ : ℕ → ℝ, (∀ᶠ n in atTop, ω.hamiltonianAction H (fun t ↦ u n (σ n, t)) = c) ∧
      (∀ r, ∀ᶠ n in atTop, τ n + r < σ n) ∧ ∀ r, ∀ᶠ n in atTop, σ n < ρ n + r := by
  have hmono (n : ℕ) := (hu n).monotoneOn_hamiltonianAction (hS n) (hH.of_le (by simp)) hJt
  have hσ : ∀ᶠ n in atTop, ∃ σ ∈ S n, ω.hamiltonianAction H (fun t ↦ u n (σ, t)) = c := by
    filter_upwards [hτ 0, hρ 0, (hA 0).eventually (gt_mem_nhds hAc),
      (hA' 0).eventually (lt_mem_nhds hcA')] with n hn hn' hAn hAn'
    exact ω.exists_hamiltonianAction_slice_eq hH.continuous ((hu n).contDiffOn_nat 1) hn hn' hAn.le
      hAn'.le
  obtain ⟨σ, hσ⟩ := hσ.choice
  refine ⟨σ, hσ.mono fun _ h ↦ h.2, fun r ↦ ?_, fun r ↦ ?_⟩
  · filter_upwards [hσ, (hA r).eventually (gt_mem_nhds hAc), hτ r] with n hn hAn hτn
    exact (hmono n).reflect_lt hτn hn.1 (hAn.trans_eq hn.2.symm)
  · filter_upwards [hσ, (hA' r).eventually (lt_mem_nhds hcA'), hρ r] with n hn hAn hρn
    exact (hmono n).reflect_lt hn.1 hρn (hn.2.trans_lt hAn)

omit hHper hJ hJper hK hL hnd in
/-- **The actions of a limit in the middle of the necks.** If the actions of the necks `u_n` at the
heights `τ_n` tend to `A`, those at the heights `ρ_n` to `A'`, and those at the heights `s + σ_n`
to `α(s)` for every `s`, where `σ_n - τ_n → ∞` and `ρ_n - σ_n → ∞`, then `α` takes values in
`[A, A']`. -/
private theorem hamiltonianAction_mem_Icc_of_tendsto
    (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n)) {σ : ℕ → ℝ}
    (hσ : ∀ r, ∀ᶠ n in atTop, σ n + r ∈ S n)
    (hτ : ∀ᶠ n in atTop, τ n + 0 ∈ S n) (hρ : ∀ᶠ n in atTop, ρ n + 0 ∈ S n)
    (hτσ : ∀ r, ∀ᶠ n in atTop, τ n + r < σ n) (hσρ : ∀ r, ∀ᶠ n in atTop, σ n < ρ n + r)
    {A A' : ℝ} {α : ℝ → ℝ}
    (hA : Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + 0, t))) atTop (𝓝 A))
    (hA' : Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + 0, t))) atTop (𝓝 A'))
    (hα : ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s + σ n, t))) atTop (𝓝 (α s)))
    (s : ℝ) : α s ∈ Icc A A' := by
  have hmono (n : ℕ) := (hu n).monotoneOn_hamiltonianAction (hS n) (hH.of_le (by simp)) hJt
  refine ⟨le_of_tendsto_of_tendsto hA (hα s) ?_, le_of_tendsto_of_tendsto (hα s) hA' ?_⟩
  · filter_upwards [hτσ (-s), hτ, hσ s] with n hn hτn hσn
    exact hmono n hτn (by rwa [add_comm]) (by linarith)
  · filter_upwards [hσρ (-s), hρ, hσ s] with n hn hρn hσn
    exact hmono n (by rwa [add_comm]) hρn (by linarith)

/-- **No neck between consecutive cylinders.** Suppose that the necks `u_n` pass near the orbit `y`
at the heights `τ_n`, and that at heights `σ_n` with `σ_n - τ_n → ∞` they converge to a connecting
trajectory `g` starting at `y₀`. If `y₀` and `y` have the same action, then `y₀ = y`. -/
private theorem eq_of_tendsto_comp_add (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y))) {σ : ℕ → ℝ} (hσ : ∀ r, ∀ᶠ n in atTop, σ n + r ∈ S n)
    (hτσ : ∀ r, ∀ᶠ n in atTop, τ n + r < σ n) {y₀ y₁ : ℝ → V} {g : ℝ × ℝ → V}
    (hy₀ : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t)
    (hg : ω.IsConnectingTrajectory H J K y₀ y₁ g)
    (hgu : ∀ s, Tendsto (fun n ↦ u n (s + σ n, 0)) atTop (𝓝 (g (s, 0))))
    (hAg : ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s + σ n, t))) atTop
      (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t)))))
    (hA : ω.hamiltonianAction H y₀ = ω.hamiltonianAction H y) : y₀ = y := by
  have hA₀ := hg.tendsto_hamiltonianAction_atBot (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK
    hJt hy₀
  refine eq_of_neck hH hHper hJ hJper hK hJt hL hnd hS hu hyper hy hyK hτ huy hAy hg.left_periodic
    hy₀ fun ε hε r _ ↦ ?_
  obtain ⟨s, hsA, hsy⟩ := ((hA₀.eventually (gt_mem_nhds (hA.trans_lt (lt_add_of_pos_right _ hε)))
    ).and (((hg.tendstoUniformly_atBot.tendsto_at 0).comp
      (tendsto_atBot_add_const_right _ (-r) tendsto_id)).eventually
        (Metric.ball_mem_nhds _ hε))).exists
  refine ⟨fun n ↦ s + σ n, Eventually.frequently ?_⟩
  filter_upwards [hσ s, hτσ (r - s), (hAg s).eventually (gt_mem_nhds hsA),
    (hgu (s + -r)).eventually (Metric.isOpen_ball.mem_nhds hsy)] with n h₀ h₁ h₂ h₃
  refine ⟨by rwa [add_comm], by linarith, h₂, ?_⟩
  rwa [show s + σ n - r = s + -r + σ n by ring]

omit hL hnd hJper in
/-- **Heights beyond a trajectory broken off.** Suppose that at the heights `σ_n` the necks `u_n`
converge, together with the actions of their loops, to a connecting trajectory `g` that ends at the
orbit `y₁`. Then the `u_n` pass near `y₁` at some heights. -/
private theorem exists_heights_of_tendsto_comp_add (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n))
    {σ : ℕ → ℝ} (hσ : ∀ r, ∀ᶠ n in atTop, σ n + r ∈ S n) {y₀ y₁ : ℝ → V} {g : ℝ × ℝ → V}
    (hy₁ : ∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t)
    (hg : ω.IsConnectingTrajectory H J K y₀ y₁ g)
    (hgu : ∀ s, Tendsto (fun n ↦ u n (s + σ n, 0)) atTop (𝓝 (g (s, 0))))
    (hAg : ∀ s, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s + σ n, t))) atTop
      (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t))))) :
    ∃ τ : ℕ → ℝ, (∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n) ∧
      Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y₁ 0)) ∧
      ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
        (𝓝 (ω.hamiltonianAction H y₁)) := by
  -- The heights `σ_n` are eventually farther than `κ_n → ∞` from the upper end of `S_n`.
  obtain ⟨κ, hκ, hκS⟩ := exists_tendsto_atTop_of_forall_eventually fun j : ℕ ↦ hσ j
  obtain ⟨ρ, hρ, hκρ, hρy, hρA⟩ :=
    exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add (b := 0)
      (p := fun n s ↦ u n (s + σ n, 0)) (q := fun s ↦ g (s, 0))
      (α := fun n s ↦ ω.hamiltonianAction H (fun t ↦ u n (s + σ n, t)))
      (tendsto_natCast_atTop_atTop.comp hκ) (fun s _ ↦ hgu s) (fun s _ ↦ hAg s)
      (by
        filter_upwards [hσ 0, hκS] with n h₀ h₁ s hs s' hs' hss'
        have hmem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (κ n)) : s + σ n ∈ S n :=
          (hSc n).out h₀ h₁ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (hu n).monotoneOn_hamiltonianAction (hS n) (hH.of_le (by simp)) hJt (hmem hs)
          (hmem hs') (by linarith))
      (hg.tendstoUniformly_atTop.tendsto_at 0)
      (hg.tendsto_hamiltonianAction_atTop (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK hJt
        hy₁)
  refine ⟨fun n ↦ ρ n + σ n, fun r ↦ ?_, hρy, fun r ↦ (hρA r).congr fun n ↦ by
    rw [add_right_comm]⟩
  filter_upwards [hσ 0, hκS, hρ.eventually_ge_atTop (-r), hκρ.eventually_ge_atTop r]
    with n h₀ h₁ h₂ h₃
  simp only [comp_apply] at h₃
  exact (hSc n).out h₀ h₁ ⟨by linarith, by linarith⟩

/-- **The first trajectory in a long neck.** Let `H` be smooth and one-periodic, with globally
Lipschitz suspended Hamiltonian vector field, so that its evolution is defined, and let `J` be
smooth, one-periodic and tamed by `ω` on the compact set `K`, in which all one-periodic orbits of
`H` are nondegenerate. Let `u_n` be Floer necks in `K` over open intervals `S_n`, of energy at most
`E`, that pass near the one-periodic orbit `y` in `K` at the heights `τ_n`: the points `u_n(τ_n, 0)`
tend to `y(0)`, the actions of the loops `u_n(τ_n + r, ·)` to `A_H(y)` for every `r`, and
`τ_n + r ∈ S_n` for large `n`. Let `x` be a one-periodic orbit in `K` such that the actions of the
loops `u_n(ρ_n + r, ·)` tend to `A_H(x)` for every `r`, with `ρ_n + r ∈ S_n` for large `n`; the
points `u_n(ρ_n, 0)` need not converge.

If `A_H(y) < A_H(x)`, then there are an orbit `y₁` with `A_H(y) < A_H(y₁) ≤ A_H(x)`, a connecting
trajectory `g` in `K` from `y` to `y₁`, and heights `σ_n` such that, along a subsequence,
`σ_n - τ_n → ∞` and `ρ_n - σ_n → ∞`, so that `σ_n + r ∈ S_n` for large `n`, for every `r`, and the
translates `u_n(· + (σ_n, 0))` converge to `g` in `C¹`, locally uniformly on the plane. Along this
subsequence the necks pass near `y₁`. -/
theorem exists_subseq_isConnectingTrajectory_of_hamiltonianAction_lt
    (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxK : ∀ t, x t ∈ K) (hρ : ∀ r, ∀ᶠ n in atTop, ρ n + r ∈ S n)
    (hAx : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hlt : ω.hamiltonianAction H y < ω.hamiltonianAction H x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      (∀ r, ∀ᶠ n in atTop, τ (φ n) + r < σ n) ∧ (∀ r, ∀ᶠ n in atTop, σ n < ρ (φ n) + r) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory H J K y y₁ g ∧
      ω.hamiltonianAction H y < ω.hamiltonianAction H y₁ ∧
      ω.hamiltonianAction H y₁ ≤ ω.hamiltonianAction H x ∧
      TendstoLocallyUniformly (fun n z ↦ u (φ n) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (u (φ n)) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      ∃ τ' : ℕ → ℝ, (∀ r, ∀ᶠ n in atTop, τ' n + r ∈ S (φ n)) ∧
        Tendsto (fun n ↦ u (φ n) (τ' n, 0)) atTop (𝓝 (y₁ 0)) ∧
        ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u (φ n) (τ' n + r, t))) atTop
          (𝓝 (ω.hamiltonianAction H y₁)) := by
  obtain ⟨c, hyc, hreg⟩ := exists_lt_forall_lt_hamiltonianAction hK hL hnd y
  -- The necks have action `c` at heights `σ_n`, infinitely far above `τ_n` and below `ρ_n`.
  obtain ⟨σ, hσ, hτσ, hσρ⟩ := exists_eventually_hamiltonianAction_eq hH hJt hS hu hτ hρ hAy hAx
    hyc (hreg x hxper hx hxK hlt)
  have hσS (r : ℝ) : ∀ᶠ n in atTop, σ n + r ∈ S n := by
    filter_upwards [hτ 0, hρ 0, hτσ (-r), hσρ (-r)] with n h₀ h₁ h₂ h₃
    exact (hSc n).out h₀ h₁ ⟨by linarith, by linarith⟩
  obtain ⟨φ, hφ, g, hg, hgper, hgK, hgfl, hgE, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_add hH hHper hJ hK hJt hu hσS
  obtain ⟨y₀, y₁, hy₀, hy₁, hgc⟩ := exists_isConnectingTrajectory_of_lintegral_ne_top
    (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hJper hK hJt hL hnd hg hgper hgK hgfl
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgE)
  have hφt := hφ.tendsto_atTop
  have hAg := tendsto_hamiltonianAction_comp_add hH hHper hJ hK hJt (S := fun n ↦ S (φ n))
    (.of_forall fun n ↦ hu (φ n)) (fun r ↦ hφt.eventually (hσS r)) hconv
  have hgu (s : ℝ) : Tendsto (fun n ↦ u (φ n) (s + σ (φ n), 0)) atTop (𝓝 (g (s, 0))) := by
    simpa using hconv.tendsto_at (s, 0)
  have hA₀ := hgc.tendsto_hamiltonianAction_atBot (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK
    hJt hy₀
  have hA₁ := hgc.tendsto_hamiltonianAction_atTop (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK
    hJt hy₁
  have hgc₀ : ω.hamiltonianAction H (fun t ↦ g (0, t)) = c :=
    tendsto_nhds_unique (hAg 0) (tendsto_const_nhds.congr' ((hφt.eventually hσ).mono fun n hn ↦ by
      simpa using hn.symm))
  obtain ⟨hle₀, hle₁⟩ := hgc₀ ▸ hgc.hamiltonianAction_mem_Icc (hH.of_le (by simp)) hHper
    (hJ.of_le (by simp)) hK hJt hy₀ hy₁ 0
  have hyx := hamiltonianAction_mem_Icc_of_tendsto hH hJt (fun n ↦ hS (φ n)) (fun n ↦ hu (φ n))
    (fun r ↦ hφt.eventually (hσS r)) (hφt.eventually (hτ 0)) (hφt.eventually (hρ 0))
    (fun r ↦ hφt.eventually (hτσ r)) (fun r ↦ hφt.eventually (hσρ r)) ((hAy 0).comp hφt)
    ((hAx 0).comp hφt) hAg
  have hy₁c : c < ω.hamiltonianAction H y₁ :=
    hreg _ hgc.right_periodic hy₁ (hgc.right_mem hK.isClosed) (hyc.trans_le hle₁)
  have hy₀A : ω.hamiltonianAction H y₀ = ω.hamiltonianAction H y := by
    refine (ge_of_tendsto' hA₀ fun s ↦ (hyx s).1).antisymm' (not_lt.1 fun h ↦ ?_)
    exact (hreg _ hgc.left_periodic hy₀ (hgc.left_mem hK.isClosed) h).not_ge hle₀
  -- The part of the neck between `y` and `g` has vanishing action, so `g` starts at `y`.
  obtain rfl : y₀ = y := eq_of_tendsto_comp_add hH hHper hJ hJper hK hJt hL hnd
    (fun n ↦ hS (φ n)) (fun n ↦ hu (φ n)) hyper hy hyK (fun r ↦ hφt.eventually (hτ r))
    (huy.comp hφt) (fun r ↦ (hAy r).comp hφt) (fun r ↦ hφt.eventually (hσS r))
    (fun r ↦ hφt.eventually (hτσ r)) hy₀ hgc hgu hAg hy₀A
  exact ⟨φ, fun n ↦ σ (φ n), y₁, g, hφ, fun r ↦ hφt.eventually (hτσ r),
    fun r ↦ hφt.eventually (hσρ r), hy₁, hgc, hyc.trans hy₁c,
    le_of_tendsto' hA₁ fun s ↦ (hyx s).2, hconv, hdconv,
    exists_heights_of_tendsto_comp_add hH hHper hJ hK hJt (fun n ↦ hS (φ n)) (fun n ↦ hu (φ n))
      (fun r ↦ hφt.eventually (hσS r)) hy₁ hgc hgu hAg⟩

/-- **Chains of Floer trajectories in long necks.** Let `H` be smooth and one-periodic, with
globally Lipschitz suspended Hamiltonian vector field, so that its evolution is defined, and let `J`
be smooth, one-periodic and tamed by `ω` on the compact set `K`, in which all one-periodic orbits of
`H` are nondegenerate. Let `u_n` be Floer necks in `K` over open intervals `S_n`, of energy at most
`E`. Suppose that they pass near the one-periodic orbit `y` in `K` at the heights `τ_n` and near
the one-periodic orbit `x` in `K` at the heights `ρ_n`: the points `u_n(τ_n, 0)` tend to `y(0)`,
the actions of the loops `u_n(τ_n + r, ·)` to `A_H(y)` for every `r`, and `τ_n + r ∈ S_n` for large
`n`; similarly for `x`.

If `A_H(y) ≤ A_H(x)`, then `y` and `x` are joined by a finite, possibly empty, chain of connecting
trajectories in `K` between one-periodic orbits, along each of which the action increases
strictly. -/
theorem reflTransGen_isActionIncreasingConnection
    (hu : ∀ n, ω.IsFloerNeck H J K E (S n) (u n))
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K) (hτ : ∀ r, ∀ᶠ n in atTop, τ n + r ∈ S n)
    (huy : Tendsto (fun n ↦ u n (τ n, 0)) atTop (𝓝 (y 0)))
    (hAy : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (τ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxK : ∀ t, x t ∈ K) (hρ : ∀ r, ∀ᶠ n in atTop, ρ n + r ∈ S n)
    (hux : Tendsto (fun n ↦ u n (ρ n, 0)) atTop (𝓝 (x 0)))
    (hAx : ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + r, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hle : ω.hamiltonianAction H y ≤ ω.hamiltonianAction H x) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) y x := by
  have hfin := (ω.finite_periodicOrbitsIn hL hK hnd).image (ω.hamiltonianAction H)
  set Λ := ω.hamiltonianAction H '' ω.periodicOrbitsIn H K
  -- Induct on the number of orbit actions in `(A_H(y), A_H(x)]`.
  induction hm : (Λ ∩ Ioc (ω.hamiltonianAction H y) (ω.hamiltonianAction H x)).ncard
    using Nat.strong_induction_on generalizing u S y τ ρ with
  | ind m ih =>
  obtain heq | hlt := hle.eq_or_lt
  · obtain rfl := eq_of_hamiltonianAction_eq hH hHper hJ hJper hK hJt hL hnd hS hu hyper hy hyK hτ
      huy hAy hxper hx hxK hρ hux hAx heq
    exact .refl
  obtain ⟨φ, σ, y₁, g, hφ, -, -, hy₁, hg, hyy₁, hy₁x, -, -, τ', hτ', huy₁, hAy₁⟩ :=
    exists_subseq_isConnectingTrajectory_of_hamiltonianAction_lt hH hHper hJ hJper hK hJt hL hnd hS
      hu hyper hy hyK hτ huy hAy hxper hx hxK hρ hAx hlt
  have hφt := hφ.tendsto_atTop
  refine .head (hg.isActionIncreasingConnection hy hy₁ hyy₁) (ih _ ?_ (fun n ↦ hS (φ n))
    (fun n ↦ hu (φ n)) hg.right_periodic hy₁ (hg.right_mem hK.isClosed) hτ' huy₁ hAy₁
    (fun r ↦ hφt.eventually (hρ r)) (hux.comp hφt) (fun r ↦ (hAx r).comp hφt) hy₁x rfl)
  rw [← hm]
  refine Set.ncard_lt_ncard (ssubset_iff_exists.2 ⟨inter_subset_inter_right _
    (Ioc_subset_Ioc_left hyy₁.le), _, ⟨⟨y₁, mem_periodicOrbitsIn.2 ⟨hg.right_periodic, hy₁,
      hg.right_mem hK.isClosed⟩, rfl⟩, hyy₁, hy₁x⟩, fun h ↦ h.2.1.false⟩) (hfin.inter_of_left _)

end TauCeti.SymplecticForm.IsFloerNeck

namespace TauCeti.SymplecticForm.IsFloerNeck

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {S E : ℝ} {R : ℕ → ℝ} {L : ℝ≥0} {w : ℕ → ℝ × ℝ → V} {u v : ℝ × ℝ → V}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hB : IsCompact B) (hJt : ∀ t, ∀ x ∈ B, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
include hH hHper hJ hJper hB hJt hL hnd

/-- **Chains of Floer trajectories in necks of growing length.** Let `H`, `J` and `B` be as in
`TauCeti.SymplecticForm.IsFloerNeck.reflTransGen_isActionIncreasingConnection`, and let `w_n` be
Floer necks in `B` of energy at most `E` over `(S - R_n, R_n - S)`, with `R_n → ∞`. Suppose that
`w_n(s - R_n, 0) → u(s, 0)` and that the actions of the loops `w_n(s - R_n, ·)` tend to those of
`u(s, ·)`, for every `s > S`, where `u(s, 0) → y(0)` and the actions of the loops of `u` tend to
`A_H(y)` as `s → ∞`, for a one-periodic orbit `y` in `B`. Suppose the same of the translates
`w_n(s + R_n, ·)` and a map `v`, for every `s < -S`, with a one-periodic orbit `y'` in `B` at
`s → -∞`. Then `y` and `y'` are joined by a finite, possibly empty, chain of connecting trajectories
in `B`, along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendsto
    (hw : ∀ n, ω.IsFloerNeck H J B E (Ioo (S - R n) (R n - S)) (w n)) (hR : Tendsto R atTop atTop)
    (y y' : ω.periodicOrbitsIn H B)
    (hwu : ∀ s, S < s → Tendsto (fun n ↦ w n (s - R n, 0)) atTop (𝓝 (u (s, 0))))
    (hAwu : ∀ s, S < s →
      Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (s - R n, t)) atTop
        (𝓝 (ω.hamiltonianAction H fun t ↦ u (s, t))))
    (hwv : ∀ s, s < -S → Tendsto (fun n ↦ w n (s + R n, 0)) atTop (𝓝 (v (s, 0))))
    (hAwv : ∀ s, s < -S →
      Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (s + R n, t)) atTop
        (𝓝 (ω.hamiltonianAction H fun t ↦ v (s, t))))
    (huy : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (y.val 0)))
    (hAuy : Tendsto (fun s ↦ ω.hamiltonianAction H fun t ↦ u (s, t)) atTop
      (𝓝 (ω.hamiltonianAction H y.val)))
    (hvy : Tendsto (fun s ↦ v (s, 0)) atBot (𝓝 (y'.val 0)))
    (hAvy : Tendsto (fun s ↦ ω.hamiltonianAction H fun t ↦ v (s, t)) atBot
      (𝓝 (ω.hamiltonianAction H y'.val))) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y.val y'.val := by
  have hmono (n : ℕ) := (hw n).monotoneOn_hamiltonianAction isOpen_Ioo (hH.of_le (by simp)) hJt
  -- Heights `ρ_n - R_n` at which the necks are close to `y`, and `R_n - ρ'_n` close to `y'`.
  obtain ⟨ρ, hρ, hRρ, hρy, hAρ⟩ := exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add
    (b := S) hR hwu hAwu
    (by
      filter_upwards [hR.eventually_ge_atTop S] with n hn s hs s' hs' hss'
      exact hmono n ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by linarith)) huy hAuy
  obtain ⟨ρ', hρ', hRρ', hρy', hAρ'⟩ := exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add
    (b := S) hR (fun s hs ↦ hwv (-s) (neg_lt_neg hs))
    (fun s hs ↦ (hAwv (-s) (neg_lt_neg hs)).neg)
    (by
      filter_upwards [hR.eventually_ge_atTop S] with n hn s hs s' hs' hss'
      exact neg_le_neg (hmono n ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)))
    (hvy.comp tendsto_neg_atTop_atBot) (hAvy.comp tendsto_neg_atTop_atBot).neg
  have hAy (r : ℝ) : Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (ρ n - R n + r, t)) atTop
      (𝓝 (ω.hamiltonianAction H y.val)) :=
    (hAρ r).congr fun n ↦ by simp only [add_sub_right_comm]
  have hAy' (r : ℝ) : Tendsto (fun n ↦ ω.hamiltonianAction H fun t ↦ w n (-ρ' n + R n + r, t))
      atTop (𝓝 (ω.hamiltonianAction H y'.val)) := by
    have hs (n : ℕ) : -(ρ' n + -r) + R n = -ρ' n + R n + r := by ring
    simpa only [neg_neg, hs] using (hAρ' (-r)).neg
  have hτ (r : ℝ) : ∀ᶠ n in atTop, ρ n - R n + r ∈ Ioo (S - R n) (R n - S) := by
    filter_upwards [hρ.eventually_gt_atTop (S - r), hRρ.eventually_gt_atTop (r + S),
      hR.eventually_ge_atTop 0] with n h₁ h₂ h₃
    exact ⟨by linarith, by linarith⟩
  have hσ (r : ℝ) : ∀ᶠ n in atTop, -ρ' n + R n + r ∈ Ioo (S - R n) (R n - S) := by
    filter_upwards [hρ'.eventually_gt_atTop (S + r), hRρ'.eventually_gt_atTop (S - r),
      hR.eventually_ge_atTop 0] with n h₁ h₂ h₃
    exact ⟨by linarith, by linarith⟩
  refine reflTransGen_isActionIncreasingConnection hH hHper hJ hJper hB hJt hL hnd
    (fun _ ↦ isOpen_Ioo) hw (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
    (periodicOrbitsIn.apply_mem y) hτ hρy hAy (periodicOrbitsIn.periodic y')
    (periodicOrbitsIn.hasDerivAt y') (periodicOrbitsIn.apply_mem y') hσ hρy' hAy'
    (le_of_tendsto_of_tendsto (hAy 0) (hAy' 0) ?_)
  filter_upwards [hτ 0, hσ 0, hRρ.eventually_ge_atTop 0, hRρ'.eventually_ge_atTop 0]
    with n h₁ h₂ h₃ h₄
  exact hmono n h₁ h₂ (by linarith)

end TauCeti.SymplecticForm.IsFloerNeck
