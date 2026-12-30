/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Neck
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Geometry.Symplectic.Floer.Cylinder.Chain
import TauCeti.Topology.MetricSpace.DiagonalHeights
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Chains of Floer trajectories broken off half-cylinders

Let `H` be a smooth one-periodic Hamiltonian on a symplectic vector space `(V, ω)` and `J` a smooth
one-periodic family of almost complex structures, tamed by `ω` on a compact set `K` in which all
one-periodic orbits of `H` are nondegenerate. Suppose also that the suspended Hamiltonian vector
field of `H` is globally Lipschitz, so that its evolution is defined on all of `V`. Let `u_n` be
solutions of the Floer equation on the half-cylinder `(a, ∞) × ℝ`, with values in `K`, of energy at
most `E`, all converging to the same orbit `x` at `s → ∞`
(`TauCeti.SymplecticForm.IsFloerHalfCylinder`). These are the ends of a sequence of solutions on a
punctured surface, such as a pair of pants, read in a cylindrical chart.

If the `u_n` converge on the half-cylinder to a solution `v`, the end `y` of `v` need not be `x`.
This file proves that the difference is made up of Floer trajectories: `y` and `x` are joined by a
finite chain of connecting trajectories in `K`, along each of which the action increases strictly
(`TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_tendsto`, with the links
`TauCeti.SymplecticForm.IsActionIncreasingConnection`). In particular `y = x` if no trajectory can
break off, for instance for reasons of index.

A half-cylinder is a Floer neck over the heights `(a, ∞)`
(`TauCeti.SymplecticForm.IsFloerHalfCylinder.isFloerNeck`). The `u_n` pass near `y` at heights
`τ_n → ∞` which grow slowly, and near `x` at heights which grow fast, so the chain is that of
`TauCeti.SymplecticForm.IsFloerNeck.reflTransGen_isActionIncreasingConnection`, where it is found
one link at a time.

## Main results

* `TauCeti.SymplecticForm.IsFloerHalfCylinder.isFloerNeck`: a half-cylinder is a neck.
* `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne`: if
  the end `y` of the limit is not `x`, translates of the half-cylinders converge in `C¹` to the
  first trajectory of the chain, which starts at `y`.
* `TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_tendsto`: the chain of
  connecting trajectories from the end of the limit to the common end of the sequence.
* `TauCeti.SymplecticForm.IsFloerHalfCylinder.tendstoLocallyUniformly_fderiv_comp_add`: pointwise
  convergence of translates of half-cylinders at heights tending to infinity gives locally uniform
  convergence of their derivatives.
* `TauCeti.SymplecticForm.IsFloerHalfCylinder.tendsto_hamiltonianAction_comp_add`: if translates of
  half-cylinders at heights tending to infinity converge locally uniformly, then the actions of
  their loops converge.
* `TauCeti.SymplecticForm.exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add`: a connecting
  trajectory from `x₀` to `x₁ ≠ x₀` that is a limit of such translates is unique up to translation.

## References

* A. Floer, *Morse theory for Lagrangian intersections*, J. Differential Geom. **28** (1988),
  513–547, on the convergence of sequences of trajectories to broken trajectories.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the breaking of trajectories at the ends of a punctured surface.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

namespace IsFloerHalfCylinder

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}

/-- A Floer half-cylinder on `(a, ∞) × ℝ` is a Floer neck over the heights `(a, ∞)`. -/
theorem isFloerNeck (h : ω.IsFloerHalfCylinder H J K E a x u) :
    ω.IsFloerNeck H J K E (Ioi a) u where
  contDiffOn := h.contDiffOn
  periodic := h.periodic
  mem := h.mem
  isComplexLinearMap := h.isComplexLinearMap
  setLIntegral_floerEnergyDensity_le := h.setLIntegral_floerEnergyDensity_le

end NormedSpace

section Data

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a : ℝ} {x : ℝ → V} {u : ℝ × ℝ → V}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
include hH hHper hJ hK hJt

/-- **Translates of half-cylinders that converge pointwise converge in `C¹`.** Let `u_k` be, for
large `k`, Floer half-cylinders on `(a, ∞) × ℝ` with energy at most `E` in a compact set, all with
the end `x`, and let `σ_k → ∞`, along a countably generated filter. If the translates
`u_k(· + (σ_k, 0))` converge pointwise to a map `v`, then their derivatives converge to that of `v`,
locally uniformly on the plane. -/
theorem tendstoLocallyUniformly_fderiv_comp_add {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → ℝ × ℝ → V}
    (hu : ∀ᶠ k in l, ω.IsFloerHalfCylinder H J K E a x (u k)) {σ : ι → ℝ}
    (hσ : Tendsto σ l atTop) {v : ℝ × ℝ → V}
    (hv : ∀ z, Tendsto (fun k ↦ u k (z + (σ k, 0))) l (𝓝 (v z))) :
    TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (u k) (z + (σ k, 0))) (fderiv ℝ v) l :=
  IsFloerNeck.tendstoLocallyUniformly_fderiv_comp_add hH hHper hJ hK hJt (S := fun _ ↦ Ioi a)
    (hu.mono fun _ h ↦ h.isFloerNeck)
    (fun r ↦ (hσ.eventually_gt_atTop (a - r)).mono fun _ hk ↦ sub_lt_iff_lt_add.1 hk) hv

/-- **Convergence of the actions of translates.** Let `u_k` be, for large `k`, Floer half-cylinders
on `(a, ∞) × ℝ` with energy at most `E` in a compact set, all with the end `x`, and let `σ_k → ∞`.
If the translates `u_k(· + (σ_k, 0))` converge locally uniformly to a map `g`, then the actions of
their loops converge to those of the loops of `g`. -/
theorem tendsto_hamiltonianAction_comp_add {ι : Type*} {l : Filter ι}
    {u : ι → ℝ × ℝ → V} (hu : ∀ᶠ k in l, ω.IsFloerHalfCylinder H J K E a x (u k)) {σ : ι → ℝ}
    (hσ : Tendsto σ l atTop) {g : ℝ × ℝ → V}
    (hug : TendstoLocallyUniformly (fun k z ↦ u k (z + (σ k, 0))) g l) (s : ℝ) :
    Tendsto (fun k ↦ ω.hamiltonianAction H fun t ↦ u k (s + σ k, t)) l
      (𝓝 (ω.hamiltonianAction H fun t ↦ g (s, t))) :=
  IsFloerNeck.tendsto_hamiltonianAction_comp_add hH hHper hJ hK hJt (S := fun _ ↦ Ioi a)
    (hu.mono fun _ h ↦ h.isFloerNeck)
    (fun r ↦ (hσ.eventually_gt_atTop (a - r)).mono fun _ hk ↦ sub_lt_iff_lt_add.1 hk) hug s

end Data

end IsFloerHalfCylinder

section Chain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}
  {E a : ℝ} {x y : ℝ → V} {L : ℝ≥0}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
include hH hHper hJ hJper hK hJt hL hnd

omit hL hnd in
/-- **Half-cylinders pass near their common end.** Half-cylinders `u_n` with the end `x` pass near
`x` at suitable heights `ρ_n → ∞`: the points `u_n(ρ_n, 0)` tend to `x(0)`, and the actions of the
loops `u_n(ρ_n + r, ·)` tend to `A_H(x)` for every `r`. -/
private theorem exists_heights_end {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop atTop ∧ Tendsto (fun n ↦ u n (ρ n, 0)) atTop (𝓝 (x 0)) ∧
      ∀ r, Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (ρ n + r, t))) atTop
        (𝓝 (ω.hamiltonianAction H x)) := by
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- At a large height, `u_n` is near `x(0)`, and its action is near `A_H(x)` already `n` below.
  have hex (n : ℕ) : ∃ s, (n : ℝ) ≤ s ∧ a < s + -n ∧ dist (u n (s, 0)) (x 0) < 1 / ((n : ℝ) + 1) ∧
      ω.hamiltonianAction H x - 1 / ((n : ℝ) + 1) <
        ω.hamiltonianAction H (fun t ↦ u n (s + -n, t)) := by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have ht : Tendsto (fun s : ℝ ↦ s + -n) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    exact ((eventually_ge_atTop _).and ((ht.eventually_gt_atTop a).and
      ((((hu n).tendstoUniformly.tendsto_at 0).eventually (Metric.ball_mem_nhds _ hpos)).and
        ((((hu n).tendsto_hamiltonianAction (hH.of_le (by simp)) hHper hJ.continuous hK hJt
          hJper).comp ht).eventually (lt_mem_nhds (sub_lt_self _ hpos)))))).exists
  choose ρ hρn hρa hρx hρA using hex
  refine ⟨ρ, tendsto_atTop_mono hρn tendsto_natCast_atTop_atTop,
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hρx n).le) hε),
    fun r ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := ω.hamiltonianAction H x)).sub hε)
    tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |r|] with n hn
    have hr := (abs_le.1 hn).1
    have har : a < ρ n + r := (hρa n).trans_le (by linarith)
  · exact (hρA n).le.trans ((hu n).monotoneOn_hamiltonianAction (hH.of_le (by simp)) hJt (hρa n)
      har (by linarith))
  · exact (hu n).hamiltonianAction_le (hH.of_le (by simp)) hHper hJ.continuous hK hJt hJper har

/-- **The first trajectory broken off half-cylinders.** Let `H` be smooth and one-periodic, with
globally Lipschitz suspended Hamiltonian vector field, so that its evolution is defined, and let `J`
be smooth, one-periodic and tamed by `ω` on the compact set `K`, in which all one-periodic orbits of
`H` are nondegenerate.

Let `u_n` be Floer half-cylinders on `(a, ∞) × ℝ` in `K`, of energy at most `E`, all converging to
the same loop `x` at `s → ∞`. Suppose that at every height `s > a` the points `u_n(s, 0)` and the
actions of the loops `u_n(s, ·)` converge to those of a map `v`, and that as `s → ∞` the points
`v(s, 0)` and the actions of the loops `v(s, ·)` tend to those of a one-periodic orbit `y` in `K`.

If `y ≠ x`, then there are an orbit `y₁` of larger action than `y`, a connecting trajectory `g` in
`K` from `y` to `y₁`, and heights `σ_n → ∞` such that, along a subsequence, the translates
`u_n(· + (σ_n, 0))` converge to `g` in `C¹`, locally uniformly on the plane. The orbits `y₁` and `x`
are joined by a finite, possibly empty, chain of connecting trajectories in `K`, along each of which
the action increases strictly. -/
theorem exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) {v : ℝ × ℝ → V}
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K)
    (huv : ∀ s, a < s → Tendsto (fun n ↦ u n (s, 0)) atTop (𝓝 (v (s, 0))))
    (hAuv : ∀ s, a < s → Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H (fun t ↦ v (s, t)))))
    (hvy : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (y 0)))
    (hAvy : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y))) (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atTop ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory H J K y y₁ g ∧
      ω.hamiltonianAction H y < ω.hamiltonianAction H y₁ ∧
      TendstoLocallyUniformly (fun n z ↦ u (φ n) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (u (φ n)) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) y₁ x := by
  have hx := (hu 0).end_hasDerivAt (hH.of_le (by simp)) hHper hJ.continuous hK hJt hJper
  have hxK := (hu 0).end_mem hK.isClosed
  have hmem {τ : ℕ → ℝ} (hτ : Tendsto τ atTop atTop) (r : ℝ) : ∀ᶠ n in atTop, τ n + r ∈ Ioi a :=
    (hτ.eventually_gt_atTop (a - r)).mono fun _ hn ↦ sub_lt_iff_lt_add.1 hn
  -- The half-cylinders pass near `y` and near `x` at heights tending to infinity.
  obtain ⟨τ, hτ, -, huy, hAy⟩ := exists_tendsto_atTop_tendsto_apply_and_tendsto_apply_add (b := a)
    (p := fun n s ↦ u n (s, 0)) (α := fun n s ↦ ω.hamiltonianAction H (fun t ↦ u n (s, t)))
    tendsto_natCast_atTop_atTop huv hAuv (.of_forall fun n ↦
      ((hu n).monotoneOn_hamiltonianAction (hH.of_le (by simp)) hJt).mono Ioo_subset_Ioi_self)
    hvy hAvy
  obtain ⟨ρ, hρ, hux, hAx⟩ := exists_heights_end hH hHper hJ hJper hK hJt hu
  have hyx : ω.hamiltonianAction H y ≤ ω.hamiltonianAction H x := by
    refine le_of_tendsto (hAy 0) ((hmem hτ 0).mono fun n hn ↦ ?_)
    exact (hu n).hamiltonianAction_le (hH.of_le (by simp)) hHper hJ.continuous hK hJt hJper hn
  have hlt := hyx.lt_of_ne fun h ↦ hne (IsFloerNeck.eq_of_hamiltonianAction_eq hH hHper hJ hJper
    hK hJt hL hnd (fun _ ↦ isOpen_Ioi) (fun n ↦ (hu n).isFloerNeck) hyper hy hyK (hmem hτ) huy hAy
    (hu 0).end_periodic hx hxK (hmem hρ) hux hAx h)
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hy₁, hg, hyy₁, hy₁x, hconv, hdconv, τ', hτ', huy₁, hAy₁⟩ :=
    IsFloerNeck.exists_subseq_isConnectingTrajectory_of_hamiltonianAction_lt hH hHper hJ hJper hK
      hJt hL hnd (fun _ ↦ isOpen_Ioi) (fun n ↦ (hu n).isFloerNeck) hyper hy hyK (hmem hτ) huy hAy
      (hu 0).end_periodic hx hxK (hmem hρ) hAx hlt
  have hφt := hφ.tendsto_atTop
  exact ⟨φ, σ, y₁, g, hφ, tendsto_atTop_mono' _ ((hσ 0).mono fun n hn ↦ by simpa using hn.le)
    (hτ.comp hφt), hy₁, hg, hyy₁, hconv, hdconv,
    IsFloerNeck.reflTransGen_isActionIncreasingConnection hH hHper hJ hJper hK hJt hL hnd
      (fun _ ↦ isOpen_Ioi) (fun n ↦ (hu (φ n)).isFloerNeck) hg.right_periodic hy₁
      (hg.right_mem hK.isClosed) hτ' huy₁ hAy₁ (hu 0).end_periodic hx hxK
      (fun r ↦ hφt.eventually (hmem hρ r)) (hux.comp hφt) (fun r ↦ (hAx r).comp hφt) hy₁x⟩

/-- **Chains of Floer trajectories broken off half-cylinders.** Let `H`, `J`, `K`, the
half-cylinders `u_n` with the common end `x`, the map `v` and the orbit `y` be as in
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne`. Then
`y` and `x` are joined by a finite, possibly empty, chain of connecting trajectories in `K` between
one-periodic orbits, along each of which the action increases strictly. The loop `x` is a
one-periodic orbit, by `TauCeti.SymplecticForm.IsFloerHalfCylinder.end_periodic` and
`TauCeti.SymplecticForm.IsFloerHalfCylinder.end_hasDerivAt`. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendsto {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ω.IsFloerHalfCylinder H J K E a x (u n)) {v : ℝ × ℝ → V}
    (hyper : Periodic y 1) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (hyK : ∀ t, y t ∈ K)
    (huv : ∀ s, a < s → Tendsto (fun n ↦ u n (s, 0)) atTop (𝓝 (v (s, 0))))
    (hAuv : ∀ s, a < s → Tendsto (fun n ↦ ω.hamiltonianAction H (fun t ↦ u n (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H (fun t ↦ v (s, t)))))
    (hvy : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (y 0)))
    (hAvy : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y))) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) y x := by
  obtain rfl | hne := eq_or_ne y x
  · exact .refl
  obtain ⟨-, -, y₁, g, -, -, hy₁, hg, hyy₁, -, -, h⟩ :=
    exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne hH hHper hJ hJper hK hJt hL
      hnd hu hyper hy hyK huv hAuv hvy hAvy hne
  exact .head (hg.isActionIncreasingConnection hy hy₁ hyy₁) h

omit hJper hL hnd in
/-- **The limit of translates is unique up to translation.** Let `H` be smooth and one-periodic, and
let `J` be smooth and tamed by `ω` on the compact set `K`. Let `u_k` be, for large `k`,
Floer half-cylinders on `(a, ∞) × ℝ` in `K`, of energy at most `E`, all with the end `x`. Suppose
that for heights `σ_k → ∞` and `τ_k → ∞` the translates `u_k(· + (σ_k, 0))` and `u_k(· + (τ_k, 0))`
converge locally uniformly to connecting trajectories `g` and `g'`, both from the orbit `x₀` to the
orbit `x₁ ≠ x₀`. Then `g'` is a translate of `g`. Indeed, if the heights drifted apart, the action
would have to increase from `x₀` to `x₁` twice. -/
theorem exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ × ℝ → V}
    (hu : ∀ᶠ k in l, ω.IsFloerHalfCylinder H J K E a x (u k)) {σ τ : ι → ℝ}
    (hσ : Tendsto σ l atTop) (hτ : Tendsto τ l atTop) {x₀ x₁ : ℝ → V}
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    {g g' : ℝ × ℝ → V} (hg : ω.IsConnectingTrajectory H J K x₀ x₁ g)
    (hg' : ω.IsConnectingTrajectory H J K x₀ x₁ g')
    (hug : TendstoLocallyUniformly (fun k z ↦ u k (z + (σ k, 0))) g l)
    (hug' : TendstoLocallyUniformly (fun k z ↦ u k (z + (τ k, 0))) g' l) :
    ∃ e, ∀ z, g' z = g (z + (e, 0)) := by
  let U := Ultrafilter.of l
  have hU : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  have hlt := hg.hamiltonianAction_lt (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK hJt hx₀ hx₁
    (hg.exists_apply_ne_apply_zero hne)
  -- If the heights drift apart, every loop of the lower limit has at most the action of every loop
  -- of the upper one.
  have key {σ τ : ι → ℝ} {g g' : ℝ × ℝ → V} (hσ : Tendsto σ l atTop) (hτ : Tendsto τ l atTop)
      (hg : ω.IsConnectingTrajectory H J K x₀ x₁ g) (hg' : ω.IsConnectingTrajectory H J K x₀ x₁ g')
      (hug : TendstoLocallyUniformly (fun k z ↦ u k (z + (σ k, 0))) g l)
      (hug' : TendstoLocallyUniformly (fun k z ↦ u k (z + (τ k, 0))) g' l)
      (hd : Tendsto (fun k ↦ τ k - σ k) U atTop) : False := by
    refine hlt.not_ge (le_of_tendsto' (hg.tendsto_hamiltonianAction_atTop (hH.of_le (by simp)) hHper
      (hJ.of_le (by simp)) hK hJt hx₁) fun s ↦ ge_of_tendsto' (hg'.tendsto_hamiltonianAction_atBot
        (hH.of_le (by simp)) hHper (hJ.of_le (by simp)) hK hJt hx₀) fun s' ↦ ?_)
    refine le_of_tendsto_of_tendsto
      ((IsFloerHalfCylinder.tendsto_hamiltonianAction_comp_add hH hHper hJ hK hJt hu hσ
        hug s).mono_left hU)
      ((IsFloerHalfCylinder.tendsto_hamiltonianAction_comp_add hH hHper hJ hK hJt hu hτ
        hug' s').mono_left hU) ?_
    filter_upwards [hd.eventually_ge_atTop (s - s'), hU hu, hU (hσ.eventually_gt_atTop (a - s))]
      with k hk huk hσk
    exact huk.monotoneOn_hamiltonianAction (hH.of_le (by simp)) hJt (mem_Ioi.2 (by linarith))
      (mem_Ioi.2 (by linarith)) (by linarith)
  rcases U.tendsto_atBot_or_nhds_or_atTop fun k ↦ τ k - σ k with h | ⟨e, he⟩ | h
  · exact (key hτ hσ hg' hg hug' hug
      (by simpa [comp_def] using tendsto_neg_atBot_atTop.comp h)).elim
  · exact ⟨e, fun z ↦ (hug.mono hU).apply_eq_apply_add_of_tendsto_sub (σ' := fun k ↦ (τ k, 0))
      hg.contDiff.continuous.continuousAt (by simpa using he.prodMk_nhds tendsto_const_nhds)
      ((hug'.tendsto_at z).mono_left hU)⟩
  · exact (key hσ hτ hg hg' hug hug' h).elim

end Chain

end TauCeti.SymplecticForm
