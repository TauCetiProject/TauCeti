/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Equations
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import TauCeti.Geometry.Manifold.Morse.Stable.Compactification
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# The gluing equations of a broken half-trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient
adapted to `f` satisfying the Morse–Smale condition. A broken half-trajectory leaving a critical
point `x 0` runs through critical points `x 0, …, x (n + 1)` along trajectories, through points
`m i` with `m i` between `x i` and `x (i + 1)`, and then along the unstable manifold of
`x (n + 1)` to its end `y`. The end is any point of this unstable manifold, and may be `x (n + 1)`
itself. This file gives coordinates on the points near `(m, y)` that come from half-trajectories
leaving `x 0`, broken or not.

A half-trajectory near the given one is read as the pair `(l, z)` of its points `l i` on the levels
of the `m i` and its end `z`. If it is unbroken, the points `l i` lie on the orbit of `z`, which
comes from `x 0` (`TauCeti.MorseBoxChain.unbrokenReadings`); the readings of all half-trajectories
near the given one are in the closure of these. The main result
(`TauCeti.MorseBoxChain.exists_coordinates_closure_unbrokenReadings`) says that near `(m, y)` this
closure has coordinates `(t, v)`: one *gluing parameter* `t j ≥ 0` for each of the `n + 1` critical
points `x 1, …, x (n + 1)`, which vanishes exactly when the half-trajectory breaks there, and
`ind (x 0) - (n + 1)` further coordinates `v`. All small coordinates with positive gluing
parameters occur, and are those of unbroken half-trajectories.

## Proof

Above `x (n + 1)` the points `l i` solve the gluing equations of the broken trajectory through the
`m i` (`TauCeti.MorseBoxChain.IsGlued`), with some value at the end: the coordinates of negative
weight of the point at which the orbit of the last point `l n` enters the Morse chart at
`x (n + 1)`. The orbit then leaves this chart towards `z`. If it spends the time `t` there, and
`σ = e ^ (-t)`, then

* the coordinates of negative weight of the entry point are `σ` times those of the exit point;
* the coordinates of positive weight of the exit point are `σ` times those of the entry point.

So `σ` and the coordinates of negative weight of the exit point determine the value at the end of
the gluing equations, and these are solved by the implicit function theorem
(`TauCeti.MorseBoxChain.exists_coordinates_isGlued`) for every small value at the end. The second
equation then gives the exit point, and with it `z`. No equation is imposed on `z`, so this also
applies when `z` is near `x (n + 1)`, where the flow has no direction.

## Main definitions

* `TauCeti.MorseBoxChain.unbrokenReadings`: the readings of the unbroken half-trajectories.

## Main results

* `TauCeti.MorseBoxChain.exists_coordinates_closure_unbrokenReadings`: coordinates on the closure
  of these readings near a broken half-trajectory.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7 (the Latour cells
  as manifolds with corners).
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS **80** (1994), §2 (compactified unstable manifolds).
* L. Qin, *On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
  J. Topol. Anal. 2 (2010), 469–526.
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713, §§1–2 (gluing parameters
  `e^{-T}`, also for half-infinite trajectories with a finite end).
-/

open Function Set Topology Filter Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseBoxChain

variable {hX : IsAdaptedPseudoGradient f X} {n : ℕ} (D : MorseBoxChain hX n)

public section

/-- **The readings of the unbroken half-trajectories.** The pairs of points `l i` on the levels of
the points `D.m i` and an end `z` such that `z` lies on the unstable manifold of the first critical
point `D.x 0` and all the points `l i` lie on the orbit of `z`. -/
def unbrokenReadings : Set ((Fin (n + 1) → M) × M) :=
  {p | p.2 ∈ hX.flow.unstableSet (D.x 0) ∧
    ∀ i, (∃ T, hX.flow T p.2 = p.1 i) ∧ f (p.1 i) = f (D.m i)}

theorem mem_unbrokenReadings {p : (Fin (n + 1) → M) × M} :
    p ∈ D.unbrokenReadings ↔ p.2 ∈ hX.flow.unstableSet (D.x 0) ∧
      ∀ i, (∃ T, hX.flow T p.2 = p.1 i) ∧ f (p.1 i) = f (D.m i) := .rfl

end

/-! ### The equations at the last break -/

/-- The end of a broken half-trajectory whose earlier pieces are those of `D`: a point `y` of the
unstable manifold of the last critical point, with a time `b` such that the orbit of `y` stays in
the chart there until time `-b`, when it is in the box. -/
private structure Tail where
  y : M
  b : ℝ
  mem : y ∈ hX.flow.unstableSet (D.x (Fin.last n).succ)
  b_mem : b ∈ hX.linearBackwardTimes (D.φ (Fin.last n).succ) y
  norm_b_lt : ‖(D.φ (Fin.last n).succ).coord ((D.φ (Fin.last n).succ).toChart (hX.flow (-b) y))‖ <
    D.ρ (Fin.last n).succ

/-- Every point of the unstable manifold of the last critical point ends a half-trajectory. -/
private theorem exists_tail (hf : IsMorse 𝓘(ℝ, E) f) {y : M}
    (hy : y ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1)))) : ∃ T : D.Tail, T.y = y := by
  obtain ⟨b, hb, hbρ⟩ := ((hX.eventually_mem_linearBackwardTimes (D.linear _) hf hy).and
    (((Flow.mem_unstableSet.1 hy).comp tendsto_neg_atTop_atBot).eventually
      ((D.φ _).eventually_mem_source_norm_coord_lt (ρ := D.ρ (Fin.last (n + 1)))
        ((norm_nonneg _).trans_lt (D.norm_a_lt (Fin.last n)))))).exists
  exact ⟨⟨y, b, hy, hb, hbρ.2⟩, rfl⟩

namespace Tail

variable {D}
variable (T : D.Tail)

/-- The coordinates of the point where the orbit of `z` leaves the last box. -/
private noncomputable def exit (z : M) : Fin (finrank ℝ E) → ℝ :=
  (D.φ (Fin.last n).succ).coord ((D.φ (Fin.last n).succ).toChart (hX.flow (-T.b) z))

/-- The coordinates of negative weight of the exit point, with the others replaced by `0`. -/
private noncomputable def low (z : M) : Fin (finrank ℝ E) → ℝ :=
  fun k ↦ if (D.φ (Fin.last n).succ).weight k = 1 then 0 else T.exit z k

private theorem low_of_ne {z : M} {k : Fin (finrank ℝ E)}
    (hk : ¬(D.φ (Fin.last n).succ).weight k = 1) : T.low z k = T.exit z k := ite_eq_right hk

/-- The points `l i` and the end `z` solve the gluing equations with the parameters `t`. -/
private def IsGlued (t : Fin (n + 1) → ℝ) (p : (Fin (n + 1) → M) × M) : Prop :=
  D.IsGlued (Fin.init t) (t (Fin.last n) • T.low p.2) p.1 ∧
    ∀ k, (D.φ (Fin.last n).succ).weight k = 1 →
      T.exit p.2 k = t (Fin.last n) * D.entry (Fin.last n) (p.1 (Fin.last n)) k

/-- A coordinate of positive weight in which the last gluing parameter is read. -/
private noncomputable def index : Fin (finrank ℝ E) := (D.exists_entry_ne_zero (Fin.last n)).choose

omit T in
private theorem weight_index : (D.φ (Fin.last n).succ).weight (index (D := D)) = 1 :=
  (D.exists_entry_ne_zero (Fin.last n)).choose_spec.1

/-- The gluing parameters, read off the points. -/
private noncomputable def param (p : (Fin (n + 1) → M) × M) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (D.param p.1)
    (T.exit p.2 (index (D := D)) / D.entry (Fin.last n) (p.1 (Fin.last n)) (index (D := D)))

/-- The points near those of the half-trajectory, to which the equations apply. -/
private structure IsNear (p : (Fin (n + 1) → M) × M) : Prop where
  fst : D.IsNear p.1
  exit_mem : hX.flow (-T.b) p.2 ∈ (D.φ (Fin.last n).succ).toChart.source
  norm_exit_lt : ‖T.exit p.2‖ < D.ρ (Fin.last n).succ
  entry_ne_zero : D.entry (Fin.last n) (p.1 (Fin.last n)) (index (D := D)) ≠ 0

private theorem isNear : T.IsNear (D.m, T.y) :=
  ⟨D.isNear_m, ((hX.mem_linearBackwardTimes _).1 T.b_mem).1, T.norm_b_lt,
    (D.exists_entry_ne_zero (Fin.last n)).choose_spec.2⟩

variable {T} {p : (Fin (n + 1) → M) × M}

private theorem IsNear.continuousAt_exit (h : T.IsNear p) :
    ContinuousAt (fun p : (Fin (n + 1) → M) × M ↦ T.exit p.2) p :=
  (D.φ _).continuous_coord.continuousAt.comp (((D.φ _).toChart.continuousAt h.exit_mem).comp
    (f := fun p : (Fin (n + 1) → M) × M ↦ hX.flow (-T.b) p.2)
    (hX.flow.continuous continuous_const continuous_snd).continuousAt)

private theorem IsNear.continuousAt_entry (h : T.IsNear p) :
    ContinuousAt (fun p : (Fin (n + 1) → M) × M ↦ D.entry (Fin.last n) (p.1 (Fin.last n))) p :=
  (h.fst.continuousAt_entry (Fin.last n)).comp (f := Prod.fst) continuousAt_fst

private theorem IsNear.continuousAt_param (h : T.IsNear p) : ContinuousAt T.param p := by
  refine continuousAt_pi.2 fun j ↦ ?_
  induction j using Fin.lastCases with
  | last =>
    simp only [param, Fin.snoc_last]
    exact (continuousAt_pi.1 h.continuousAt_exit _).div (continuousAt_pi.1 h.continuousAt_entry _)
      h.entry_ne_zero
  | cast j =>
    simp only [param, Fin.snoc_castSucc]
    exact (continuousAt_pi.1 h.fst.continuousAt_param j).comp (f := Prod.fst) continuousAt_fst

private theorem IsNear.continuousAt_low (h : T.IsNear p) :
    ContinuousAt (fun p : (Fin (n + 1) → M) × M ↦ T.low p.2) p := by
  refine continuousAt_pi.2 fun k ↦ ?_
  by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
  · simpa only [low, hk, ↓reduceIte] using continuousAt_const
  · simpa only [low, hk, ↓reduceIte] using continuousAt_pi.1 h.continuousAt_exit k

private theorem IsNear.eventually (h : T.IsNear p) : ∀ᶠ p' in 𝓝 p, T.IsNear p' := by
  have hc : ContinuousAt (fun p : (Fin (n + 1) → M) × M ↦ hX.flow (-T.b) p.2) p :=
    (hX.flow.continuous continuous_const continuous_snd).continuousAt
  filter_upwards [(continuous_fst.tendsto p).eventually h.fst.eventually,
    hc.eventually ((D.φ _).toChart.open_source.mem_nhds h.exit_mem),
    h.continuousAt_exit.norm.eventually (gt_mem_nhds h.norm_exit_lt),
    (continuousAt_pi.1 h.continuousAt_entry _).eventually_ne h.entry_ne_zero] with p' h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- A solution of the gluing equations determines its parameters. -/
private theorem IsGlued.param_eq {t : Fin (n + 1) → ℝ} (h : T.IsGlued t p) (hp : T.IsNear p) :
    T.param p = t := by
  rw [param, h.1.param_eq hp.fst, h.2 _ weight_index, mul_div_cancel_right₀ _ hp.entry_ne_zero]
  exact Fin.snoc_init_self t

/-- The end lies on the unstable manifold of the last critical point when its exit point has no
coordinates of positive weight. -/
private theorem IsNear.snd_mem_unstableSet_iff (hp : T.IsNear p) :
    p.2 ∈ hX.flow.unstableSet (D.x (Fin.last n).succ) ↔
      ∀ k, (D.φ (Fin.last n).succ).weight k = 1 → T.exit p.2 k = 0 :=
  (Flow.apply_mem_unstableSet_iff _ _).symm.trans
    (D.mem_unstableSet_iff _ _ hp.exit_mem hp.norm_exit_lt)

/-- The last parameter vanishes exactly when the end comes from the last critical point. -/
private theorem IsGlued.last_eq_zero_iff {t : Fin (n + 1) → ℝ} (h : T.IsGlued t p)
    (hp : T.IsNear p) :
    t (Fin.last n) = 0 ↔ p.2 ∈ hX.flow.unstableSet (D.x (Fin.last n).succ) := by
  rw [hp.snd_mem_unstableSet_iff]
  refine ⟨fun h0 k hk ↦ by rw [h.2 k hk, h0, zero_mul], fun h0 ↦ ?_⟩
  exact (mul_eq_zero.1 ((h.2 _ weight_index).symm.trans (h0 _ weight_index))).resolve_right
    hp.entry_ne_zero

/-- Solutions with positive parameters on the levels of the `D.m i` are readings of unbroken
half-trajectories. -/
private theorem IsGlued.mem_unbrokenReadings {t : Fin (n + 1) → ℝ} (h : T.IsGlued t p)
    (hp : T.IsNear p) (ht : ∀ j, 0 < t j) (hf : ∀ i, f (p.1 i) = f (D.m i)) :
    p ∈ D.unbrokenReadings := by
  obtain ⟨h0, horb⟩ := h.1.forall_exists_flow_eq hp.fst fun j ↦ ht j.castSucc
  obtain ⟨S, hS⟩ := horb (Fin.last n)
  obtain ⟨R, hR⟩ := IsAdaptedPseudoGradient.exists_flow_eq_of_forall_coord_eq (hX := hX)
    (D.linear (Fin.last n).succ) (D.mem_target _) (ht (Fin.last n)) (hp.fst.entry_mem _)
    (by simpa only [entry_apply] using hp.fst.norm_entry_lt (Fin.last n)) hp.exit_mem
    hp.norm_exit_lt (by simpa only [entry_apply, exit] using h.2) fun k hk ↦ by
      simpa only [fromBelow_last, Pi.smul_apply, smul_eq_mul, T.low_of_ne hk, exit, entry_apply]
        using (D.isGlued_iff.1 h.1 (Fin.last n)).2 k hk
  have hz : hX.flow (R + S) (p.1 0) = p.2 := by rw [Flow.map_add, hS, hR]
  refine ⟨hz ▸ (Flow.apply_mem_unstableSet_iff _ _).2 h0, fun i ↦ ⟨?_, hf i⟩⟩
  obtain ⟨U, hU⟩ := horb i
  exact ⟨U + -(R + S), by rw [← hz, Flow.map_add, Flow.map_neg_apply_map, hU]⟩

variable (T) in
/-- Near the half-trajectory, the readings of the unbroken half-trajectories solve the gluing
equations with positive parameters. -/
private theorem eventually_exists_isGlued (hf : IsMorse 𝓘(ℝ, E) f) :
    ∀ᶠ p in 𝓝 (D.m, T.y), p ∈ D.unbrokenReadings → ∃ t, (∀ j, 0 < t j) ∧ T.IsGlued t p := by
  have hlt : f T.y < f (D.m (Fin.last n)) :=
    (Flow.le_of_mem_unstableSet_of_antitone T.mem hX.mdifferentiable.continuous.continuousAt
      (hX.antitone_flow _)).trans_lt
        (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne _) (D.mem (Fin.last n))).1
  have hc : Continuous fun p : (Fin (n + 1) → M) × M ↦ (p.1 (Fin.last n), p.2) := by fun_prop
  filter_upwards [(continuous_fst.tendsto _).eventually (D.eventually_exists_isGlued hf),
    (hc.tendsto _).eventually (IsAdaptedPseudoGradient.eventually_exists_pos_forall_coord_eq
      (D.linear (Fin.last n).succ) hf (D.mem _).2 (D.a_mem _) T.mem T.b_mem hlt)]
    with p hp hp' ⟨hz, horb⟩
  choose S hS using fun i ↦ (horb i).1
  obtain ⟨τ, hτ, hg⟩ := hp (hS 0 ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hz)
    fun i ↦ ⟨S i + -S 0, by rw [← hS 0, Flow.map_add, Flow.map_neg_apply_map, hS]⟩
  obtain ⟨σ, hσ, hpos, hneg⟩ := hp' ⟨-S (Fin.last n), by rw [← hS, Flow.map_neg_apply_map]⟩
  refine ⟨Fin.snoc (α := fun _ ↦ ℝ) τ σ, fun j ↦ ?_, ?_, ?_⟩
  · induction j using Fin.lastCases <;> simp [hσ, hτ]
  · rw [Fin.init_snoc, Fin.snoc_last]
    exact hg _ fun k hk ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, T.low_of_ne hk, exit, entry_apply] using hneg k hk
  · simpa only [Fin.snoc_last, entry_apply, exit] using hpos

/-- Limits of solutions with positive parameters are solutions with nonnegative parameters. -/
private theorem IsNear.isGlued_param_of_mem_closure (hp : T.IsNear p)
    (hcl : p ∈ closure {p | ∃ t, (∀ j, 0 < t j) ∧ T.IsGlued t p}) :
    (∀ j, 0 ≤ T.param p j) ∧ T.IsGlued (T.param p) p := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  set 𝓕 := 𝓝[{p | ∃ t, (∀ j, 0 < t j) ∧ T.IsGlued t p}] p
  have hle : 𝓕 ≤ 𝓝 p := nhdsWithin_le_nhds
  have hev : ∀ᶠ p' in 𝓕, (∀ j, 0 < T.param p' j) ∧ T.IsGlued (T.param p') p' := by
    filter_upwards [self_mem_nhdsWithin, hle hp.eventually] with p' ⟨t, ht, hg⟩ hn
    rw [hg.param_eq hn]
    exact ⟨ht, hg⟩
  have hlast := (continuousAt_pi.1 hp.continuousAt_param (Fin.last n)).tendsto.mono_left hle
  have hinit : Fin.init (T.param p) = D.param p.1 := Fin.init_snoc (α := fun _ ↦ ℝ) _ _
  refine ⟨fun j ↦ ge_of_tendsto
    ((continuousAt_pi.1 hp.continuousAt_param j).tendsto.mono_left hle)
      (hev.mono fun p' h ↦ (h.1 j).le), ?_, fun k hk ↦ ?_⟩
  · rw [hinit]
    refine (hp.fst.isGlued_param_of_mem_closure (mem_closure_of_tendsto
      ((hlast.smul (hp.continuousAt_low.tendsto.mono_left hle)).prodMk_nhds
        ((continuous_fst.tendsto p).mono_left hle)) (hev.mono fun p' h ↦ ?_))).2
    exact ⟨_, fun j ↦ h.1 j.castSucc, h.2.1⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((continuousAt_pi.1 hp.continuousAt_exit k).tendsto.mono_left hle)
      (hlast.mul ((continuousAt_pi.1 hp.continuousAt_entry k).tendsto.mono_left hle))
      (hev.mono fun p' h ↦ h.2.2 k hk)

/-- The exit point determines the end. -/
private theorem IsNear.snd_eq_of_exit_eq {p' : (Fin (n + 1) → M) × M} (hp : T.IsNear p)
    (hp' : T.IsNear p') (h : T.exit p.2 = T.exit p'.2) : p.2 = p'.2 := by
  have := (D.φ _).toChart.injOn hp.exit_mem hp'.exit_mem ((D.φ _).coord.injective h)
  rw [← Flow.map_neg_apply_map hX.flow (-T.b) p.2, this, Flow.map_neg_apply_map]

/-! ### The value at the end -/

variable (T) in
/-- The value at the end of the chain `D` and the points of the chain, read off the points: a
solution of the equations of the half-trajectory gives one of the gluing equations of `D`. -/
private noncomputable def value (p : (Fin (n + 1) → M) × M) :
    (Fin (finrank ℝ E) → ℝ) × (Fin (n + 1) → M) :=
  (T.param p (Fin.last n) • T.low p.2, p.1)

private theorem IsNear.continuousAt_value (hp : T.IsNear p) : ContinuousAt T.value p :=
  ((continuousAt_pi.1 hp.continuousAt_param _).smul hp.continuousAt_low).prodMk continuousAt_fst

variable (T) in
private theorem value_self : T.value (D.m, T.y) = (0, D.m) := by
  have hexit : T.exit T.y (index (D := D)) = 0 :=
    T.isNear.snd_mem_unstableSet_iff.1 T.mem _ weight_index
  simp only [value, param, Fin.snoc_last, hexit, zero_div, zero_smul]

private theorem init_param (p : (Fin (n + 1) → M) × M) : Fin.init (T.param p) = D.param p.1 :=
  Fin.init_snoc (α := fun _ ↦ ℝ) _ _

variable (T) in
/-- Near the half-trajectory, the points in the closure of the readings of the unbroken
half-trajectories solve the equations with nonnegative parameters, on the levels of the `D.m i`. -/
private theorem exists_isOpen_forall_isGlued (hf : IsMorse 𝓘(ℝ, E) f)
    {U : Set ((Fin (finrank ℝ E) → ℝ) × (Fin (n + 1) → M))} (hU : U ∈ 𝓝 (0, D.m)) :
    ∃ V : Set ((Fin (n + 1) → M) × M), IsOpen V ∧ (D.m, T.y) ∈ V ∧
      (∀ p ∈ V, T.IsNear p ∧ T.value p ∈ U) ∧
      ∀ p ∈ V ∩ closure D.unbrokenReadings, (∀ j, 0 ≤ T.param p j) ∧ T.IsGlued (T.param p) p ∧
        ∀ i, f (p.1 i) = f (D.m i) := by
  have hnear : ∀ᶠ p in 𝓝 (D.m, T.y), T.IsNear p ∧ T.value p ∈ U :=
    T.isNear.eventually.and
      (T.isNear.continuousAt_value.eventually (by rw [T.value_self]; exact hU))
  obtain ⟨V, hVs, hVo, hV⟩ := mem_nhds_iff.1 (hnear.and (T.eventually_exists_isGlued hf))
  refine ⟨V, hVo, hV, fun p hp ↦ (hVs hp).1, fun p hp ↦ ?_⟩
  obtain ⟨hnn, hg⟩ := (hVs hp.1).1.1.isGlued_param_of_mem_closure
    (closure_mono (s := V ∩ D.unbrokenReadings) (fun p' hp' ↦ (hVs hp'.1).2 hp'.2)
      (hVo.inter_closure hp))
  refine ⟨hnn, hg, fun i ↦ ?_⟩
  have hclosed : IsClosed {p : (Fin (n + 1) → M) × M | f (p.1 i) = f (D.m i)} :=
    isClosed_eq (hX.mdifferentiable.continuous.comp (by fun_prop)) continuous_const
  exact closure_minimal (fun p' hp' ↦ (hp'.2 i).2) hclosed hp.2

/-- **The coordinates separate solutions.** Let `κ`, together with the gluing parameters and the
value at the end, separate the solutions of the gluing equations of `D` in `U`. Two solutions of the
equations of the half-trajectory agree if they have the same parameters, the same `κ`, and the same
coordinates of negative weight of the exit point. -/
private theorem IsGlued.eq_of_param_eq {G : Type*}
    {κ : (Fin (finrank ℝ E) → ℝ) × (Fin (n + 1) → M) → G}
    {U : Set ((Fin (finrank ℝ E) → ℝ) × (Fin (n + 1) → M))}
    (hinj : InjOn (fun p ↦ ((D.param p.2, p.1), κ p))
      {p ∈ U | D.IsGlued (D.param p.2) p.1 p.2 ∧ ∀ i, f (p.2 i) = f (D.m i)})
    {p' : (Fin (n + 1) → M) × M} (hg : T.IsGlued (T.param p) p) (hg' : T.IsGlued (T.param p') p')
    (hp : T.IsNear p ∧ T.value p ∈ U) (hp' : T.IsNear p' ∧ T.value p' ∈ U)
    (hfl : ∀ i, f (p.1 i) = f (D.m i)) (hfl' : ∀ i, f (p'.1 i) = f (D.m i))
    (hpar : T.param p = T.param p') (hκ : κ (T.value p) = κ (T.value p'))
    (hneg : ∀ k, ¬(D.φ (Fin.last n).succ).weight k = 1 → T.exit p.2 k = T.exit p'.2 k) :
    p = p' := by
  -- The values at the end agree, and so do the points of the chain.
  have hlow : T.low p.2 = T.low p'.2 := funext fun k ↦ by
    by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
    · simp only [low, hk, ↓reduceIte]
    · rw [T.low_of_ne hk, T.low_of_ne hk, hneg k hk]
  have hval : T.value p = T.value p' := hinj
    ⟨hp.2, by simpa only [value, init_param] using hg.1, hfl⟩
    ⟨hp'.2, by simpa only [value, init_param] using hg'.1, hfl'⟩
    (Prod.ext (Prod.ext (by simp only [value]; rw [← init_param, ← init_param, hpar])
      (by simp only [value, hpar, hlow])) hκ)
  have hfst : p.1 = p'.1 := congrArg Prod.snd hval
  refine Prod.ext hfst (hp.1.snd_eq_of_exit_eq hp'.1 (funext fun k ↦ ?_))
  by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
  · rw [hg.2 k hk, hg'.2 k hk, hpar, hfst]
  · exact hneg k hk

variable (T) in
/-- The end with given coordinates of its exit point. -/
private noncomputable def ofExit (e : Fin (finrank ℝ E) → ℝ) : M :=
  hX.flow T.b ((D.φ (Fin.last n).succ).toChart.symm ((D.φ (Fin.last n).succ).coord.symm e))

variable (T) in
private theorem tendsto_ofExit : Tendsto T.ofExit (𝓝 (T.exit T.y)) (𝓝 T.y) := by
  have hs : Continuous (D.φ (Fin.last n).succ).coord.symm :=
    LinearMap.continuous_of_finiteDimensional (D.φ (Fin.last n).succ).coord.symm.toLinearMap
  have hsymm : (D.φ (Fin.last n).succ).toChart.symm
      ((D.φ (Fin.last n).succ).coord.symm (T.exit T.y)) = hX.flow (-T.b) T.y :=
    (D.φ _).toChart_symm_coord_symm_coord T.isNear.exit_mem
  have ht : (D.φ (Fin.last n).succ).coord.symm (T.exit T.y) ∈
      (D.φ (Fin.last n).succ).toChart.target := D.mem_target _ _ T.norm_b_lt
  have h := (hX.flow.continuous (continuous_const (y := T.b)) continuous_id).continuousAt.comp
    (((D.φ _).toChart.continuousAt_symm ht).comp hs.continuousAt)
  have hy : T.ofExit (T.exit T.y) = T.y := by
    rw [ofExit, hsymm, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have h' : Tendsto T.ofExit (𝓝 (T.exit T.y)) (𝓝 (T.ofExit (T.exit T.y))) := h.tendsto
  rwa [hy] at h'

variable (T) in
private theorem eventually_exit_ofExit : ∀ᶠ e in 𝓝 (T.exit T.y), T.exit (T.ofExit e) = e := by
  have hs : Continuous (D.φ (Fin.last n).succ).coord.symm :=
    LinearMap.continuous_of_finiteDimensional (D.φ (Fin.last n).succ).coord.symm.toLinearMap
  filter_upwards [hs.continuousAt.eventually ((D.φ _).toChart.open_target.mem_nhds
    (D.mem_target _ _ T.norm_b_lt))] with e he
  rw [exit, ofExit, Flow.map_neg_apply_map, (D.φ _).toChart.right_inv he,
    LinearEquiv.apply_symm_apply]

/-- The gluing parameters, coordinates in `G`, and the coordinates of negative weight of the exit
point. -/
private abbrev Coord (D : MorseBoxChain hX n) (G : Type*) : Type _ :=
  (Fin (n + 1) → ℝ) × G × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)

/-- **Solving the gluing equations of a half-trajectory.** Let `L₀` solve the gluing equations of
the chain `D` for each small value at the end, with a further property `P`. For small gluing
parameters `t`, and coordinates of negative weight `η` of the exit point near those of `T.y`, take
the solution whose value at the end is `t (last n) • η`; its last entry point then gives the
coordinates of positive weight of the exit point, and so the end. -/
private theorem exists_tendsto_isGlued (T : D.Tail) {G : Type*} [TopologicalSpace G] [Zero G]
    {L₀ : ((Fin n → ℝ) × (Fin (finrank ℝ E) → ℝ)) × G → Fin (n + 1) → M}
    (hL₀ : Tendsto L₀ (𝓝 0) (𝓝 D.m))
    {P : ((Fin n → ℝ) × (Fin (finrank ℝ E) → ℝ)) × G → Prop}
    (hsol : ∀ᶠ s in 𝓝 0, D.IsGlued s.1.1 s.1.2 (L₀ s) ∧ P s) :
    ∃ L : Coord D G → (Fin (n + 1) → M) × M,
      Tendsto L (𝓝 0) (𝓝 (D.m, T.y)) ∧ ∀ᶠ s in 𝓝 0, T.IsGlued s.1 (L s) ∧
        (L s).1 = L₀ ((Fin.init s.1, s.1 (Fin.last n) • T.low (L s).2), s.2.1) ∧
        P ((Fin.init s.1, s.1 (Fin.last n) • T.low (L s).2), s.2.1) ∧
        ∀ k, T.exit (L s).2 k.val = T.exit T.y k.val + s.2.2 k := by
  -- The coordinates of negative weight of the exit point, extended by `0`.
  let η : Coord D G → Fin (finrank ℝ E) → ℝ := fun s k ↦
    if hk : (D.φ (Fin.last n).succ).weight k = 1 then 0 else T.exit T.y k + s.2.2 ⟨k, hk⟩
  have hη : Continuous η := continuous_pi fun k ↦ by
    by_cases hk : (D.φ (Fin.last n).succ).weight k = 1 <;> simp only [η, hk, ↓reduceDIte] <;>
      fun_prop
  let l : Coord D G → Fin (n + 1) → M := fun s ↦
    L₀ ((Fin.init s.1, s.1 (Fin.last n) • η s), s.2.1)
  have harg : Tendsto (fun s : Coord D G ↦ ((Fin.init s.1, s.1 (Fin.last n) • η s), s.2.1)) (𝓝 0)
      (𝓝 (0 : ((Fin n → ℝ) × (Fin (finrank ℝ E) → ℝ)) × G)) := by
    refine Continuous.tendsto' (((continuous_pi fun j ↦ ?_).prodMk (by fun_prop)).prodMk
      (by fun_prop)) _ _ ?_
    · exact (continuous_apply j.castSucc).comp continuous_fst
    · exact Prod.ext (Prod.ext rfl (zero_smul ℝ _)) rfl
  have hl : Tendsto l (𝓝 0) (𝓝 D.m) := hL₀.comp harg
  -- The exit point.
  let e : Coord D G → Fin (finrank ℝ E) → ℝ := fun s k ↦
    if (D.φ (Fin.last n).succ).weight k = 1 then
      s.1 (Fin.last n) * D.entry (Fin.last n) (l s (Fin.last n)) k else η s k
  have he : Tendsto e (𝓝 0) (𝓝 (T.exit T.y)) := by
    refine tendsto_pi_nhds.2 fun k ↦ ?_
    by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
    · have h₁ : Tendsto (fun s : Coord D G ↦ s.1 (Fin.last n)) (𝓝 0) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ rfl
      have h₂ := h₁.mul ((continuousAt_pi.1
        (D.isNear_m.continuousAt_entry (Fin.last n)) k).tendsto.comp hl)
      simpa only [e, hk, ↓reduceIte, zero_mul, comp_apply,
        T.isNear.snd_mem_unstableSet_iff.1 T.mem k hk] using h₂
    · have h₁ := (continuous_pi_iff.1 hη k).tendsto (0 : Coord D G)
      simpa only [e, hk, η, ↓reduceIte, ↓reduceDIte, Prod.snd_zero, Pi.zero_apply, add_zero]
        using h₁
  refine ⟨fun s ↦ (l s, T.ofExit (e s)), hl.prodMk_nhds (T.tendsto_ofExit.comp he), ?_⟩
  filter_upwards [harg.eventually hsol, he.eventually T.eventually_exit_ofExit] with s hs hes
  have hlow : T.low (T.ofExit (e s)) = η s := funext fun k ↦ by
    by_cases hk : (D.φ (Fin.last n).succ).weight k = 1 <;>
      simp only [low, hes, hk, e, η, ↓reduceIte, ↓reduceDIte]
  refine ⟨⟨by simpa only [hlow] using hs.1, fun k hk ↦ ?_⟩, by simp only [hlow, l],
    by simpa only [hlow] using hs.2, fun k ↦ ?_⟩
  · simp only [hes, e, hk, ↓reduceIte]
  · simp only [hes, e, k.property, ↓reduceIte, η, ↓reduceDIte]

end Tail

/-! ### Coordinates on the readings near a broken half-trajectory -/

public section

/-- **Coordinates near a broken half-trajectory.** Let `X` satisfy the Morse–Smale condition, let
`y` lie on the unstable manifold of the last critical point of the chain `D`, and let `F` have
dimension `ind (D.x 0) - (n + 1)`. On a neighbourhood `U` of the points `D.m` and the end `y`, there
is a continuous map `Ξ` to `(Fin (n + 1) → ℝ) × F` which is injective on the closure of the readings
of the unbroken half-trajectories. On this closure its first `n + 1` coordinates, the gluing
parameters, are nonnegative. The parameter at a critical point of the chain vanishes exactly when
the next point, or the end for the last critical point, comes from that critical point. All small
coordinates `s` with positive gluing parameters are those of the reading `L s` of an unbroken
half-trajectory, which tends to `(D.m, y)` as `s` tends to `0`. -/
theorem exists_coordinates_closure_unbrokenReadings (hf : IsMorse 𝓘(ℝ, E) f)
    (h : hX.IsMorseSmale) {y : M} (hy : y ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + (n + 1) = manifoldMorseIndex 𝓘(ℝ, E) f (D.x 0)) :
    ∃ U ∈ 𝓝 (D.m, y), ∃ (Ξ : (Fin (n + 1) → M) × M → (Fin (n + 1) → ℝ) × F)
      (L : (Fin (n + 1) → ℝ) × F → (Fin (n + 1) → M) × M),
      ContinuousOn Ξ U ∧ InjOn Ξ (U ∩ closure D.unbrokenReadings) ∧
      (∀ p ∈ U ∩ closure D.unbrokenReadings, (∀ j, 0 ≤ (Ξ p).1 j) ∧
        (∀ j : Fin n, (Ξ p).1 j.castSucc = 0 ↔
          p.1 j.succ ∈ hX.flow.unstableSet (D.x j.succ.castSucc)) ∧
        ((Ξ p).1 (Fin.last n) = 0 ↔ p.2 ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))))) ∧
      Tendsto L (𝓝 0) (𝓝 (D.m, y)) ∧
      ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, L s ∈ D.unbrokenReadings ∧ Ξ (L s) = s := by
  obtain ⟨T, rfl⟩ := D.exists_tail hf hy
  -- The coordinates are those of the chain `D` and the coordinates of negative weight at the end.
  set N := {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ
  have hN : finrank ℝ N = manifoldMorseIndex 𝓘(ℝ, E) f (D.x (Fin.last (n + 1))) :=
    (D.φ (Fin.last n).succ).finrank_snd_splitCoord
  have hle := h.add_manifoldMorseIndex_le_of_chain hf (x := D.x) rfl rfl D.ne D.mem
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hle
  let G := EuclideanSpace ℝ (Fin g)
  have hG : finrank ℝ G = g := finrank_euclideanSpace_fin
  let e : (G × N) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, hN, hG]; omega)
  obtain ⟨κ, L₀, U, hU, hκ, hinj, hL₀, hsol⟩ := D.exists_coordinates_isGlued hf h (F := G)
    (by rw [hG]; omega)
  obtain ⟨L, hL, hLs⟩ := T.exists_tendsto_isGlued hL₀ hsol
  obtain ⟨V, hVo, hV, hVs, hcl⟩ := T.exists_isOpen_forall_isGlued hf hU
  let ex : (Fin (n + 1) → M) × M → N := fun p k ↦ T.exit p.2 k.val - T.exit T.y k.val
  refine ⟨V, hVo.mem_nhds hV, fun p ↦ (T.param p, e (κ (T.value p), ex p)),
    fun s ↦ L (s.1, e.symm s.2), fun p hp ↦ ?_, fun p hp p' hp' heq ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩
  · have hn := (hVs p hp).1
    have hex : ContinuousAt ex p := continuousAt_pi.2 fun k ↦
      (continuousAt_pi.1 hn.continuousAt_exit k.val).sub continuousAt_const
    have hκR : ContinuousWithinAt (fun p ↦ κ (T.value p)) V p :=
      (hκ _ (hVs p hp).2).comp hn.continuousAt_value.continuousWithinAt fun p' hp' ↦ (hVs p' hp').2
    exact hn.continuousAt_param.continuousWithinAt.prodMk
      (e.continuous.continuousAt.comp_continuousWithinAt (hκR.prodMk hex.continuousWithinAt))
  · obtain ⟨hpar, hval⟩ := Prod.ext_iff.1 heq
    obtain ⟨hκe, hexe⟩ := Prod.ext_iff.1 (e.injective hval)
    obtain ⟨-, hg, hfl⟩ := hcl p hp
    obtain ⟨-, hg', hfl'⟩ := hcl p' hp'
    exact hg.eq_of_param_eq hinj hg' (hVs p hp.1) (hVs p' hp'.1) hfl hfl' hpar hκe fun k hk ↦
      sub_left_injective (congrFun hexe ⟨k, hk⟩)
  · obtain ⟨hnn, hg, -⟩ := hcl p hp
    have hn := (hVs p hp.1).1
    refine ⟨hnn, fun j ↦ ?_, hg.last_eq_zero_iff hn⟩
    exact hg.1.param_eq_zero_iff hn.fst j
  · exact hL.comp (Continuous.tendsto' (by fun_prop) _ _ (Prod.ext rfl (map_zero e.symm)))
  · have hE : Tendsto (fun s : (Fin (n + 1) → ℝ) × F ↦ (s.1, e.symm s.2)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (Prod.ext rfl (map_zero e.symm))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hE.eventually hLs),
      nhdsWithin_le_nhds ((hL.comp hE).eventually T.isNear.eventually)]
      with s hs ⟨hg, hfst, ⟨hfl, hκs⟩, hexit⟩ hn
    have hpar := hg.param_eq hn
    refine ⟨hg.mem_unbrokenReadings hn hs fun i ↦ by rw [hfst]; exact hfl i, Prod.ext hpar ?_⟩
    refine (e.symm_apply_eq.1 (Prod.ext ?_ (funext fun k ↦ ?_)).symm).symm
    · simp only [Tail.value, hpar]
      rw [hfst]
      exact hκs
    · simp only [ex]
      rw [hexit k, add_sub_cancel_left]

end

end MorseBoxChain

end TauCeti
