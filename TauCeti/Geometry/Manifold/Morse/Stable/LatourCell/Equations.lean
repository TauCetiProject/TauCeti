/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Corner.Equations
import TauCeti.Geometry.Manifold.TangentCone.Parametrization
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import TauCeti.Geometry.Manifold.Morse.Stable.Compactification
import TauCeti.Geometry.Manifold.Morse.Stable.UnstableCompactification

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
comes from `x 0`. The set `TauCeti.MorseBoxChain.unbrokenReadings` consists of such pairs of points
on one orbit from `x 0`; when `z` lies below the levels of the `m i` they are exactly the readings
of unbroken half-trajectories, and the readings of all half-trajectories near the given one are in
the closure of this set. The main result
(`TauCeti.MorseBoxChain.exists_coordinates_closure_unbrokenReadings`) says that near `(m, y)` this
closure has coordinates `(t, v)`: one *gluing parameter* `t j ≥ 0` for each of the `n + 1` critical
points `x 1, …, x (n + 1)`, which vanishes exactly when the half-trajectory breaks there, and
`ind (x 0) - (n + 1)` further coordinates `v`. All small coordinates with positive gluing parameters
occur, and are those of unbroken half-trajectories. The end `z` is a function of the coordinates,
defined also for negative gluing parameters and of class `C¹` at `0`, and its derivative in the
directions of `v` reaches the tangent space at `y` of the unstable manifold of `x (n + 1)`.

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
applies when `z` is near `x (n + 1)`, where the flow has no direction. Since the implicit function
theorem gives solutions of class `C¹` for all small parameters, `z` is of class `C¹` in `(t, v)`.
For `t = 0` and vanishing further coordinates of the chain, `v` contains the coordinates of negative
weight of the exit point, so `z` runs through the points of the unstable manifold of `x (n + 1)`
near `y`.

## Main definitions

* `TauCeti.MorseBoxChain.unbrokenReadings`: points on the levels of the `m i` and an end, all on
  one orbit from `x 0`; near a broken half-trajectory, the readings of the unbroken ones.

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

/-- **Points on one orbit from the first critical point**, read on the levels of the `D.m i`. The
pairs of points `l i` on the levels of the points `D.m i` and an end `z` such that `z` lies on the
unstable manifold of the first critical point `D.x 0` and all the points `l i` lie on the orbit of
`z`. The points `l i` may lie before or after `z` on the orbit. When `z` lies below the levels of
the `D.m i`, as near a half-trajectory that ends below them, these pairs are the readings of the
unbroken half-trajectories from `D.x 0`: their points on those levels and their end. -/
def unbrokenReadings : Set ((Fin (n + 1) → M) × M) :=
  {p | p.2 ∈ hX.flow.unstableSet (D.x 0) ∧
    ∀ i, (∃ T, hX.flow T p.2 = p.1 i) ∧ f (p.1 i) = f (D.m i)}

@[simp]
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

/-- The coordinates of negative weight of the point where the orbit of `z` leaves the last box. -/
private noncomputable def exitNeg (z : M) : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ :=
  fun k ↦ T.exit z k

/-- The points `l i` and the end `z` solve the gluing equations with the parameters `t`. -/
private def IsGlued (t : Fin (n + 1) → ℝ) (p : (Fin (n + 1) → M) × M) : Prop :=
  D.IsGlued (Fin.init t) (t (Fin.last n) • T.exitNeg p.2) p.1 ∧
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

private theorem IsNear.continuousAt_exitNeg (h : T.IsNear p) :
    ContinuousAt (fun p : (Fin (n + 1) → M) × M ↦ T.exitNeg p.2) p :=
  continuousAt_pi.2 fun k ↦ continuousAt_pi.1 h.continuousAt_exit k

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
      simpa only [fromBelow_last, hk, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, exitNeg, exit,
        entry_apply] using (D.isGlued_iff.1 h.1 (Fin.last n)).2 k hk
  have hz : hX.flow (R + S) (p.1 0) = p.2 := by rw [Flow.map_add, hS, hR]
  refine ⟨hz ▸ (Flow.apply_mem_unstableSet_iff _ _).2 h0, fun i ↦ ⟨?_, hf i⟩⟩
  obtain ⟨U, hU⟩ := horb i
  exact ⟨U + -(R + S), by rw [← hz, Flow.map_add, Flow.map_neg_apply_map, hU]⟩

variable (T) in
/-- Near the half-trajectory, the readings of the unbroken half-trajectories solve the gluing
equations with positive parameters. -/
private theorem eventually_exists_isGlued (hf : IsMorse 𝓘(ℝ, E) f) :
    ∀ᶠ p in 𝓝 (D.m, T.y), p ∈ D.unbrokenReadings → ∃ t, (∀ j, 0 < t j) ∧ T.IsGlued t p := by
  have hlt := hX.apply_flow_le_of_chain D.mem T.mem (Fin.last (n + 1)) 0
  rw [Flow.map_zero_apply] at hlt
  replace hlt := hlt.trans_lt (D.apply_m_mem_Ioo (Fin.last n)).1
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
    exact hg _ fun k ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, exitNeg, exit, entry_apply] using hneg k k.property
  · simpa only [Fin.snoc_last, entry_apply, exit] using hpos

private theorem init_param (p : (Fin (n + 1) → M) × M) : Fin.init (T.param p) = D.param p.1 :=
  Fin.init_snoc (α := fun _ ↦ ℝ) _ _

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
  refine ⟨fun j ↦ ge_of_tendsto
    ((continuousAt_pi.1 hp.continuousAt_param j).tendsto.mono_left hle)
      (hev.mono fun p' h ↦ (h.1 j).le), ?_, fun k hk ↦ ?_⟩
  · rw [init_param]
    refine (hp.fst.isGlued_param_of_mem_closure (mem_closure_of_tendsto
      ((hlast.smul (hp.continuousAt_exitNeg.tendsto.mono_left hle)).prodMk_nhds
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
    ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M) :=
  (T.param p (Fin.last n) • T.exitNeg p.2, p.1)

private theorem IsNear.continuousAt_value (hp : T.IsNear p) : ContinuousAt T.value p :=
  ((continuousAt_pi.1 hp.continuousAt_param _).smul hp.continuousAt_exitNeg).prodMk
    continuousAt_fst

variable (T) in
private theorem value_self : T.value (D.m, T.y) = (0, D.m) := by
  have hexit : T.exit T.y (index (D := D)) = 0 :=
    T.isNear.snd_mem_unstableSet_iff.1 T.mem _ weight_index
  simp only [value, param, Fin.snoc_last, hexit, zero_div, zero_smul]

variable (T) in
/-- Near the half-trajectory, the points in the closure of the readings of the unbroken
half-trajectories solve the equations with nonnegative parameters, on the levels of the `D.m i`. -/
private theorem exists_isOpen_forall_isGlued (hf : IsMorse 𝓘(ℝ, E) f)
    {U : Set (({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M))}
    (hU : U ∈ 𝓝 (0, D.m)) :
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
    {κ : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M) → G}
    {U : Set (({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M))}
    (hinj : InjOn (fun p ↦ ((D.param p.2, p.1), κ p))
      {p ∈ U | D.IsGlued (D.param p.2) p.1 p.2 ∧ ∀ i, f (p.2 i) = f (D.m i)})
    {p' : (Fin (n + 1) → M) × M} (hg : T.IsGlued (T.param p) p) (hg' : T.IsGlued (T.param p') p')
    (hp : T.IsNear p ∧ T.value p ∈ U) (hp' : T.IsNear p' ∧ T.value p' ∈ U)
    (hfl : ∀ i, f (p.1 i) = f (D.m i)) (hfl' : ∀ i, f (p'.1 i) = f (D.m i))
    (hpar : T.param p = T.param p') (hκ : κ (T.value p) = κ (T.value p'))
    (hneg : ∀ k, ¬(D.φ (Fin.last n).succ).weight k = 1 → T.exit p.2 k = T.exit p'.2 k) :
    p = p' := by
  -- The values at the end agree, and so do the points of the chain.
  have hlow : T.exitNeg p.2 = T.exitNeg p'.2 := funext fun k ↦ hneg k k.property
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
/-- The exit point depends on the end in a way of class `C¹`. -/
private theorem contMDiffAt_exit :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 T.exit T.y :=
  (D.φ (Fin.last n).succ).coord.toLinearMap.toContinuousLinearMap.contMDiff.contMDiffAt.comp T.y
    (hX.contMDiffAt_one_toChart_comp_flow T.isNear.exit_mem)

variable (T) in
private theorem contMDiffAt_exitNeg :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) 1 T.exitNeg T.y :=
  contMDiffAt_pi_module_iff.2 fun k ↦ contMDiffAt_pi_module_iff.1 T.contMDiffAt_exit k

variable (T) in
/-- The end depends on the exit point in a way of class `C¹`. -/
private theorem contMDiffAt_ofExit :
    ContMDiffAt 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 𝓘(ℝ, E) 1 T.ofExit (T.exit T.y) := by
  have ht : (D.φ (Fin.last n).succ).coord.symm (T.exit T.y) ∈
      (D.φ (Fin.last n).succ).toChart.target := D.mem_target _ _ T.norm_b_lt
  exact ((hX.contMDiff_flow_apply T.b).of_le (by simp)).contMDiffAt.comp _
    ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le (by simp)
      (D.φ (Fin.last n).succ).mem_maximalAtlas) ht).comp _
        (D.φ (Fin.last n).succ).coord.symm.toLinearMap.toContinuousLinearMap.contMDiff.contMDiffAt)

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
  filter_upwards [(D.φ _).isOpen_preimage_coord_symm_target.mem_nhds
    (D.mem_target _ _ T.norm_b_lt)] with e he
  rw [exit, ofExit, Flow.map_neg_apply_map, (D.φ _).toChart.right_inv he,
    LinearEquiv.apply_symm_apply]

/-- The gluing parameters, coordinates in `G`, and the coordinates of negative weight of the exit
point. -/
private abbrev Coord (D : MorseBoxChain hX n) (G : Type*) : Type _ :=
  (Fin (n + 1) → ℝ) × G × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)

section Solve

variable {G : Type*} [NormedAddCommGroup G]

variable (T) in
/-- The argument of the solution of the gluing equations of the chain, for given coordinates of the
half-trajectory: the parameters at the breaks before the last, and the value at the end, which is
the last parameter times the coordinates of negative weight of the exit point. -/
private noncomputable def chainArg (s : Coord D G) :
    ((Fin n → ℝ) × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)) × G :=
  ((Fin.init s.1, s.1 (Fin.last n) •
    fun k : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} ↦ T.exit T.y k + s.2.2 k), s.2.1)

variable (T) in
private theorem chainArg_zero : T.chainArg (0 : Coord D G) = 0 :=
  Prod.ext (Prod.ext rfl (zero_smul ℝ _)) rfl

variable (T) in
private theorem contDiff_chainArg [NormedSpace ℝ G] {m : WithTop ℕ∞} :
    ContDiff ℝ m (T.chainArg (G := G)) := by
  refine ContDiff.prodMk (.prodMk (contDiff_pi.2 fun j ↦ ?_) (contDiff_pi.2 fun k ↦ ?_))
    (by fun_prop)
  · exact (contDiff_apply ℝ (fun _ ↦ ℝ) j.castSucc).comp contDiff_fst
  · simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop

variable (T) in
/-- The exit point with given coordinates of the half-trajectory: its coordinates of negative weight
are prescribed, and those of positive weight are the last parameter times those of the last entry
point `D.entry (Fin.last n) l`. -/
private noncomputable def exitPoint (l : M) (s : Coord D G) (k : Fin (finrank ℝ E)) : ℝ :=
  if hk : (D.φ (Fin.last n).succ).weight k = 1 then
    s.1 (Fin.last n) * D.entry (Fin.last n) l k else T.exit T.y k + s.2.2 ⟨k, hk⟩

variable (T) in
private theorem exitPoint_zero (l : M) : T.exitPoint l (0 : Coord D G) = T.exit T.y := by
  funext k
  by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
  · simp only [exitPoint, hk, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, zero_mul,
      T.isNear.snd_mem_unstableSet_iff.1 T.mem k hk]
  · simp only [exitPoint, hk, ↓reduceDIte, Prod.snd_zero, Pi.zero_apply, add_zero]

/-- The exit point is of class `C¹` at `0` in the coordinates, if the last point of the chain is. -/
private theorem contDiffAt_exitPoint [NormedSpace ℝ G] {l : Coord D G → M}
    (hl : ContMDiffAt 𝓘(ℝ, Coord D G) 𝓘(ℝ, E) 1 l 0) (hl0 : l 0 = D.m (Fin.last n)) :
    ContDiffAt ℝ 1 (fun s ↦ T.exitPoint (l s) s) 0 := by
  have hent : ContDiffAt ℝ 1 (fun s ↦ D.entry (Fin.last n) (l s)) 0 :=
    ((hl0 ▸ D.contMDiffAt_entry (Fin.last n) :
      ContMDiffAt _ _ _ (D.entry (Fin.last n)) (l 0)).comp 0 hl).contDiffAt
  refine contDiffAt_pi.2 fun k ↦ ?_
  by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
  · simp only [exitPoint, hk, ↓reduceDIte]
    exact ContDiffAt.mul (by fun_prop) (contDiffAt_pi.1 hent k)
  · simp only [exitPoint, hk, ↓reduceDIte]
    fun_prop

/-- **Solving the gluing equations of a half-trajectory.** Let `L₀` solve the gluing equations of
the chain `D` for each small value at the end, with a further property `P`. For small gluing
parameters `t`, and coordinates of negative weight `η` of the exit point near those of `T.y`, take
the solution whose value at the end is `t (last n) • η`; its last entry point then gives the
coordinates of positive weight of the exit point, and so the end. If the last point of `L₀` is of
class `C¹` at `0`, then so is the end. -/
private theorem exists_tendsto_isGlued [NormedSpace ℝ G] (T : D.Tail)
    {L₀ : ((Fin n → ℝ) × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)) × G → Fin (n + 1) → M}
    (hL₀ : Tendsto L₀ (𝓝 0) (𝓝 D.m))
    (hL₀' : ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) ×
      ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)) × G) 𝓘(ℝ, E) 1
        (fun s ↦ L₀ s (Fin.last n)) 0)
    {P : ((Fin n → ℝ) × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)) × G → Prop}
    (hsol : ∀ᶠ s in 𝓝 0, D.IsGlued s.1.1 s.1.2 (L₀ s) ∧ P s) :
    ∃ L : Coord D G → (Fin (n + 1) → M) × M,
      Tendsto L (𝓝 0) (𝓝 (D.m, T.y)) ∧
      ContMDiffAt 𝓘(ℝ, Coord D G) 𝓘(ℝ, E) 1 (fun s ↦ (L s).2) 0 ∧
      ∀ᶠ s in 𝓝 0, T.IsGlued s.1 (L s) ∧
        (L s).1 = L₀ ((Fin.init s.1, s.1 (Fin.last n) • T.exitNeg (L s).2), s.2.1) ∧
        P ((Fin.init s.1, s.1 (Fin.last n) • T.exitNeg (L s).2), s.2.1) ∧
        ∀ k, T.exit (L s).2 k.val = T.exit T.y k.val + s.2.2 k := by
  have harg : Tendsto (T.chainArg (G := G)) (𝓝 0) (𝓝 0) :=
    (T.contDiff_chainArg (m := 0)).continuous.tendsto' _ _ T.chainArg_zero
  have hl : Tendsto (L₀ ∘ T.chainArg) (𝓝 0) (𝓝 D.m) := hL₀.comp harg
  have hl0 : (L₀ ∘ T.chainArg) 0 = D.m :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (hl.mono_left (pure_le_nhds 0))
  have hld : ContMDiffAt 𝓘(ℝ, Coord D G) 𝓘(ℝ, E) 1 (fun s ↦ L₀ (T.chainArg s) (Fin.last n)) 0 :=
    ContMDiffAt.comp (g := fun s ↦ L₀ s (Fin.last n)) 0 (by rwa [T.chainArg_zero])
      T.contDiff_chainArg.contMDiff.contMDiffAt
  let e : Coord D G → Fin (finrank ℝ E) → ℝ := fun s ↦
    T.exitPoint (L₀ (T.chainArg s) (Fin.last n)) s
  have hed : ContDiffAt ℝ 1 e 0 := contDiffAt_exitPoint hld (congrFun hl0 _)
  have he0 : e 0 = T.exit T.y := T.exitPoint_zero _
  have he : Tendsto e (𝓝 0) (𝓝 (T.exit T.y)) := he0 ▸ hed.continuousAt.tendsto
  refine ⟨fun s ↦ (L₀ (T.chainArg s), T.ofExit (e s)),
    hl.prodMk_nhds (T.tendsto_ofExit.comp he), ContMDiffAt.comp (g := T.ofExit) (f := e) 0
      (by rw [he0]; exact T.contMDiffAt_ofExit) hed.contMDiffAt, ?_⟩
  filter_upwards [harg.eventually hsol, he.eventually T.eventually_exit_ofExit] with s hs hes
  have hlow : T.exitNeg (T.ofExit (e s)) =
      fun k : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} ↦ T.exit T.y k + s.2.2 k :=
    funext fun k ↦ by
      simp only [exitNeg, hes, e, exitPoint, k.property, ↓reduceDIte]
  refine ⟨⟨by simpa only [hlow, chainArg] using hs.1, fun k hk ↦ ?_⟩, by simp only [hlow, chainArg],
    by simpa only [hlow, chainArg] using hs.2, fun k ↦ congrFun hlow k⟩
  simp only [hes, e, exitPoint, hk, ↓reduceDIte]

/-- **The ends with vanishing last parameter.** Let the ends `(L s).2` solve the equations with the
parameters `s.1` and have the coordinates of negative weight prescribed by `s.2.2`, and let `L s`
tend to the half-trajectory. Every point `z` near `T.y` of the unstable manifold of the last
critical point is such an end, with all parameters `0`: the one with its coordinates of negative
weight. -/
private theorem eventually_snd_eq {L : Coord D G → (Fin (n + 1) → M) × M}
    (hL : Tendsto L (𝓝 0) (𝓝 (D.m, T.y)))
    (hLs : ∀ᶠ s in 𝓝 0, T.IsGlued s.1 (L s) ∧
      ∀ k, T.exit (L s).2 k.val = T.exit T.y k.val + s.2.2 k) :
    ∀ᶠ z in 𝓝[hX.flow.unstableSet (D.x (Fin.last n).succ)] T.y,
      (L (0, 0, T.exitNeg z - T.exitNeg T.y)).2 = z := by
  have hz : Tendsto (fun z ↦ (D.m, z)) (𝓝 T.y) (𝓝 (D.m, T.y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hs : Tendsto (fun z ↦ ((0, 0, T.exitNeg z - T.exitNeg T.y) : Coord D G)) (𝓝 T.y) (𝓝 0) := by
    have h := (T.isNear.continuousAt_exitNeg.tendsto.comp hz).sub_const (T.exitNeg T.y)
    rw [sub_self] at h
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hz.eventually T.isNear.eventually),
    nhdsWithin_le_nhds (hs.eventually hLs),
    nhdsWithin_le_nhds ((hL.comp hs).eventually T.isNear.eventually)] with z hzu hzn ⟨hg, hneg⟩ hn
  refine hn.snd_eq_of_exit_eq hzn (funext fun k ↦ ?_)
  by_cases hk : (D.φ (Fin.last n).succ).weight k = 1
  · exact (hg.2 k hk).trans ((zero_mul _).trans (hzn.snd_mem_unstableSet_iff.1 hzu k hk).symm)
  · exact (hneg ⟨k, hk⟩).trans (add_sub_cancel _ _)

/-- **Coordinates near a broken half-trajectory**, for the space of further coordinates
`G × ({k // ¬weight k = 1} → ℝ)` of coordinates of the chain and coordinates of negative weight of
the exit point. -/
private theorem exists_coordinates (T : D.Tail) (hf : IsMorse 𝓘(ℝ, E) f) (h : hX.IsMorseSmale)
    [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (hG : finrank ℝ G + n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f (D.x (Fin.last (n + 1))) =
      manifoldMorseIndex 𝓘(ℝ, E) f (D.x 0)) :
    ∃ U ∈ 𝓝 (D.m, T.y), ∃ (Ξ : (Fin (n + 1) → M) × M → Coord D G)
      (L : Coord D G → (Fin (n + 1) → M) × M),
      ContinuousOn Ξ U ∧ LeftInvOn L Ξ (U ∩ closure D.unbrokenReadings) ∧
      (∀ p ∈ U ∩ closure D.unbrokenReadings, (∀ j, 0 ≤ (Ξ p).1 j) ∧
        (∀ j : Fin n, (Ξ p).1 j.castSucc = 0 ↔
          p.1 j.succ ∈ hX.flow.unstableSet (D.x j.succ.castSucc)) ∧
        ((Ξ p).1 (Fin.last n) = 0 ↔ p.2 ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))))) ∧
      Tendsto L (𝓝 0) (𝓝 (D.m, T.y)) ∧ (∀ᶠ s in 𝓝 0, Ξ (L s) = s) ∧
      (∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, L s ∈ D.unbrokenReadings) ∧
      ContMDiffAt 𝓘(ℝ, Coord D G) 𝓘(ℝ, E) 1 (fun s ↦ (L s).2) 0 ∧
      ∀ᶠ z in 𝓝[hX.flow.unstableSet (D.x (Fin.last n).succ)] T.y,
        (L (0, 0, T.exitNeg z - T.exitNeg T.y)).2 = z := by
  obtain ⟨κ, L₀, U, hU, hκ, hinj, hL₀, hL₀', hsol⟩ := D.exists_coordinates_isGlued hf h hG
  obtain ⟨L, hL, hLd, hLs⟩ := T.exists_tendsto_isGlued hL₀ (hL₀' _) hsol
  obtain ⟨V, hVo, hV, hVs, hcl⟩ := T.exists_isOpen_forall_isGlued hf hU
  let Ξ : (Fin (n + 1) → M) × M → Coord D G := fun p ↦
    (T.param p, κ (T.value p), T.exitNeg p.2 - T.exitNeg T.y)
  have hΞ : ContinuousOn Ξ V := fun p hp ↦ by
    have hn := (hVs p hp).1
    have hκR : ContinuousWithinAt (fun p ↦ κ (T.value p)) V p :=
      (hκ _ (hVs p hp).2).comp hn.continuousAt_value.continuousWithinAt fun p' hp' ↦ (hVs p' hp').2
    exact hn.continuousAt_param.continuousWithinAt.prodMk (hκR.prodMk
      (hn.continuousAt_exitNeg.sub continuousAt_const).continuousWithinAt)
  -- The points `L s` solve the equations, and have the coordinates `s`.
  have hLV : ∀ᶠ s in 𝓝 0, L s ∈ V ∧ Ξ (L s) = s ∧ T.IsGlued (T.param (L s)) (L s) ∧
      ∀ i, f ((L s).1 i) = f (D.m i) := by
    filter_upwards [hLs, hL.eventually (hVo.mem_nhds hV)] with s ⟨hg, hfst, ⟨hfl, hκs⟩, hexit⟩ hsV
    have hpar := hg.param_eq (hVs _ hsV).1
    refine ⟨hsV, Prod.ext hpar (Prod.ext ?_ (funext fun k ↦ ?_)), hpar.symm ▸ hg,
      fun i ↦ by rw [hfst]; exact hfl i⟩
    · simp only [Ξ, value, hpar]
      rw [hfst]
      exact hκs
    · exact (congrArg (· - T.exit T.y k) (hexit k)).trans (add_sub_cancel_left _ _)
  have hL0 : L 0 = (D.m, T.y) :=
    tendsto_nhds_unique (tendsto_pure_nhds _ _) (hL.mono_left (pure_le_nhds 0))
  have hΞ0 : Tendsto Ξ (𝓝 (D.m, T.y)) (𝓝 0) := by
    have := (hΞ.continuousAt (hVo.mem_nhds hV)).tendsto
    rwa [show Ξ (D.m, T.y) = 0 from hL0 ▸ hLV.self_of_nhds.2.1] at this
  refine ⟨V ∩ {p | L (Ξ p) ∈ V ∧ Ξ (L (Ξ p)) = Ξ p ∧ T.IsGlued (T.param (L (Ξ p))) (L (Ξ p)) ∧
    ∀ i, f ((L (Ξ p)).1 i) = f (D.m i)}, inter_mem (hVo.mem_nhds hV) (hΞ0.eventually hLV), Ξ, L,
    hΞ.mono inter_subset_left, fun p hp ↦ ?_, fun p hp ↦ ?_, hL, hLV.mono fun s hs ↦ hs.2.1, ?_,
    hLd, eventually_snd_eq hL (hLs.mono fun s hs ↦ ⟨hs.1, hs.2.2.2⟩)⟩
  · obtain ⟨-, hg, hfl⟩ := hcl p ⟨hp.1.1, hp.2⟩
    obtain ⟨hpV, hΞp, hg', hfl'⟩ := hp.1.2
    have h2 := (Prod.ext_iff.1 hΞp).2
    exact hg'.eq_of_param_eq hinj hg (hVs _ hpV) (hVs p hp.1.1) hfl' hfl (congrArg Prod.fst hΞp)
      (congrArg Prod.fst h2) fun k hk ↦ sub_left_injective (congrFun (congrArg Prod.snd h2) ⟨k, hk⟩)
  · obtain ⟨hnn, hg, -⟩ := hcl p ⟨hp.1.1, hp.2⟩
    have hn := (hVs p hp.1.1).1
    exact ⟨hnn, fun j ↦ hg.1.param_eq_zero_iff hn.fst j, hg.last_eq_zero_iff hn⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hLV] with s hs ⟨hsV, hΞs, hg, hfl⟩
    exact hg.mem_unbrokenReadings (hVs _ hsV).1 (fun j ↦ by
      rw [show T.param (L s) = s.1 from congrArg Prod.fst hΞs]; exact hs j) hfl

end Solve

end Tail

/-! ### Coordinates on the readings near a broken half-trajectory -/

public section

/-- **Coordinates near a broken half-trajectory.** Let `X` satisfy the Morse–Smale condition, let
`y` lie on the unstable manifold of the last critical point of the chain `D`, and let `F` have
dimension `ind (D.x 0) - (n + 1)`. On a neighbourhood `U` of the points `D.m` and the end `y`, there
is a continuous map `Ξ` to `(Fin (n + 1) → ℝ) × F`, and for all `s` in `(Fin (n + 1) → ℝ) × F` there
are points and an end `L s`, which tend to `(D.m, y)` as `s` tends to `0`, such that `Ξ (L s) = s`
for small `s`, whatever the signs of its coordinates.

* On the closure of `D.unbrokenReadings`, the pairs of points on one orbit from `D.x 0`, `L` is the
  inverse of `Ξ`; near `(D.m, y)` these pairs are the readings of the unbroken half-trajectories. On
  this closure the first `n + 1` coordinates, the gluing parameters, are nonnegative, and the
  parameter at a critical point of the chain vanishes exactly when the next point, or the end for
  the last critical point, comes from that critical point.
* All small coordinates `s` with positive gluing parameters are those of a point `L s` of
  `D.unbrokenReadings`.
* The end `(L s).2` is of class `C¹` in `s` at `0`, and its derivative maps the vectors tangent to
  the stratum, those in `F`, onto a subspace containing the tangent space at `y` of the unstable
  manifold of the last critical point. -/
theorem exists_coordinates_closure_unbrokenReadings (hf : IsMorse 𝓘(ℝ, E) f)
    (h : hX.IsMorseSmale) {y : M} (hy : y ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + (n + 1) = manifoldMorseIndex 𝓘(ℝ, E) f (D.x 0)) :
    ∃ U ∈ 𝓝 (D.m, y), ∃ (Ξ : (Fin (n + 1) → M) × M → (Fin (n + 1) → ℝ) × F)
      (L : (Fin (n + 1) → ℝ) × F → (Fin (n + 1) → M) × M),
      ContinuousOn Ξ U ∧ LeftInvOn L Ξ (U ∩ closure D.unbrokenReadings) ∧
      (∀ p ∈ U ∩ closure D.unbrokenReadings, (∀ j, 0 ≤ (Ξ p).1 j) ∧
        (∀ j : Fin n, (Ξ p).1 j.castSucc = 0 ↔
          p.1 j.succ ∈ hX.flow.unstableSet (D.x j.succ.castSucc)) ∧
        ((Ξ p).1 (Fin.last n) = 0 ↔ p.2 ∈ hX.flow.unstableSet (D.x (Fin.last (n + 1))))) ∧
      Tendsto L (𝓝 0) (𝓝 (D.m, y)) ∧ (∀ᶠ s in 𝓝 0, Ξ (L s) = s) ∧
      (∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, L s ∈ D.unbrokenReadings) ∧
      ContMDiffAt 𝓘(ℝ, (Fin (n + 1) → ℝ) × F) 𝓘(ℝ, E) 1 (fun s ↦ (L s).2) 0 ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet (D.x (Fin.last (n + 1)))) y) ≤
        LinearMap.range (((mfderiv 𝓘(ℝ, (Fin (n + 1) → ℝ) × F) 𝓘(ℝ, E)
          (fun s ↦ (L s).2) 0).toLinearMap : (Fin (n + 1) → ℝ) × F →ₗ[ℝ] E).comp
            (.inr ℝ (Fin (n + 1) → ℝ) F)) := by
  obtain ⟨T, rfl⟩ := D.exists_tail hf hy
  -- The coordinates are those of the chain `D` and the coordinates of negative weight at the end.
  set N := {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ
  have hN : finrank ℝ N = manifoldMorseIndex 𝓘(ℝ, E) f (D.x (Fin.last (n + 1))) :=
    (D.φ (Fin.last n).succ).finrank_snd_splitCoord
  have hle := h.add_manifoldMorseIndex_le_of_chain hf (x := D.x) rfl rfl D.ne D.mem
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hle
  have hG : finrank ℝ (EuclideanSpace ℝ (Fin g)) = g := finrank_euclideanSpace_fin
  let e : (EuclideanSpace ℝ (Fin g) × N) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, hN, hG]; omega)
  obtain ⟨U, hU, Ξ, L, hΞ, hinv, hpar, hL, hΞL, hLu, hLd, hLz⟩ :=
    T.exists_coordinates hf h (G := EuclideanSpace ℝ (Fin g)) (by rw [hG]; omega)
  let E' : ((Fin (n + 1) → ℝ) × F) ≃L[ℝ] Tail.Coord D (EuclideanSpace ℝ (Fin g)) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr e.symm
  have hE : Tendsto E' (𝓝 0) (𝓝 0) := E'.continuous.tendsto' _ _ (map_zero E')
  have hLd' : ContMDiffAt 𝓘(ℝ, (Fin (n + 1) → ℝ) × F) 𝓘(ℝ, E) 1 (fun s ↦ (L (E' s)).2) 0 :=
    ContMDiffAt.comp (g := fun s ↦ (L s).2) 0 (by rwa [map_zero]) E'.contDiff.contMDiff.contMDiffAt
  refine ⟨U, hU, fun p ↦ E'.symm (Ξ p), fun s ↦ L (E' s), E'.symm.continuous.comp_continuousOn hΞ,
    fun p hp ↦ ?_, fun p hp ↦ hpar p hp, hL.comp hE, ?_, ?_, hLd', ?_⟩
  · exact (congrArg L (E'.apply_symm_apply _)).trans (hinv hp)
  · filter_upwards [hE.eventually hΞL] with s hs
    rw [hs, E'.symm_apply_apply]
  · exact (tendsto_nhdsWithin_iff.2 ⟨hE.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs ↦ hs⟩).eventually hLu
  · refine span_mtangentConeAt_le_range_mfderiv_comp_inr (hLd'.mdifferentiableAt one_ne_zero) hy
      (ρ := fun z ↦ e (0, T.exitNeg z - T.exitNeg T.y)) ?_ ?_ ?_
    · have hρ : ContDiff ℝ 1 fun v : N ↦ e (0, v - T.exitNeg T.y) := e.contDiff.comp (by fun_prop)
      exact (hρ.contMDiff.contMDiffAt.comp T.y T.contMDiffAt_exitNeg).mdifferentiableAt one_ne_zero
    · rw [sub_self]
      exact map_zero e
    · filter_upwards [hLz] with z hz
      refine Eq.trans (congrArg (fun s ↦ (L s).2) ?_) hz
      exact Prod.ext rfl (e.symm_apply_apply _)

end

end MorseBoxChain

end TauCeti
