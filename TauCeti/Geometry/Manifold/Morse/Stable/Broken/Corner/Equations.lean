/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import TauCeti.Analysis.Calculus.ImplicitFunction.Parameter
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.Morse.Stable.Stratum

/-!
# The gluing equations of a broken trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M` and `X` a pseudo-gradient
adapted to `f`. A broken trajectory runs through critical points `x 0, …, x (n + 1)` along
trajectories, its *pieces*, through points `m i` with `m i` between `x i` and `x (i + 1)`. This file
writes the points of `M` near the `m i` that lie on one trajectory, or on a trajectory broken at
some of the critical points `x 1, …, x n`, as the solutions of a system of equations that depends
smoothly on `n` *gluing parameters*, and solves this system by the implicit function theorem. The
system has a further parameter, a *value at the end* `v`, which is `0` for these trajectories. Other
values allow the last piece to pass near `x (n + 1)` and leave it again, as for a half-trajectory
that also breaks there.

**The equations.** Choose Morse charts at the critical points in which `X` is linear, and follow
the orbit of a point `l i` near `m i` forward for a fixed time into the chart at `x (i + 1)`, to a
point with coordinates `entry i (l i)`, and backward for a fixed time into the chart at `x i`, to a
point with coordinates `exit i (l i)`. In the chart at `x (j + 1)`, the flow for time `t` multiplies
the coordinates of positive weight by `e ^ (-t)` and those of negative weight by `e ^ t`. So `l j`
and `l (j + 1)` lie on one orbit that crosses this chart in time `t` exactly when, for the
parameter `τ j = e ^ (-t)`,

* `exit (j + 1) (l (j + 1)) = τ j • entry j (l j)` in the coordinates of positive weight;
* `entry j (l j) = τ j • exit (j + 1) (l (j + 1))` in the coordinates of negative weight.

At `τ j = 0` the same equations say that `l (j + 1)` lies on the unstable manifold of
`x (j + 1)` and `l j` on its stable manifold: the trajectory breaks there. With the conditions that
`l 0` comes from `x 0` and that the coordinates of negative weight of `entry n (l n)` are those of
the prescribed value `v`, these are the *gluing equations* (`TauCeti.MorseBoxChain.IsGlued`). For
`v = 0` the last condition says that `l n` goes to `x (n + 1)`.

**Their solutions.** The equations are smooth in `(τ, v, l)`, also across `τ = 0`. At `τ = 0` and
`v = 0` they decouple into one system for each piece, which says that `l i` lies on the unstable
manifold of `x i` and on the stable manifold of `x (i + 1)`. Its derivative at `m i` is onto exactly
because these manifolds are transverse, which is the Morse–Smale condition. By the implicit function
theorem, the solutions with `f (l i) = f (m i)` are parametrised by `τ`, `v` and
`ind (x 0) - ind (x (n + 1)) - 1 - n` further coordinates
(`TauCeti.MorseBoxChain.exists_coordinates_isGlued`), and depend on them in a `C¹` way at `0`, also
across negative `τ`. All breaks are treated at once. Estimates on
the passage near a critical point enter only to show that the unbroken trajectories near a broken
one solve the equations with positive parameters
(`TauCeti.MorseBoxChain.eventually_exists_isGlued`).

The gluing parameters `τ = e ^ (-t)` in Morse charts where `X` is linear, with `τ = 0` at a break
and equations that stay smooth across `τ = 0`, are those of Wehrheim. Where Wehrheim glues the
breaks one at a time, here a single application of the implicit function theorem solves the
equations at all breaks together.

## Main definitions

* `TauCeti.MorseBoxChain`: Morse charts along the pieces of a broken trajectory.
* `TauCeti.MorseBoxChain.IsGlued`: the gluing equations.
* `TauCeti.MorseBoxChain.param`: the gluing parameters, read off the points.
* `TauCeti.MorseBoxChain.IsNear`: the points near the pieces to which the equations apply.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_morseBoxChain`: every broken trajectory has a chain of
  Morse boxes.
* `TauCeti.MorseBoxChain.exists_coordinates_isGlued`: under the Morse–Smale condition, the
  solutions of the gluing equations have the gluing parameters, the value at the end and finitely
  many further coordinates as coordinates.
* `TauCeti.MorseBoxChain.IsGlued.forall_exists_flow_eq` and
  `TauCeti.MorseBoxChain.eventually_exists_isGlued`: near the pieces, the solutions with positive
  parameters are the points on one orbit that comes from `x 0`.
* `TauCeti.MorseBoxChain.IsGlued.last_mem_stableSet`: for the value `0` at the end, this orbit goes
  to `x (n + 1)`.
* `TauCeti.MorseBoxChain.IsGlued.param_eq_zero_iff`: the parameter at a critical point vanishes
  exactly when the next piece comes from that critical point.
* `TauCeti.MorseBoxChain.IsNear.isGlued_param_of_mem_closure`: limits of solutions with positive
  parameters are solutions with nonnegative parameters.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing in a Morse chart at a once-broken trajectory).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* L. Qin, *On moduli spaces and CW structures arising from Morse theory on Hilbert manifolds*,
  J. Topol. Anal. 2 (2010), 469–526 (compactified trajectory spaces as manifolds with corners, for
  vector fields that are linear in Morse charts).
* K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and associative
  gluing*, Geom. Topol. Monogr. 18 (2012), 369–450, arXiv:1205.0713, §§1–2 (gluing parameters
  `e^{-T}` in Morse charts where the vector field is linear, and smoothness up to the broken ends).
-/

public section

open Function Set Topology Filter Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **A chain of Morse boxes along a broken trajectory.** Critical points `x 0, …, x (n + 1)`,
points `m i` on trajectories from `x i` to `x (i + 1)`, and at each `x j` a Morse chart in which the
pseudo-gradient `X` is linear, with a box of radius `ρ j` in which the stable and unstable
manifolds of `x j` are the coordinate subspaces. The orbit of `m i` is in the box at `x (i + 1)` at
time `a i` and stays in the chart from then on, and it is in the box at `x i` at time `-b i` and
stays in the chart before then. -/
structure MorseBoxChain (hX : IsAdaptedPseudoGradient f X) (n : ℕ) where
  /-- The critical points through which the broken trajectory runs. -/
  x : Fin (n + 2) → M
  /-- A point on each piece of the broken trajectory. -/
  m : Fin (n + 1) → M
  /-- A Morse chart at each critical point. -/
  φ : ∀ j, MorseChart E f (x j)
  /-- The radii of the boxes, in the coordinates of the Morse charts. -/
  ρ : Fin (n + 2) → ℝ
  /-- A time after which the piece `i` stays in the chart at its lower end. -/
  a : Fin (n + 1) → ℝ
  /-- A time such that the piece `i` is in the chart at its upper end until `-b i`. -/
  b : Fin (n + 1) → ℝ
  /-- The point `m i` lies on a trajectory from `x i` to `x (i + 1)`. -/
  mem : ∀ i, m i ∈ hX.flow.unstableSet (x i.castSucc) ∩ hX.flow.stableSet (x i.succ)
  /-- Consecutive critical points are distinct. -/
  ne : ∀ i : Fin (n + 1), x i.castSucc ≠ x i.succ
  /-- The pseudo-gradient is linear in the charts, with the weights of the charts. -/
  linear : ∀ j, ∀ y ∈ (φ j).toChart.source,
    (φ j).coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ j).toChart y (X y)) =
      fun k ↦ -((φ j).weight k * (φ j).coord ((φ j).toChart y) k)
  /-- The boxes lie in the charts. -/
  mem_target : ∀ j z, ‖z‖ < ρ j → (φ j).coord.symm z ∈ (φ j).toChart.target
  /-- In the box, the stable manifold is where the coordinates of negative weight vanish. -/
  mem_stableSet_iff : ∀ j, ∀ y ∈ (φ j).toChart.source, ‖(φ j).coord ((φ j).toChart y)‖ < ρ j →
    (y ∈ hX.flow.stableSet (x j) ↔
      ∀ k, ¬(φ j).weight k = 1 → (φ j).coord ((φ j).toChart y) k = 0)
  /-- In the box, the unstable manifold is where the coordinates of positive weight vanish. -/
  mem_unstableSet_iff : ∀ j, ∀ y ∈ (φ j).toChart.source,
    ‖(φ j).coord ((φ j).toChart y)‖ < ρ j →
    (y ∈ hX.flow.unstableSet (x j) ↔
      ∀ k, (φ j).weight k = 1 → (φ j).coord ((φ j).toChart y) k = 0)
  /-- The orbit of `m i` stays in the chart at `x (i + 1)` from time `a i` on. -/
  a_mem : ∀ i, a i ∈ hX.linearForwardTimes (φ i.succ) (m i)
  /-- The orbit of `m i` is in the box at `x (i + 1)` at time `a i`. -/
  norm_a_lt : ∀ i, ‖(φ i.succ).coord ((φ i.succ).toChart (hX.flow (a i) (m i)))‖ < ρ i.succ
  /-- The orbit of `m i` stays in the chart at `x i` until time `-b i`. -/
  b_mem : ∀ i, b i ∈ hX.linearBackwardTimes (φ i.castSucc) (m i)
  /-- The orbit of `m i` is in the box at `x i` at time `-b i`. -/
  norm_b_lt : ∀ i, ‖(φ i.castSucc).coord ((φ i.castSucc).toChart (hX.flow (-b i) (m i)))‖ <
    ρ i.castSucc

namespace MorseBoxChain

variable {hX : IsAdaptedPseudoGradient f X} {n : ℕ} (D : MorseBoxChain hX n)

/-- The coordinates, in the Morse chart at the lower end of the piece `i`, of the point where the
orbit of `y` enters the box there. -/
noncomputable def entry (i : Fin (n + 1)) (y : M) : Fin (finrank ℝ E) → ℝ :=
  (D.φ i.succ).coord ((D.φ i.succ).toChart (hX.flow (D.a i) y))

/-- The coordinates, in the Morse chart at the upper end of the piece `i`, of the point where the
orbit of `y` leaves the box there. -/
noncomputable def exit (i : Fin (n + 1)) (y : M) : Fin (finrank ℝ E) → ℝ :=
  (D.φ i.castSucc).coord ((D.φ i.castSucc).toChart (hX.flow (-D.b i) y))

/-- The coordinates from above in the gluing equations: at the piece `j + 1`, the coordinates of the
entry point of the previous piece multiplied by the gluing parameter `τ j`, and `0` at the first
piece. -/
noncomputable def fromAbove (τ : Fin n → ℝ) (l : Fin (n + 1) → M) :
    Fin (n + 1) → Fin (finrank ℝ E) → ℝ :=
  Fin.cases 0 fun j ↦ τ j • D.entry j.castSucc (l j.castSucc)

/-- The coordinates from below in the gluing equations: at the piece `j`, the coordinates of the
exit point of the next piece multiplied by the gluing parameter `τ j`, and at the last piece the
coordinates of negative weight `v`, extended by `0`. -/
noncomputable def fromBelow (τ : Fin n → ℝ) (v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)
    (l : Fin (n + 1) → M) : Fin (n + 1) → Fin (finrank ℝ E) → ℝ :=
  Fin.lastCases (fun k ↦ if hk : (D.φ (Fin.last n).succ).weight k = 1 then 0 else v ⟨k, hk⟩)
    fun j ↦ τ j • D.exit j.succ (l j.succ)

/-- **The gluing equations** for the points `l i` near the pieces of a broken trajectory, with
gluing parameters `τ j` at the intermediate critical points: in the coordinates of positive weight
at the upper end of the piece `i`, the exit point of `l i` is `τ` times the entry point of the piece
above, and in the coordinates of negative weight at its lower end, the entry point of `l i` is `τ`
times the exit point of the piece below. For `τ j = e ^ (-t)`, they say that the flow for time `t`
takes the entry point of the piece `j` to the exit point of the next one. For `τ j = 0`, they say
that these points lie on the stable and the unstable manifold of the critical point between.

There is no piece below the last one, and there the coordinates of negative weight of the entry
point are prescribed by `v`, which has a value for each of these coordinates. For `v = 0` the last
point lies on the stable manifold of the last critical point, as on a trajectory that ends there.
The other values describe trajectories that pass near this critical point and leave it, as in a
half-trajectory that continues below. -/
def IsGlued (τ : Fin n → ℝ) (v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)
    (l : Fin (n + 1) → M) : Prop :=
  ∀ i, (∀ k, (D.φ i.castSucc).weight k = 1 → D.exit i (l i) k = D.fromAbove τ l i k) ∧
    ∀ k, ¬(D.φ i.succ).weight k = 1 → D.entry i (l i) k = D.fromBelow τ v l i k

/-- The entry point of the orbit of `y`, in the chart at the lower end of the piece `i`. -/
theorem entry_apply (i : Fin (n + 1)) (y : M) :
    D.entry i y = (D.φ i.succ).coord ((D.φ i.succ).toChart (hX.flow (D.a i) y)) := (rfl)

/-- The exit point of the orbit of `y`, in the chart at the upper end of the piece `i`. -/
theorem exit_apply (i : Fin (n + 1)) (y : M) :
    D.exit i y = (D.φ i.castSucc).coord ((D.φ i.castSucc).toChart (hX.flow (-D.b i) y)) := (rfl)

/-- The exit point of the orbit of `y` from the box above the piece `j + 1`, in the chart at the
lower end of the piece `j`: the indices `j.succ.castSucc` and `j.castSucc.succ` agree
definitionally. -/
theorem exit_succ_apply (j : Fin n) (y : M) :
    D.exit j.succ y = (D.φ j.castSucc.succ).coord
      ((D.φ j.castSucc.succ).toChart (hX.flow (-D.b j.succ) y)) := (rfl)

/-- The gluing equations, written out at each piece. -/
theorem isGlued_iff {τ : Fin n → ℝ} {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ}
    {l : Fin (n + 1) → M} :
    D.IsGlued τ v l ↔
      ∀ i, (∀ k, (D.φ i.castSucc).weight k = 1 → D.exit i (l i) k = D.fromAbove τ l i k) ∧
        ∀ k, ¬(D.φ i.succ).weight k = 1 → D.entry i (l i) k = D.fromBelow τ v l i k := .rfl

@[simp] theorem fromAbove_zero (τ : Fin n → ℝ) (l : Fin (n + 1) → M) :
    D.fromAbove τ l 0 = 0 := (rfl)

@[simp] theorem fromAbove_succ (τ : Fin n → ℝ) (l : Fin (n + 1) → M) (j : Fin n) :
    D.fromAbove τ l j.succ = τ j • D.entry j.castSucc (l j.castSucc) := (rfl)

@[simp] theorem fromBelow_last (τ : Fin n → ℝ)
    (v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) (l : Fin (n + 1) → M) :
    D.fromBelow τ v l (Fin.last n) =
      fun k ↦ if hk : (D.φ (Fin.last n).succ).weight k = 1 then 0 else v ⟨k, hk⟩ := by
  simp [fromBelow]

@[simp] theorem fromBelow_castSucc (τ : Fin n → ℝ)
    (v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) (l : Fin (n + 1) → M) (j : Fin n) :
    D.fromBelow τ v l j.castSucc = τ j • D.exit j.succ (l j.succ) := by simp [fromBelow]

@[simp] theorem fromAbove_zero_left (l : Fin (n + 1) → M) : D.fromAbove 0 l = 0 := by
  funext i
  refine Fin.cases (by simp) (fun j ↦ by simp) i

@[simp] theorem fromBelow_zero_zero (l : Fin (n + 1) → M) : D.fromBelow 0 0 l = 0 := by
  funext i
  refine Fin.lastCases (by ext; simp) (fun j ↦ by simp) i

/-- The critical points along a chain decrease strictly in value. -/
theorem strictAnti_apply : StrictAnti fun j ↦ f (D.x j) :=
  hX.strictAnti_apply_of_chain D.ne D.mem

/-- The point on a piece of a chain lies strictly between the ends of the piece in value. -/
theorem apply_m_mem_Ioo (i : Fin (n + 1)) :
    f (D.m i) ∈ Ioo (f (D.x i.succ)) (f (D.x i.castSucc)) :=
  hX.mem_Ioo_of_mem_unstableSet_inter_stableSet (D.ne i) (D.mem i)

variable {D} in
/-- **Critical points of a chain listed by an injective index map.** If a predicate `P` on the
critical points of `f` holds exactly at the critical points `x (g j + 1)` of the chain, for an
injective `g : Fin k → Fin (n + 1)`, then `j ↦ x (g j + 1)` is an equivalence from `Fin k` onto the
critical points satisfying `P`. The critical points along a chain decrease strictly in value, so
they are distinct. -/
theorem exists_equiv_of_injective {k : ℕ} {g : Fin k → Fin (n + 1)} (hg : Injective g)
    {P : criticalPoints 𝓘(ℝ, E) f → Prop} (hP : ∀ q, P q ↔ ∃ j, D.x (g j).succ = q) :
    ∃ e : Fin k ≃ {q // P q}, ∀ j, D.x (g j).succ = (e j).val := by
  have hcrit (j : Fin k) : D.x (g j).succ ∈ criticalPoints 𝓘(ℝ, E) f :=
    hX.mem_criticalPoints_of_mem_stableSet (D.mem (g j)).2
  refine ⟨Equiv.ofBijective (fun j ↦ ⟨⟨_, hcrit j⟩, (hP _).2 ⟨j, rfl⟩⟩)
    ⟨fun j j' hjj' ↦ ?_, fun q ↦ ?_⟩, fun _ ↦ rfl⟩
  · have : D.x (g j).succ = D.x (g j').succ := congrArg (fun q : {q // P q} ↦ (q.val : M)) hjj'
    exact hg (Fin.succ_injective _ (D.strictAnti_apply.injective (congrArg f this)))
  · obtain ⟨j, hj⟩ := (hP q).1 q.property
    exact ⟨j, Subtype.ext (Subtype.ext hj)⟩

/-- The space of values of the gluing equations at the piece `i`, together with its level. -/
private abbrev Eqn (i : Fin (n + 1)) : Type :=
  ({k // (D.φ i.castSucc).weight k = 1} → ℝ) × ({k // ¬(D.φ i.succ).weight k = 1} → ℝ) × ℝ

/-- The defect of the points `l i` in the gluing equations, together with the differences of the
levels of `l i` and `m i`. -/
private noncomputable def defect (τ : Fin n → ℝ)
    (v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) (l : Fin (n + 1) → M) (i : Fin (n + 1)) :
    D.Eqn i :=
  (fun k ↦ D.exit i (l i) k - D.fromAbove τ l i k,
    fun k ↦ D.entry i (l i) k - D.fromBelow τ v l i k, f (l i) - f (D.m i))

/-- The defect vanishes on the solutions of the gluing equations on the levels of the `m i`. -/
private theorem defect_eq_zero_iff {τ : Fin n → ℝ}
    {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ} {l : Fin (n + 1) → M} :
    D.defect τ v l = 0 ↔ D.IsGlued τ v l ∧ ∀ i, f (l i) = f (D.m i) := by
  simp only [funext_iff, defect, IsGlued, Prod.ext_iff, Pi.zero_apply, Prod.fst_zero,
    Prod.snd_zero, sub_eq_zero, Subtype.forall, forall_and, and_assoc]

/-! ### The equations at the broken trajectory -/

private theorem flow_a_mem_source (i : Fin (n + 1)) :
    hX.flow (D.a i) (D.m i) ∈ (D.φ i.succ).toChart.source :=
  ((hX.mem_linearForwardTimes _).1 (D.a_mem i)).1

private theorem flow_neg_b_mem_source (i : Fin (n + 1)) :
    hX.flow (-D.b i) (D.m i) ∈ (D.φ i.castSucc).toChart.source :=
  ((hX.mem_linearBackwardTimes _).1 (D.b_mem i)).1

/-- The piece `i` enters the lower box on the stable manifold. -/
private theorem entry_m_eq_zero (i : Fin (n + 1)) {k : Fin (finrank ℝ E)}
    (hk : ¬(D.φ i.succ).weight k = 1) : D.entry i (D.m i) k = 0 :=
  (D.mem_stableSet_iff _ _ (D.flow_a_mem_source i) (D.norm_a_lt i)).1
    ((Flow.apply_mem_stableSet_iff _ _).2 (D.mem i).2) k hk

/-- The piece `i` leaves the upper box on the unstable manifold. -/
private theorem exit_m_eq_zero (i : Fin (n + 1)) {k : Fin (finrank ℝ E)}
    (hk : (D.φ i.castSucc).weight k = 1) : D.exit i (D.m i) k = 0 :=
  (D.mem_unstableSet_iff _ _ (D.flow_neg_b_mem_source i) (D.norm_b_lt i)).1
    ((Flow.apply_mem_unstableSet_iff _ _).2 (D.mem i).1) k hk

/-- The points of the broken trajectory solve the gluing equations at the parameters `0`, with the
value `0` at the end. -/
theorem isGlued_zero : D.IsGlued 0 0 D.m := fun i ↦
  ⟨fun k hk ↦ by simp [D.exit_m_eq_zero i hk], fun k hk ↦ by simp [D.entry_m_eq_zero i hk]⟩

/-- **The dimension count.** The solutions of the gluing equations on the levels of the `m i`, for
fixed gluing parameters and a fixed value at the end, have dimension
`ind (x 0) - ind (x (n + 1)) - 1 - n`. -/
private theorem finrank_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : finrank ℝ F + n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f (D.x (Fin.last (n + 1))) =
      manifoldMorseIndex 𝓘(ℝ, E) f (D.x 0)) :
    finrank ℝ (Fin (n + 1) → E) = finrank ℝ (∀ i, D.Eqn i) + finrank ℝ F := by
  set ind : Fin (n + 2) → ℕ := fun j ↦ manifoldMorseIndex 𝓘(ℝ, E) f (D.x j)
  have hE (i : Fin (n + 1)) :
      finrank ℝ (D.Eqn i) + ind i.castSucc = finrank ℝ E + ind i.succ + 1 := by
    have h₁ := (D.φ i.castSucc).finrank_fst_splitCoord_add_manifoldMorseIndex
    have h₂ := (D.φ i.succ).finrank_snd_splitCoord
    rw [finrank_prod, finrank_prod, finrank_self, h₂]
    simp only [ind]
    omega
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hE i
  have h₁ := Fin.sum_univ_castSucc ind
  have h₂ := Fin.sum_univ_succ ind
  rw [finrank_pi_fintype, finrank_pi_fintype]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum ⊢
  simp only [ind] at hsum h₁ h₂
  omega

/-! ### The derivative of the equations at the broken trajectory -/

section Chart

variable {x : M} (φ : MorseChart E f x) {T : ℝ}

/-- The coordinates in a Morse chart of the point at a fixed time on an orbit are `C¹`. The maps
`TauCeti.MorseBoxChain.entry` and `TauCeti.MorseBoxChain.exit` are of this form. -/
private theorem contMDiffAt_coord_toChart_flow {y : M} (hy : hX.flow T y ∈ φ.toChart.source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1
      (fun y ↦ φ.coord (φ.toChart (hX.flow T y))) y :=
  (φ.coord.toLinearMap.toContinuousLinearMap.contMDiff.contMDiffAt).comp _
    (hX.contMDiffAt_one_toChart_comp_flow hy)

/-- The derivative of the coordinates in a Morse chart of the point at a fixed time on an orbit. -/
private theorem mvfderiv_coord_toChart_flow_apply {y : M} (hy : hX.flow T y ∈ φ.toChart.source)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ φ.coord (φ.toChart (hX.flow T y))) y v =
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.toChart ∘ hX.flow T) y v) := by
  have h := (φ.coord.toLinearMap.toContinuousLinearMap.hasMFDerivAt
    (x := φ.toChart (hX.flow T y))).comp y
      ((hX.contMDiffAt_one_toChart_comp_flow hy).mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact congrArg (· v) h.mfderiv

/-- The coordinates in a Morse chart of the point at a fixed time on the orbit of one of finitely
many points depend continuously on the points. -/
private theorem continuousAt_coord_toChart_flow {l : Fin (n + 1) → M} {i : Fin (n + 1)}
    (hl : hX.flow T (l i) ∈ φ.toChart.source) :
    ContinuousAt (fun l : Fin (n + 1) → M ↦ φ.coord (φ.toChart (hX.flow T (l i)))) l :=
  φ.continuous_coord.continuousAt.comp ((φ.toChart.continuousAt hl).comp
    (f := fun l : Fin (n + 1) → M ↦ hX.flow T (l i))
    (hX.flow.continuous continuous_const (continuous_apply i)).continuousAt)

end Chart

-- `D.entry i` and `D.exit i` unfold to the maps of the section `Chart`, for the chart at the lower
-- end of the piece and the time `D.a i`, and for the chart at its upper end and the time `-D.b i`.

/-- The entry point of a piece depends on the point of the piece in a way of class `C¹`. -/
theorem contMDiffAt_entry (i : Fin (n + 1)) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 (D.entry i) (D.m i) :=
  contMDiffAt_coord_toChart_flow _ (D.flow_a_mem_source i)

private theorem contMDiffAt_exit (i : Fin (n + 1)) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (finrank ℝ E) → ℝ) 1 (D.exit i) (D.m i) :=
  contMDiffAt_coord_toChart_flow _ (D.flow_neg_b_mem_source i)

private theorem mvfderiv_entry_apply (i : Fin (n + 1)) (v : TangentSpace 𝓘(ℝ, E) (D.m i)) :
    mvfderiv 𝓘(ℝ, E) (D.entry i) (D.m i) v = (D.φ i.succ).coord
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((D.φ i.succ).toChart ∘ hX.flow (D.a i)) (D.m i) v) :=
  mvfderiv_coord_toChart_flow_apply _ (D.flow_a_mem_source i) v

private theorem mvfderiv_exit_apply (i : Fin (n + 1)) (v : TangentSpace 𝓘(ℝ, E) (D.m i)) :
    mvfderiv 𝓘(ℝ, E) (D.exit i) (D.m i) v = (D.φ i.castSucc).coord
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((D.φ i.castSucc).toChart ∘ hX.flow (-D.b i)) (D.m i) v) :=
  mvfderiv_coord_toChart_flow_apply _ (D.flow_neg_b_mem_source i) v

/-- Vectors tangent to the unstable manifold above do not move the coordinates of positive weight of
the exit point. -/
private theorem mvfderiv_exit_eq_zero (hf : IsMorse 𝓘(ℝ, E) f) (i : Fin (n + 1))
    {v : TangentSpace 𝓘(ℝ, E) (D.m i)}
    (hv : v ∈ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet (D.x i.castSucc)) (D.m i)))
    {k : Fin (finrank ℝ E)} (hk : (D.φ i.castSucc).weight k = 1) :
    mvfderiv 𝓘(ℝ, E) (D.exit i) (D.m i) v k = 0 := by
  obtain ⟨c, rfl⟩ : v ∈ range (hX.unstableFrame (D.φ i.castSucc) (D.m i)) := by
    rw [hX.range_unstableFrame (D.linear _) hf (D.mem i).1]
    exact hv
  rw [mvfderiv_exit_apply, hX.mfderiv_unstableFrame (D.linear _) (D.b_mem i)]
  refine (congrFun ((D.φ i.castSucc).coord.map_smul _ _) k).trans ?_
  rw [Pi.smul_apply, (D.φ i.castSucc).coord_negativeExtend_of_not_weight_neg c
    (by rw [hk]; norm_num), smul_zero]

/-- Vectors tangent to the stable manifold below do not move the coordinates of negative weight of
the entry point. -/
private theorem mvfderiv_entry_eq_zero (i : Fin (n + 1)) {v : TangentSpace 𝓘(ℝ, E) (D.m i)}
    (hv : v ∈ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet (D.x i.succ)) (D.m i)))
    {k : Fin (finrank ℝ E)} (hk : ¬(D.φ i.succ).weight k = 1) :
    mvfderiv 𝓘(ℝ, E) (D.entry i) (D.m i) v k = 0 := by
  have h := (hX.stableNormal_eq_zero_iff (D.linear _) (D.mem i).2 v).2 hv
  rw [hX.stableNormal_apply (D.linear _) (D.a_mem i),
    smul_eq_zero_iff_right (Real.exp_ne_zero _)] at h
  have h' := congrFun h ⟨k, ((D.φ i.succ).weight_ne_one_iff k).1 hk⟩
  rw [mvfderiv_entry_apply]
  exact ((D.φ i.succ).negativeCoord_apply _ ⟨k, _⟩).symm.trans h'

/-- **The derivative of the equations of one piece is onto.** By the Morse–Smale condition, the
unstable and stable manifolds that meet along the piece are transverse. So the coordinates of
positive weight above, which are the equations of the unstable manifold, and those of negative
weight below, which are the equations of the stable manifold, have independent derivatives. The
velocity of the piece solves both and moves the level. -/
private theorem exists_mvfderiv_eq (hf : IsMorse 𝓘(ℝ, E) f) (h : hX.IsMorseSmale) (i : Fin (n + 1))
    (z : D.Eqn i) : ∃ v : TangentSpace 𝓘(ℝ, E) (D.m i),
      (∀ k, mvfderiv 𝓘(ℝ, E) (D.exit i) (D.m i) v k.val = z.1 k) ∧
      (∀ k, mvfderiv 𝓘(ℝ, E) (D.entry i) (D.m i) v k.val = z.2.1 k) ∧
      mvfderiv 𝓘(ℝ, E) f (D.m i) v = z.2.2 := by
  classical
  -- Solve the first two equations separately, and combine them by transversality.
  obtain ⟨v₁, hv₁⟩ : ∃ v, mvfderiv 𝓘(ℝ, E) (D.exit i) (D.m i) v =
      fun k ↦ if hk : (D.φ i.castSucc).weight k = 1 then z.1 ⟨k, hk⟩ else 0 := by
    obtain ⟨v, hv⟩ := (hX.isInvertible_mfderiv_toChart_comp_flow
      (D.flow_neg_b_mem_source i)).surjective ((D.φ i.castSucc).coord.symm _)
    exact ⟨v, by rw [mvfderiv_exit_apply, hv]; exact LinearEquiv.apply_symm_apply _ _⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v, mvfderiv 𝓘(ℝ, E) (D.entry i) (D.m i) v =
      fun k ↦ if hk : ¬(D.φ i.succ).weight k = 1 then z.2.1 ⟨k, hk⟩ else 0 := by
    obtain ⟨v, hv⟩ := (hX.isInvertible_mfderiv_toChart_comp_flow
      (D.flow_a_mem_source i)).surjective ((D.φ i.succ).coord.symm _)
    exact ⟨v, by rw [mvfderiv_entry_apply, hv]; exact LinearEquiv.apply_symm_apply _ _⟩
  have htop := h.span_mtangentConeAt_sup_eq_top (D.mem i)
  obtain ⟨u, s, hu, hs, hus⟩ : ∃ u s : TangentSpace 𝓘(ℝ, E) (D.m i), u ∈ Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet (D.x i.castSucc)) (D.m i)) ∧ s ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet (D.x i.succ)) (D.m i)) ∧
      u + s = v₂ - v₁ := by
    obtain ⟨u, hu, s, hs, hus⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := v₂ - v₁)))
    exact ⟨u, s, hu, hs, hus⟩
  have hw : v₁ + u = v₂ - s := by
    rw [eq_sub_iff_add_eq, add_assoc]
    exact (congrArg (v₁ + ·) hus).trans (add_sub_cancel _ _)
  -- The velocity solves the first two homogeneous equations, and moves `f`.
  have hreg := hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet (D.ne i) (D.mem i)
  have hXf := (hX.mvfderiv_apply_lt_zero _ hreg).ne
  have hXu := Submodule.subset_span (R := ℝ) (hX.mem_mtangentConeAt_of_isInvariant
    (hX.flow.isInvariant_unstableSet (D.x i.castSucc)) (D.mem i).1)
  have hXs := Submodule.subset_span (R := ℝ) (hX.mem_mtangentConeAt_of_isInvariant
    (hX.flow.isInvariant_stableSet (D.x i.succ)) (D.mem i).2)
  set c := (z.2.2 - mvfderiv 𝓘(ℝ, E) f (D.m i) (v₁ + u)) / mvfderiv 𝓘(ℝ, E) f (D.m i) (X (D.m i))
  refine ⟨v₁ + u + c • X (D.m i), fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      D.mvfderiv_exit_eq_zero hf i hu k.property, D.mvfderiv_exit_eq_zero hf i hXu k.property, hv₁]
    simp [k.property]
  · rw [hw, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      D.mvfderiv_entry_eq_zero i hs k.property, D.mvfderiv_entry_eq_zero i hXs k.property, hv₂]
    simp [k.property]
  · rw [map_add (mvfderiv 𝓘(ℝ, E) f (D.m i)) (v₁ + u), map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hXf, add_sub_cancel]

/-! ### The implicit function theorem -/

/-- The parameters of the gluing equations: the gluing parameters, and the value at the end. -/
private abbrev Param : Type := (Fin n → ℝ) × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)

/-- The product of the preferred charts at the points `m i`. -/
private noncomputable def chart : OpenPartialHomeomorph (Fin (n + 1) → M) (Fin (n + 1) → E) :=
  OpenPartialHomeomorph.pi fun i ↦ chartAt E (D.m i)

private theorem m_mem_chart_source : D.m ∈ D.chart.source := fun i _ ↦ mem_chart_source E (D.m i)

/-- A map read at one of the points in the preferred charts is `C¹`. -/
private theorem contDiffAt_comp_chart_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : Fin (n + 1)} {g : M → F} (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g (D.m i)) :
    ContDiffAt ℝ 1 (fun q : D.Param × (Fin (n + 1) → E) ↦ g (D.chart.symm q.2 i))
      (0, D.chart D.m) :=
  ContDiffAt.comp (g := g ∘ (chartAt E (D.m i)).symm)
    (f := fun q : D.Param × (Fin (n + 1) → E) ↦ q.2 i) (0, D.chart D.m)
    hg.contDiffAt_comp_chartAt_symm (by fun_prop)

private theorem contDiffAt_defect (hf : IsMorse 𝓘(ℝ, E) f) :
    ContDiffAt ℝ 1 (fun q : D.Param × (Fin (n + 1) → E) ↦
      D.defect q.1.1 q.1.2 (D.chart.symm q.2)) (0, D.chart D.m) := by
  have hτ (j : Fin n) : ContDiffAt ℝ 1 (fun q : D.Param × (Fin (n + 1) → E) ↦ q.1.1 j)
      (0, D.chart D.m) := by fun_prop
  have hA (i) : ContDiffAt ℝ 1 (fun q : D.Param × (Fin (n + 1) → E) ↦
      D.fromAbove q.1.1 (D.chart.symm q.2) i) (0, D.chart D.m) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using contDiffAt_const
    · simp only [fromAbove_succ]
      exact (hτ j).smul (D.contDiffAt_comp_chart_symm (D.contMDiffAt_entry j.castSucc))
  have hB (i) : ContDiffAt ℝ 1 (fun q : D.Param × (Fin (n + 1) → E) ↦
      D.fromBelow q.1.1 q.1.2 (D.chart.symm q.2) i) (0, D.chart D.m) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · refine contDiffAt_pi.2 fun k ↦ ?_
      by_cases hk : (D.φ (Fin.last n).succ).weight k = 1 <;>
        simp only [fromBelow_last, hk, ↓reduceDIte] <;> fun_prop
    · simp only [fromBelow_castSucc]
      exact (hτ j).smul (D.contDiffAt_comp_chart_symm (D.contMDiffAt_exit j.succ))
  refine contDiffAt_pi.2 fun i ↦ (contDiffAt_pi.2 fun k ↦ ?_).prodMk
    ((contDiffAt_pi.2 fun k ↦ ?_).prodMk ?_)
  · exact (contDiffAt_pi.1 (D.contDiffAt_comp_chart_symm (D.contMDiffAt_exit i)) k.val).sub
      (contDiffAt_pi.1 (hA i) k.val)
  · exact (contDiffAt_pi.1 (D.contDiffAt_comp_chart_symm (D.contMDiffAt_entry i)) k.val).sub
      (contDiffAt_pi.1 (hB i) k.val)
  · exact (D.contDiffAt_comp_chart_symm ((hf.contMDiff.of_le (by simp)).contMDiffAt)).sub
      contDiffAt_const

/-- **The gluing equations as coordinates.** Under the Morse–Smale condition, the parameters
and the defect in the gluing equations are the first components of a chart of the product of the
space of parameters with `Fin (n + 1) → E` at the broken trajectory. At the parameters `0` the
equations decouple into those of the pieces, whose derivatives are onto. The equations are of class
`C¹`, so the inverse of the chart is of class `C¹` at the image of the broken trajectory. -/
private theorem exists_openPartialHomeomorph (hf : IsMorse 𝓘(ℝ, E) f)
    (h : hX.IsMorseSmale) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f (D.x (Fin.last (n + 1))) =
      manifoldMorseIndex 𝓘(ℝ, E) f (D.x 0)) :
    ∃ Ψ : OpenPartialHomeomorph (D.Param × (Fin (n + 1) → E))
        ((D.Param × ∀ i, D.Eqn i) × F),
      (0, D.chart D.m) ∈ Ψ.source ∧ Ψ (0, D.chart D.m) = 0 ∧
        (∀ q, (Ψ q).1 = (q.1, D.defect q.1.1 q.1.2 (D.chart.symm q.2))) ∧
        ContDiffAt ℝ 1 Ψ.symm 0 := by
  have hG := D.contDiffAt_defect hf
  have hd := (hG.differentiableAt one_ne_zero).hasFDerivAt
  have hbase : D.chart.symm (D.chart D.m) = D.m := D.chart.left_inv D.m_mem_chart_source
  have h0 : D.defect 0 0 D.m = 0 := D.defect_eq_zero_iff.2 ⟨D.isGlued_zero, fun _ ↦ rfl⟩
  have hsurj : Surjective fun e ↦ fderiv ℝ (fun q : D.Param × (Fin (n + 1) → E) ↦
      D.defect q.1.1 q.1.2 (D.chart.symm q.2)) (0, D.chart D.m) (0, e) := by
    intro z
    choose v hv₁ hv₂ hv₃ using fun i ↦ D.exists_mvfderiv_eq hf h i (z i)
    -- At gluing parameters `0` the equations decouple into those of the pieces.
    have hin := hd.comp (D.chart D.m)
      (hasFDerivAt_prodMk_right (0 : D.Param) (D.chart D.m))
    refine ⟨v, funext fun i ↦ ?_⟩
    have hder {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : M → F'} :
        fderiv ℝ (g ∘ (chartAt E (D.m i)).symm) (chartAt E (D.m i) (D.m i)) (v i) =
          mvfderiv 𝓘(ℝ, E) g (D.m i) (v i) :=
      DFunLike.congr_fun (fderiv_comp_chartAt_symm (E := E)) (v i)
    have hpiece {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : M → F'}
        (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F') 1 g (D.m i)) :
        HasFDerivAt (fun e : Fin (n + 1) → E ↦ g (D.chart.symm e i))
          ((fderiv ℝ (g ∘ (chartAt E (D.m i)).symm) (D.chart D.m i)).comp
            (ContinuousLinearMap.proj i)) (D.chart D.m) :=
      HasFDerivAt.comp (g := g ∘ (chartAt E (D.m i)).symm) (D.chart D.m)
        (hg.contDiffAt_comp_chartAt_symm.differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_apply i _)
    have hfi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f (D.m i) := (hf.contMDiff.of_le (by simp)).contMDiffAt
    have h₁ := hpiece (D.contMDiffAt_exit i)
    have h₂ := hpiece (D.contMDiffAt_entry i)
    have h₃ := hpiece hfi
    have hprod := (hasFDerivAt_pi.2 fun k : {k // (D.φ i.castSucc).weight k = 1} ↦
      hasFDerivAt_pi'.1 h₁ k.val).prodMk ((hasFDerivAt_pi.2
        fun k : {k // ¬(D.φ i.succ).weight k = 1} ↦ hasFDerivAt_pi'.1 h₂ k.val).prodMk
          (h₃.sub_const (f (D.m i))))
    have hcomp := (hasFDerivAt_pi'.1 hin i).unique (hprod.congr_of_eventuallyEq
      (.of_forall fun e ↦ by simp [defect]))
    refine (DFunLike.congr_fun hcomp v).trans ?_
    refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) ?_)
    · exact (congrFun hder k.val).trans (hv₁ i k)
    · exact (congrFun hder k.val).trans (hv₂ i k)
    · exact hder.trans (hv₃ i)
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨs⟩ := (hG.hasStrictFDerivAt hd one_ne_zero)
    |>.exists_openPartialHomeomorph_fst_prodMk (F := F) hsurj (D.finrank_eq hF)
  have hval : Ψ (0, D.chart D.m) = 0 := by
    rw [hΨ0]
    exact Prod.ext (Prod.ext rfl ((congrArg _ hbase).trans h0)) rfl
  exact ⟨Ψ, hΨ, hval, hΨ1, hval ▸ hΨs hG⟩

/-! ### Solutions with positive parameters are unbroken trajectories -/

/-- Some coordinate of positive weight of an entry point of the broken trajectory does not vanish:
otherwise the piece would pass through the critical point. -/
theorem exists_entry_ne_zero (i : Fin (n + 1)) :
    ∃ k, (D.φ i.succ).weight k = 1 ∧ D.entry i (D.m i) k ≠ 0 := by
  by_contra! hall
  have h0 : D.entry i (D.m i) = 0 := funext fun k ↦ by
    by_cases hk : (D.φ i.succ).weight k = 1
    exacts [hall k hk, D.entry_m_eq_zero i hk]
  -- Then the piece would pass through the critical point.
  have hx : hX.flow (D.a i) (D.m i) = D.x i.succ := by
    refine (D.φ i.succ).toChart.injOn (D.flow_a_mem_source i) (D.φ i.succ).mem_source ?_
    exact (D.φ i.succ).coord.injective (h0.trans (by rw [(D.φ i.succ).apply_self, map_zero]))
  exact hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet (D.ne i)
    (hX.flow.isInvariant_unstableSet_inter_stableSet _ _ (D.a i) (D.mem i))
    (hx ▸ (D.φ i.succ).mfderiv_self)

/-- A coordinate of positive weight that does not vanish at the entry point of the piece `j`. The
gluing parameter at the critical point below is read in this coordinate. -/
noncomputable def coordIndex (j : Fin n) : Fin (finrank ℝ E) :=
  (D.exists_entry_ne_zero j.castSucc).choose

/-- The coordinate that measures the gluing parameter has positive weight. -/
theorem weight_coordIndex (j : Fin n) : (D.φ j.castSucc.succ).weight (D.coordIndex j) = 1 :=
  (D.exists_entry_ne_zero j.castSucc).choose_spec.1

/-- The denominator of the gluing parameter does not vanish at the broken trajectory. -/
theorem entry_coordIndex_ne_zero (j : Fin n) :
    D.entry j.castSucc (D.m j.castSucc) (D.coordIndex j) ≠ 0 :=
  (D.exists_entry_ne_zero j.castSucc).choose_spec.2

/-- The gluing parameters of the points `l i`: the solution `τ j` of the gluing equation at the
piece `j + 1` in the coordinate `TauCeti.MorseBoxChain.coordIndex`. -/
noncomputable def param (l : Fin (n + 1) → M) (j : Fin n) : ℝ :=
  D.exit j.succ (l j.succ) (D.coordIndex j) / D.entry j.castSucc (l j.castSucc) (D.coordIndex j)

/-- The gluing parameter as a quotient of coordinates of the exit and entry points. -/
theorem param_apply (l : Fin (n + 1) → M) (j : Fin n) : D.param l j =
    D.exit j.succ (l j.succ) (D.coordIndex j) /
      D.entry j.castSucc (l j.castSucc) (D.coordIndex j) :=
  (rfl)

/-- The gluing parameters of the broken trajectory vanish. -/
@[simp] theorem param_m : D.param D.m = 0 := funext fun j ↦ by
  rw [param, D.exit_m_eq_zero j.succ (D.weight_coordIndex j), zero_div, Pi.zero_apply]

/-- Points `l i` near the pieces: their orbits pass through the boxes at both ends of the pieces at
the times `a i` and `-b i`, and their gluing parameters are defined. This holds near the broken
trajectory (`TauCeti.MorseBoxChain.isNear_m`, `TauCeti.MorseBoxChain.IsNear.eventually`). -/
structure IsNear (l : Fin (n + 1) → M) : Prop where
  /-- The orbits enter the charts below the pieces. -/
  entry_mem : ∀ i, hX.flow (D.a i) (l i) ∈ (D.φ i.succ).toChart.source
  /-- They enter the boxes there. -/
  norm_entry_lt : ∀ i, ‖D.entry i (l i)‖ < D.ρ i.succ
  /-- The orbits leave the charts above the pieces. -/
  exit_mem : ∀ i, hX.flow (-D.b i) (l i) ∈ (D.φ i.castSucc).toChart.source
  /-- They leave the boxes there. -/
  norm_exit_lt : ∀ i, ‖D.exit i (l i)‖ < D.ρ i.castSucc
  /-- The denominators of the gluing parameters do not vanish. -/
  entry_coordIndex_ne_zero : ∀ j : Fin n, D.entry j.castSucc (l j.castSucc) (D.coordIndex j) ≠ 0

/-- The points of the broken trajectory are near the pieces. -/
theorem isNear_m : D.IsNear D.m :=
  ⟨D.flow_a_mem_source, D.norm_a_lt, D.flow_neg_b_mem_source, D.norm_b_lt,
    D.entry_coordIndex_ne_zero⟩

variable {D} in
theorem IsNear.continuousAt_entry {l : Fin (n + 1) → M} (hl : D.IsNear l) (i : Fin (n + 1)) :
    ContinuousAt (fun l : Fin (n + 1) → M ↦ D.entry i (l i)) l :=
  continuousAt_coord_toChart_flow _ (hl.entry_mem i)

variable {D} in
theorem IsNear.continuousAt_exit {l : Fin (n + 1) → M} (hl : D.IsNear l) (i : Fin (n + 1)) :
    ContinuousAt (fun l : Fin (n + 1) → M ↦ D.exit i (l i)) l :=
  continuousAt_coord_toChart_flow _ (hl.exit_mem i)

variable {D} in
theorem IsNear.continuousAt_param {l : Fin (n + 1) → M} (hl : D.IsNear l) :
    ContinuousAt D.param l :=
  continuousAt_pi.2 fun j ↦ ((continuousAt_pi.1 (hl.continuousAt_exit j.succ) (D.coordIndex j)).div
    (continuousAt_pi.1 (hl.continuousAt_entry j.castSucc) (D.coordIndex j))
      (hl.entry_coordIndex_ne_zero j))

variable {D} in
/-- Being near the pieces is an open condition. -/
theorem IsNear.eventually {l : Fin (n + 1) → M} (hl : D.IsNear l) : ∀ᶠ l' in 𝓝 l, D.IsNear l' := by
  have hc (t : ℝ) (i : Fin (n + 1)) :
      ContinuousAt (fun l : Fin (n + 1) → M ↦ hX.flow t (l i)) l :=
    (hX.flow.continuous continuous_const (continuous_apply i)).continuousAt
  filter_upwards [eventually_all.2 fun i ↦
      (hc (D.a i) i).eventually ((D.φ i.succ).toChart.open_source.mem_nhds (hl.entry_mem i)),
    eventually_all.2 fun i ↦ (hl.continuousAt_entry i).norm.eventually
      (gt_mem_nhds (hl.norm_entry_lt i)),
    eventually_all.2 fun i ↦ (hc (-D.b i) i).eventually
      ((D.φ i.castSucc).toChart.open_source.mem_nhds (hl.exit_mem i)),
    eventually_all.2 fun i ↦ (hl.continuousAt_exit i).norm.eventually
      (gt_mem_nhds (hl.norm_exit_lt i)),
    eventually_all.2 fun j ↦ (continuousAt_pi.1 (hl.continuousAt_entry j.castSucc)
      (D.coordIndex j)).eventually_ne (hl.entry_coordIndex_ne_zero j)] with l' h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

variable {D}

/-- The equations of the unstable manifold at the upper end of a piece. -/
theorem IsNear.mem_unstableSet_iff {l : Fin (n + 1) → M} (hl : D.IsNear l) (i : Fin (n + 1)) :
    l i ∈ hX.flow.unstableSet (D.x i.castSucc) ↔
      ∀ k, (D.φ i.castSucc).weight k = 1 → D.exit i (l i) k = 0 :=
  (Flow.apply_mem_unstableSet_iff _ _).symm.trans
    (D.mem_unstableSet_iff _ _ (hl.exit_mem i) (hl.norm_exit_lt i))

/-- The equations of the stable manifold at the lower end of a piece. -/
theorem IsNear.mem_stableSet_iff {l : Fin (n + 1) → M} (hl : D.IsNear l) (i : Fin (n + 1)) :
    l i ∈ hX.flow.stableSet (D.x i.succ) ↔
      ∀ k, ¬(D.φ i.succ).weight k = 1 → D.entry i (l i) k = 0 :=
  (Flow.apply_mem_stableSet_iff _ _).symm.trans
    (D.mem_stableSet_iff _ _ (hl.entry_mem i) (hl.norm_entry_lt i))

/-- If the points `l i` solve the gluing equations with a positive parameter at a critical point,
then the points above and below that critical point lie on one orbit. -/
private theorem IsGlued.exists_flow_eq {τ : Fin n → ℝ}
    {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ}
    {l : Fin (n + 1) → M} (h : D.IsGlued τ v l) (hl : D.IsNear l) {j : Fin n} (hτ : 0 < τ j) :
    ∃ T, hX.flow T (l j.castSucc) = l j.succ :=
  IsAdaptedPseudoGradient.exists_flow_eq_of_forall_coord_eq (D.linear j.castSucc.succ)
    (D.mem_target _) hτ (hl.entry_mem _) (hl.norm_entry_lt _) (hl.exit_mem j.succ)
    (hl.norm_exit_lt j.succ)
    (fun k hk ↦ ((h j.succ).1 k (by rw [← Fin.succ_castSucc]; exact hk)).trans (by simp [entry]))
    fun k hk ↦ ((h j.castSucc).2 k hk).trans
      (by rw [fromBelow_castSucc, Pi.smul_apply, smul_eq_mul, D.exit_succ_apply])

/-- **Solutions of the gluing equations with positive parameters lie on one orbit**, which comes
from the first critical point. -/
theorem IsGlued.forall_exists_flow_eq {τ : Fin n → ℝ}
    {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ}
    {l : Fin (n + 1) → M} (h : D.IsGlued τ v l) (hl : D.IsNear l) (hτ : ∀ j, 0 < τ j) :
    l 0 ∈ hX.flow.unstableSet (D.x 0) ∧ ∀ i, ∃ T, hX.flow T (l 0) = l i := by
  refine ⟨(hl.mem_unstableSet_iff 0).2 fun k hk ↦ by simpa using (h 0).1 k hk, fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => exact ⟨0, Flow.map_zero_apply _ _⟩
  | succ j ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨S, hS⟩ := h.exists_flow_eq hl (hτ j)
    exact ⟨S + T, by rw [Flow.map_add, hT, hS]⟩

/-- The last point of a solution of the gluing equations with the value `0` at the end lies on the
stable manifold of the last critical point. -/
theorem IsGlued.last_mem_stableSet {τ : Fin n → ℝ} {l : Fin (n + 1) → M} (h : D.IsGlued τ 0 l)
    (hl : D.IsNear l) : l (Fin.last n) ∈ hX.flow.stableSet (D.x (Fin.last (n + 1))) :=
  (hl.mem_stableSet_iff (Fin.last n)).2 fun k hk ↦ by simpa using (h (Fin.last n)).2 k hk

/-- **Points on one orbit near a broken trajectory solve the gluing equations** with positive
parameters, if the orbit comes from the first critical point `D.x 0`, for every `v` with the
coordinates of negative weight of the last entry point. -/
theorem eventually_exists_isGlued (D : MorseBoxChain hX n) (hf : IsMorse 𝓘(ℝ, E) f) :
    ∀ᶠ l in 𝓝 D.m, l 0 ∈ hX.flow.unstableSet (D.x 0) → (∀ i, ∃ T, hX.flow T (l 0) = l i) →
      ∃ τ, (∀ j, 0 < τ j) ∧ ∀ v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ,
        (∀ k, D.entry (Fin.last n) (l (Fin.last n)) k.val = v k) → D.IsGlued τ v l := by
  have hpair (j : Fin n) := (((continuous_apply j.castSucc).prodMk
      (continuous_apply (A := fun _ ↦ M) j.succ)).tendsto D.m).eventually
    (IsAdaptedPseudoGradient.eventually_exists_pos_forall_coord_eq (D.linear j.castSucc.succ) hf
      (D.mem j.castSucc).2 (D.a_mem j.castSucc) (D.mem j.succ).1 (D.b_mem j.succ)
      ((D.apply_m_mem_Ioo j.succ).2.trans (D.apply_m_mem_Ioo j.castSucc).1))
  filter_upwards [eventually_all.2 hpair, D.isNear_m.eventually] with l hl hnear h0 horb
  have hsucc (j : Fin n) : ∃ T, hX.flow T (l j.castSucc) = l j.succ := by
    obtain ⟨T, hT⟩ := horb j.castSucc
    obtain ⟨S, hS⟩ := horb j.succ
    exact ⟨S - T, by rw [← hT, ← Flow.map_add, sub_add_cancel, hS]⟩
  choose τ hτ hexit hentry using fun j ↦ hl j (hsucc j)
  refine ⟨τ, hτ, fun v hv i ↦ ⟨?_, ?_⟩⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact fun k hk ↦ by simpa using (hnear.mem_unstableSet_iff 0).1 h0 k hk
    · exact fun k hk ↦ (hexit j k hk).trans (by simp [entry])
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact fun k hk ↦ by simpa only [fromBelow_last, hk, ↓reduceDIte] using hv ⟨k, hk⟩
    · exact fun k hk ↦ (hentry j k hk).trans
        (by rw [fromBelow_castSucc, Pi.smul_apply, smul_eq_mul, D.exit_succ_apply])

/-! ### The gluing parameters of solutions -/

/-- A solution of the gluing equations near the pieces determines its parameters. -/
theorem IsGlued.param_eq {τ : Fin n → ℝ}
    {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ} {l : Fin (n + 1) → M}
    (h : D.IsGlued τ v l) (hl : D.IsNear l) : D.param l = τ := funext fun j ↦ by
  have := (h j.succ).1 _ (D.weight_coordIndex j)
  rw [fromAbove_succ, Pi.smul_apply, smul_eq_mul] at this
  rw [param, this, mul_div_cancel_right₀ _ (hl.entry_coordIndex_ne_zero j)]

/-- **Limits of solutions of the gluing equations with positive parameters** are solutions with
nonnegative parameters. -/
theorem IsNear.isGlued_param_of_mem_closure
    {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ} {l : Fin (n + 1) → M} (hl : D.IsNear l)
    (hcl : (v, l) ∈
      closure {p : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M) |
        ∃ τ, (∀ j, 0 < τ j) ∧ D.IsGlued τ p.1 p.2}) :
    (∀ j, 0 ≤ D.param l j) ∧ D.IsGlued (D.param l) v l := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  set 𝓕 := 𝓝[{p : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M) |
    ∃ τ, (∀ j, 0 < τ j) ∧ D.IsGlued τ p.1 p.2}] (v, l)
  have hv : Tendsto Prod.fst 𝓕 (𝓝 v) := (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have hle : Tendsto Prod.snd 𝓕 (𝓝 l) := (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ p in 𝓕, (∀ j, 0 < D.param p.2 j) ∧ D.IsGlued (D.param p.2) p.1 p.2 := by
    filter_upwards [self_mem_nhdsWithin, hle.eventually hl.eventually] with p ⟨τ, hτ, hg⟩ hn
    rw [hg.param_eq hn]
    exact ⟨hτ, hg⟩
  have hp (j) := (continuousAt_pi.1 hl.continuousAt_param j).tendsto.comp hle
  have hen (i k) := (continuousAt_pi.1 (hl.continuousAt_entry i) k).tendsto.comp hle
  have hex (i k) := (continuousAt_pi.1 (hl.continuousAt_exit i) k).tendsto.comp hle
  refine ⟨fun j ↦ ge_of_tendsto (hp j) (hev.mono fun p h ↦ (h.1 j).le), fun i ↦
    ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hex i k) ?_ (hev.mono fun p h ↦ (h.2 i).1 k hk)
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simpa using (hp j).mul (hen j.castSucc k)
  · refine tendsto_nhds_unique_of_eventuallyEq (hen i k) ?_ (hev.mono fun p h ↦ (h.2 i).2 k hk)
    induction i using Fin.lastCases with
    | last => simpa only [fromBelow_last, hk, ↓reduceDIte] using tendsto_pi_nhds.1 hv ⟨k, hk⟩
    | cast j => simpa using (hp j).mul (hex j.succ k)

/-- **The parameter vanishes at the breaks**: the parameter of a solution at a critical point
vanishes exactly when the next point lies on the unstable manifold of that critical point. -/
theorem IsGlued.param_eq_zero_iff {τ : Fin n → ℝ}
    {v : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ}
    {l : Fin (n + 1) → M} (h : D.IsGlued τ v l) (hl : D.IsNear l) (j : Fin n) :
    τ j = 0 ↔ l j.succ ∈ hX.flow.unstableSet (D.x j.succ.castSucc) := by
  rw [hl.mem_unstableSet_iff]
  refine ⟨fun h0 k hk ↦ by simp [(h j.succ).1 k hk, h0], fun h0 ↦ ?_⟩
  have := ((h j.succ).1 _ (D.weight_coordIndex j)).symm.trans (h0 _ (D.weight_coordIndex j))
  rw [fromAbove_succ, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_zero.1 this).resolve_right (hl.entry_coordIndex_ne_zero j)

/-- **Solving the gluing equations.** The chart of
`TauCeti.MorseBoxChain.exists_openPartialHomeomorph` gives, for all small parameters and each
small `s.2 : F`, a solution of the gluing equations whose last coordinate in the chart is `s.2`. The
points of the solution are of class `C¹` at `0` in `s`. -/
private theorem exists_tendsto_isGlued (D : MorseBoxChain hX n) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (Ψ : OpenPartialHomeomorph (D.Param × (Fin (n + 1) → E))
      ((D.Param × ∀ i, D.Eqn i) × F))
    (hΨ : (0, D.chart D.m) ∈ Ψ.source) (hΨ0 : Ψ (0, D.chart D.m) = 0)
    (hΨ1 : ∀ q, (Ψ q).1 = (q.1, D.defect q.1.1 q.1.2 (D.chart.symm q.2)))
    (hΨs : ContDiffAt ℝ 1 Ψ.symm 0) :
    ∃ L : D.Param × F → Fin (n + 1) → M, Tendsto L (𝓝 0) (𝓝 D.m) ∧
      (∀ i, ContMDiffAt 𝓘(ℝ, D.Param × F) 𝓘(ℝ, E) 1 (fun s ↦ L s i) 0) ∧
      ∀ᶠ s in 𝓝 0, D.IsGlued s.1.1 s.1.2 (L s) ∧ (∀ i, f (L s i) = f (D.m i)) ∧
        (Ψ ((D.param (L s), s.1.2), D.chart (L s))).2 = s.2 := by
  have hj : Continuous fun s : D.Param × F ↦ ((s.1, (0 : ∀ i, D.Eqn i)), s.2) := by
    fun_prop
  set S : D.Param × F → D.Param × (Fin (n + 1) → E) :=
    fun s ↦ Ψ.symm ((s.1, 0), s.2)
  have h0t : (((0 : D.Param × F).1, (0 : ∀ i, D.Eqn i)), (0 : D.Param × F).2) ∈
      Ψ.target := by
    have := Ψ.map_source hΨ
    rwa [hΨ0] at this
  have hS0 : S 0 = (0, D.chart D.m) := by
    have := Ψ.left_inv hΨ
    rwa [hΨ0] at this
  have hSc : Tendsto S (𝓝 0) (𝓝 (0, D.chart D.m)) := by
    rw [← hS0]
    exact (Ψ.continuousAt_symm h0t).comp (f := fun s : D.Param × F ↦
      ((s.1, (0 : ∀ i, D.Eqn i)), s.2)) hj.continuousAt
  have hS2 : Tendsto (fun s ↦ (S s).2) (𝓝 0) (𝓝 (D.chart D.m)) :=
    (continuous_snd.tendsto _).comp hSc
  have hmt := D.chart.map_source D.m_mem_chart_source
  have hL : Tendsto (fun s ↦ D.chart.symm (S s).2) (𝓝 0) (𝓝 D.m) := by
    have := (D.chart.continuousAt_symm hmt).tendsto.comp hS2
    rwa [D.chart.left_inv D.m_mem_chart_source] at this
  refine ⟨fun s ↦ D.chart.symm (S s).2, hL, fun i ↦ ?_, ?_⟩
  · have hSs : ContDiffAt ℝ 1 (fun s ↦ (S s).2 i) 0 :=
      contDiffAt_pi.1 (hΨs.comp (0 : D.Param × F) (f := fun s : D.Param × F ↦
        ((s.1, (0 : ∀ i, D.Eqn i)), s.2)) (by fun_prop)).snd i
    have hi : (S 0).2 i = chartAt E (D.m i) (D.m i) := by rw [hS0]; rfl
    refine ContMDiffAt.comp (g := (chartAt E (D.m i)).symm) (f := fun s ↦ (S s).2 i) 0 ?_
      hSs.contMDiffAt
    rw [hi]
    exact contMDiffOn_chart_symm.contMDiffAt (chart_target_mem_nhds E (D.m i))
  filter_upwards [hj.continuousAt.eventually (Ψ.open_target.mem_nhds h0t),
    hS2.eventually (D.chart.open_target.mem_nhds hmt),
    hL.eventually D.isNear_m.eventually] with s hs hst hn
  have hright : Ψ (S s) = ((s.1, 0), s.2) := Ψ.right_inv hs
  have h1 := (hΨ1 (S s)).symm.trans (congrArg Prod.fst hright)
  have hS1 : (S s).1 = s.1 := congrArg Prod.fst h1
  obtain ⟨hg, hfl⟩ := D.defect_eq_zero_iff.1 (congrArg Prod.snd h1)
  rw [hS1] at hg
  have hs' : ((D.param (D.chart.symm (S s).2), s.1.2), D.chart (D.chart.symm (S s).2)) = S s := by
    rw [hg.param_eq hn, D.chart.right_inv hst, ← hS1]
  exact ⟨hg, hfl, by rw [hs', hright]⟩

/-- **Coordinates on the solutions of the gluing equations.** Let `X` satisfy the Morse–Smale
condition, and let `F` have dimension `ind (x 0) - ind (x (n + 1)) - 1 - n`. On a neighbourhood `U`
of the value `0` at the end and the points `m i`, there is a continuous map `κ` to `F` that,
together with the gluing parameters and the value `v` at the end, separates the solutions of the
gluing equations on the levels of the `m i`. All small gluing parameters, whatever their signs,
small values `v` and small coordinates in `F` are those of a solution `L s`, which tends to the
points `m i` as `s` tends to `0`, and whose points are of class `C¹` in `s` at `0`. -/
theorem exists_coordinates_isGlued (D : MorseBoxChain hX n) (hf : IsMorse 𝓘(ℝ, E) f)
    (h : hX.IsMorseSmale)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + n + 1 + manifoldMorseIndex 𝓘(ℝ, E) f (D.x (Fin.last (n + 1))) =
      manifoldMorseIndex 𝓘(ℝ, E) f (D.x 0)) :
    ∃ (κ : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M) → F)
      (L : ((Fin n → ℝ) × ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)) × F →
        Fin (n + 1) → M),
      ∃ U ∈ 𝓝 (0, D.m), ContinuousOn κ U ∧
        InjOn (fun p ↦ ((D.param p.2, p.1), κ p))
          {p ∈ U | D.IsGlued (D.param p.2) p.1 p.2 ∧ ∀ i, f (p.2 i) = f (D.m i)} ∧
        Tendsto L (𝓝 0) (𝓝 D.m) ∧
        (∀ i, ContMDiffAt 𝓘(ℝ, ((Fin n → ℝ) ×
          ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ)) × F) 𝓘(ℝ, E) 1
            (fun s ↦ L s i) 0) ∧
        ∀ᶠ s in 𝓝 0, D.IsGlued s.1.1 s.1.2 (L s) ∧
          (∀ i, f (L s i) = f (D.m i)) ∧ κ (s.1.2, L s) = s.2 := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨs⟩ := D.exists_openPartialHomeomorph hf h hF
  obtain ⟨L, hL, hLd, hLs⟩ := D.exists_tendsto_isGlued Ψ hΨ hΨ0 hΨ1 hΨs
  set R : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M) →
      D.Param × (Fin (n + 1) → E) :=
    fun p ↦ ((D.param p.2, p.1), D.chart p.2)
  have hsnd :
      Tendsto Prod.snd (𝓝 ((0 : {k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ), D.m)) (𝓝 D.m) :=
    continuous_snd.tendsto _
  have hRc {p : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M)}
      (hn : D.IsNear p.2) (hp : p.2 ∈ D.chart.source) : ContinuousAt R p :=
    ((hn.continuousAt_param.comp continuousAt_snd).prodMk continuousAt_fst).prodMk
      ((D.chart.continuousAt hp).comp continuousAt_snd)
  have hRs : ∀ᶠ p in 𝓝 (0, D.m), R p ∈ Ψ.source :=
    (hRc (p := (0, D.m)) D.isNear_m D.m_mem_chart_source).eventually (Ψ.open_source.mem_nhds
      (by simp only [R, D.param_m]; exact hΨ))
  refine ⟨fun p ↦ (Ψ (R p)).2, L, _, (hsnd.eventually D.isNear_m.eventually).and
    ((hsnd.eventually (D.chart.open_source.mem_nhds D.m_mem_chart_source)).and hRs), ?_, ?_, hL,
    hLd, hLs⟩
  · intro p hp
    exact (continuousAt_snd.comp ((Ψ.continuousAt hp.2.2).comp
      (hRc hp.1 hp.2.1))).continuousWithinAt
  · rintro ⟨v, l⟩ ⟨hl, hg, hfl⟩ ⟨v', l'⟩ ⟨hl', hg', hfl'⟩ heq
    -- On solutions, the first component of the chart consists of the parameters.
    have hval {p : ({k // ¬(D.φ (Fin.last n).succ).weight k = 1} → ℝ) × (Fin (n + 1) → M)}
        (hs : p.2 ∈ D.chart.source)
        (hg : D.IsGlued (D.param p.2) p.1 p.2) (hfl : ∀ i, f (p.2 i) = f (D.m i)) :
        (Ψ (R p)).1 = ((D.param p.2, p.1), 0) := by
      rw [hΨ1]
      simp only [R]
      rw [D.chart.left_inv hs, D.defect_eq_zero_iff.2 ⟨hg, hfl⟩]
    have hΨeq : Ψ (R (v, l)) = Ψ (R (v', l')) := Prod.ext
      ((hval hl.2.1 hg hfl).trans ((congrArg (·, 0) (congrArg Prod.fst heq)).trans
        (hval hl'.2.1 hg' hfl').symm)) (Prod.ext_iff.1 heq).2
    have := congrArg Prod.snd (Ψ.injOn hl.2.2 hl'.2.2 hΨeq)
    refine Prod.ext (congrArg (fun q ↦ q.1.2) heq) ?_
    exact D.chart.injOn hl.2.1 hl'.2.1 this

end MorseBoxChain

/-- **Every broken trajectory has a chain of Morse boxes**, for any choice of points `m i` on its
pieces. -/
theorem IsAdaptedPseudoGradient.exists_morseBoxChain (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {n : ℕ} {x : Fin (n + 2) → M} {m : Fin (n + 1) → M}
    (hm : ∀ i, m i ∈ hX.flow.unstableSet (x i.castSucc) ∩ hX.flow.stableSet (x i.succ))
    (hne : ∀ i : Fin (n + 1), x i.castSucc ≠ x i.succ) :
    ∃ D : MorseBoxChain hX n, D.x = x ∧ D.m = m := by
  have hcrit (j : Fin (n + 2)) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0 := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact hX.mfderiv_eq_zero_of_mem_unstableSet (hm 0).1
    · exact hX.mfderiv_eq_zero_of_mem_stableSet (hm i).2
  choose φ ρ hφ hρ htarget hloc using fun j ↦ hX.exists_morseChart_box hf (hcrit j)
  have ha (i : Fin (n + 1)) : ∃ a, a ∈ hX.linearForwardTimes (φ i.succ) (m i) ∧
      ‖(φ i.succ).coord ((φ i.succ).toChart (hX.flow a (m i)))‖ < ρ i.succ :=
    ((hX.eventually_mem_linearForwardTimes (hφ _) (hm i).2).and
      ((Flow.mem_stableSet.1 (hm i).2).eventually
        ((φ i.succ).eventually_mem_source_norm_coord_lt (hρ _)))).exists.imp fun _ h ↦ ⟨h.1, h.2.2⟩
  have hb (i : Fin (n + 1)) : ∃ b, b ∈ hX.linearBackwardTimes (φ i.castSucc) (m i) ∧
      ‖(φ i.castSucc).coord ((φ i.castSucc).toChart (hX.flow (-b) (m i)))‖ < ρ i.castSucc :=
    ((hX.eventually_mem_linearBackwardTimes (hφ _) hf (hm i).1).and
      (((Flow.mem_unstableSet.1 (hm i).1).comp tendsto_neg_atTop_atBot).eventually
        ((φ i.castSucc).eventually_mem_source_norm_coord_lt (hρ _)))).exists.imp
          fun _ h ↦ ⟨h.1, h.2.2⟩
  choose a ha haρ using ha
  choose b hb hbρ using hb
  exact ⟨{
    x := x
    m := m
    φ := φ
    ρ := ρ
    a := a
    b := b
    mem := hm
    ne := hne
    linear := hφ
    mem_target := htarget
    mem_stableSet_iff := fun j y hy hyρ ↦ (hloc j y hy hyρ).1.trans (by simp [funext_iff])
    mem_unstableSet_iff := fun j y hy hyρ ↦ (hloc j y hy hyρ).2.trans (by simp [funext_iff])
    a_mem := ha
    norm_a_lt := haρ
    b_mem := hb
    norm_b_lt := hbρ }, rfl, rfl⟩

end TauCeti
