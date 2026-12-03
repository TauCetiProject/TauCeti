/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Sequences
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Broken limits of the trajectories of the Euclidean quartic

Let `p` and `q` be critical points of the Euclidean quartic `∑ i, (yᵢ² - 1)² / 4` on `ι → ℝ`,
with `q` obtained from `p` by replacing some zero coordinates by `±1`. The trajectories from `p`
to `q` in the cube `[-1, 1]^ι` are the curves `t ↦ quarticTrajectoryPoint p q (τ + t)`: each
moving coordinate `i` (one with `p i ≠ q i`) runs from `0` to `q i` along the unit-rate orbit
`q(s) = 1 / √(1 + e^{-2s})`, delayed by its own time shift `τ i`
(`TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory`). This file proves the sequential broken
compactness of these trajectory spaces, with explicit time shifts.

A sequence of trajectories, given by time shifts `τ n`, has a subsequence along which every time
separation `τ n i - τ n j` converges in `EReal`, to a limit `D i j`
(`TauCeti.exists_strictMono_tendsto_quarticBrokenPiece`). Coordinates with finite separations
move together in the limit; a coordinate `i` with `D i j = ⊤` has finished moving before `j`
starts. Translating the time by `-τ n b` keeps the coordinate `b` in view, and the translated
trajectories converge locally uniformly in time to the curve `TauCeti.quarticBrokenPiece p q D_b`,
for `D_b = fun j ↦ D j b` (`TauCeti.tendstoLocallyUniformly_quarticBrokenPiece`): its coordinate
`i` is `q i` if `i` is ahead of `b`, `0` if `i` is behind, and `q i q(D i b + t)` otherwise. This is
the time-shift form of the convergence of trajectories to broken trajectories.

When `q` is a critical point obtained from `p` by replacing zero coordinates by `±1` (the
hypotheses `hq` and `hpq` below), the limit is a broken trajectory from `p` to `q`:

* each piece `TauCeti.quarticBrokenPiece p q D_b` is a trajectory
  (`TauCeti.quarticWellSumFlow_quarticBrokenPiece`), from the critical point
  `TauCeti.quarticBreakSource p q D_b`, where the coordinates ahead of `b` have moved, to the
  critical point `TauCeti.quarticBreakTarget p q D_b`, where all but those behind `b` have
  (`TauCeti.quarticBrokenPiece_mem_quarticConnectingSet`), and it is not constant, since `b` moves
  (`TauCeti.quarticBreakSource_ne_quarticBreakTarget_of_tendsto`);
* any two coordinates either have a finite separation, and give the same piece up to a
  translation of time, or one is ahead of the other, and its piece comes entirely before the
  other's (`TauCeti.quarticBrokenPiece_trichotomy`), so the pieces form a single chain;
* the chain runs from `p` to `q`: each piece starts at `p` or where another piece ends
  (`TauCeti.quarticBreakSource_eq_or_exists_quarticBreakTarget_eq`), and ends at `q` or where
  another piece starts (`TauCeti.quarticBreakTarget_eq_or_exists_quarticBreakSource_eq`).

The extended time separations obey the rules of differences (`EReal.eq_add_of_tendsto_coe_sub`,
`EReal.eq_neg_of_tendsto_coe_sub`, `EReal.eq_top_of_tendsto_coe_sub_of_ne_bot_of_eq_top`), from
which these properties follow.

The limits use the unit-rate orbit extended to `EReal` by its limits `0` at `⊥` and `1` at `⊤`
(`TauCeti.intervalBaseOrbitEReal`), which is continuous, so that the pieces depend continuously on
the extended time shifts.

## Main definitions

* `TauCeti.quarticBrokenPiece`, `TauCeti.quarticBreakSource`, `TauCeti.quarticBreakTarget`: the
  piece of a broken trajectory with extended time shifts, and its two ends.

## Main results

* `TauCeti.exists_strictMono_tendsto_quarticBrokenPiece`: sequential broken compactness.
* `TauCeti.tendstoLocallyUniformly_quarticBrokenPiece`: convergence of the translated
  trajectories to the pieces, once the time separations converge.
* `TauCeti.quarticBrokenPiece_injective`: a piece determines its extended time shifts.
* `TauCeti.quarticBrokenPiece_mem_quarticConnectingSet`,
  `TauCeti.quarticWellSumFlow_quarticBrokenPiece`, `TauCeti.quarticBrokenPiece_trichotomy`,
  `TauCeti.quarticBreakSource_eq_or_exists_quarticBreakTarget_eq`,
  `TauCeti.quarticBreakTarget_eq_or_exists_quarticBreakSource_eq`: under `hq` and `hpq`, the
  pieces form a broken trajectory from `p` to `q`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (convergence of trajectories to broken trajectories).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness of spaces of trajectories).
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti

/-! ### Pieces of broken trajectories -/

variable {ι : Type*} {p q : ι → ℝ}

/-- The **piece of a broken trajectory** of the Euclidean quartic from `p` to `q` with extended
time shifts `D`: the curve whose moving coordinate `i` is `q i * q(D i + t)`, for the unit-rate
orbit `q` extended by `0` at `⊥` and `1` at `⊤`, and whose other coordinates are `p i`. A
coordinate with `D i = ⊤` has already moved to `q i`, one with `D i = ⊥` is `0` (that is, `p i`
when `p i = 0`), and the others move. When `q` is a critical point obtained from `p` by replacing
zero coordinates by `±1`, it is a trajectory from `TauCeti.quarticBreakSource p q D` to
`TauCeti.quarticBreakTarget p q D` (`TauCeti.quarticBrokenPiece_mem_quarticConnectingSet`). -/
def quarticBrokenPiece (p q : ι → ℝ) (D : {i // p i ≠ q i} → EReal) (t : ℝ) : ι → ℝ :=
  fun i ↦ if h : p i = q i then p i else q i * intervalBaseOrbitEReal (D ⟨i, h⟩ + t)

/-- The point at which the piece `TauCeti.quarticBrokenPiece p q D` starts: the moving coordinates
with `D i = ⊤` have moved to `q i`. It is a critical point when `q` is obtained from `p` by
replacing zero coordinates by `±1`. -/
def quarticBreakSource (p q : ι → ℝ) (D : {i // p i ≠ q i} → EReal) : ι → ℝ :=
  fun i ↦ if h : p i = q i then p i else if D ⟨i, h⟩ = ⊤ then q i else p i

/-- The point at which the piece `TauCeti.quarticBrokenPiece p q D` ends: the moving coordinates
other than those with `D i = ⊥` have moved to `q i`. It is a critical point when `q` is obtained
from `p` by replacing zero coordinates by `±1`
(`TauCeti.quarticBreakTarget_eq_neg_one_or_eq_zero_or_eq_one`). -/
def quarticBreakTarget (p q : ι → ℝ) (D : {i // p i ≠ q i} → EReal) : ι → ℝ :=
  fun i ↦ if h : p i = q i then p i else if D ⟨i, h⟩ = ⊥ then p i else q i

variable {D : {i // p i ≠ q i} → EReal}

theorem quarticBrokenPiece_apply_of_eq (D : {i // p i ≠ q i} → EReal) (t : ℝ) {i : ι}
    (h : p i = q i) : quarticBrokenPiece p q D t i = p i := by
  simp [quarticBrokenPiece, h]

theorem quarticBrokenPiece_apply_of_ne (D : {i // p i ≠ q i} → EReal) (t : ℝ) {i : ι}
    (h : p i ≠ q i) :
    quarticBrokenPiece p q D t i = q i * intervalBaseOrbitEReal (D ⟨i, h⟩ + t) := by
  simp [quarticBrokenPiece, h]

@[simp]
theorem quarticBrokenPiece_apply_coe (D : {i // p i ≠ q i} → EReal) (t : ℝ)
    (j : {i // p i ≠ q i}) :
    quarticBrokenPiece p q D t j = q j * intervalBaseOrbitEReal (D j + t) :=
  quarticBrokenPiece_apply_of_ne D t j.property

theorem quarticBreakSource_apply_of_eq (D : {i // p i ≠ q i} → EReal) {i : ι} (h : p i = q i) :
    quarticBreakSource p q D i = p i := by
  simp [quarticBreakSource, h]

theorem quarticBreakSource_apply_of_ne (D : {i // p i ≠ q i} → EReal) {i : ι} (h : p i ≠ q i) :
    quarticBreakSource p q D i = if D ⟨i, h⟩ = ⊤ then q i else p i := by
  simp [quarticBreakSource, h]

@[simp]
theorem quarticBreakSource_apply_coe (D : {i // p i ≠ q i} → EReal) (j : {i // p i ≠ q i}) :
    quarticBreakSource p q D j = if D j = ⊤ then q j else p j :=
  quarticBreakSource_apply_of_ne D j.property

theorem quarticBreakTarget_apply_of_eq (D : {i // p i ≠ q i} → EReal) {i : ι} (h : p i = q i) :
    quarticBreakTarget p q D i = p i := by
  simp [quarticBreakTarget, h]

theorem quarticBreakTarget_apply_of_ne (D : {i // p i ≠ q i} → EReal) {i : ι} (h : p i ≠ q i) :
    quarticBreakTarget p q D i = if D ⟨i, h⟩ = ⊥ then p i else q i := by
  simp [quarticBreakTarget, h]

@[simp]
theorem quarticBreakTarget_apply_coe (D : {i // p i ≠ q i} → EReal) (j : {i // p i ≠ q i}) :
    quarticBreakTarget p q D j = if D j = ⊥ then p j else q j :=
  quarticBreakTarget_apply_of_ne D j.property

/-- With finite time shifts the piece is the trajectory with these time shifts. -/
@[simp]
theorem quarticBrokenPiece_coe (τ : {i // p i ≠ q i} → ℝ) (t : ℝ) :
    quarticBrokenPiece p q (fun j ↦ (τ j : EReal)) t =
      quarticTrajectoryPoint p q fun j ↦ τ j + t := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBrokenPiece_apply_of_eq _ _ h, quarticTrajectoryPoint_apply_of_eq _ h]
  · rw [quarticTrajectoryPoint_apply_of_ne _ h]
    simp [quarticBrokenPiece, h, ← EReal.coe_add]

/-- With finite time shifts the piece starts at `p`. -/
@[simp]
theorem quarticBreakSource_coe (τ : {i // p i ≠ q i} → ℝ) :
    quarticBreakSource p q (fun j ↦ (τ j : EReal)) = p := by
  funext i
  by_cases h : p i = q i
  · exact quarticBreakSource_apply_of_eq _ h
  · simp [quarticBreakSource_apply_of_ne _ h]

/-- With finite time shifts the piece ends at `q`. -/
@[simp]
theorem quarticBreakTarget_coe (τ : {i // p i ≠ q i} → ℝ) :
    quarticBreakTarget p q (fun j ↦ (τ j : EReal)) = q := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBreakTarget_apply_of_eq _ h, h]
  · simp [quarticBreakTarget_apply_of_ne _ h]

/-- The pieces depend continuously on the extended time shifts and the time, jointly. -/
theorem continuous_quarticBrokenPiece :
    Continuous fun x : ({i // p i ≠ q i} → EReal) × ℝ ↦ quarticBrokenPiece p q x.1 x.2 := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : p i = q i
  · exact (continuous_const (y := p i)).congr fun x ↦
      (quarticBrokenPiece_apply_of_eq x.1 x.2 h).symm
  have hadd : Continuous fun x : ({i // p i ≠ q i} → EReal) × ℝ ↦ x.1 ⟨i, h⟩ + (x.2 : EReal) :=
    continuous_iff_continuousAt.2 fun _ ↦
      EReal.Tendsto.add ((continuous_apply _).comp continuous_fst).continuousAt
        (continuous_coe_real_ereal.comp continuous_snd).continuousAt
        (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  exact (continuous_const.mul (continuous_intervalBaseOrbitEReal.comp hadd)).congr
    fun x ↦ (quarticBrokenPiece_apply_coe x.1 x.2 ⟨i, h⟩).symm

/-- **Convergence to a piece**: when the extended time shifts converge, the pieces converge
locally uniformly in time. -/
theorem tendstoLocallyUniformly_quarticBrokenPiece_of_tendsto {α : Type*} {l : Filter α}
    {σ : α → {i // p i ≠ q i} → EReal} (hσ : Tendsto σ l (𝓝 D)) :
    TendstoLocallyUniformly (fun n ↦ quarticBrokenPiece p q (σ n)) (quarticBrokenPiece p q D) l :=
  Continuous.tendstoLocallyUniformly_of_tendsto (Φ := quarticBrokenPiece p q)
    continuous_quarticBrokenPiece hσ

/-- A moving coordinate of the two ends of a piece differs exactly when its extended time shift
is finite. -/
theorem quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff (j : {i // p i ≠ q i}) :
    quarticBreakSource p q D j ≠ quarticBreakTarget p q D j ↔ D j ≠ ⊤ ∧ D j ≠ ⊥ := by
  rw [quarticBreakSource_apply_coe, quarticBreakTarget_apply_coe]
  have hj := j.property
  by_cases ht : D j = ⊤
  · simp [ht]
  · by_cases hb : D j = ⊥ <;> simp [ht, hb, hj]

/-- The coordinates moving along a piece move from `p` to `q`. -/
theorem ne_of_quarticBreakSource_ne {i : ι}
    (h : quarticBreakSource p q D i ≠ quarticBreakTarget p q D i) : p i ≠ q i := fun h' ↦
  h (by rw [quarticBreakSource_apply_of_eq _ h', quarticBreakTarget_apply_of_eq _ h'])

/-- The extended time shifts of the coordinates moving along a piece are finite. -/
theorem ne_top_and_ne_bot_of_quarticBreakSource_ne {i : ι}
    (h : quarticBreakSource p q D i ≠ quarticBreakTarget p q D i) :
    D ⟨i, ne_of_quarticBreakSource_ne h⟩ ≠ ⊤ ∧ D ⟨i, ne_of_quarticBreakSource_ne h⟩ ≠ ⊥ :=
  (quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff
    ⟨i, ne_of_quarticBreakSource_ne h⟩).1 h

section Critical

variable (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
include hq hpq

omit hq in
/-- **The piece is a trajectory between its two ends**, written in the time-shift chart of
`TauCeti.quarticBreakSource p q D` and `TauCeti.quarticBreakTarget p q D`: its moving coordinates
are those with finite extended time shifts, delayed by them. -/
theorem quarticBrokenPiece_eq_quarticTrajectoryPoint (D : {i // p i ≠ q i} → EReal) (t : ℝ) :
    quarticBrokenPiece p q D t =
      quarticTrajectoryPoint (quarticBreakSource p q D) (quarticBreakTarget p q D)
        fun j ↦ (D ⟨j, ne_of_quarticBreakSource_ne j.property⟩).toReal + t := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBrokenPiece_apply_of_eq _ _ h, quarticTrajectoryPoint_apply_of_eq _
      (by rw [quarticBreakSource_apply_of_eq _ h, quarticBreakTarget_apply_of_eq _ h]),
      quarticBreakSource_apply_of_eq _ h]
  rw [quarticBrokenPiece_apply_of_ne _ _ h]
  have hiff : quarticBreakSource p q D i ≠ quarticBreakTarget p q D i ↔
      D ⟨i, h⟩ ≠ ⊤ ∧ D ⟨i, h⟩ ≠ ⊥ :=
    quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff ⟨i, h⟩
  by_cases hD : D ⟨i, h⟩ ≠ ⊤ ∧ D ⟨i, h⟩ ≠ ⊥
  · rw [quarticTrajectoryPoint_apply_of_ne _ (hiff.2 hD)]
    simp only [quarticBreakTarget_apply_of_ne _ h]
    lift D ⟨i, h⟩ to ℝ using hD with x hx
    simp [← EReal.coe_add]
  rw [quarticTrajectoryPoint_apply_of_eq _ (not_not.1 (mt hiff.1 hD)),
    quarticBreakSource_apply_of_ne _ h]
  rcases not_and_or.1 hD with hD | hD <;> rw [not_not] at hD <;> simp [hD, hpq i h]

/-- The end of a piece is a critical point of the quartic. -/
theorem quarticBreakTarget_eq_neg_one_or_eq_zero_or_eq_one (D : {i // p i ≠ q i} → EReal)
    (i : ι) : quarticBreakTarget p q D i = -1 ∨ quarticBreakTarget p q D i = 0 ∨
      quarticBreakTarget p q D i = 1 := by
  have hp := forall_eq_neg_one_or_eq_zero_or_eq_one_left hq hpq
  by_cases h : p i = q i
  · rw [quarticBreakTarget_apply_of_eq _ h]; exact hp i
  · rw [quarticBreakTarget_apply_of_ne _ h]
    split_ifs
    exacts [hp i, hq i]

omit hq in
/-- Along a piece only zero coordinates of its start move. -/
theorem quarticBreakSource_eq_zero_of_ne (D : {i // p i ≠ q i} → EReal) {i : ι}
    (h : quarticBreakSource p q D i ≠ quarticBreakTarget p q D i) :
    quarticBreakSource p q D i = 0 := by
  have hpi := ne_of_quarticBreakSource_ne h
  rw [quarticBreakSource_apply_of_ne _ hpi]
  simpa [(ne_top_and_ne_bot_of_quarticBreakSource_ne h).1] using hpq i hpi

/-- **The piece lies on a trajectory** from `TauCeti.quarticBreakSource p q D` to
`TauCeti.quarticBreakTarget p q D`. -/
theorem quarticBrokenPiece_mem_quarticConnectingSet (D : {i // p i ≠ q i} → EReal) (t : ℝ) :
    quarticBrokenPiece p q D t ∈
      quarticConnectingSet (quarticBreakSource p q D) (quarticBreakTarget p q D) := by
  rw [quarticBrokenPiece_eq_quarticTrajectoryPoint hpq]
  exact quarticTrajectoryPoint_mem_quarticConnectingSet
    (quarticBreakTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq D)
    (fun _ ↦ quarticBreakSource_eq_zero_of_ne hpq D) _

/-- **The piece is a flow line**: flowing for time `s` advances its time by `s`. -/
theorem quarticWellSumFlow_quarticBrokenPiece (D : {i // p i ≠ q i} → EReal) (s t : ℝ) :
    quarticWellSumFlow s (quarticBrokenPiece p q D t) = quarticBrokenPiece p q D (s + t) := by
  rw [quarticBrokenPiece_eq_quarticTrajectoryPoint hpq,
    quarticBrokenPiece_eq_quarticTrajectoryPoint hpq, quarticWellSumFlow_quarticTrajectoryPoint
      (quarticBreakTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq D)]
  congr 1
  funext j
  ring

omit hq in
/-- **A piece determines its extended time shifts**: at any time, the point of the piece records
the extended time shift of every moving coordinate. -/
theorem quarticBrokenPiece_injective (t : ℝ) :
    Function.Injective fun D : {i // p i ≠ q i} → EReal ↦ quarticBrokenPiece p q D t := by
  intro D D' h
  funext j
  have hj := congr_fun h j
  have hq0 : q j ≠ 0 := fun h0 ↦ j.property (by rw [hpq j j.property, h0])
  simp only [quarticBrokenPiece_apply_coe, mul_right_inj' hq0] at hj
  have h' := congrArg (· - (t : EReal)) (strictMono_intervalBaseOrbitEReal.injective hj)
  simpa only [EReal.add_sub_cancel_right] using h'

omit hpq in
/-- **Convergence of trajectories to the pieces.** Let `τ n` be time shifts of trajectories from
`p` to `q` whose time separations `τ n j - τ n b` from a coordinate `b` converge in `EReal` to
`D j`. Then the trajectories, translated in time to keep `b` in view, converge locally uniformly in
time to the piece `TauCeti.quarticBrokenPiece p q D`. -/
theorem tendstoLocallyUniformly_quarticBrokenPiece {α : Type*} {l : Filter α}
    {τ : α → {i // p i ≠ q i} → ℝ} (b : {i // p i ≠ q i})
    (hτ : ∀ j, Tendsto (fun n ↦ ((τ n j - τ n b : ℝ) : EReal)) l (𝓝 (D j))) :
    TendstoLocallyUniformly
      (fun n t ↦ quarticWellSumFlow (t - τ n b) (quarticTrajectoryPoint p q (τ n)))
      (quarticBrokenPiece p q D) l := by
  have h := tendstoLocallyUniformly_quarticBrokenPiece_of_tendsto (tendsto_pi_nhds.2 hτ)
  refine h.congr fun n t ↦ ?_
  rw [quarticWellSumFlow_quarticTrajectoryPoint hq, quarticBrokenPiece_coe]
  congr 1
  funext j
  ring

end Critical

/-! ### The pieces form a broken trajectory -/

section Chain

variable {α : Type*} {l : Filter α} [l.NeBot] {τ : α → {i // p i ≠ q i} → ℝ}
  {E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal}

/-- The piece of a coordinate is not constant: the coordinate itself moves along it. -/
theorem quarticBreakSource_ne_quarticBreakTarget_of_tendsto
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    (b : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j b) ≠ quarticBreakTarget p q fun j ↦ E j b := fun h ↦
  ((quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff (D := fun j ↦ E j b) b).2
    (by simp [EReal.eq_zero_of_tendsto_coe_sub_self (hE b b)])) (congr_fun h b)

/-- **Coordinates with a finite time separation give the same piece**, translated in time by
their separation. -/
theorem quarticBrokenPiece_eq_of_tendsto
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    {b b' : {i // p i ≠ q i}} {x : ℝ} (hx : E b b' = x) (t : ℝ) :
    quarticBrokenPiece p q (fun j ↦ E j b') t =
      quarticBrokenPiece p q (fun j ↦ E j b) (x + t) := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBrokenPiece_apply_of_eq _ _ h, quarticBrokenPiece_apply_of_eq _ _ h]
  simp only [quarticBrokenPiece_apply_of_ne _ _ h]
  rw [EReal.eq_add_of_tendsto_coe_sub (hE _ b) (hE b b') (hE _ b') (.inr (by simp [hx]))
    (.inr (by simp [hx])), hx, EReal.coe_add, add_assoc]

/-- **The pieces are ordered**: if `b'` is ahead of `b`, every coordinate that has reached `q` at
the end of the piece of `b'` has already reached it at the start of the piece of `b`. -/
theorem quarticBreakSource_apply_eq_of_quarticBreakTarget_apply_eq
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    {b b' : {i // p i ≠ q i}} (hb : E b' b = ⊤) {i : ι}
    (hi : quarticBreakTarget p q (fun j ↦ E j b') i = q i) :
    quarticBreakSource p q (fun j ↦ E j b) i = q i := by
  by_cases h : p i = q i
  · rw [quarticBreakSource_apply_of_eq _ h, h]
  have hk : E ⟨i, h⟩ b' ≠ ⊥ := fun hk ↦
    h (by simpa [quarticBreakTarget_apply_of_ne _ h, hk] using hi)
  simp [quarticBreakSource_apply_of_ne _ h,
    EReal.eq_top_of_tendsto_coe_sub_of_ne_bot_of_eq_top (hE _ b') (hE b' b) (hE _ b) hk hb]

/-- **The pieces form a single chain**: two coordinates either have a finite time separation, and
then give the same piece up to a translation of time (`TauCeti.quarticBrokenPiece_eq_of_tendsto`),
or one of them is ahead of the other, and then every coordinate that has reached `q` at the end of
its piece has already reached it at the start of the piece of the other
(`TauCeti.quarticBreakSource_apply_eq_of_quarticBreakTarget_apply_eq`). -/
theorem quarticBrokenPiece_trichotomy
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    (b b' : {i // p i ≠ q i}) :
    (∃ x : ℝ, ∀ t, quarticBrokenPiece p q (fun j ↦ E j b') t =
        quarticBrokenPiece p q (fun j ↦ E j b) (x + t)) ∨
      (∀ i, quarticBreakTarget p q (fun j ↦ E j b') i = q i →
        quarticBreakSource p q (fun j ↦ E j b) i = q i) ∨
      ∀ i, quarticBreakTarget p q (fun j ↦ E j b) i = q i →
        quarticBreakSource p q (fun j ↦ E j b') i = q i := by
  by_cases ht : E b b' = ⊤
  · exact .inr (.inr fun _ ↦ quarticBreakSource_apply_eq_of_quarticBreakTarget_apply_eq hE ht)
  by_cases hb : E b b' = ⊥
  · exact .inr (.inl fun _ ↦ quarticBreakSource_apply_eq_of_quarticBreakTarget_apply_eq hE
      (EReal.eq_top_of_tendsto_coe_sub_of_eq_bot (hE b b') (hE b' b) hb))
  lift E b b' to ℝ using ⟨ht, hb⟩ with x hx
  exact .inl ⟨x, quarticBrokenPiece_eq_of_tendsto hE hx.symm⟩

/-- A coordinate `k` ahead of `b` has fewer coordinates ahead of it than `b`. -/
private theorem ncard_eq_top_lt [Finite ι]
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    {k b : {i // p i ≠ q i}} (h : E k b = ⊤) : {m | E m k = ⊤}.ncard < {m | E m b = ⊤}.ncard :=
  Set.ncard_lt_ncard ⟨fun m hm ↦ EReal.eq_top_of_tendsto_coe_sub_of_eq_top_of_ne_bot (hE m k)
      (hE k b) (hE m b) hm (by simp [h]),
    fun hsub ↦ by
      simpa [EReal.eq_zero_of_tendsto_coe_sub_self (hE k k)] using hsub (Set.mem_ofPred.2 h)⟩
    (Set.toFinite _)

/-- **Each piece starts at `p` or where another piece ends.** -/
theorem quarticBreakSource_eq_or_exists_quarticBreakTarget_eq [Finite ι]
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    (b : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j b) = p ∨
      ∃ b', quarticBreakTarget p q (fun j ↦ E j b') = quarticBreakSource p q fun j ↦ E j b := by
  rcases Set.eq_empty_or_nonempty {k | E k b = ⊤} with hA | hA
  · refine .inl (funext fun i ↦ ?_)
    by_cases h : p i = q i
    · exact quarticBreakSource_apply_of_eq _ h
    · have hi : E ⟨i, h⟩ b ≠ ⊤ := fun h' ↦ hA.subset (Set.mem_ofPred.2 h')
      simp [quarticBreakSource_apply_of_ne _ h, hi]
  right
  -- The piece ending where the piece of `b` starts is that of a coordinate ahead of `b` with the
  -- most coordinates ahead of it.
  obtain ⟨b', hb', hmax⟩ := Set.exists_max_image _ (fun k ↦ {m | E m k = ⊤}.ncard)
    (Set.toFinite _) hA
  refine ⟨b', funext fun i ↦ ?_⟩
  by_cases h : p i = q i
  · rw [quarticBreakTarget_apply_of_eq _ h, quarticBreakSource_apply_of_eq _ h]
  simp only [quarticBreakTarget_apply_of_ne _ h, quarticBreakSource_apply_of_ne _ h]
  -- A coordinate is not behind `b'` exactly when it is ahead of `b`.
  by_cases hk : E ⟨i, h⟩ b' = ⊥
  · have hkb : E ⟨i, h⟩ b ≠ ⊤ := fun hkb ↦ by
      exact (hmax _ hkb).not_gt (ncard_eq_top_lt hE
        (EReal.eq_top_of_tendsto_coe_sub_of_eq_bot (hE ⟨i, h⟩ b') (hE b' ⟨i, h⟩) hk))
    simp [hk, hkb]
  · simp [hk, EReal.eq_top_of_tendsto_coe_sub_of_ne_bot_of_eq_top (hE _ b') (hE b' b) (hE _ b) hk
      hb']

/-- **Each piece ends at `q` or where another piece starts.** -/
theorem quarticBreakTarget_eq_or_exists_quarticBreakSource_eq [Finite ι]
    (hE : ∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) l (𝓝 (E i j)))
    (b : {i // p i ≠ q i}) :
    quarticBreakTarget p q (fun j ↦ E j b) = q ∨
      ∃ b', quarticBreakSource p q (fun j ↦ E j b') = quarticBreakTarget p q fun j ↦ E j b := by
  rcases Set.eq_empty_or_nonempty {k | E k b = ⊥} with hB | hB
  · refine .inl (funext fun i ↦ ?_)
    by_cases h : p i = q i
    · rw [quarticBreakTarget_apply_of_eq _ h, h]
    · have hi : E ⟨i, h⟩ b ≠ ⊥ := fun h' ↦ hB.subset (Set.mem_ofPred.2 h')
      simp [quarticBreakTarget_apply_of_ne _ h, hi]
  right
  -- The piece starting where the piece of `b` ends is that of a coordinate behind `b` with the
  -- fewest coordinates ahead of it.
  obtain ⟨b', hb', hmin⟩ := Set.exists_min_image _ (fun k ↦ {m | E m k = ⊤}.ncard)
    (Set.toFinite _) hB
  have hbb' : E b b' = ⊤ :=
    EReal.eq_top_of_tendsto_coe_sub_of_eq_bot (hE b' b) (hE b b') (Set.mem_ofPred.1 hb')
  refine ⟨b', funext fun i ↦ ?_⟩
  by_cases h : p i = q i
  · rw [quarticBreakSource_apply_of_eq _ h, quarticBreakTarget_apply_of_eq _ h]
  simp only [quarticBreakSource_apply_of_ne _ h, quarticBreakTarget_apply_of_ne _ h]
  -- A coordinate is ahead of `b'` exactly when it is not behind `b`.
  by_cases hk : E ⟨i, h⟩ b = ⊥
  · have hkb' : E ⟨i, h⟩ b' ≠ ⊤ := fun hkb' ↦
      (hmin _ hk).not_gt (ncard_eq_top_lt hE hkb')
    simp [hk, hkb']
  · simp [hk, EReal.eq_top_of_tendsto_coe_sub_of_ne_bot_of_eq_top (hE _ b) (hE b b') (hE _ b') hk
      hbb']

end Chain

/-! ### Sequential broken compactness -/

/-- **Sequential broken compactness of the trajectory spaces of the Euclidean quartic.** Every
sequence of trajectories from `p` to `q`, given by time shifts `τ n`, has a subsequence along which
every time separation `τ n i - τ n j` converges in `EReal`, to `E i j`. Along it, for every
coordinate `b`, the trajectories translated in time to keep `b` in view converge locally uniformly
in time to the piece `TauCeti.quarticBrokenPiece p q (fun j ↦ E j b)`. When moreover `q` is
obtained from `p` by replacing zero coordinates by `±1`, these pieces form a broken trajectory from
`p` to `q` (`TauCeti.quarticBrokenPiece_mem_quarticConnectingSet`,
`TauCeti.quarticBrokenPiece_trichotomy`,
`TauCeti.quarticBreakSource_eq_or_exists_quarticBreakTarget_eq`,
`TauCeti.quarticBreakTarget_eq_or_exists_quarticBreakSource_eq`). -/
theorem exists_strictMono_tendsto_quarticBrokenPiece [Finite ι]
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (τ : ℕ → {i // p i ≠ q i} → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal,
      (∀ i j, Tendsto (fun n ↦ ((τ (φ n) i - τ (φ n) j : ℝ) : EReal)) atTop (𝓝 (E i j))) ∧
      ∀ b, TendstoLocallyUniformly
        (fun n t ↦ quarticWellSumFlow (t - τ (φ n) b) (quarticTrajectoryPoint p q (τ (φ n))))
        (quarticBrokenPiece p q fun j ↦ E j b) atTop := by
  obtain ⟨E, φ, hφ, hE⟩ := CompactSpace.tendsto_subseq
    fun n (i j : {i // p i ≠ q i}) ↦ ((τ n i - τ n j : ℝ) : EReal)
  have hE' : ∀ i j, Tendsto (fun n ↦ ((τ (φ n) i - τ (φ n) j : ℝ) : EReal)) atTop (𝓝 (E i j)) :=
    fun i j ↦ (continuous_apply j).tendsto _ |>.comp ((continuous_apply i).tendsto _ |>.comp hE)
  exact ⟨φ, hφ, E, hE', fun b ↦ tendstoLocallyUniformly_quarticBrokenPiece hq b fun j ↦ hE' j b⟩

end TauCeti
