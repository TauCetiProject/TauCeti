/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Breaking
public import TauCeti.Topology.Compactification.SeparationMatrix.Stratum

/-!
# The compactified trajectory spaces of the Euclidean quartic

Let `p` and `q` be critical points of the Euclidean quartic `∑ i, (yᵢ² - 1)² / 4` on `ι → ℝ`, with
`q` obtained from `p` by replacing some zero coordinates by `±1`. A trajectory from `p` to `q` in
the cube `[-1, 1]^ι` is given by the time shifts `τ` of its moving coordinates, the coordinates
`{i // p i ≠ q i}`, up to a common translation
(`TauCeti.Analysis.Calculus.Morse.Quartic.Trajectory`). A sequence of trajectories breaks when
some differences of time shifts tend to infinity, and it converges to a broken trajectory when all
these differences converge in `EReal` (`TauCeti.Analysis.Calculus.Morse.Quartic.Breaking`).

So the compactified space of trajectories from `p` to `q`, with its broken trajectories, is the
closure of the separation matrices `TauCeti.separationMatrix τ` of the time shifts in the compact
space of `EReal`-valued matrices on the moving coordinates. By
`TauCeti.closure_range_separationMatrix` this closure is the set of extended separation matrices
`E` (`TauCeti.IsSeparationMatrix`); it is compact (`TauCeti.isCompact_setOf_isSeparationMatrix`)
and Hausdorff. This file identifies its open stratum with the trajectory space, and shows that each
of its points is a limit of trajectories converging to a broken trajectory. It does not construct a
map from the closure to the broken trajectories.

* **The open stratum.** The trajectory space itself, with the quotient topology, is homeomorphic
  to the finite separation matrices, a dense subset of the compactification, by sending a
  trajectory to the separation matrix of its time shifts
  (`TauCeti.quarticConnectingOrbitSeparationHomeomorph`).
* **Every limit is a point.** The limits `E` of the separations of a sequence of trajectories, as
  in the sequential broken compactness theorem
  `TauCeti.exists_strictMono_tendsto_quarticBrokenPiece`, are extended separation matrices
  (`TauCeti.IsSeparationMatrix.of_tendsto_coe_sub`).
* **Every point is a limit.** Conversely, every extended separation matrix `E` is the limit of the
  separations of a sequence of time shifts, and the trajectories through
  `TauCeti.quarticTrajectoryPoint p q (τ n)`, translated in time to keep a moving coordinate `b` in
  view, converge locally uniformly in time to the piece
  `TauCeti.quarticBrokenPiece p q (fun j ↦ E j b)`
  (`TauCeti.IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece`). When `p i = 0`
  for the moving coordinates, these are trajectories from `p` to `q`
  (`TauCeti.quarticTrajectoryPoint_mem_quarticConnectingSet`), and by the chain theorems of
  `TauCeti.Analysis.Calculus.Morse.Quartic.Breaking`, applied to this sequence, the pieces form a
  broken trajectory from `p` to `q`; and they determine `E`
  (`TauCeti.quarticBrokenPiece_injective`).

The indices at a finite separation in `E` are the coordinates moving together along one piece
(`TauCeti.quarticBrokenPiece_eq_of_tendsto`), and the blocks are ordered by the order in which the
pieces are traversed: a block infinitely far ahead of another has finished moving before the other
starts.

* **The strata.** The compactification is stratified by these ordered blocks
  (`TauCeti.separationStratum`), each stratum being homeomorphic to a product of spaces of time
  shifts modulo translation, one for each block (`TauCeti.separationStratumHomeomorph`). The break
  points of a broken trajectory depend only on its stratum: in the stratum of `β`, the piece of the
  moving coordinate `c` runs from the point where the coordinates of the fibres of `β` after that
  of `c` have moved to the point where all but those of the fibres before it have
  (`TauCeti.quarticBreakSource_of_mem_separationStratum`,
  `TauCeti.quarticBreakTarget_of_mem_separationStratum`), and the coordinates moving along it are
  those of the fibre of `c`
  (`TauCeti.quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff_of_mem_separationStratum`).

This file does not identify each factor of a stratum with the space of trajectories between the
two ends of the corresponding piece, nor construct the corner charts at the strata.

## Main definitions

* `TauCeti.quarticConnectingOrbitSeparationHomeomorph`: the space of unparametrized trajectories
  from `p` to `q` is homeomorphic to the finite separation matrices of the moving coordinates.

## Main results

* `TauCeti.IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece`: every point of the
  compactification is a limit of time shifts whose trajectories converge to its pieces.
* `TauCeti.quarticBreakSource_of_mem_separationStratum`,
  `TauCeti.quarticBreakTarget_of_mem_separationStratum`: the break points depend only on the
  stratum.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (compactified spaces of broken trajectories) and §3 (the
  comparison of the Morse complex with cellular homology, which this quartic on the cube models).
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {ι : Type*} {p q : ι → ℝ}

/-- **The open stratum of the compactified trajectory space.** The space of unparametrized
trajectories of the Euclidean quartic from `p` to `q`, with the quotient topology, is homeomorphic
to the separation matrices of the time shifts of the moving coordinates, with the topology of
`{i // p i ≠ q i} → {i // p i ≠ q i} → EReal`. For finite `ι`, their closure is the compactified
trajectory space (`TauCeti.closure_range_separationMatrix`). -/
def quarticConnectingOrbitSeparationHomeomorph
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0) :
    Quotient (quarticConnectingOrbitSetoid p q) ≃ₜ
      range (separationMatrix : ({i // p i ≠ q i} → ℝ) → _ → _ → EReal) :=
  (quarticConnectingOrbitHomeomorph hq hpq).trans separationMatrixHomeomorph

@[simp]
theorem quarticConnectingOrbitSeparationHomeomorph_mk
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (y : quarticConnectingSet p q) :
    quarticConnectingOrbitSeparationHomeomorph hq hpq ⟦y⟧ =
      ⟨separationMatrix (quarticTimeShift p q y), mem_range_self _⟩ := by
  simp [quarticConnectingOrbitSeparationHomeomorph]

@[simp]
theorem quarticConnectingOrbitSeparationHomeomorph_symm_mk
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (τ : {i // p i ≠ q i} → ℝ) :
    (quarticConnectingOrbitSeparationHomeomorph hq hpq).symm
        ⟨separationMatrix τ, mem_range_self τ⟩ =
      ⟦⟨_, quarticTrajectoryPoint_mem_quarticConnectingSet hq hpq τ⟩⟧ := by
  simp [quarticConnectingOrbitSeparationHomeomorph]

/-- **Every point of the compactified trajectory space is a limit of trajectories.** For every
extended separation matrix `E` of the moving coordinates, there are time shifts `τ n` whose time
separations `τ n i - τ n j` converge to `E i j` in `EReal`. Along them, for every moving coordinate
`b`, the trajectories through `TauCeti.quarticTrajectoryPoint p q (τ n)`, translated in time to keep
`b` in view, converge locally uniformly in time to the piece
`TauCeti.quarticBrokenPiece p q (fun j ↦ E j b)`. When `p i = 0` for the moving coordinates, these
are trajectories from `p` to `q` (`TauCeti.quarticTrajectoryPoint_mem_quarticConnectingSet`) and
the pieces form a broken trajectory from `p` to `q`
(`TauCeti.quarticBrokenPiece_mem_quarticConnectingSet`, `TauCeti.quarticBrokenPiece_trichotomy`,
`TauCeti.quarticBreakSource_eq_or_exists_quarticBreakTarget_eq`,
`TauCeti.quarticBreakTarget_eq_or_exists_quarticBreakSource_eq`). This is the converse of the
sequential broken compactness theorem `TauCeti.exists_strictMono_tendsto_quarticBrokenPiece`. -/
theorem IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece [Finite ι]
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    {E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal} (hE : IsSeparationMatrix E) :
    ∃ τ : ℕ → {i // p i ≠ q i} → ℝ,
      (∀ i j, Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) atTop (𝓝 (E i j))) ∧
      ∀ b, TendstoLocallyUniformly
        (fun n t ↦ quarticWellSumFlow (t - τ n b) (quarticTrajectoryPoint p q (τ n)))
        (quarticBrokenPiece p q fun j ↦ E j b) atTop := by
  obtain ⟨τ, hτ⟩ := hE.exists_tendsto
  have hτ' (i j : {i // p i ≠ q i}) :
      Tendsto (fun n ↦ ((τ n i - τ n j : ℝ) : EReal)) atTop (𝓝 (E i j)) :=
    by simpa only [separationMatrix_apply] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hτ i) j
  exact ⟨τ, hτ', fun b ↦ tendstoLocallyUniformly_quarticBrokenPiece hq b fun j ↦ hτ' j b⟩

/-! ### The strata -/

section Stratum

variable {κ : Type*} [LinearOrder κ] {β : {i // p i ≠ q i} → κ}
  {E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal}

/-- **The break points depend only on the stratum.** In the stratum of `β`, the piece of the
moving coordinate `c` starts at the point where the moving coordinates of the fibres of `β` after
that of `c`, infinitely far ahead of `c`, have moved to `q`. -/
theorem quarticBreakSource_of_mem_separationStratum (hE : E ∈ separationStratum β)
    (c : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j c) =
      fun i ↦ if h : p i = q i then p i else if β c < β ⟨i, h⟩ then q i else p i := by
  funext i
  by_cases h : p i = q i
  · simp [quarticBreakSource_apply_of_eq _ h, h]
  · simp [quarticBreakSource_apply_of_ne _ h, h, apply_eq_top_iff_of_mem_separationStratum hE]

/-- **The break points depend only on the stratum.** In the stratum of `β`, the piece of the
moving coordinate `c` ends at the point where all the moving coordinates but those of the fibres of
`β` before that of `c`, infinitely far behind `c`, have moved to `q`. -/
theorem quarticBreakTarget_of_mem_separationStratum (hE : E ∈ separationStratum β)
    (c : {i // p i ≠ q i}) :
    quarticBreakTarget p q (fun j ↦ E j c) =
      fun i ↦ if h : p i = q i then p i else if β ⟨i, h⟩ < β c then p i else q i := by
  funext i
  by_cases h : p i = q i
  · simp [quarticBreakTarget_apply_of_eq _ h, h]
  · simp [quarticBreakTarget_apply_of_ne _ h, h, apply_eq_bot_iff_of_mem_separationStratum hE]

/-- In the stratum of `β`, the coordinates moving along the piece of the moving coordinate `c` are
the moving coordinates of the fibre of `c`. -/
theorem quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff_of_mem_separationStratum
    (hE : E ∈ separationStratum β) (c j : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j c) j ≠ quarticBreakTarget p q (fun j ↦ E j c) j ↔
      β j = β c := by
  rw [quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff,
    apply_ne_top_and_ne_bot_iff_of_mem_separationStratum hE]

end Stratum

end TauCeti
