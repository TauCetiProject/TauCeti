/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Quartic.Breaking
public import TauCeti.Topology.Compactification.SeparationMatrix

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
(`TauCeti.quarticBrokenPiece_eq_of_tendsto`), and the order of the blocks is the order in which the
pieces are traversed. This file does not formalize the resulting labelling of the strata by the
chains of critical points from `p` to `q`, nor the corner charts at the strata.

## Main definitions

* `TauCeti.quarticConnectingOrbitSeparationHomeomorph`: the space of unparametrized trajectories
  from `p` to `q` is homeomorphic to the finite separation matrices of the moving coordinates.

## Main results

* `TauCeti.IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece`: every point of the
  compactification is a limit of time shifts whose trajectories converge to its pieces.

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

end TauCeti
