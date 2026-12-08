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
  moving coordinate `c` runs from the critical point `TauCeti.quarticStratumSource p q β (β c)`,
  where the coordinates of the fibres of `β` after that of `c` have moved, to the critical point
  `TauCeti.quarticStratumTarget p q β (β c)`, where all but those of the fibres before it have
  (`TauCeti.quarticBreakSource_of_mem_separationStratum`,
  `TauCeti.quarticBreakTarget_of_mem_separationStratum`), and the coordinates moving along it are
  those of the fibre of `c`
  (`TauCeti.quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff_of_mem_separationStratum`).
  The blocks are traversed from the last to the first: the first piece starts at `p`
  (`TauCeti.quarticStratumSource_eq_of_forall_le`), each piece ends where the next one starts
  (`TauCeti.quarticStratumTarget_eq_quarticStratumSource`), the last one ends at `q`
  (`TauCeti.quarticStratumTarget_eq_of_forall_ge`), and the piece of a block is constant exactly
  when the block is empty (`TauCeti.quarticStratumSource_eq_quarticStratumTarget_iff`).
* **Each stratum is a product of trajectory spaces.** So the stratum of `β` is the product, over
  the blocks `m`, of the spaces of unparametrized trajectories from the start to the end of the
  piece of `m` (`TauCeti.quarticSeparationStratumHomeomorph`): a stratum with `k + 1` nonempty
  blocks, broken at the critical points `p = r₀, r₁, …, rₖ₊₁ = q`, is homeomorphic to
  `𝓜(r₀, r₁) × ⋯ × 𝓜(rₖ, rₖ₊₁)`. The factor of a broken trajectory at a block is the trajectory
  of its piece there (`TauCeti.quarticSeparationStratumHomeomorph_apply`), and conversely
  trajectories through the blocks glue to the broken trajectory whose matrix is assembled from
  their time shifts (`TauCeti.coe_quarticSeparationStratumHomeomorph_symm_apply_mk`).

This file does not construct the corner charts at the strata.

## Main definitions

* `TauCeti.quarticConnectingOrbitSeparationHomeomorph`: the space of unparametrized trajectories
  from `p` to `q` is homeomorphic to the finite separation matrices of the moving coordinates.
* `TauCeti.quarticStratumSource`, `TauCeti.quarticStratumTarget`: the critical points at which the
  piece of a block of a stratum starts and ends.
* `TauCeti.quarticSeparationStratumHomeomorph`: each stratum of the compactified trajectory space
  is homeomorphic to the product of the trajectory spaces between consecutive break points.

## Main results

* `TauCeti.IsSeparationMatrix.exists_tendstoLocallyUniformly_quarticBrokenPiece`: every point of the
  compactification is a limit of time shifts whose trajectories converge to its pieces.
* `TauCeti.quarticBreakSource_of_mem_separationStratum`,
  `TauCeti.quarticBreakTarget_of_mem_separationStratum`: the break points depend only on the
  stratum.
* `TauCeti.quarticSeparationStratumHomeomorph_apply`: the factors of a broken trajectory in a
  stratum are the trajectories of its pieces.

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

variable {κ : Type*} [LinearOrder κ]

variable (p q) in
/-- The **start of the piece of the block `m`** in the stratum of `β`: the moving coordinates of
the later blocks, traversed before the block `m`, have moved to `q`, and the other coordinates are
those of `p`. In the stratum of `β` it is the break point at which the piece of every moving
coordinate `c` with `β c = m` starts (`TauCeti.quarticBreakSource_of_mem_separationStratum`). -/
def quarticStratumSource (β : {i // p i ≠ q i} → κ) (m : κ) : ι → ℝ :=
  fun i ↦ if h : p i = q i then p i else if m < β ⟨i, h⟩ then q i else p i

variable (p q) in
/-- The **end of the piece of the block `m`** in the stratum of `β`: the moving coordinates of the
earlier blocks, traversed after the block `m`, are those of `p`, and the other coordinates are those
of `q`. In the stratum of `β` it is the break point at which the piece of every moving coordinate
`c` with `β c = m` ends (`TauCeti.quarticBreakTarget_of_mem_separationStratum`). -/
def quarticStratumTarget (β : {i // p i ≠ q i} → κ) (m : κ) : ι → ℝ :=
  fun i ↦ if h : p i = q i then p i else if β ⟨i, h⟩ < m then p i else q i

variable {β : {i // p i ≠ q i} → κ} {m : κ}

theorem quarticStratumSource_apply_of_eq {i : ι} (h : p i = q i) :
    quarticStratumSource p q β m i = p i := by
  simp [quarticStratumSource, h]

@[simp]
theorem quarticStratumSource_apply_coe (j : {i // p i ≠ q i}) :
    quarticStratumSource p q β m j = if m < β j then q j else p j := by
  simp [quarticStratumSource, j.property]

theorem quarticStratumTarget_apply_of_eq {i : ι} (h : p i = q i) :
    quarticStratumTarget p q β m i = p i := by
  simp [quarticStratumTarget, h]

@[simp]
theorem quarticStratumTarget_apply_coe (j : {i // p i ≠ q i}) :
    quarticStratumTarget p q β m j = if β j < m then p j else q j := by
  simp [quarticStratumTarget, j.property]

/-- The moving coordinates of the piece of the block `m` are those of the block. -/
theorem quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff (j : {i // p i ≠ q i}) :
    quarticStratumSource p q β m j ≠ quarticStratumTarget p q β m j ↔ β j = m := by
  simp only [quarticStratumSource_apply_coe, quarticStratumTarget_apply_coe]
  rcases lt_trichotomy (β j) m with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h, j.property]
  · simp [h, h.not_gt, h.ne']

/-- The coordinates moving along the piece of a block move from `p` to `q`. -/
theorem ne_of_quarticStratumSource_ne {i : ι}
    (h : quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i) : p i ≠ q i := fun h' ↦
  h (by rw [quarticStratumSource_apply_of_eq h', quarticStratumTarget_apply_of_eq h'])

/-- The piece of the block `m` is constant exactly when the block is empty. -/
theorem quarticStratumSource_eq_quarticStratumTarget_iff :
    quarticStratumSource p q β m = quarticStratumTarget p q β m ↔ ∀ j, β j ≠ m := by
  refine ⟨fun h j hj ↦ (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff j).2 hj
    (congr_fun h j), fun h ↦ funext fun i ↦ ?_⟩
  by_contra hi
  exact h _ ((quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff
    ⟨i, ne_of_quarticStratumSource_ne hi⟩).1 hi)

variable (p q β m) in
/-- The coordinates moving along the piece of the block `m` are the moving coordinates of `p` and
`q` in the block `m`. -/
def quarticStratumMovingEquiv :
    {i // quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i} ≃
      {j : {i // p i ≠ q i} // β j = m} where
  toFun i := ⟨⟨i, ne_of_quarticStratumSource_ne i.property⟩,
    (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff _).1 i.property⟩
  invFun j := ⟨j.val, (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff j.val).2
    j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_coe_quarticStratumMovingEquiv_apply
    (i : {i // quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i}) :
    ((quarticStratumMovingEquiv p q β m i : {i // p i ≠ q i}) : ι) = i :=
  (rfl)

@[simp]
theorem coe_quarticStratumMovingEquiv_symm_apply (j : {j : {i // p i ≠ q i} // β j = m}) :
    ((quarticStratumMovingEquiv p q β m).symm j : ι) = j.val :=
  (rfl)

/-- **The first piece starts at `p`.** When no block comes after `m`, the piece of the block `m`
starts at `p`. -/
theorem quarticStratumSource_eq_of_forall_le (h : ∀ j, β j ≤ m) :
    quarticStratumSource p q β m = p := by
  funext i
  by_cases hi : p i = q i
  · exact quarticStratumSource_apply_of_eq hi
  · simpa [(h ⟨i, hi⟩).not_gt] using quarticStratumSource_apply_coe (β := β) (m := m) ⟨i, hi⟩

/-- **The last piece ends at `q`.** When no block comes before `m`, the piece of the block `m`
ends at `q`. -/
theorem quarticStratumTarget_eq_of_forall_ge (h : ∀ j, m ≤ β j) :
    quarticStratumTarget p q β m = q := by
  funext i
  by_cases hi : p i = q i
  · rw [quarticStratumTarget_apply_of_eq hi, hi]
  · simpa [(h ⟨i, hi⟩).not_gt] using quarticStratumTarget_apply_coe (β := β) (m := m) ⟨i, hi⟩

/-- **Consecutive pieces meet.** If the block `m` comes before `m'` and no block lies strictly
between them, the piece of `m'`, traversed first, ends where the piece of `m` starts. -/
theorem quarticStratumTarget_eq_quarticStratumSource {m m' : κ} (hm : m < m')
    (h : ∀ j, m < β j → m' ≤ β j) :
    quarticStratumTarget p q β m' = quarticStratumSource p q β m := by
  funext i
  by_cases hi : p i = q i
  · rw [quarticStratumTarget_apply_of_eq hi, quarticStratumSource_apply_of_eq hi]
  have key : β ⟨i, hi⟩ < m' ↔ ¬ m < β ⟨i, hi⟩ :=
    ⟨fun h' h'' ↦ (h _ h'').not_gt h', fun h' ↦ (not_lt.1 h').trans_lt hm⟩
  simp only [quarticStratumTarget, quarticStratumSource, hi, dite_false, key]
  split_ifs <;> rfl

section Critical

variable (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
include hq hpq

/-- The end of the piece of a block is a critical point of the quartic. -/
theorem quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one (i : ι) :
    quarticStratumTarget p q β m i = -1 ∨ quarticStratumTarget p q β m i = 0 ∨
      quarticStratumTarget p q β m i = 1 := by
  have hp := forall_eq_neg_one_or_eq_zero_or_eq_one_left hq hpq
  by_cases h : p i = q i
  · rw [quarticStratumTarget_apply_of_eq h]; exact hp i
  · simp only [quarticStratumTarget, h, dite_false]
    split_ifs
    exacts [hp i, hq i]

omit hq in
/-- Along the piece of a block only zero coordinates of its start move. -/
theorem quarticStratumSource_eq_zero_of_ne {i : ι}
    (h : quarticStratumSource p q β m i ≠ quarticStratumTarget p q β m i) :
    quarticStratumSource p q β m i = 0 := by
  have hi := ne_of_quarticStratumSource_ne h
  have hβ := (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff ⟨i, hi⟩).1 h
  simpa [quarticStratumSource, hi, hβ] using hpq i hi

end Critical

variable {E : {i // p i ≠ q i} → {i // p i ≠ q i} → EReal}

/-- **The break points depend only on the stratum.** In the stratum of `β`, the piece of the
moving coordinate `c` starts at the start of the piece of its block, where the moving coordinates
of the blocks after that of `c`, infinitely far ahead of `c`, have moved to `q`. -/
theorem quarticBreakSource_of_mem_separationStratum (hE : E ∈ separationStratum β)
    (c : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j c) = quarticStratumSource p q β (β c) := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBreakSource_apply_of_eq _ h, quarticStratumSource_apply_of_eq h]
  · simp [quarticBreakSource_apply_of_ne _ h, quarticStratumSource, h,
      apply_eq_top_iff_of_mem_separationStratum hE]

/-- **The break points depend only on the stratum.** In the stratum of `β`, the piece of the
moving coordinate `c` ends at the end of the piece of its block, where all the moving coordinates
but those of the blocks before that of `c`, infinitely far behind `c`, have moved to `q`. -/
theorem quarticBreakTarget_of_mem_separationStratum (hE : E ∈ separationStratum β)
    (c : {i // p i ≠ q i}) :
    quarticBreakTarget p q (fun j ↦ E j c) = quarticStratumTarget p q β (β c) := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBreakTarget_apply_of_eq _ h, quarticStratumTarget_apply_of_eq h]
  · simp [quarticBreakTarget_apply_of_ne _ h, quarticStratumTarget, h,
      apply_eq_bot_iff_of_mem_separationStratum hE]

/-- In the stratum of `β`, the coordinates moving along the piece of the moving coordinate `c` are
the moving coordinates of the fibre of `c`. -/
theorem quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff_of_mem_separationStratum
    (hE : E ∈ separationStratum β) (c j : {i // p i ≠ q i}) :
    quarticBreakSource p q (fun j ↦ E j c) j ≠ quarticBreakTarget p q (fun j ↦ E j c) j ↔
      β j = β c := by
  rw [quarticBreakSource_apply_ne_quarticBreakTarget_apply_iff,
    apply_ne_top_and_ne_bot_iff_of_mem_separationStratum hE]

/-- In the stratum of `β`, the piece of the moving coordinate `c` is a trajectory from the start to
the end of the piece of its block. -/
theorem quarticBrokenPiece_mem_quarticConnectingSet_of_mem_separationStratum
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (hE : E ∈ separationStratum β) (c : {i // p i ≠ q i}) (t : ℝ) :
    quarticBrokenPiece p q (fun j ↦ E j c) t ∈
      quarticConnectingSet (quarticStratumSource p q β (β c))
        (quarticStratumTarget p q β (β c)) := by
  rw [← quarticBreakSource_of_mem_separationStratum hE,
    ← quarticBreakTarget_of_mem_separationStratum hE]
  exact quarticBrokenPiece_mem_quarticConnectingSet hq hpq _ t

/-! ### Each stratum is a product of trajectory spaces -/

/-- **Each stratum is a product of trajectory spaces.** The stratum of `β` in the compactified
space of trajectories from `p` to `q` is homeomorphic to the product, over the blocks `m`, of the
spaces of unparametrized trajectories from the start to the end of the piece of `m`. The factor of
a broken trajectory at the block of `c` is the trajectory of its piece through `c`
(`TauCeti.quarticSeparationStratumHomeomorph_apply`). An empty block contributes the point, the
constant trajectory at its start. -/
def quarticSeparationStratumHomeomorph (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (β : {i // p i ≠ q i} → κ) :
    separationStratum β ≃ₜ ∀ m, Quotient (quarticConnectingOrbitSetoid
      (quarticStratumSource p q β m) (quarticStratumTarget p q β m)) :=
  (separationStratumHomeomorph β).trans <| Homeomorph.piCongrRight fun m ↦
    (quotientSpanOneCongrLeft (quarticStratumMovingEquiv p q β m).symm).trans
      (quarticConnectingOrbitHomeomorph
        (quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq)
        fun _ ↦ quarticStratumSource_eq_zero_of_ne hpq).symm

/-- **The piece in the chart of its block.** In the stratum of `β`, the piece of the moving
coordinate `c` is written in the time-shift chart of the start and the end of the piece of its
block: its moving coordinates are those of the block, delayed by their separations from `c`. -/
theorem quarticBrokenPiece_eq_quarticTrajectoryPoint_of_mem_separationStratum
    (hpq : ∀ i, p i ≠ q i → p i = 0) (hE : E ∈ separationStratum β) (c : {i // p i ≠ q i})
    (t : ℝ) :
    quarticBrokenPiece p q (fun j ↦ E j c) t =
      quarticTrajectoryPoint (quarticStratumSource p q β (β c)) (quarticStratumTarget p q β (β c))
        fun i ↦ (E ⟨i, ne_of_quarticStratumSource_ne i.property⟩ c).toReal + t := by
  funext i
  by_cases h : p i = q i
  · rw [quarticBrokenPiece_apply_of_eq _ _ h, quarticTrajectoryPoint_apply_of_eq _
      (by rw [quarticStratumSource_apply_of_eq h, quarticStratumTarget_apply_of_eq h]),
      quarticStratumSource_apply_of_eq h]
  rw [quarticBrokenPiece_apply_of_ne _ _ h]
  rcases lt_trichotomy (β ⟨i, h⟩) (β c) with hβ | hβ | hβ
  · -- A block after that of `c` is still at `p`, where the moving coordinates vanish.
    have hs : quarticStratumSource p q β (β c) i = quarticStratumTarget p q β (β c) i := by
      simp [quarticStratumSource, quarticStratumTarget, h, hβ, hβ.not_gt]
    rw [quarticTrajectoryPoint_apply_of_eq _ hs,
      (apply_eq_bot_iff_of_mem_separationStratum hE).2 hβ, EReal.bot_add,
      intervalBaseOrbitEReal_bot, mul_zero]
    simp [quarticStratumSource, hβ.not_gt, hpq i h]
  · have hs := (quarticStratumSource_apply_ne_quarticStratumTarget_apply_iff
      (β := β) (m := β c) ⟨i, h⟩).2 hβ
    have hfin := (apply_ne_top_and_ne_bot_iff_of_mem_separationStratum hE).2 hβ
    rw [quarticTrajectoryPoint_apply_of_ne _ hs]
    lift E ⟨i, h⟩ c to ℝ using hfin with x hx
    simp [quarticStratumTarget, h, hβ, ← EReal.coe_add, intervalBaseOrbitEReal_coe]
  · -- A block before that of `c` has already moved to `q`.
    have hs : quarticStratumSource p q β (β c) i = quarticStratumTarget p q β (β c) i := by
      simp [quarticStratumSource, quarticStratumTarget, h, hβ, hβ.not_gt]
    rw [quarticTrajectoryPoint_apply_of_eq _ hs,
      (apply_eq_top_iff_of_mem_separationStratum hE).2 hβ, EReal.top_add_coe,
      intervalBaseOrbitEReal_top, mul_one]
    simp [quarticStratumSource, h, hβ]

/-- **The factors of a broken trajectory are its pieces.** The factor at the block of the moving
coordinate `c` of a broken trajectory `E` in the stratum of `β` is the trajectory of the piece of
`E` through `c`, from the start to the end of the piece of the block. -/
theorem quarticSeparationStratumHomeomorph_apply (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1)
    (hpq : ∀ i, p i ≠ q i → p i = 0) (E : separationStratum β) (c : {i // p i ≠ q i}) :
    quarticSeparationStratumHomeomorph hq hpq β E (β c) =
      Quotient.mk (quarticConnectingOrbitSetoid (quarticStratumSource p q β (β c))
          (quarticStratumTarget p q β (β c)))
        ⟨quarticBrokenPiece p q (fun j ↦ E.val j c) 0,
          quarticBrokenPiece_mem_quarticConnectingSet_of_mem_separationStratum hq hpq E.property c
            0⟩ := by
  simp only [quarticSeparationStratumHomeomorph, Homeomorph.trans_apply,
    Homeomorph.piCongrRight_apply, separationStratumHomeomorph_apply_eq_mk,
    quotientSpanOneCongrLeft_mk, Equiv.symm_symm, quarticConnectingOrbitHomeomorph_symm_mk]
  congr 2
  rw [quarticBrokenPiece_eq_quarticTrajectoryPoint_of_mem_separationStratum hpq E.property c 0]
  simp only [add_zero]
  -- The time shifts agree pointwise: `quarticStratumMovingEquiv` keeps the underlying index.
  rfl

/-- **Gluing pieces into a broken trajectory.** The broken trajectory in the stratum of `β` whose
piece of each block `m` is the trajectory with time shifts `τ m` on the moving coordinates of the
block is the matrix assembled from the separation matrices of the `τ m`, with the later blocks
infinitely far ahead of the earlier ones. -/
theorem coe_quarticSeparationStratumHomeomorph_symm_apply_mk
    (hq : ∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) (hpq : ∀ i, p i ≠ q i → p i = 0)
    (τ : ∀ m, {j : {i // p i ≠ q i} // β j = m} → ℝ) :
    ((quarticSeparationStratumHomeomorph hq hpq β).symm (fun m ↦ Quotient.mk _
        ⟨quarticTrajectoryPoint (quarticStratumSource p q β m) (quarticStratumTarget p q β m)
          (τ m ∘ quarticStratumMovingEquiv p q β m),
          quarticTrajectoryPoint_mem_quarticConnectingSet
            (quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq)
            (fun _ ↦ quarticStratumSource_eq_zero_of_ne hpq) _⟩) :
        {i // p i ≠ q i} → {i // p i ≠ q i} → EReal) =
      blockSeparationMatrix β fun m ↦ separationMatrix (τ m) := by
  rw [((quarticSeparationStratumHomeomorph hq hpq β).symm_apply_eq
    (x := (separationStratumHomeomorph β).symm fun m ↦ Submodule.Quotient.mk (τ m))).2
    (funext fun m ↦ ?_), separationStratumHomeomorph_symm_mk]
  simp only [quarticSeparationStratumHomeomorph, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, Homeomorph.piCongrRight_apply, quotientSpanOneCongrLeft_mk,
    Equiv.symm_symm]
  rw [Homeomorph.eq_symm_apply, quarticConnectingOrbitHomeomorph_mk,
    quarticTimeShift_quarticTrajectoryPoint
      (quarticStratumTarget_eq_neg_one_or_eq_zero_or_eq_one hq hpq)
      (fun _ ↦ quarticStratumSource_eq_zero_of_ne hpq)]

end Stratum

end TauCeti
