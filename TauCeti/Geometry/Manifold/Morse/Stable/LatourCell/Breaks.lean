/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# The breaks of a broken half-trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f`, and `c : ι → ℝ` a family of levels that avoid the critical values. For a critical point `x`,
let `Ū(x)` be the Latour cell of `x`, the space of broken half-trajectories leaving `x`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`), a point of which is given by its end and its
points on the levels. It *breaks* at a critical point `q` if it lies in the image of the
composition map `L(x, q) × Ū(q) → Ū(x)`
(`TauCeti.IsAdaptedPseudoGradient.morseLatourCellComp`). This file reads the breaks off the end and
the recorded points, and shows that a half-trajectory is determined by its end and one recorded
point in each gap between its breaks.

* If a recorded point, or the end, comes from a critical point `q ≠ x`, the half-trajectory breaks
  at `q`; and each of them comes from `x` or from a break. If a recorded point goes to a critical
  point `q` above the end, the half-trajectory breaks at `q`.
* A half-trajectory contains the whole orbit of each of its recorded points, above its end. So two
  half-trajectories with the same end and a common recorded point agree on the levels that this
  orbit crosses, which are those not separated from the recorded point by a break.

These are used to chart the Latour cells near a broken half-trajectory.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `morseLatourCell_induction`: induction on the first break of a half-trajectory.
* `mem_range_morseLatourCellComp_of_fst_mem_unstableSet`,
  `mem_range_morseLatourCellComp_of_snd_apply_mem_unstableSet`,
  `mem_range_morseLatourCellComp_of_snd_apply_mem_stableSet`: a half-trajectory breaks at the
  critical points from which its end and its recorded points come, and to which these go.
* `eq_of_forall_exists_snd_apply_eq`: a half-trajectory is determined by its end and one recorded
  point in each gap between its breaks.
* `IsMorseSmale.eventually_forall_mem_range_imp_mem_range_morseLatourCellComp`: nearby
  half-trajectories break only where the given one does.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 7.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}
  {hX : IsAdaptedPseudoGradient f X} {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x) {x q : criticalPoints 𝓘(ℝ, E) f}

/-- **Induction on the first break of a half-trajectory.** A property of broken half-trajectories
holds for all of them if it holds for the unbroken ones, and passes from `b` to the half-trajectory
that runs along an unbroken trajectory `a` and then along `b`. -/
theorem morseLatourCell_induction [Finite (criticalPoints 𝓘(ℝ, E) f)]
    {P : ∀ x : criticalPoints 𝓘(ℝ, E) f, hX.morseLatourCell c x → Prop}
    (unbroken : ∀ (x : criticalPoints 𝓘(ℝ, E) f) (w : hX.morseLatourCell c x),
      w ∉ hX.morseLatourCellBoundary c x → P x w)
    (comp : ∀ (x z : criticalPoints 𝓘(ℝ, E) f) (a : hX.morseBrokenTrajectorySpace c x z)
      (b : hX.morseLatourCell c z), a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z → P z b →
        P x (hX.morseLatourCellComp hc x z (a, b)))
    (x : criticalPoints 𝓘(ℝ, E) f) (w : hX.morseLatourCell c x) : P x w := by
  let r : criticalPoints 𝓘(ℝ, E) f → criticalPoints 𝓘(ℝ, E) f → Prop := fun y x ↦ f y < f x
  have : IsTrans _ r := ⟨fun _ _ _ ↦ lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ ↦ lt_irrefl _⟩
  induction x using (Finite.wellFounded_of_trans_of_irrefl r).induction with | _ x ih
  by_cases hw : w ∈ hX.morseLatourCellBoundary c x
  · obtain ⟨z, a, b, ha, rfl⟩ :=
      hX.exists_morseLatourCellComp_eq_of_mem_morseLatourCellBoundary hc hw
    exact comp x z a b ha (ih z (value_lt_of_mem_morseBrokenTrajectorySpace a.property) b)
  · exact unbroken x w hw

/-! ### The faces of a composite -/

/-- If the second factor of a composite breaks at `q`, so does the composite. -/
theorem mem_range_morseLatourCellComp_of_snd {z : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z} {b : hX.morseLatourCell c z}
    (hb : b ∈ range (hX.morseLatourCellComp hc z q)) :
    hX.morseLatourCellComp hc x z (a, b) ∈ range (hX.morseLatourCellComp hc x q) := by
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := hb
  exact ⟨(hX.morseBrokenTrajectorySpaceComp hc x z q (a, b₁), b₂),
    hX.morseLatourCellComp_assoc hc x z q a b₁ b₂⟩

/-- A break of a half-trajectory leaving `x` lies strictly below `x` in value. -/
theorem value_lt_of_mem_range_morseLatourCellComp {w : hX.morseLatourCell c x}
    (hw : w ∈ range (hX.morseLatourCellComp hc x q)) : f q < f x := by
  obtain ⟨⟨a, -⟩, -⟩ := hw
  exact value_lt_of_mem_morseBrokenTrajectorySpace a.property

/-- A composite ends where its second factor does. -/
theorem fst_morseLatourCellComp {z : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) :
    (hX.morseLatourCellComp hc x z w).val.1 = w.2.val.1 := by
  rw [coe_morseLatourCellComp_apply]

/-- Below the level of `z`, the recorded points of a composite at `z` are those of the second
factor. -/
theorem snd_apply_morseLatourCellComp_of_lt {z : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) {i : c ⁻¹' Iio (f x)}
    (hi : c i < f z) : (hX.morseLatourCellComp hc x z w).val.2 i = w.2.val.2 ⟨i, hi⟩ := by
  rw [coe_morseLatourCellComp_apply]
  exact concatUnstableRecords_of_gt _ _ _ hi

/-- Above the level of `z`, the recorded points of a composite at `z` are those of the first
factor. -/
theorem snd_apply_morseLatourCellComp_of_gt {z : criticalPoints 𝓘(ℝ, E) f}
    (w : hX.morseBrokenTrajectorySpace c x z × hX.morseLatourCell c z) {i : c ⁻¹' Iio (f x)}
    (hi : f z < c i) :
    (hX.morseLatourCellComp hc x z w).val.2 i = w.1.val ⟨i, hi, i.property⟩ := by
  rw [coe_morseLatourCellComp_apply]
  exact concatUnstableRecords_of_lt _ _ _ hi

/-- The recorded points of an unbroken trajectory from `x` to `z` lie on one orbit from `x` to
`z`. -/
private theorem exists_forall_flow_eq {z : criticalPoints 𝓘(ℝ, E) f}
    {a : hX.morseBrokenTrajectorySpace c x z}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c x z) :
    ∃ p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z, ∀ i, f (a.val i) = c i ∧
      (∃ t, hX.flow t p = a.val i) ∧ a.val i ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet z := by
  obtain ⟨p, hp, hap⟩ :=
    hX.mem_morseTrajectoryRecords.1 (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  refine ⟨p, hp, fun i ↦ ⟨(hap i).1, (hap i).2, ?_⟩⟩
  obtain ⟨t, ht⟩ := (hap i).2
  exact ht ▸ hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t hp

/-! ### Reading the breaks off the end and the recorded points -/

section Finite

variable [Finite (criticalPoints 𝓘(ℝ, E) f)]

/-- **A half-trajectory breaks at the critical point from which its end comes**, if this is not its
start. -/
theorem mem_range_morseLatourCellComp_of_fst_mem_unstableSet {w : hX.morseLatourCell c x}
    (hqx : q ≠ x) (hw : w.val.1 ∈ hX.flow.unstableSet q) :
    w ∈ range (hX.morseLatourCellComp hc x q) := by
  induction x, w using morseLatourCell_induction hc with
  | unbroken x w hwb =>
    exact absurd hw ((Flow.disjoint_unstableSet
      (Subtype.coe_injective.ne hqx.symm)).notMem_of_mem_left
        (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hwb))
  | comp x z a b ha ih =>
    rw [fst_morseLatourCellComp] at hw
    by_cases hqz : q = z
    · subst hqz
      exact ⟨(a, b), rfl⟩
    · exact mem_range_morseLatourCellComp_of_snd hc (ih hqz hw)

/-- **A half-trajectory breaks at the critical points from which its recorded points come**, other
than its start. -/
theorem mem_range_morseLatourCellComp_of_snd_apply_mem_unstableSet {w : hX.morseLatourCell c x}
    (hqx : q ≠ x) {i : c ⁻¹' Iio (f x)} (hw : w.val.2 i ∈ hX.flow.unstableSet q) :
    w ∈ range (hX.morseLatourCellComp hc x q) := by
  induction x, w using morseLatourCell_induction hc with
  | unbroken x w hwb =>
    rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hwb,
      hX.upperLevelPoint_mem_unstableSet_iff] at hw
    exact absurd hw ((Flow.disjoint_unstableSet
      (Subtype.coe_injective.ne hqx.symm)).notMem_of_mem_left
        (hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hwb))
  | comp x z a b ha ih =>
    rcases (hc i z).lt_or_gt with hi | hi
    · rw [snd_apply_morseLatourCellComp_of_lt hc _ hi] at hw
      by_cases hqz : q = z
      · subst hqz
        exact ⟨(a, b), rfl⟩
      · exact mem_range_morseLatourCellComp_of_snd hc (ih hqz hw)
    · rw [snd_apply_morseLatourCellComp_of_gt hc _ hi] at hw
      obtain ⟨p, -, hp⟩ := exists_forall_flow_eq ha
      exact absurd hw ((Flow.disjoint_unstableSet
        (Subtype.coe_injective.ne hqx.symm)).notMem_of_mem_left (hp _).2.2.1)

/-- **A half-trajectory breaks at the critical points to which its recorded points go**, if these
lie above its end. -/
theorem mem_range_morseLatourCellComp_of_snd_apply_mem_stableSet {w : hX.morseLatourCell c x}
    (hq : f w.val.1 < f q) {i : c ⁻¹' Iio (f x)} (hw : w.val.2 i ∈ hX.flow.stableSet q) :
    w ∈ range (hX.morseLatourCellComp hc x q) := by
  induction x, w using morseLatourCell_induction hc with
  | unbroken x w hwb =>
    rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hwb,
      hX.upperLevelPoint_mem_stableSet_iff] at hw
    exact absurd hq (Flow.le_of_mem_stableSet_of_antitone hw
      hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)).not_gt
  | comp x z a b ha ih =>
    rw [fst_morseLatourCellComp] at hq
    rcases (hc i z).lt_or_gt with hi | hi
    · rw [snd_apply_morseLatourCellComp_of_lt hc _ hi] at hw
      exact mem_range_morseLatourCellComp_of_snd hc (ih hq hw)
    · rw [snd_apply_morseLatourCellComp_of_gt hc _ hi] at hw
      obtain ⟨p, -, hp⟩ := exists_forall_flow_eq ha
      obtain rfl : z = q := Subtype.ext <| by_contra fun hne ↦
        (Flow.disjoint_stableSet hne).notMem_of_mem_left (hp _).2.2.2 hw
      exact ⟨(a, b), rfl⟩

/-- The end of a half-trajectory comes from its start or from one of its breaks. -/
theorem exists_fst_mem_unstableSet (w : hX.morseLatourCell c x) :
    ∃ q : criticalPoints 𝓘(ℝ, E) f, (q = x ∨ w ∈ range (hX.morseLatourCellComp hc x q)) ∧
      w.val.1 ∈ hX.flow.unstableSet q := by
  obtain ⟨q, hq, hw⟩ := hX.exists_tendsto_atBot w.val.1
  refine ⟨⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 hq⟩, or_iff_not_imp_left.2 fun hqx ↦ ?_,
    Flow.mem_unstableSet.2 hw⟩
  exact mem_range_morseLatourCellComp_of_fst_mem_unstableSet hc hqx (Flow.mem_unstableSet.2 hw)

/-- The recorded points of a half-trajectory come from its start or from one of its breaks. -/
theorem exists_snd_apply_mem_unstableSet (w : hX.morseLatourCell c x) (i : c ⁻¹' Iio (f x)) :
    ∃ q : criticalPoints 𝓘(ℝ, E) f, (q = x ∨ w ∈ range (hX.morseLatourCellComp hc x q)) ∧
      w.val.2 i ∈ hX.flow.unstableSet q := by
  obtain ⟨q, hq, hw⟩ := hX.exists_tendsto_atBot (w.val.2 i)
  refine ⟨⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 hq⟩, or_iff_not_imp_left.2 fun hqx ↦ ?_,
    Flow.mem_unstableSet.2 hw⟩
  exact mem_range_morseLatourCellComp_of_snd_apply_mem_unstableSet hc hqx
    (Flow.mem_unstableSet.2 hw)

/-! ### Half-trajectories contain whole orbits -/

include hc in
/-- **A half-trajectory contains the orbits of its recorded points.** If the orbit of the recorded
point on the level `c j` crosses the level `c i`, both above the end, it does so at the recorded
point there. -/
theorem snd_apply_eq_flow_snd_apply {w : hX.morseLatourCell c x} {i j : c ⁻¹' Iio (f x)}
    (hi : f w.val.1 ≤ c i) {t : ℝ} (ht : f (hX.flow t (w.val.2 j)) = c i) :
    w.val.2 i = hX.flow t (w.val.2 j) := by
  induction x, w using morseLatourCell_induction hc with
  | unbroken x w hwb =>
    obtain ⟨s, hs⟩ := hX.exists_upperLevelPoint_eq_flow (c j) w.val.1
    rw [hX.apply_eq_upperLevelPoint_of_notMem_morseLatourCellBoundary hwb j, hs,
      ← Flow.map_add] at ht ⊢
    exact hX.snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords
      (mem_morseLatourCell.1 w.property) (ht.trans (max_eq_right hi).symm)
  | comp x z a b ha ih =>
    rw [fst_morseLatourCellComp] at hi
    obtain ⟨p, hp, hap⟩ := exists_forall_flow_eq ha
    rcases (hc i z).lt_or_gt with hiz | hiz <;> rcases (hc j z).lt_or_gt with hjz | hjz
    · rw [snd_apply_morseLatourCellComp_of_lt hc _ hjz] at ht ⊢
      rw [snd_apply_morseLatourCellComp_of_lt hc _ hiz]
      exact ih hi ht
    · -- The orbit of a point above `z` goes to `z`.
      rw [snd_apply_morseLatourCellComp_of_gt hc _ hjz] at ht
      have := Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff _ t).2
        (hap ⟨j, hjz, j.property⟩).2.2.2) hX.mdifferentiable.continuous.continuousAt
          (hX.antitone_flow _)
      exact absurd (ht ▸ this) hiz.not_ge
    · -- The orbit of a point below `z` comes from `z` or from below.
      rw [snd_apply_morseLatourCellComp_of_lt hc _ hjz] at ht
      obtain ⟨r, hr, hbr⟩ := exists_snd_apply_mem_unstableSet hc b ⟨j, hjz⟩
      have hrz : f r ≤ f z := hr.elim (fun h ↦ h ▸ le_rfl) fun h ↦
        (value_lt_of_mem_range_morseLatourCellComp hc h).le
      have := Flow.le_of_mem_unstableSet_of_antitone ((Flow.apply_mem_unstableSet_iff _ t).2 hbr)
        hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
      exact absurd ((ht ▸ this).trans hrz) hiz.not_ge
    · rw [snd_apply_morseLatourCellComp_of_gt hc _ hjz] at ht ⊢
      rw [snd_apply_morseLatourCellComp_of_gt hc _ hiz]
      obtain ⟨hi', ⟨s, hs⟩, -⟩ := hap ⟨i, hiz, i.property⟩
      obtain ⟨-, ⟨s', hs'⟩, -⟩ := hap ⟨j, hjz, j.property⟩
      dsimp only at hs hs' ht hi' ⊢
      rw [← hs', ← Flow.map_add] at ht ⊢
      rw [← hs] at hi' ⊢
      rw [(hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hp hiz i.property).unique
        hi' ht]

/-- **A half-trajectory is determined by its end and one recorded point in each gap.** Let `w₁` and
`w₂` be half-trajectories leaving `x` with the same end. If each level above some break of `w₁` is
separated by no break of `w₁` from a level above the end on which `w₁` and `w₂` have the same point,
then `w₁ = w₂`. Below its breaks, `w₁` is determined by its end. -/
theorem eq_of_forall_exists_snd_apply_eq {w₁ w₂ : hX.morseLatourCell c x}
    (hend : w₁.val.1 = w₂.val.1)
    (hgap : ∀ (i : c ⁻¹' Iio (f x)) (q : criticalPoints 𝓘(ℝ, E) f),
      w₁ ∈ range (hX.morseLatourCellComp hc x q) → f q < c i →
      ∃ j : c ⁻¹' Iio (f x), f w₁.val.1 < c j ∧ w₁.val.2 j = w₂.val.2 j ∧
        ∀ q' : criticalPoints 𝓘(ℝ, E) f, w₁ ∈ range (hX.morseLatourCellComp hc x q') →
          f q' ∉ uIcc (c i) (c j)) : w₁ = w₂ := by
  have hrec (w : hX.morseLatourCell c x) (i : c ⁻¹' Iio (f x)) :
      f (w.val.2 i) = max (f w.val.1) (c i) :=
    hX.value_snd_apply_eq_max_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 w.property) i
  have horb (w : hX.morseLatourCell c x) (i : c ⁻¹' Iio (f x)) {t : ℝ}
      (ht : f (hX.flow t w.val.1) = max (f w.val.1) (c i)) : w.val.2 i = hX.flow t w.val.1 :=
    hX.snd_apply_eq_flow_of_mem_morseBrokenUnstableRecords (mem_morseLatourCell.1 w.property) ht
  refine Subtype.ext (Prod.ext hend (funext fun i ↦ ?_))
  rcases le_or_gt (c i) (f w₁.val.1) with hi | hi
  · -- At or below the level of the end, the recorded point is the end.
    have h0 (w : hX.morseLatourCell c x) (hw : c i ≤ f w.val.1) : w.val.2 i = w.val.1 := by
      simpa using horb w i (t := 0) (by rw [Flow.map_zero_apply, max_eq_left hw])
    rw [h0 w₁ hi, h0 w₂ (hend ▸ hi), hend]
  by_cases hq : ∃ q : criticalPoints 𝓘(ℝ, E) f,
      w₁ ∈ range (hX.morseLatourCellComp hc x q) ∧ f q < c i
  · obtain ⟨q, hq, hqi⟩ := hq
    obtain ⟨j, hj, hjeq, hno⟩ := hgap i q hq hqi
    have hfj : f (w₁.val.2 j) = c j := (hrec w₁ j).trans (max_eq_right hj.le)
    -- The orbit of the common point crosses the level `c i`, as no break separates the levels.
    obtain ⟨t, ht⟩ : ∃ t, f (hX.flow t (w₁.val.2 j)) = c i := by
      rcases lt_trichotomy (c i) (c j) with hij | hij | hij
      · obtain ⟨r, hr, hwr⟩ := hX.exists_tendsto_atTop (w₁.val.2 j)
        have hwr := Flow.mem_stableSet.2 hwr
        have hrj : f r ≤ c j := hfj ▸ Flow.le_of_mem_stableSet_of_antitone hwr
          hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
        refine hX.exists_flow_eq_of_mem_stableSet hwr (not_le.1 fun hir ↦ ?_) (hfj ▸ hij)
        exact hno ⟨r, mem_criticalPoints_iff_mfderiv_eq_zero.2 hr⟩
          (mem_range_morseLatourCellComp_of_snd_apply_mem_stableSet hc (hi.trans_le hir) hwr)
          (by rw [uIcc_of_le hij.le]; exact ⟨hir, hrj⟩)
      · exact ⟨0, by rw [Flow.map_zero_apply, hfj, hij]⟩
      · obtain ⟨r, hr, hwr⟩ := exists_snd_apply_mem_unstableSet hc w₁ j
        have hrj : c j ≤ f r := hfj ▸ Flow.le_of_mem_unstableSet_of_antitone hwr
          hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
        refine hX.exists_flow_eq_of_mem_unstableSet hwr ?_ (hfj ▸ hij)
        rcases hr with rfl | hr
        · exact i.property
        · exact not_le.1 fun hri ↦ hno r hr (by rw [uIcc_of_ge hij.le]; exact ⟨hrj, hri⟩)
    have ht₂ : f (hX.flow t (w₂.val.2 j)) = c i := hjeq ▸ ht
    have hi₂ : f w₂.val.1 ≤ c i := hend ▸ hi.le
    rw [snd_apply_eq_flow_snd_apply hc hi.le ht, snd_apply_eq_flow_snd_apply hc hi₂ ht₂, hjeq]
  · -- Without a break below, the level is crossed by the orbit of the end.
    push Not at hq
    obtain ⟨r, hr, hwr⟩ := exists_fst_mem_unstableSet hc w₁
    obtain ⟨t, ht⟩ := hX.exists_flow_eq_of_mem_unstableSet hwr
      (hr.elim (fun h ↦ h ▸ i.property) fun h ↦ (hq r h).lt_of_ne (hc i r)) hi
    rw [horb w₁ i (ht.trans (max_eq_right hi.le).symm),
      horb w₂ i (hend ▸ ht.trans (max_eq_right hi.le).symm), hend]

end Finite

/-- **Nearby half-trajectories break only where `w` does.** Under the Morse–Smale condition, every
half-trajectory of `Ū(x)` near `w` breaks only at critical points at which `w` breaks: the faces of
the other critical points are closed and miss `w`. -/
theorem IsMorseSmale.eventually_forall_mem_range_imp_mem_range_morseLatourCellComp [Countable ι]
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) (w : hX.morseLatourCell c x) :
    ∀ᶠ w' in 𝓝 w, ∀ q : criticalPoints 𝓘(ℝ, E) f,
      w' ∈ range (hX.morseLatourCellComp hc x q) → w ∈ range (hX.morseLatourCellComp hc x q) := by
  have := hf.finite_criticalPoints.to_subtype
  exact (locallyFinite_of_finite fun q ↦ range (hX.morseLatourCellComp hc x q))
    |>.eventually_subset (fun q ↦ h.isClosed_range_morseLatourCellComp hc hf x q) w

end IsAdaptedPseudoGradient

end TauCeti
