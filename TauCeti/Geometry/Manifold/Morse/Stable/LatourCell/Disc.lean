/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.RelCWComplex
public import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2.VanishingOn
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Face

/-!
# The Latour cell is its lower part with one disc attached

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
`X`, and record broken half-trajectories on the levels of a family `c`. The Latour cell `Ū(x)` of a
critical point `x` of index `k` (`TauCeti.IsAdaptedPseudoGradient.morseLatourCell`) is the space of
broken half-trajectories leaving `x`, and the end point is a map `Ū(x) → M` whose restriction to
the unbroken half-trajectories is a copy of the unstable manifold `W^u(x)`. This file describes
`Ū(x)` near its centre, the constant half-trajectory at `x`, in a Morse chart of `M`.

* Near the level of `x`, the unstable manifold is the unstable slice of a Morse chart. A trajectory
  leaving `x` may return to the chart, but only below some level `f x - δ`. So there are normalized
  charts `ψ` at `x`, with `f = f x - ∑_{i < k} yᵢ² + ∑_{i ≥ k} yᵢ²`, in which the part of `W^u(x)`
  above the level `f x - δ` is exactly the disc `‖y‖² < δ` of the first `k` coordinates
  (`TauCeti.IsAdaptedPseudoGradient.exists_normalizedChart_mem_unstableSet_iff`, in
  `TauCeti.Geometry.Manifold.Morse.Stable.MorseChart`). The results below assume such a chart.
* If moreover all the broken half-trajectories in `∂Ū(x)` end at or below the level `f x - δ`, the
  first `k` coordinates of the end point are a chart of `Ū(x)`, defined on all the half-trajectories
  ending above this level (`exists_openPartialHomeomorph_morseLatourCell` in
  `TauCeti.IsAdaptedPseudoGradient`).
* So for `0 < ε < δ` the Latour cell is a relative CW complex over its part ending in
  `{f ≤ f x - ε}`, with a single cell, of dimension `k`, attached along this part. The end point map
  carries its characteristic map to that of the cell which `x` contributes to the sublevels of `f`
  in Milnor's theorem (`TauCeti.IsAdaptedPseudoGradient.exists_relCWComplex_morseLatourCell`).

The last statement compares the Latour cells with the cells attached to the sublevels of `f`, and
`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Homology` deduces from it that the Latour cells
carry the homology of a fibration over `M` across a critical level.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_openPartialHomeomorph_morseLatourCell`: the chart of the
  Latour cell at its centre.
* `TauCeti.IsAdaptedPseudoGradient.exists_relCWComplex_morseLatourCell`: the Latour cell as a
  relative CW complex with one cell.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 3.
* F. Latour, *Existence de 1-formes fermées non singulières dans une classe de cohomologie de de
  Rham*, Publ. Math. IHÉS 80 (1994).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.2.
-/

public section

open Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-! ### The top of a Latour cell -/

section Chart

variable {ι : Type*} {c : ι → ℝ} {n k : ℕ} {δ : ℝ}
  (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)

/-- Suppose that the unstable manifold `W^u(x)` above the level `f x - δ` is the disc `‖y‖² < δ` of
the first `k` coordinates of a chart `ψ`. Then `ψ⁻¹` carries the ball of radius `√δ` in these
coordinates into `W^u(x)`, above the level `f x - δ`. -/
private theorem symm_extend_mem_unstableSet (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ ball 0 √δ) :
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v ∈ ψ.target ∧
      ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v) ∈
        hX.flow.unstableSet x ∧
      f x - δ < f (ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v)) := by
  rw [mem_ball_zero_iff] at hv
  have ht : LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v ∈ ψ.target :=
    htarget (by rwa [mem_ball_zero_iff, LinearIsometry.norm_map])
  refine ⟨ht, (hψ _).2 ⟨ψ.map_target ht, ?_⟩⟩
  rw [ψ.right_inv ht, LinearIsometry.norm_map]
  exact ⟨(Real.lt_sqrt (norm_nonneg v)).1 hv,
    fun j hj ↦ EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le hk v hj⟩

/-- In the situation of `symm_extend_mem_unstableSet`, the points of the ball lift continuously to
unbroken half-trajectories ending at their images under `ψ⁻¹`. -/
private theorem exists_continuousOn_lift_morseLatourCell (hx : x ∈ criticalPoints 𝓘(ℝ, E) f)
    (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0) :
    ∃ s : EuclideanSpace ℝ (Fin k) → hX.morseLatourCell c x, ContinuousOn s (ball 0 √δ) ∧
      ∀ v ∈ ball 0 √δ, (s v : M × (c ⁻¹' Iio (f x) → M)).1 =
        ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v) := by
  classical
  obtain ⟨Θ, hΘ⟩ := hX.exists_homeomorph_compl_morseLatourCellBoundary (c := c) x
  have hdisc (v : ball (0 : EuclideanSpace ℝ (Fin k)) √δ) :=
    hX.symm_extend_mem_unstableSet ψ hk htarget hψ v.property
  let s (v : EuclideanSpace ℝ (Fin k)) : hX.morseLatourCell c x :=
    if h : v ∈ ball 0 √δ then Θ.symm ⟨_, (hdisc ⟨v, h⟩).2.1⟩
    else Θ.symm ⟨x, hX.mem_unstableSet_self hx⟩
  refine ⟨s, ?_, fun v hv ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (ball 0 √δ).domRestrict s = fun v : ball (0 : EuclideanSpace ℝ (Fin k)) √δ ↦
        ((Θ.symm ⟨_, (hdisc v).2.1⟩ : _) : hX.morseLatourCell c x) := by
      funext v
      simp only [domRestrict_apply, s, v.property, ↓reduceDIte]
    rw [this]
    refine continuous_subtypeVal.comp (Θ.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact ψ.continuousOn_symm.comp_continuous
      ((LinearIsometry.continuous _).comp continuous_subtypeVal) fun v ↦ (hdisc v).1
  · simp only [s, hv, ↓reduceDIte]
    rw [← hΘ, Homeomorph.apply_symm_apply]

/-- **The chart of a Latour cell at its centre.** Suppose that the unstable manifold `W^u(x)` above
the level `f x - δ` is the disc `‖y‖² < δ` of the first `k` coordinates of a chart `ψ` of `M`, and
that the half-trajectories of the boundary of the Latour cell of `x` end at or below that level.
Then the first `k` coordinates of the end point are a chart of the Latour cell, defined on all the
half-trajectories ending above the level `f x - δ`, onto the ball of radius `√δ`. -/
theorem exists_openPartialHomeomorph_morseLatourCell (hx : x ∈ criticalPoints 𝓘(ℝ, E) f)
    (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    (hbd : ∀ w ∈ hX.morseLatourCellBoundary c x,
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ f x - δ) :
    ∃ Φ : OpenPartialHomeomorph (hX.morseLatourCell c x) (EuclideanSpace ℝ (Fin k)),
      Φ.source = {w : hX.morseLatourCell c x |
        f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1} ∧
      Φ.target = ball 0 √δ ∧
      (∀ w, Φ w = EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1)) ∧
      ∀ v ∈ ball 0 √δ, ((Φ.symm v : hX.morseLatourCell c x) : M × (c ⁻¹' Iio (f x) → M)).1 =
        ψ.symm (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v) := by
  have hev : Continuous fun w : hX.morseLatourCell c x ↦ (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
    continuous_fst.comp continuous_subtypeVal
  obtain ⟨s, hsc, hs⟩ := hX.exists_continuousOn_lift_morseLatourCell (c := c) ψ hk hx htarget hψ
  have hdisc {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ ball 0 √δ) :=
    hX.symm_extend_mem_unstableSet ψ hk htarget hψ hv
  have hin {w : hX.morseLatourCell c x} (hw : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :
      w ∉ hX.morseLatourCellBoundary c x := fun h ↦ (hbd w h).not_gt hw
  have hread {w : hX.morseLatourCell c x} (hw : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :=
    (hψ _).1 ⟨hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary (hin hw), hw⟩
  have hmaps {w : hX.morseLatourCell c x} (hw : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :
      EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1) ∈ ball 0 √δ := by
    obtain ⟨-, hn, h0⟩ := hread hw
    rwa [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _),
      ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).norm_map,
      EuclideanSpace.piLpExtendByZero_castLEEmb_take hk h0]
  have hlevel {v : EuclideanSpace ℝ (Fin k)} (hv : v ∈ ball 0 √δ) :
      f x - δ < f (s v : M × (c ⁻¹' Iio (f x) → M)).1 := by
    rw [hs v hv]
    exact (hdisc hv).2.2
  refine ⟨{
    toFun w := EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1)
    invFun := s
    source := {w | f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1}
    target := ball 0 √δ
    map_source' w hw := hmaps hw
    map_target' v hv := hlevel hv
    left_inv' w hw := ?_
    right_inv' v hv := ?_
    open_source := isOpen_lt continuous_const (hX.mdifferentiable.continuous.comp hev)
    open_target := isOpen_ball
    continuousOn_toFun := (EuclideanSpace.continuous_take hk).comp_continuousOn
      (ψ.continuousOn.comp hev.continuousOn fun w hw ↦ (hread hw).1)
    continuousOn_invFun := hsc }, rfl, rfl, fun _ ↦ rfl, hs⟩
  · refine hX.eq_of_fst_eq_of_notMem_morseLatourCellBoundary (hin (hlevel (hmaps hw))) (hin hw) ?_
    rw [hs _ (hmaps hw), EuclideanSpace.piLpExtendByZero_castLEEmb_take hk (hread hw).2.2,
      ψ.left_inv (hread hw).1]
  · rw [hs v hv, ψ.right_inv (hdisc hv).1, EuclideanSpace.take_piLpExtendByZero_castLEEmb]

/-- In the coordinates of a chart in the normal form of the Morse lemma, `f` at the end point of an
unbroken half-trajectory ending close to the level of `x` is `f x` minus the square of the norm. -/
private theorem apply_fst_eq_sub_norm_take_sq
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ f x - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    (hfψ : ∀ y ∈ ψ.source, f y = f x + ∑ i, (if i.val < k then -1 else 1) * ψ y i ^ 2)
    {w : hX.morseLatourCell c x} (hw : w ∉ hX.morseLatourCellBoundary c x)
    (hwδ : f x - δ < f (w : M × (c ⁻¹' Iio (f x) → M)).1) :
    f (w : M × (c ⁻¹' Iio (f x) → M)).1 =
      f x - ‖EuclideanSpace.take hk (ψ (w : M × (c ⁻¹' Iio (f x) → M)).1)‖ ^ 2 := by
  obtain ⟨hs, -, h0⟩ :=
    (hψ _).1 ⟨hX.fst_mem_unstableSet_of_notMem_morseLatourCellBoundary hw, hwδ⟩
  rw [hfψ _ hs, EuclideanSpace.sum_ite_mul_sq_eq_neg_norm_sq h0, ← sub_eq_add_neg,
    ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).norm_map,
    EuclideanSpace.piLpExtendByZero_castLEEmb_take hk h0]

/-- **The Latour cell is its lower part with one disc attached.** In the situation of
`TauCeti.IsAdaptedPseudoGradient.exists_openPartialHomeomorph_morseLatourCell`, with `ψ` a chart in
the normal form of the Morse lemma, let `a = f x` and `0 < ε < δ`. The Latour cell of `x` is a
finite relative CW complex over the part `{f ≤ a - ε}` of the half-trajectories ending at or below
the level `a - ε`. It has exactly one cell, of dimension the number `k` of negative coordinates,
attached along this part, and the end point map carries its characteristic map to that of the cell
`{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k}` of the chart `ψ`. -/
theorem exists_relCWComplex_morseLatourCell (hx : x ∈ criticalPoints 𝓘(ℝ, E) f)
    {a : ℝ} (ha : f x = a) (htarget : ball 0 √δ ⊆ ψ.target)
    (hψ : ∀ y, (y ∈ hX.flow.unstableSet x ∧ a - δ < f y) ↔
      y ∈ ψ.source ∧ ‖ψ y‖ ^ 2 < δ ∧ ∀ j : Fin n, k ≤ j.val → ψ y j = 0)
    (hbd : ∀ w ∈ hX.morseLatourCellBoundary c x,
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - δ)
    (hfψ : ∀ y ∈ ψ.source, f y = a + ∑ i, (if i.val < k then -1 else 1) * ψ y i ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεδ : ε < δ) :
    ∃ (_ : RelCWComplex (univ : Set (hX.morseLatourCell c x))
        {w | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - ε})
      (_ : RelCWComplex.Finite (univ : Set (hX.morseLatourCell c x))),
      (∀ m (j : RelCWComplex.cell (univ : Set (hX.morseLatourCell c x)) m),
        RelCWComplex.cellFrontier m j ⊆
          {w | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ a - ε}) ∧
      ∃ j : RelCWComplex.cell (univ : Set (hX.morseLatourCell c x)) k,
        (∀ s : Σ m, RelCWComplex.cell (univ : Set (hX.morseLatourCell c x)) m, s = ⟨k, j⟩) ∧
        ∀ z ∈ closedBall (0 : Fin k → ℝ) 1,
          (RelCWComplex.map k j z : M × (c ⁻¹' Iio (f x) → M)).1 =
            ψ.morseCellMap hk ε ((EuclideanSpace.equiv (Fin k) ℝ).unitBallHomeomorph.symm z) := by
  subst ha
  obtain ⟨Φ, hsrc, htgt, hΦ, hΦs⟩ :=
    hX.exists_openPartialHomeomorph_morseLatourCell ψ hk hx htarget hψ hbd
  have hfe : Continuous fun w : hX.morseLatourCell c x ↦ f (w : M × (c ⁻¹' Iio (f x) → M)).1 :=
    hX.mdifferentiable.continuous.comp (continuous_fst.comp continuous_subtypeVal)
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin k)) √ε ⊆ ball 0 √δ :=
    closedBall_subset_ball (Real.sqrt_lt_sqrt hε.le hεδ)
  have hdisc (_ : PUnit) : closedBall 0 √ε ∩ {y | ∀ j : Fin k, k ≤ j.val → y j = 0} ⊆ Φ.target :=
    inter_subset_left.trans (hsub.trans htgt.ge)
  have hnorm {w : hX.morseLatourCell c x} (hw : w ∈ Φ.source) :
      f (w : M × (c ⁻¹' Iio (f x) → M)).1 = f x - ‖Φ w‖ ^ 2 := by
    rw [hsrc] at hw
    rw [hΦ]
    exact hX.apply_fst_eq_sub_norm_take_sq ψ hk hψ hfψ (fun h ↦ (hbd w h).not_gt hw) hw
  have hfΦ (_ : PUnit) (w) (hw : w ∈ Φ.source) : f (w : M × (c ⁻¹' Iio (f x) → M)).1 =
      f x + ∑ j : Fin k, (if j.val < k then -1 else 1) * Φ w j ^ 2 := by
    simp [hnorm hw, EuclideanSpace.real_norm_sq_eq, sub_eq_add_neg]
  -- The lower part and the disc cover the Latour cell.
  have huniv : {w : hX.morseLatourCell c x | f (w : M × (c ⁻¹' Iio (f x) → M)).1 ≤ f x - ε} ∪
      ⋃ _ : PUnit, Φ.source ∩ Φ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin k, k ≤ j.val → y j = 0} =
        univ := by
    refine eq_univ_of_forall fun w ↦ or_iff_not_imp_left.2 fun hw ↦ mem_iUnion.2 ⟨⟨⟩, ?_⟩
    rw [mem_ofPred_eq, not_le] at hw
    have hw' : w ∈ Φ.source := hsrc ▸ (by linarith : f x - δ < _)
    exact ⟨hw', by linarith [hnorm hw'], fun j hj ↦ absurd hj j.is_lt.not_ge⟩
  let e m := morseRelCWComplexCellEquiv (c := f x) hfe (fun _ : PUnit ↦ Φ) Subsingleton.pairwise
    (fun _ ↦ k) (fun _ ↦ le_rfl) hε hdisc hfΦ m
  rw [← huniv]
  refine ⟨morseRelCWComplex (c := f x) hfe (fun _ : PUnit ↦ Φ) Subsingleton.pairwise (fun _ ↦ k)
    (fun _ ↦ le_rfl) hε hdisc hfΦ, finite_morseRelCWComplex _ _ _ _ _ _ _ _,
    fun m j ↦ (cellFrontier_morseRelCWComplex_subset _ _ _ _ _ _ _ _ m j).trans fun _ ↦ le_of_eq,
    (e k).symm ⟨⟨⟩, rfl⟩,
    fun ⟨m, s⟩ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨⟨u, hu⟩, rfl⟩ := (e m).symm.surjective s
    subst hu
    rfl
  · have hn : ‖(EuclideanSpace.equiv (Fin k) ℝ).unitBallHomeomorph.symm z‖ ≤ 1 :=
      (EuclideanSpace.equiv (Fin k) ℝ).norm_unitBallHomeomorph_symm_le_one_iff.2
        (mem_closedBall_zero_iff.1 hz)
    have hid (v : EuclideanSpace ℝ (Fin k)) :
        LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb le_rfl) v = v := by
      ext i
      simp
    rw [coe_map_morseRelCWComplex, comp_apply, OpenPartialHomeomorph.morseCellMap_def, hid, hΦs,
      map_smul, OpenPartialHomeomorph.morseCellMap_def]
    refine hsub (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hn

end Chart

end IsAdaptedPseudoGradient

end TauCeti
