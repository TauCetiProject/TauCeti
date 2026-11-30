/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.IndexOne
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedAugmentation
public import TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum

/-!
# The integral Morse boundary and trajectory signs at a unique maximum and a unique minimum

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
Morse–Smale pseudo-gradient adapted to `f`, and `𝔬 : TauCeti.MorseOrientation f X` a choice of
orientations of the unstable manifolds. This file is the integral counterpart of
`TauCeti.Geometry.Manifold.Morse.Boundary.UniqueExtremum`, which treats the mod-two boundary.

* **A unique maximum on an oriented manifold is an integral cycle.** If `M` is orientable and `f`
  has a single critical point `p` of index `n`, then every coefficient of the integral Morse
  boundary of `p` vanishes
  (`IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank`). For an orientation
  of `M`, the fundamental chain of the integral Morse complex is a cycle
  (`IsMorseSmale.signedMorseBoundary_signedMorseFundamentalChain`),
  and here it is `±p`. Geometrically, the two trajectories into a critical point `q` of index
  `n - 1` both come from `p`, and the orientation of `M` makes them carry opposite trajectory signs
  `+1` and `-1` (`exists_trajectorySign_eq_one_and_eq_neg_one_of_stableSet`,
  `signedTrajectoryCount_eq_zero_of_stableSet`,
  `IsMorseSmale.exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_finrank`,
  `IsMorseSmale.signedTrajectoryCount_eq_zero_of_unique_index_finrank`).
* **A unique minimum is never reached**: the dual statement, that the two trajectories out of a
  critical point of index `1` both go to a single critical point `m` of index `0` and carry opposite
  signs `+1` and `-1`, needs no orientation of `M`
  (`exists_trajectorySign_eq_one_and_eq_neg_one_of_unstableSet`,
  `IsMorseSmale.exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_zero`,
  `IsMorseSmale.signedTrajectoryCount_eq_zero_of_unique_index_zero`, and
  `IsMorseSmale.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero`).

The orientability hypothesis cannot be dropped from the first statement. On the real projective
plane, the moment function has a single maximum, a single saddle and a single minimum, and the two
trajectories from the maximum to the saddle carry the same sign, so that the integral boundary of
the maximum is twice the saddle, up to sign, while its mod-two boundary vanishes.

On a surface every coefficient of the Morse boundary joins a critical point of index `2` to one of
index `1`, or a critical point of index `1` to one of index `0`. So the integral Morse boundary of a
Morse–Smale pair on a compact orientable surface vanishes as soon as `f` has at most one critical
point of index `2` and at most one of index `0`
(`IsMorseSmale.signedMorseBoundary_eq_zero_of_finrank_eq_two`), and the two trajectories between any
consecutive-index critical points carry opposite signs `+1` and `-1`
(`IsMorseSmale.exists_trajectorySign_eq_one_and_eq_neg_one_of_finrank_eq_two`,
`IsMorseSmale.signedTrajectoryCount_eq_zero_of_finrank_eq_two`),
with coefficients in any ring and whatever the orientations `𝔬`. The standard Morse function on the
torus is such a function
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundary_sphereHeight_comp_fst_add_comp_snd`): its
integral Morse complex is free on one generator in degrees `0` and `2` and two in degree `1`,
with zero differential, and its homology is the integral homology `ℤ, ℤ², ℤ` of the torus.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_morseOrientation_trajectorySign_eq`: extending local Morse charts and orientations at two
  critical points of consecutive index to global `MorseOrientation` data.
* `exists_trajectorySign_eq_one_and_eq_neg_one_of_unstableSet`: opposite trajectory signs into an
  index-zero critical point, without orientability of `M`.
* `exists_trajectorySign_eq_one_and_eq_neg_one_of_stableSet` and
  `signedTrajectoryCount_eq_zero_of_stableSet`: opposite trajectory signs and vanishing signed count
  from a top-index critical point on an orientable manifold.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank`: on an orientable manifold, every
  coefficient of the integral boundary of the only critical point of index `n` vanishes.
* `signedMorseBoundary_single_eq_zero_of_unique_index_finrank`: on an orientable manifold, the
  only critical point of index `n` is an integral cycle, with coefficients in any ring.
* `signedMorseBoundary_eq_zero_of_finrank_eq_two`: on a compact orientable surface, the integral
  Morse boundary vanishes when `f` has at most one critical point of index `2` and at most one of
  index `0`.
* `exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_zero` and
  `signedTrajectoryCount_eq_zero_of_unique_index_zero`: opposite signs and vanishing signed count
  into a unique critical point of index `0`, without orientability of `M`.
* `exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_finrank` and
  `signedTrajectoryCount_eq_zero_of_unique_index_finrank`: opposite signs and vanishing signed
  count from a unique critical point of index `n`, on an orientable manifold.
* `exists_trajectorySign_eq_one_and_eq_neg_one_of_finrank_eq_two` and
  `signedTrajectoryCount_eq_zero_of_finrank_eq_two`: opposite signs and vanishing signed count on
  an orientable surface with at most one maximum and one minimum.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations, and the integral Morse complex of the
  torus).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (the Morse complex, and its computation for the torus and the real projective plane).
-/

public section

open Set Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

private structure ChartOrient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (f : M → ℝ) (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (r : criticalPoints 𝓘(ℝ, E) f) where
  chart : MorseChart E f r
  coord : ∀ y ∈ chart.toChart.source,
    chart.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart.toChart y (X y)) =
      fun i ↦ -(chart.weight i * chart.coord (chart.toChart y) i)
  orient : Orientation ℝ ({i // chart.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r))

/-- Given Morse charts and orientations at two critical points `p` and `q` of consecutive index,
there exist global `MorseOrientation` data agreeing with them at `p` and `q`, so both
`trajectorySign` and `signedTrajectoryCount` coincide with those of the global data. -/
theorem exists_morseOrientation_trajectorySign_eq (hX : IsAdaptedPseudoGradient f X) {p q : M}
    {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    let pc : criticalPoints 𝓘(ℝ, E) f :=
      ⟨p, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)⟩
    let qc : criticalPoints 𝓘(ℝ, E) f :=
      ⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl)⟩
    ∃ 𝔬 : MorseOrientation f X,
      (∀ z, hX.trajectorySign φp φq op oq hpq z =
        hX.trajectorySign (𝔬.chart pc) (𝔬.chart qc) (𝔬.orientation pc) (𝔬.orientation qc)
          hpq z) ∧
      hX.signedTrajectoryCount φp φq op oq hpq = hX.signedMorseBoundaryCoeff 𝔬 pc qc := by
  classical
  let pc : criticalPoints 𝓘(ℝ, E) f :=
    ⟨p, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)⟩
  let qc : criticalPoints 𝓘(ℝ, E) f :=
    ⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl)⟩
  have hpne : pc ≠ qc := fun h ↦ by
    have : p = q := congrArg Subtype.val h
    rw [this] at hpq
    omega
  obtain ⟨𝔬₀⟩ := hX.nonempty_morseOrientation
  let d : (r : criticalPoints 𝓘(ℝ, E) f) → ChartOrient f X r := fun r ↦
    if h1 : r = pc then h1 ▸ ⟨φp, hφp, op⟩
    else if h2 : r = qc then h2 ▸ ⟨φq, hφq, oq⟩
    else ⟨𝔬₀.chart r, 𝔬₀.coord_mfderiv_chart r, 𝔬₀.orientation r⟩
  let 𝔬 : MorseOrientation f X :=
    ⟨fun r ↦ (d r).chart, fun r ↦ (d r).coord, fun r ↦ (d r).orient⟩
  have hdp : d pc = ⟨φp, hφp, op⟩ := dite_eq_left rfl
  have hdq : d qc = ⟨φq, hφq, oq⟩ := (dite_eq_right hpne.symm).trans (dite_eq_left rfl)
  have hsign (z : M) : hX.trajectorySign φp φq op oq hpq z =
      hX.trajectorySign (𝔬.chart pc) (𝔬.chart qc) (𝔬.orientation pc) (𝔬.orientation qc)
        hpq z := by
    have hcongr : ∀ {dp : ChartOrient f X pc} {dq : ChartOrient f X qc},
        dp = ⟨φp, hφp, op⟩ → dq = ⟨φq, hφq, oq⟩ →
          hX.trajectorySign φp φq op oq hpq z =
            hX.trajectorySign dp.chart dq.chart dp.orient dq.orient hpq z := by
      rintro dp dq rfl rfl; rfl
    exact hcongr hdp hdq
  refine ⟨𝔬, hsign, ?_⟩
  rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one (𝔬 := 𝔬) (p := pc) (q := qc) hpq,
    signedTrajectoryCount_def, signedTrajectoryCount_def]
  exact finsum_mem_congr rfl fun z _ ↦ hsign z

/-- **Opposite trajectory signs into an index-zero critical point.** Let `q` have Morse index `1`,
`m` have Morse index `0`, and suppose that every point of `W^u(q) - {q}` lies in `W^s(m)`. Then for
any Morse charts at `q` and `m` in which `X` is linear and any orientations `oq` and `om`, the two
trajectories from `q` to `m` carry opposite signs `+1` and `-1`. No orientability of `M` is
needed. -/
theorem exists_trajectorySign_eq_one_and_eq_neg_one_of_unstableSet
    {hX : IsAdaptedPseudoGradient f X} {q m : M}
    {φq : MorseChart E f q} {φm : MorseChart E f m}
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hφm : ∀ y ∈ φm.toChart.source,
      φm.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φm.toChart y (X y)) =
        fun i ↦ -(φm.weight i * φm.coord (φm.toChart y) i))
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (om : Orientation ℝ ({i // φm.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f m)))
    (hm0 : manifoldMorseIndex 𝓘(ℝ, E) f m = 0)
    (hqm : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f m + 1)
    (hW : ∀ y ∈ hX.flow.unstableSet q, y ≠ q → y ∈ hX.flow.stableSet m) :
    ∃ y₁ ∈ hX.morseTrajectorySlice q m, ∃ y₂ ∈ hX.morseTrajectorySlice q m,
      hX.trajectorySign φq φm oq om hqm y₁ = 1 ∧ hX.trajectorySign φq φm oq om hqm y₂ = -1 := by
  have hqcrit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 := (φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl
  exact exists_trajectorySign_eq_one_and_eq_neg_one_of_signedTrajectoryCount_eq_zero hφq hφm hMS hf
    (hX.ncard_morseTrajectorySlice_eq_two_of_unstableSet hf hqcrit (by omega) hW)
    (hX.signedTrajectoryCount_eq_zero_of_mem_stableSet (φ := φq) (φq := φm) (op := oq) (oq := om)
      (hpq := hqm) hφq hf (by omega) hW)

/-- **Opposite trajectory signs from a top-index critical point.** On an orientable compact
manifold `M` of dimension `n`, let `p` have index `n`, `q` have index `n - 1`, and suppose that
every point of `W^s(q) - {q}` lies in `W^u(p)`. Then for any Morse charts at `p` and `q` in which
`X` is linear and any orientations `op` and `oq`, the two trajectories from `p` to `q` carry
opposite signs `+1` and `-1`. -/
theorem exists_trajectorySign_eq_one_and_eq_neg_one_of_stableSet [Orientable 𝓘(ℝ, E) M]
    {hX : IsAdaptedPseudoGradient f X} {p q : M}
    {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hW : ∀ y ∈ hX.flow.stableSet q, y ≠ q → y ∈ hX.flow.unstableSet p) :
    ∃ y₁ ∈ hX.morseTrajectorySlice p q, ∃ y₂ ∈ hX.morseTrajectorySlice p q,
      hX.trajectorySign φp φq op oq hpq y₁ = 1 ∧ hX.trajectorySign φp φq op oq hpq y₂ = -1 := by
  have hne : p ≠ q := by rintro rfl; omega
  have hqcrit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 := (φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl
  obtain ⟨y₁, y₂, hyn, hslice⟩ := Set.ncard_eq_two.1
    (hX.ncard_morseTrajectorySlice_eq_two_of_stableSet hqcrit (by omega) hW)
  have hy₁ : y₁ ∈ hX.morseTrajectorySlice p q := hslice ▸ mem_insert _ _
  have hy₂ : y₂ ∈ hX.morseTrajectorySlice p q := hslice ▸ mem_insert_of_mem _ (mem_singleton _)
  have hy₁m := hX.mem_morseTrajectorySlice.1 hy₁
  have hy₂m := hX.mem_morseTrajectorySlice.1 hy₂
  have hnot : y₂ ∉ hX.flow.orbit y₁ := fun hmem ↦ by
    obtain ⟨t, ht⟩ := hX.flow.mem_orbit_iff.1 hmem
    exact hyn (hX.eq_of_flow_eq_of_value_eq hne ⟨hy₁m.1, hy₁m.2.1⟩ (t' := 0)
      (ht.trans (Flow.map_zero_apply _ _).symm) (hy₁m.2.2.trans hy₂m.2.2.symm))
  obtain ⟨oM⟩ := Orientable.nonempty_orientation (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨𝔬, hsign, -⟩ := hX.exists_morseOrientation_trajectorySign_eq hφp hφq op oq hpq
  let pc : criticalPoints 𝓘(ℝ, E) f :=
    ⟨p, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)⟩
  let qc : criticalPoints 𝓘(ℝ, E) f :=
    ⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 hqcrit⟩
  have hqc : manifoldMorseIndex 𝓘(ℝ, E) f qc + 1 = finrank ℝ E := by
    simp only [qc]
    omega
  have hmul := hMS.fundamentalSign_mul_trajectorySign_eq_neg hf 𝔬 oM (q := qc) hqc
    (a := fun _ ↦ pc) (w := ![y₁, y₂])
    (fun i ↦ by
      fin_cases i
      · exact ⟨hy₁m.1, hy₁m.2.1⟩
      · exact ⟨hy₂m.1, hy₂m.2.1⟩)
    hnot (fun _ ↦ hpq)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmul
  rw [← hsign y₂, ← hsign y₁] at hmul
  have hfsign : hX.trajectorySign φp φq op oq hpq y₂ =
      -hX.trajectorySign φp φq op oq hpq y₁ := by
    rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬) (oM := oM) (p := pc) hp with
      hf1 | hf1
    · simpa [hf1] using hmul
    · rw [hf1] at hmul
      linarith
  exact hX.exists_trajectorySign_eq_one_and_eq_neg_one_of_trajectorySign_eq_neg hφp hφq hMS hf
    ⟨hy₁m.1, hy₁m.2.1⟩ ⟨hy₂m.1, hy₂m.2.1⟩ hfsign

/-- **Vanishing of the signed trajectory count from a top-index critical point.** On an orientable
compact manifold `M` of dimension `n`, if `p` has index `n`, `q` has index `n - 1`, and every point
of `W^s(q) - {q}` lies in `W^u(p)`, then the signed count of trajectories from `p` to `q`
vanishes. -/
theorem signedTrajectoryCount_eq_zero_of_stableSet [Orientable 𝓘(ℝ, E) M]
    {hX : IsAdaptedPseudoGradient f X} {p q : M}
    {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hW : ∀ y ∈ hX.flow.stableSet q, y ≠ q → y ∈ hX.flow.unstableSet p) :
    hX.signedTrajectoryCount φp φq op oq hpq = 0 :=
  hX.signedTrajectoryCount_eq_zero_of_exists_trajectorySign
    (hX.ncard_morseTrajectorySlice_eq_two_of_stableSet
      ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl) (by omega) hW)
    (exists_trajectorySign_eq_one_and_eq_neg_one_of_stableSet hφp hφq hMS hf op oq hp hpq hW)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem unique_max_or_unique_min_of_finrank_eq_two
    (hE : finrank ℝ E = 2)
    (hmax : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 2}.Subsingleton)
    (hmin : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 0}.Subsingleton)
    {p q : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    (manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E ∧
      ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = finrank ℝ E →
        y = p) ∨
    (manifoldMorseIndex 𝓘(ℝ, E) f q = 0 ∧
      ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = 0 → y = q) := by
  have hle : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ finrank ℝ E := manifoldMorseIndex_le_finrank
  rcases (by omega : manifoldMorseIndex 𝓘(ℝ, E) f p = 2 ∨
      manifoldMorseIndex 𝓘(ℝ, E) f q = 0) with hp2 | hq0
  · exact Or.inl ⟨hE ▸ hp2, fun y hy hy2 ↦ hmax ⟨hy, hE ▸ hy2⟩ ⟨hp, hp2⟩⟩
  · exact Or.inr ⟨hq0, fun y hy hy0 ↦ hmin ⟨hy, hy0⟩ ⟨hq, hq0⟩⟩

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X)
include h hf

/-- **At a unique maximum of an oriented manifold, the integral boundary vanishes.** Under the
Morse–Smale condition, if `M` is orientable and `p` is the only critical point of index
`n = dim M`, then every coefficient of the integral Morse boundary of `p` vanishes, whatever the
orientations of the unstable manifolds. -/
theorem signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank [Orientable 𝓘(ℝ, E) M]
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f y = finrank ℝ E → y = p)
    (q : criticalPoints 𝓘(ℝ, E) f) : hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
  obtain ⟨oM⟩ := Orientable.nonempty_orientation (I := 𝓘(ℝ, E)) (M := M)
  -- In the cycle relation of the fundamental chain, only the term of `p` survives.
  have hsum := h.finsum_fundamentalSign_mul_signedMorseBoundaryCoeff hf 𝔬 (oM := oM) q
  rw [finsum_eq_single _ p fun p' hp' ↦ ?_] at hsum
  · rcases fundamentalSign_eq_one_or_eq_neg_one (hX := hX) (𝔬 := 𝔬) (oM := oM) hp with
      h1 | h1 <;> simpa [h1] using hsum
  · refine mul_eq_zero_of_left (fundamentalSign_of_morseIndex_ne fun hp'n ↦ hp' ?_) _
    exact Subtype.ext (huniq p' (mem_criticalPoints_iff_mfderiv_eq_zero.1 p'.property) hp'n)

/-- **On an oriented manifold, a unique maximum is an integral cycle.** Under the Morse–Smale
condition, if `M` is orientable and `f` has at most one critical point of index `n = dim M`, then
the integral Morse boundary of that critical point vanishes, with coefficients in any ring and
whatever the orientations of the unstable manifolds. -/
theorem signedMorseBoundary_single_eq_zero_of_unique_index_finrank [Orientable 𝓘(ℝ, E) M]
    {R : Type*} [Ring R] {p : criticalPoints 𝓘(ℝ, E) f}
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (hmax : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = finrank ℝ E}.Subsingleton)
    (a : R) : hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p a) = 0 := by
  ext q
  rw [signedMorseBoundary_single_apply, Finsupp.coe_zero, Pi.zero_apply,
    h.signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank hf 𝔬 hp
      (fun y hy hyn ↦ hmax ⟨hy, hyn⟩ ⟨mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property, hp⟩),
    Int.cast_zero, mul_zero]

/-- **On an orientable surface with one maximum and one minimum, the integral Morse boundary
vanishes.** Under the Morse–Smale condition, on a compact orientable surface, if `f` has at most
one critical point of index `2` and at most one of index `0`, then the integral Morse boundary is
zero, with coefficients in any ring and whatever the orientations of the unstable manifolds. -/
theorem signedMorseBoundary_eq_zero_of_finrank_eq_two [Orientable 𝓘(ℝ, E) M]
    (hE : finrank ℝ E = 2)
    (hmax : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 2}.Subsingleton)
    (hmin : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 0}.Subsingleton)
    (R : Type*) [Ring R] : hX.signedMorseBoundary 𝔬 hf R = 0 := by
  have hcoeff (p q : criticalPoints 𝓘(ℝ, E) f) : hX.signedMorseBoundaryCoeff 𝔬 p q = 0 := by
    by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
    · rcases unique_max_or_unique_min_of_finrank_eq_two hE hmax hmin
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.property)
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 q.property) hind with
        ⟨hp2, huniq⟩ | ⟨-, huniq⟩
      · exact h.signedMorseBoundaryCoeff_eq_zero_of_unique_index_finrank hf 𝔬 hp2 huniq q
      · exact h.signedMorseBoundaryCoeff_eq_zero_of_unique_index_zero hf 𝔬 huniq p
    · exact signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hind
  ext p q
  simp [hcoeff]

/-- **Opposite trajectory signs to a unique index-zero critical point.** Under the Morse–Smale
condition, if `m` is the only critical point of index `0`, then for every critical point `q` of
index `1`, the two trajectories from `q` to `m` carry opposite signs `+1` and `-1`, without any
orientability assumption on `M`. -/
theorem exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_zero {q m : M}
    {φq : MorseChart E f q} {φm : MorseChart E f m}
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (hφm : ∀ y ∈ φm.toChart.source,
      φm.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φm.toChart y (X y)) =
        fun i ↦ -(φm.weight i * φm.coord (φm.toChart y) i))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (om : Orientation ℝ ({i // φm.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f m)))
    (hm0 : manifoldMorseIndex 𝓘(ℝ, E) f m = 0)
    (hqm : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f m + 1)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = 0 → y = m) :
    ∃ y₁ ∈ hX.morseTrajectorySlice q m, ∃ y₂ ∈ hX.morseTrajectorySlice q m,
      hX.trajectorySign φq φm oq om hqm y₁ = 1 ∧ hX.trajectorySign φq φm oq om hqm y₂ = -1 :=
  exists_trajectorySign_eq_one_and_eq_neg_one_of_unstableSet hφq hφm h hf oq om hm0 hqm fun _ ↦
    h.mem_stableSet_of_unique_index_zero hf (by omega) huniq

/-- **The signed trajectory count to a unique index-zero critical point vanishes.** Under the
Morse–Smale condition, if `m` is the only critical point of index `0`, then the signed count of
trajectories from any index-one critical point `q` to `m` vanishes, without any orientability
assumption on `M`. -/
theorem signedTrajectoryCount_eq_zero_of_unique_index_zero {q m : M}
    {φq : MorseChart E f q} {φm : MorseChart E f m}
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (om : Orientation ℝ ({i // φm.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f m)))
    (hm0 : manifoldMorseIndex 𝓘(ℝ, E) f m = 0)
    (hqm : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f m + 1)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → manifoldMorseIndex 𝓘(ℝ, E) f y = 0 → y = m) :
    hX.signedTrajectoryCount φq φm oq om hqm = 0 :=
  hX.signedTrajectoryCount_eq_zero_of_mem_stableSet (φ := φq) (φq := φm) (op := oq) (oq := om)
    (hpq := hqm) hφq hf (by omega) fun _ ↦
    h.mem_stableSet_of_unique_index_zero hf (by omega) huniq

/-- **Opposite trajectory signs from a unique top-index critical point.** On an orientable compact
manifold `M` of dimension `n`, if `p` is the only critical point of index `n`, then for every
critical point `q` of index `n - 1`, the two trajectories from `p` to `q` carry opposite signs
`+1` and `-1`. -/
theorem exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_finrank [Orientable 𝓘(ℝ, E) M]
    {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f y = finrank ℝ E → y = p) :
    ∃ y₁ ∈ hX.morseTrajectorySlice p q, ∃ y₂ ∈ hX.morseTrajectorySlice p q,
      hX.trajectorySign φp φq op oq hpq y₁ = 1 ∧ hX.trajectorySign φp φq op oq hpq y₂ = -1 :=
  exists_trajectorySign_eq_one_and_eq_neg_one_of_stableSet hφp hφq h hf op oq hp hpq fun _ ↦
    h.mem_unstableSet_of_unique_index_finrank hf (by omega) huniq

/-- **The signed trajectory count from a unique top-index critical point vanishes.** On an
orientable compact manifold `M` of dimension `n`, if `p` is the only critical point of index `n`,
then the signed count of trajectories from `p` to any critical point `q` of index `n - 1`
vanishes. -/
theorem signedTrajectoryCount_eq_zero_of_unique_index_finrank [Orientable 𝓘(ℝ, E) M]
    {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (huniq : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f y = finrank ℝ E → y = p) :
    hX.signedTrajectoryCount φp φq op oq hpq = 0 :=
  signedTrajectoryCount_eq_zero_of_stableSet hφp hφq h hf op oq hp hpq fun _ ↦
    h.mem_unstableSet_of_unique_index_finrank hf (by omega) huniq

/-- **Opposite trajectory signs on an orientable surface with at most one maximum and one
minimum.** On an orientable compact surface, if `f` has at most one critical point of index `2` and
at most one of index `0`, then for any critical points `p`, `q` of consecutive index with Morse
charts in which `X` is linear and any orientations `op` and `oq`, the two trajectories from `p` to
`q` carry opposite signs `+1` and `-1`. -/
theorem exists_trajectorySign_eq_one_and_eq_neg_one_of_finrank_eq_two [Orientable 𝓘(ℝ, E) M]
    (hE : finrank ℝ E = 2)
    (hmax : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 2}.Subsingleton)
    (hmin : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 0}.Subsingleton)
    {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    ∃ y₁ ∈ hX.morseTrajectorySlice p q, ∃ y₂ ∈ hX.morseTrajectorySlice p q,
      hX.trajectorySign φp φq op oq hpq y₁ = 1 ∧ hX.trajectorySign φp φq op oq hpq y₂ = -1 := by
  rcases unique_max_or_unique_min_of_finrank_eq_two hE hmax hmin
      ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)
      ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl) hpq with ⟨hp2, huniq⟩ | ⟨hq0, huniq⟩
  · exact h.exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_finrank hf hφp hφq op oq
      hp2 hpq huniq
  · exact h.exists_trajectorySign_eq_one_and_eq_neg_one_of_unique_index_zero hf hφp hφq op oq
      hq0 hpq huniq

/-- **Signed trajectory counts vanish on an orientable surface with at most one maximum and one
minimum.** On an orientable compact surface, if `f` has at most one critical point of index `2` and
at most one of index `0`, then for any critical points `p`, `q` of consecutive index with Morse
charts in which `X` is linear and any orientations `op` and `oq`, the signed trajectory count from
`p` to `q` vanishes. -/
theorem signedTrajectoryCount_eq_zero_of_finrank_eq_two [Orientable 𝓘(ℝ, E) M]
    (hE : finrank ℝ E = 2)
    (hmax : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 2}.Subsingleton)
    (hmin : {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x = 0}.Subsingleton)
    {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
    (hφp : ∀ y ∈ φp.toChart.source,
      φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
        fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hφq : ∀ y ∈ φq.toChart.source,
      φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
        fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) :
    hX.signedTrajectoryCount φp φq op oq hpq = 0 := by
  obtain ⟨𝔬, -, hcoeff⟩ := hX.exists_morseOrientation_trajectorySign_eq hφp hφq op oq hpq
  have hb := congrArg (fun L ↦ L (Finsupp.single
      ⟨p, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φp.mfderiv_eq_zero_iff φp.mem_source).2 rfl)⟩
      (1 : ℤ))
      ⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 ((φq.mfderiv_eq_zero_iff φq.mem_source).2 rfl)⟩)
    (h.signedMorseBoundary_eq_zero_of_finrank_eq_two hf 𝔬 hE hmax hmin ℤ)
  rw [signedMorseBoundary_single_apply, one_mul, Int.cast_id, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply] at hb
  exact hcoeff.trans hb

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
