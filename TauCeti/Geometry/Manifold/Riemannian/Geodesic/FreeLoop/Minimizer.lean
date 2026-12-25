/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.MappingSpace
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Interior
public import TauCeti.Topology.MappingSpace.FreeLoop.Length
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Lipschitz.Limit
import TauCeti.Topology.Homotopy.Homotopic.With
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Length

/-!
# Existence of a shortest loop in a free homotopy class

Let `M` be a compact finite-dimensional manifold without boundary, equipped with a continuous
Riemannian metric and the induced Riemannian distance (`[MetricSpace M]`,
`[RiemannianBundle ...]`, `[IsContinuousRiemannianBundle ...]` and `[IsRiemannianManifold IM M]`).
A free loop is a continuous map `γ : Circle → M`; its length is the total variation of its
unit-interval representative, `TauCeti.freeLoopLength γ = eVariationOn (γ ∘ unitToCircle) univ`.

We prove the direct-method existence theorem: every path component of the free loop space contains
a loop of minimal length. The argument is:

* every loop is homotopic to a smooth loop
  (`ContinuousMap.exists_contMDiff_homotopic_of_isCompact_closure_range`), so the path component
  contains a loop of finite length and the infimum `L` of the lengths is finite;
* a minimizing sequence is replaced, inside its free homotopy class, by Lipschitz loops with
  bounded Lipschitz constant
  (`TauCeti.exists_lipschitzOnWith_joined_closedUnitPath_of_eVariationOn_lt_top`), with constants
  tending to `L`;
* Arzelà–Ascoli (`TauCeti.isCompact_setOfPred_lipschitzWith`), via `IsCompact.tendsto_subseq`,
  extracts a convergent subsequence in `C(unitInterval, M)` along which the Lipschitz constants
  still tend to `L`;
* the limit stays in the free homotopy class because the free loop space is locally
  path-connected (`ContinuousMap.locallyPathConnectedSpace_of_isManifold`), so
  `pathComponent γ₀` is closed (`IsClosed.pathComponent`);
* the Lipschitz constants pass to the limit, so the limit is `L`-Lipschitz and has length at most
  `L`; since `L` is a lower bound for the lengths in the path component, the limit has minimal
  length.

The resulting minimizer `γ` has finite length `L`, is `L`-Lipschitz after reading it on the unit
interval, and its total variation on each subinterval `[s, t]` is exactly `L * (t - s)`.

## Main results

* `TauCeti.Manifold.exists_length_minimizer_mem_pathComponent`: on a compact finite-dimensional
  manifold without boundary with a continuous Riemannian metric and the Riemannian distance,
  existence of a length minimizer in `pathComponent γ₀`, with finite length `L`, `L`-Lipschitz
  regularity, and subinterval variation equal to `L * (t - s)`.
* `TauCeti.Manifold.exists_mem_pathComponent_freeLoopLength_lt_top`: on a finite-dimensional
  manifold without boundary with a continuous Riemannian metric and the Riemannian distance, every
  free loop is homotopic to a loop of finite length.

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, proof of Theorem 7.9 (existence of a
  shortest loop in a free homotopy class by the direct method).
-/

public section

open Set Metric Function Filter
open Bundle Manifold
open scoped ENNReal NNReal Topology ContDiff Manifold

namespace TauCeti.Manifold

/-! ### Finite-length representatives -/

section MinimalLengths

variable {M : Type*} [MetricSpace M]

/-- The set of lengths of loops in the path component of `γ₀`. -/
private noncomputable def loopLengths (γ₀ : C(Circle, M)) : Set ℝ≥0∞ :=
  freeLoopLength '' pathComponent γ₀

/-- Given a sequence of closed paths of finite lengths `v n` in a free homotopy class, there is a
sequence of closed paths in the same class that are `(v n).toNNReal`-Lipschitz and joined to the
originals in the free loop space. -/
private lemma exists_lipschitzOnWith_symm_mem_pathComponent_sequence
    {γ₀ : C(Circle, M)} {v : ℕ → ℝ≥0∞}
    (p : ℕ → C(unitInterval, M)) (hp : ∀ n, p n 0 = p n 1)
    (hv_ne_top : ∀ n, v n ≠ ⊤)
    (hplen : ∀ n, eVariationOn (p n) univ = v n)
    (hpmem : ∀ n, circleMapHomeomorphClosedUnitPath.symm ⟨p n, hp n⟩ ∈ pathComponent γ₀) :
    ∃ (q : ℕ → C(unitInterval, M)) (hq_closed : ∀ n, q n 0 = q n 1),
      (∀ n, LipschitzOnWith (v n).toNNReal (q n) univ) ∧
      (∀ n, circleMapHomeomorphClosedUnitPath.symm ⟨q n, hq_closed n⟩ ∈ pathComponent γ₀) := by
  have hq_exists : ∀ n : ℕ, ∃ q : C(unitInterval, M), ∃ hq : q 0 = q 1,
      LipschitzOnWith (v n).toNNReal q univ ∧
      Joined (circleMapHomeomorphClosedUnitPath.symm ⟨q, hq⟩)
        (circleMapHomeomorphClosedUnitPath.symm ⟨p n, hp n⟩) := by
    intro n
    obtain ⟨q, hq, -, hlip, hj⟩ :=
      exists_lipschitzOnWith_joined_closedUnitPath_of_eVariationOn_lt_top (p := p n) (hp n)
        (by rw [hplen n]; exact lt_top_iff_ne_top.mpr (hv_ne_top n))
    refine ⟨q, hq, ?_, hj⟩
    simpa only [hplen n] using hlip
  choose q hq_closed hq_lip hq_joined using hq_exists
  have hq_mem : ∀ n, circleMapHomeomorphClosedUnitPath.symm ⟨q n, hq_closed n⟩ ∈
      pathComponent γ₀ := by
    intro n
    rw [mem_pathComponent_iff]
    exact (mem_pathComponent_iff.mp (hpmem n)).trans (hq_joined n).symm
  exact ⟨q, hq_closed, hq_lip, hq_mem⟩

end MinimalLengths

section FiniteLengthRepresentative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x)]
  [IsRiemannianManifold IM M] [BoundarylessManifold IM M]

include E H IM

/-- On a finite-dimensional manifold without boundary with a continuous Riemannian metric and the
Riemannian distance, the path component of every free loop contains a loop of finite length. -/
lemma exists_mem_pathComponent_freeLoopLength_lt_top
    (γ₀ : C(Circle, M)) :
    ∃ γ ∈ pathComponent γ₀, freeLoopLength γ < ⊤ := by
  obtain ⟨γ, hγ, hhom⟩ :=
    γ₀.exists_contMDiff_homotopic_of_isCompact_closure_range (I := 𝓡 1) (J := IM) ⊤
      (isCompact_range γ₀.continuous).closure
  refine ⟨γ, mem_pathComponent_iff.mpr (ContinuousMap.homotopic_iff_joined.mp hhom), ?_⟩
  exact freeLoopLength_lt_top_of_contMDiff (hγ.of_le (by simp))

end FiniteLengthRepresentative

/-! ### The minimizer theorem -/

section Minimizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x)]
  [IsRiemannianManifold IM M]

section Compact

variable [CompactSpace M]

include E H IM in
omit [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x)]
  [IsRiemannianManifold IM M] in
/-- A sequence of `l n`-Lipschitz closed paths in the free homotopy class of `γ₀`, with `l n`
tending to `L`, yields a closed path in that free homotopy class whose unit-interval representative
is `L`-Lipschitz and has total variation at most `L`. -/
private lemma exists_limit_loop
    (γ₀ : C(Circle, M))
    {L : ℝ≥0} {l : ℕ → ℝ≥0} {q : ℕ → C(unitInterval, M)}
    (hq_closed : ∀ n, q n 0 = q n 1)
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hq_lip : ∀ n, LipschitzOnWith (l n) (q n) univ)
    (hq_mem : ∀ n, circleMapHomeomorphClosedUnitPath.symm ⟨q n, hq_closed n⟩ ∈ pathComponent γ₀) :
    ∃ (qlim : C(unitInterval, M)) (hcl : qlim 0 = qlim 1),
      circleMapHomeomorphClosedUnitPath.symm ⟨qlim, hcl⟩ ∈ pathComponent γ₀ ∧
      eVariationOn qlim univ ≤ (L : ℝ≥0∞) ∧
      LipschitzOnWith L qlim univ := by
  -- The model copy of `M` with vector-space charts is boundaryless, and `C(Circle, M)` is
  -- homeomorphic to the mapping space into that copy.
  have : LocallyPathConnectedSpace C(Circle, M) := by
    let := TauCeti.BoundarylessModel.interiorChartedSpace IM (M := M)
    have : LocallyPathConnectedSpace C(Circle, TauCeti.BoundarylessModel IM M) :=
      ContinuousMap.locallyPathConnectedSpace_of_isManifold (K := Circle)
        (M := TauCeti.BoundarylessModel IM M) (I := 𝓘(ℝ, E))
    exact (Homeomorph.arrowCongr (Homeomorph.refl Circle)
      (TauCeti.BoundarylessModel.homeomorph IM M)).symm.locallyPathConnectedSpace
  obtain ⟨B, hB⟩ := hl_tendsto.bddAbove_range
  obtain ⟨qlim, -, φ, hφ, hconv⟩ :=
    (TauCeti.isCompact_setOfPred_lipschitzWith (X := unitInterval) (Y := M) B).tendsto_subseq
      (x := q) fun n => (lipschitzOnWith_univ.mp (hq_lip n)).weaken (hB ⟨n, rfl⟩)
  have hlφ : Tendsto (fun k => l (φ k)) atTop (𝓝 L) := hl_tendsto.comp hφ.tendsto_atTop
  have hcl : qlim 0 = qlim 1 :=
    (isClosed_eq (continuous_eval_const (0 : unitInterval))
      (continuous_eval_const (1 : unitInterval))).mem_of_tendsto
      hconv (Eventually.of_forall fun k => hq_closed (φ k))
  have hmem : circleMapHomeomorphClosedUnitPath.symm ⟨qlim, hcl⟩ ∈ pathComponent γ₀ := by
    have hconv' : Tendsto (fun k => (⟨q (φ k), hq_closed (φ k)⟩ : ClosedUnitPath M)) atTop
        (𝓝 ⟨qlim, hcl⟩) := tendsto_subtype_rng.2 hconv
    exact (IsClosed.pathComponent γ₀).mem_of_tendsto
      (circleMapHomeomorphClosedUnitPath.symm.continuous.tendsto ⟨qlim, hcl⟩ |>.comp hconv')
      (Eventually.of_forall fun k => hq_mem (φ k))
  have hlip : LipschitzWith L qlim :=
    lipschitzWith_of_tendsto (F := atTop) (l := fun k => l (φ k))
      (q := fun k => q (φ k)) (qlim := qlim)
      (fun x => ((continuous_eval_const x).tendsto qlim).comp hconv) hlφ
      (Eventually.of_forall fun k => lipschitzOnWith_univ.mp (hq_lip (φ k)))
  refine ⟨qlim, hcl, hmem, ?_, lipschitzOnWith_univ.mpr hlip⟩
  exact LipschitzOnWith.eVariationOn_unitInterval_le (f := qlim) hlip.lipschitzOnWith

omit [CompactSpace M] [BoundarylessManifold IM M] in
/-- From a free loop `γ₀`, extract a sequence of lengths `l n` tending to the infimum `L : ℝ≥0` of
the lengths in the path component of `γ₀`, together with `l n`-Lipschitz closed paths `q n` in that
path component. Moreover, every length in the path component is at least `L`. -/
private lemma exists_lipschitz_sequence
    [BoundarylessManifold IM M]
    (γ₀ : C(Circle, M)) :
    ∃ (L : ℝ≥0) (l : ℕ → ℝ≥0) (q : ℕ → C(unitInterval, M))
      (hq_closed : ∀ n, q n 0 = q n 1),
      Tendsto l atTop (𝓝 L) ∧
      (∀ n, LipschitzOnWith (l n) (q n) univ) ∧
      (∀ n, circleMapHomeomorphClosedUnitPath.symm ⟨q n, hq_closed n⟩ ∈ pathComponent γ₀) ∧
      (∀ δ ∈ pathComponent γ₀, (L : ℝ≥0∞) ≤ freeLoopLength δ) := by
  obtain ⟨γfin, hγfin_mem, hγfin_fin⟩ :=
    exists_mem_pathComponent_freeLoopLength_lt_top (IM := IM) γ₀
  have hne : (loopLengths γ₀).Nonempty :=
    ⟨freeLoopLength γfin, ⟨γfin, hγfin_mem, rfl⟩⟩
  have hbdd : BddBelow (loopLengths γ₀) := ⟨0, by
    rintro _ ⟨δ, -, rfl⟩
    exact zero_le⟩
  obtain ⟨u, -, hu_tendsto, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
  let Ltop : ℝ≥0∞ := sInf (loopLengths γ₀)
  have hLtop_lt_top : Ltop < ⊤ :=
    lt_of_le_of_lt (csInf_le hbdd ⟨γfin, hγfin_mem, rfl⟩) hγfin_fin
  let L : ℝ≥0 := Ltop.toNNReal
  have hL_coe : (L : ℝ≥0∞) = Ltop := ENNReal.coe_toNNReal (ne_of_lt hLtop_lt_top)
  have hev : ∀ᶠ n in atTop, u n < ⊤ :=
    hu_tendsto.eventually (isOpen_Iio.mem_nhds hLtop_lt_top)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let v : ℕ → ℝ≥0∞ := fun n => u (n + N)
  have hv_ne_top : ∀ n, v n ≠ ⊤ := fun n => ne_of_lt (hN (n + N) (Nat.le_add_left N n))
  have hv_tendsto : Tendsto v atTop (𝓝 Ltop) :=
    hu_tendsto.comp (tendsto_add_atTop_nat N)
  have hl_tendsto : Tendsto (fun n => (v n).toNNReal) atTop (𝓝 L) := by
    -- `tendsto_toNNReal_iff'` is stated for the composition `ENNReal.toNNReal ∘ v`.
    rw [show (fun n => (v n).toNNReal) = ENNReal.toNNReal ∘ v by rfl,
      ENNReal.tendsto_toNNReal_iff' (a := L) hv_ne_top]
    simpa only [hL_coe] using hv_tendsto
  have hrep : ∀ n, ∃ (p : C(unitInterval, M)) (hp : p 0 = p 1),
      eVariationOn p univ = v n ∧
        circleMapHomeomorphClosedUnitPath.symm ⟨p, hp⟩ ∈ pathComponent γ₀ := by
    intro n
    obtain ⟨δ, hδmem, hδlen⟩ := hu_mem (n + N)
    have hp : (δ.comp TauCeti.unitToCircle) 0 = (δ.comp TauCeti.unitToCircle) 1 := by
      simp
    refine ⟨δ.comp TauCeti.unitToCircle, hp, ?_, ?_⟩
    · rw [freeLoopLength_def] at hδlen
      simpa [v] using hδlen
    · have hcoord : (⟨δ.comp TauCeti.unitToCircle, hp⟩ : ClosedUnitPath M) =
          circleMapHomeomorphClosedUnitPath δ := by
        apply Subtype.ext
        exact (coe_circleMapHomeomorphClosedUnitPath δ).symm
      rw [hcoord, Homeomorph.symm_apply_apply]
      exact hδmem
  choose p hp hplen hpmem using hrep
  obtain ⟨q, hq_closed, hq_lip, hq_mem⟩ :=
    exists_lipschitzOnWith_symm_mem_pathComponent_sequence p hp hv_ne_top hplen hpmem
  refine ⟨L, fun n => (v n).toNNReal, q, hq_closed, hl_tendsto, hq_lip, hq_mem, ?_⟩
  intro δ hδmem
  have hmem : freeLoopLength δ ∈ loopLengths γ₀ := ⟨δ, hδmem, rfl⟩
  exact hL_coe ▸ csInf_le hbdd hmem

include E H IM in
omit [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x)]
  [IsRiemannianManifold IM M] in
/-- Given a sequence of `l n`-Lipschitz closed paths with constants `l n` tending to `L`, and such
that `L` is a lower bound for every length in the path component, Arzelà–Ascoli produces a limit
loop of minimal length `L` which is `L`-Lipschitz. -/
private lemma exists_minimizer_of_lipschitz_sequence
    (γ₀ : C(Circle, M))
    {L : ℝ≥0} {l : ℕ → ℝ≥0} {q : ℕ → C(unitInterval, M)}
    (hq_closed : ∀ n, q n 0 = q n 1)
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hq_lip : ∀ n, LipschitzOnWith (l n) (q n) univ)
    (hq_mem : ∀ n, circleMapHomeomorphClosedUnitPath.symm ⟨q n, hq_closed n⟩ ∈ pathComponent γ₀)
    (hL_le_of_mem : ∀ δ ∈ pathComponent γ₀, (L : ℝ≥0∞) ≤ freeLoopLength δ) :
    ∃ γ ∈ pathComponent γ₀,
      freeLoopLength γ = (L : ℝ≥0∞) ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ) ∧
      LipschitzOnWith L (γ.comp TauCeti.unitToCircle) univ := by
  obtain ⟨qlim, hcl, hmem, hlen_le, hlip⟩ :=
    exists_limit_loop (IM := IM) γ₀ hq_closed hl_tendsto hq_lip hq_mem
  let γ : C(Circle, M) := circleMapHomeomorphClosedUnitPath.symm ⟨qlim, hcl⟩
  have hγcomp : γ.comp TauCeti.unitToCircle = qlim := by
    ext t
    exact circleMapHomeomorphClosedUnitPath_symm_unitToCircle ⟨qlim, hcl⟩ t
  have hγ_len_le : freeLoopLength γ ≤ (L : ℝ≥0∞) :=
    (freeLoopLength_circleMapHomeomorphClosedUnitPath_symm qlim hcl).trans_le hlen_le
  have hγ_len_eq : freeLoopLength γ = (L : ℝ≥0∞) :=
    le_antisymm hγ_len_le (hL_le_of_mem γ hmem)
  have hmin : ∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ := by
    intro δ hδ
    rw [hγ_len_eq]
    exact hL_le_of_mem δ hδ
  have hγ_lip : LipschitzOnWith L (γ.comp TauCeti.unitToCircle) univ := by
    rw [hγcomp]
    exact hlip
  exact ⟨γ, hmem, hγ_len_eq, hmin, hγ_lip⟩

include E H IM in
/-- **Existence of a shortest loop in a free homotopy class.** Let `M` be a compact
finite-dimensional manifold without boundary, equipped with a continuous Riemannian metric and the
induced Riemannian distance, and `γ₀ : Circle → M` a free loop. Then the path component of `γ₀` in
the free loop space contains a loop `γ` of minimal length. Moreover, the minimal length is
represented as a nonnegative real number `L : ℝ≥0`, the unit-interval representative of `γ` is
`L`-Lipschitz, and its total variation on every subinterval `[s, t]` is exactly `L * (t - s)`. -/
theorem exists_length_minimizer_mem_pathComponent
    (γ₀ : C(Circle, M)) :
    ∃ γ ∈ pathComponent γ₀, ∃ L : ℝ≥0,
      freeLoopLength γ = (L : ℝ≥0∞) ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ) ∧
      LipschitzOnWith L (γ.comp TauCeti.unitToCircle) univ ∧
      (∀ s t : unitInterval, s ≤ t →
        eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
          (L : ℝ≥0∞) * ENNReal.ofReal ((t : ℝ) - (s : ℝ))) := by
  classical
  obtain ⟨L, l, q, hq_closed, hl_tendsto, hq_lip, hq_mem, hL_le⟩ :=
    exists_lipschitz_sequence (IM := IM) γ₀
  obtain ⟨γ, hγ_mem, hγ_len_eq, hmin, hγ_lip⟩ :=
    exists_minimizer_of_lipschitz_sequence (IM := IM) γ₀ hq_closed hl_tendsto
      hq_lip hq_mem hL_le
  have htotal : eVariationOn (γ.comp TauCeti.unitToCircle) univ = (L : ℝ≥0∞) := by
    simpa [freeLoopLength_def] using hγ_len_eq
  refine ⟨γ, hγ_mem, L, hγ_len_eq, hmin, hγ_lip, ?_⟩
  intro s t hst
  exact hγ_lip.eVariationOn_Icc_unitInterval_eq htotal s t hst

end Compact

end Minimizer

end TauCeti.Manifold
