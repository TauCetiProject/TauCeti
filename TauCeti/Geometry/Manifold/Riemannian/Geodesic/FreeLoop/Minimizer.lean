/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.SampledSmoothApproximation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
public import TauCeti.Topology.MappingSpace.FreeLoop.Length
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.Lipschitz.Limit
import TauCeti.Topology.Homotopy.Homotopic.With
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Length
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Existence of a shortest loop in a free homotopy class

Let `M` be a compact Riemannian manifold (with the Riemannian distance, `[MetricSpace M]` and
`[IsRiemannianManifold I M]`). A free loop is a continuous map `γ : Circle → M`; its length is the
total variation of its unit-interval representative,
`TauCeti.freeLoopLength γ = eVariationOn (γ ∘ unitToCircle) univ`.

We prove the direct-method existence theorem: every path component of the free loop space contains
a loop of minimal length. The argument is:

* every loop is homotopic to a smooth loop (`TauCeti.Manifold.exists_smooth_loop_joined`), so the
  path component contains a loop of finite length and the infimum of the lengths is finite;
* a minimizing sequence is replaced, inside its free homotopy class, by Lipschitz loops with
  bounded Lipschitz constant
  (`TauCeti.exists_lipschitzOnWith_joined_mkLoop_of_eVariationOn_lt_top`);
* Arzelà–Ascoli (`TauCeti.exists_tendsto_subseq_of_lipschitzWith_of_tendsto`) extracts a convergent
  subsequence in `C(I, M)`;
* the limit stays in the free homotopy class because uniformly close loops are homotopic through
  short geodesics (`TauCeti.Manifold.exists_pos_forall_homotopic_of_edist_lt`);
* lower semicontinuity of total variation
  (`TauCeti.eVariationOn_le_liminf_of_eventually_le`) shows that the limit has minimal length.

The resulting minimizer `γ` has finite length `L`, is `L`-Lipschitz after reading it on the unit
interval, and its total variation on each subinterval `[s, t]` is exactly `L * (t - s)`.

## Main results

* `TauCeti.Manifold.exists_length_minimizer_mem_pathComponent`: existence of a length minimizer in
  `pathComponent γ₀`, with finite length `L`, `L`-Lipschitz regularity, and subinterval variation
  equal to `L * (t - s)`.
* `TauCeti.Manifold.exists_mem_pathComponent_freeLoopLength_lt_top`: every free loop is homotopic
  to a loop of finite length.

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, proof of Theorem 7.9 (existence of a
  shortest loop in a free homotopy class by the direct method).
-/

public section

open Set Metric Function Filter
open Bundle Manifold
open scoped ENNReal NNReal unitInterval Topology ContDiff Manifold

namespace TauCeti.Manifold

/-! ### Finite-length representatives -/

section MinimalLengths

variable {M : Type*} [MetricSpace M]

/-- The set of finite lengths of loops in the path component of `γ₀`. -/
private noncomputable def finiteLoopLengths (γ₀ : C(Circle, M)) : Set ℝ :=
  {x | 0 ≤ x ∧ ∃ p : C(I, M), ∃ hp : p 0 = p 1,
    mkLoop p hp ∈ pathComponent γ₀ ∧ eVariationOn p univ = ENNReal.ofReal x}

/-- The total variation of a loop in the path component, if finite, belongs to
`finiteLoopLengths`. -/
private lemma toReal_mem_finiteLoopLengths {γ₀ δ : C(Circle, M)}
    (hδ : δ ∈ pathComponent γ₀) (hδfin : freeLoopLength δ ≠ ⊤) :
    (freeLoopLength δ).toReal ∈ finiteLoopLengths γ₀ := by
  have hclosed : (δ.comp TauCeti.unitToCircle) 0 = (δ.comp TauCeti.unitToCircle) 1 := by
    simp
  refine ⟨ENNReal.toReal_nonneg, δ.comp TauCeti.unitToCircle, hclosed, ?_, ?_⟩
  · rw [mkLoop_self_comp_unitToCircle]
    exact hδ
  · have hδfin' : eVariationOn (δ.comp TauCeti.unitToCircle) univ ≠ ⊤ := by
      simpa only [freeLoopLength_def] using hδfin
    rw [freeLoopLength_def]
    exact (ENNReal.ofReal_toReal hδfin').symm

/-- If `L` is a lower bound for the finite lengths in the class of `γ₀`, then any loop in the
class whose length is at most `L` has length exactly `L`. -/
private lemma freeLoopLength_eq_of_lower_bound {γ₀ γ : C(Circle, M)} {L : ℝ≥0}
    (hL : ∀ η ∈ pathComponent γ₀, freeLoopLength η ≠ ⊤ → L ≤ (freeLoopLength η).toNNReal)
    (hγ_mem : γ ∈ pathComponent γ₀) (hγ_len_le : freeLoopLength γ ≤ (L : ℝ≥0∞)) :
    freeLoopLength γ = (L : ℝ≥0∞) := by
  have hγ_fin : freeLoopLength γ < ⊤ := lt_of_le_of_lt hγ_len_le (by simp)
  have hL_le : L ≤ (freeLoopLength γ).toNNReal := hL γ hγ_mem (ne_of_lt hγ_fin)
  have h : (L : ℝ≥0∞) ≤ freeLoopLength γ := by
    calc (L : ℝ≥0∞) ≤ ((freeLoopLength γ).toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hL_le
      _ = freeLoopLength γ := ENNReal.coe_toNNReal (ne_of_lt hγ_fin)
  exact le_antisymm hγ_len_le h

/-- A loop of length `L` in the class is minimal among all loops in the class, provided `L` is a
lower bound for all finite lengths in the class. -/
private lemma freeLoopLength_le_of_mem {γ₀ γ δ : C(Circle, M)} {L : ℝ≥0}
    (hL : ∀ η ∈ pathComponent γ₀, freeLoopLength η ≠ ⊤ → L ≤ (freeLoopLength η).toNNReal)
    (hγ_len : freeLoopLength γ = (L : ℝ≥0∞)) (hδ : δ ∈ pathComponent γ₀) :
    freeLoopLength γ ≤ freeLoopLength δ := by
  by_cases hδtop : freeLoopLength δ = ⊤
  · rw [hδtop]
    exact le_top
  · have hL_le : L ≤ (freeLoopLength δ).toNNReal := hL δ hδ hδtop
    rw [hγ_len]
    calc (L : ℝ≥0∞) ≤ ((freeLoopLength δ).toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hL_le
      _ = freeLoopLength δ := ENNReal.coe_toNNReal hδtop

/-- Choose a sequence of finite lengths approaching `L` from above and closed paths in the class
with those lengths. -/
private lemma exists_length_sequence_of_approx {γ₀ : C(Circle, M)} {L : ℝ≥0}
    (hL_le : ∀ x ∈ finiteLoopLengths γ₀, (L : ℝ) ≤ x)
    (happrox : ∀ n : ℕ, ∃ x ∈ finiteLoopLengths γ₀,
      x < (L : ℝ) + 1 / ((n : ℝ) + 1)) :
    ∃ (l : ℕ → ℝ≥0) (p : ℕ → C(I, M)) (hp : ∀ n, p n 0 = p n 1),
      Tendsto l atTop (𝓝 L) ∧
      (∀ n, eVariationOn (p n) univ = (l n : ℝ≥0∞)) ∧
      (∀ n, mkLoop (p n) (hp n) ∈ pathComponent γ₀) := by
  choose x hxmem hxlt using happrox
  choose p hp hpmem hplen using fun n => (hxmem n).2
  have hlge : ∀ n, (L : ℝ) ≤ x n := fun n => hL_le (x n) (hxmem n)
  have hl_nonneg : ∀ n, 0 ≤ x n := fun n => (hxmem n).1
  have hl_tendsto : Tendsto x atTop (𝓝 (L : ℝ)) := by
    have hupper : Tendsto (fun n : ℕ => (L : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (L : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (L : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlge
      (fun n => (hxlt n).le)
  let lnn : ℕ → ℝ≥0 := fun n => (x n).toNNReal
  have hl_tendsto_nn : Tendsto lnn atTop (𝓝 L) := by
    have h := tendsto_real_toNNReal hl_tendsto
    simpa [lnn, Real.toNNReal_coe] using h
  have hplen_nn : ∀ n, eVariationOn (p n) univ = (lnn n : ℝ≥0∞) := by
    intro n
    rw [hplen n, ENNReal.ofReal_eq_coe_nnreal (hl_nonneg n)]
    congr 1
    apply Subtype.ext
    simp [lnn, hl_nonneg n]
  exact ⟨lnn, p, hp, hl_tendsto_nn, hplen_nn, hpmem⟩

/-- Given a sequence of closed paths of lengths `l n` in a free homotopy class, there is a
sequence of closed paths in the same class that are `l n`-Lipschitz, joined to the originals in
the free loop space, and of total variation at most `l n`. -/
private lemma exists_lipschitzOnWith_mkLoop_mem_pathComponent_sequence
    {γ₀ : C(Circle, M)} {l : ℕ → ℝ≥0}
    (p : ℕ → C(I, M)) (hp : ∀ n, p n 0 = p n 1)
    (hplen : ∀ n, eVariationOn (p n) univ = (l n : ℝ≥0∞))
    (hpmem : ∀ n, mkLoop (p n) (hp n) ∈ pathComponent γ₀) :
    ∃ (q : ℕ → C(I, M)) (hq_closed : ∀ n, q n 0 = q n 1),
      (∀ n, eVariationOn (q n) univ ≤ (l n : ℝ≥0∞)) ∧
      (∀ n, LipschitzOnWith (l n) (q n) univ) ∧
      (∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) := by
  have hpfin : ∀ n, eVariationOn (p n) univ < ⊤ := by
    intro n
    rw [hplen n]
    exact ENNReal.coe_lt_top
  have hq_exists : ∀ n : ℕ, ∃ q : C(I, M), ∃ hq : q 0 = q 1,
      eVariationOn q univ ≤ (l n : ℝ≥0∞) ∧
      LipschitzOnWith (l n) q univ ∧
      Joined (mkLoop q hq) (mkLoop (p n) (hp n)) := by
    intro n
    obtain ⟨q, hq, hlen, hlip, hj⟩ :=
      exists_lipschitzOnWith_joined_mkLoop_of_eVariationOn_lt_top (p := p n) (hp n) (hpfin n)
    refine ⟨q, hq, ?_, ?_, hj⟩
    · simpa [hplen n] using hlen
    · have hto : (eVariationOn (p n) univ).toNNReal = l n := by
        rw [hplen n, ENNReal.toNNReal_coe]
      simpa [hto] using hlip
  choose q hq_closed hq_len hq_lip hq_joined using hq_exists
  have hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀ := by
    intro n
    rw [mem_pathComponent_iff]
    exact (mem_pathComponent_iff.mp (hpmem n)).trans (hq_joined n).symm
  exact ⟨q, hq_closed, hq_len, hq_lip, hq_mem⟩

end MinimalLengths

/-! ### The minimizer theorem -/

section Minimizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
  [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
  [IsRiemannianManifold IM M]

include E H IM

/-- The path component of every free loop contains a loop of finite length. -/
lemma exists_mem_pathComponent_freeLoopLength_lt_top
    (γ₀ : C(Circle, M)) :
    ∃ γ ∈ pathComponent γ₀, freeLoopLength γ < ⊤ := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IM) (n := ∞)
  obtain ⟨γ, hγ, hj⟩ := exists_smooth_loop_joined («I» := IM) (M := M) γ₀
  exact ⟨γ, mem_pathComponent_iff.mpr hj,
    freeLoopLength_lt_top_of_contMDiff (hγ.of_le (by simp))⟩

/-- The path component of `γ₀` contains a loop of finite length, so there is a finite length in
`finiteLoopLengths γ₀`. -/
private lemma finiteLoopLengths_nonempty
    (γ₀ : C(Circle, M)) : (finiteLoopLengths γ₀).Nonempty := by
  obtain ⟨γ, hγ_mem, hγ_fin⟩ := exists_mem_pathComponent_freeLoopLength_lt_top (IM := IM) γ₀
  exact ⟨_, toReal_mem_finiteLoopLengths hγ_mem (ne_of_lt hγ_fin)⟩

/-- The infimum `L` of the finite loop lengths in the path component is a lower bound for those
lengths, and finite lengths approach `L` from above. -/
private lemma exists_sInf_finiteLoopLengths
    (γ₀ : C(Circle, M)) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ x ∈ finiteLoopLengths γ₀, L ≤ x) ∧
      (∀ n : ℕ, ∃ x ∈ finiteLoopLengths γ₀, x < L + 1 / ((n : ℝ) + 1)) := by
  have hne : (finiteLoopLengths γ₀).Nonempty := finiteLoopLengths_nonempty (IM := IM) γ₀
  have hbdd : BddBelow (finiteLoopLengths γ₀) := ⟨0, fun x hx => hx.1⟩
  refine ⟨sInf (finiteLoopLengths γ₀), le_csInf hne (fun x hx => hx.1), ?_, ?_⟩
  · intro x hx
    exact csInf_le hbdd hx
  · intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : sInf (finiteLoopLengths γ₀) < sInf (finiteLoopLengths γ₀) + 1 / ((n : ℝ) + 1) := by
      linarith
    exact exists_lt_of_csInf_lt hne hlt

/-- A uniform limit of loops in a free homotopy class lies in that class. -/
private lemma mem_pathComponent_of_tendsto_uniformly
    {γ₀ : C(Circle, M)} {q : ℕ → C(I, M)} {qlim : C(I, M)} {φ : ℕ → ℕ}
    (hconv : Tendsto (q ∘ φ) atTop (𝓝 qlim))
    (hq_closed : ∀ n, q n 0 = q n 1) (hcl : qlim 0 = qlim 1)
    (hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) :
    mkLoop qlim hcl ∈ pathComponent γ₀ := by
  obtain ⟨r, hrpos, -, hhom⟩ :=
    TauCeti.Manifold.exists_pos_forall_homotopic_of_edist_lt («I» := IM) (M := M)
  have hconv_at : ∀ᶠ k in atTop, dist (q (φ k)) qlim < r := by
    rw [Metric.tendsto_atTop] at hconv
    exact eventually_atTop.mpr (hconv r hrpos)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hconv_at
  have hclose : ∀ z : Circle,
      edist (mkLoop (q (φ K)) (hq_closed (φ K)) z) (mkLoop qlim hcl z) <
        ENNReal.ofReal r := by
    intro z
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [mkLoop_unitToCircle, mkLoop_unitToCircle, edist_lt_ofReal]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (hK K le_rfl)
  have hhom' : (mkLoop (q (φ K)) (hq_closed (φ K))).Homotopic
      (mkLoop qlim hcl) :=
    hhom hclose
  have hj : Joined (mkLoop (q (φ K)) (hq_closed (φ K)))
      (mkLoop qlim hcl) :=
    ContinuousMap.homotopic_iff_joined.mp hhom'
  rw [mem_pathComponent_iff]
  exact (mem_pathComponent_iff.mp (hq_mem (φ K))).trans hj

/-- A sequence of `l n`-Lipschitz closed paths, with `l n` tending to `L`, has a
uniformly convergent subsequence whose limit is closed, stays in the free homotopy class, is
`L`-Lipschitz, and has length at most `L`. -/
private lemma exists_limit_loop
    (γ₀ : C(Circle, M))
    {L : ℝ≥0} {l : ℕ → ℝ≥0} {q : ℕ → C(I, M)}
    (hq_closed : ∀ n, q n 0 = q n 1)
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hq_len : ∀ n, eVariationOn (q n) univ ≤ (l n : ℝ≥0∞))
    (hq_lip : ∀ n, LipschitzOnWith (l n) (q n) univ)
    (hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) :
    ∃ (qlim : C(I, M)) (hcl : qlim 0 = qlim 1),
      mkLoop qlim hcl ∈ pathComponent γ₀ ∧
      eVariationOn qlim univ ≤ (L : ℝ≥0∞) ∧
      LipschitzOnWith L qlim univ := by
  obtain ⟨φ, qlim, -, hconv, hlφ⟩ :=
    exists_tendsto_subseq_of_lipschitzWith_of_tendsto hl_tendsto
      (fun n => lipschitzOnWith_univ.mp (hq_lip n))
  have hcl : qlim 0 = qlim 1 :=
    (isClosed_eq (continuous_eval_const (0 : I)) (continuous_eval_const (1 : I))).mem_of_tendsto
      hconv (Eventually.of_forall fun k => hq_closed (φ k))
  refine ⟨qlim, hcl,
    mem_pathComponent_of_tendsto_uniformly (IM := IM) hconv hq_closed hcl hq_mem, ?_, ?_⟩
  · have hle : eVariationOn qlim univ ≤
        liminf (fun k => (l (φ k) : ℝ≥0∞)) atTop :=
      TauCeti.eVariationOn_le_liminf_of_eventually_le (s := univ)
        (u := fun k => (l (φ k) : ℝ≥0∞))
        (F := fun k => q (φ k)) (f := qlim)
        (Eventually.of_forall fun k => hq_len (φ k))
        (fun t _ => ((continuous_eval_const t).tendsto qlim).comp hconv)
    have hof : Tendsto (fun k => (l (φ k) : ℝ≥0∞)) atTop (𝓝 (L : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto L).comp hlφ
    rwa [hof.liminf_eq] at hle
  · have hlip : LipschitzWith L qlim :=
      lipschitzWith_of_tendsto (F := atTop) (l := fun k => l (φ k)) (q := fun k => q (φ k))
        hconv hlφ (fun k => lipschitzOnWith_univ.mp (hq_lip (φ k)))
    exact lipschitzOnWith_univ.mpr hlip

/-- From a free loop `γ₀`, extract a sequence of lengths `l n` tending to the infimum `L` of
the finite lengths in the path component of `γ₀`, together with `l n`-Lipschitz closed paths `q n`
in that path component whose lengths are at most `l n`. Moreover, every finite length in the path
component is at least `L`. -/
private lemma exists_lipschitz_sequence
    (γ₀ : C(Circle, M)) :
    ∃ (L : ℝ≥0) (l : ℕ → ℝ≥0) (q : ℕ → C(I, M))
      (hq_closed : ∀ n, q n 0 = q n 1),
      Tendsto l atTop (𝓝 L) ∧
      (∀ n, eVariationOn (q n) univ ≤ (l n : ℝ≥0∞)) ∧
      (∀ n, LipschitzOnWith (l n) (q n) univ) ∧
      (∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength δ ≠ ⊤ → L ≤ (freeLoopLength δ).toNNReal) := by
  obtain ⟨L, hL, hL_real, happrox⟩ := exists_sInf_finiteLoopLengths (IM := IM) γ₀
  let Lnn : ℝ≥0 := L.toNNReal
  have hLnn : (Lnn : ℝ) = L := Real.coe_toNNReal L hL
  have hL_le' : ∀ x ∈ finiteLoopLengths γ₀, (Lnn : ℝ) ≤ x := by
    intro x hx
    simpa [hLnn] using hL_real x hx
  have happrox' : ∀ n : ℕ, ∃ x ∈ finiteLoopLengths γ₀,
      x < (Lnn : ℝ) + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨x, hx, hlt⟩ := happrox n
    exact ⟨x, hx, by simpa [hLnn] using hlt⟩
  obtain ⟨l, p, hp, hl_tendsto, hplen, hpmem⟩ :=
    exists_length_sequence_of_approx hL_le' happrox'
  obtain ⟨q, hq_closed, hq_len, hq_lip, hq_mem⟩ :=
    exists_lipschitzOnWith_mkLoop_mem_pathComponent_sequence p hp hplen hpmem
  refine ⟨Lnn, l, q, hq_closed, hl_tendsto, hq_len, hq_lip, hq_mem, ?_⟩
  intro δ hδ hδtop
  rw [← NNReal.coe_le_coe, hLnn, ENNReal.coe_toNNReal_eq_toReal]
  exact hL_real ((freeLoopLength δ).toReal) (toReal_mem_finiteLoopLengths hδ hδtop)

/-- Given a sequence of `l n`-Lipschitz closed paths with lengths bounded by `l n` tending to `L`,
and such that `L` is a lower bound for all finite lengths in the path component,
Arzelà–Ascoli produces a limit loop of minimal length `L` which is `L`-Lipschitz. -/
private lemma exists_minimizer_of_lipschitz_sequence
    (γ₀ : C(Circle, M))
    {L : ℝ≥0} {l : ℕ → ℝ≥0} {q : ℕ → C(I, M)}
    (hq_closed : ∀ n, q n 0 = q n 1)
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hq_len : ∀ n, eVariationOn (q n) univ ≤ (l n : ℝ≥0∞))
    (hq_lip : ∀ n, LipschitzOnWith (l n) (q n) univ)
    (hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀)
    (hL_le_of_mem : ∀ δ ∈ pathComponent γ₀, freeLoopLength δ ≠ ⊤ →
      L ≤ (freeLoopLength δ).toNNReal) :
    ∃ γ ∈ pathComponent γ₀,
      freeLoopLength γ = (L : ℝ≥0∞) ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ) ∧
      LipschitzOnWith L (γ.comp TauCeti.unitToCircle) univ := by
  obtain ⟨qlim, hcl, hmem, hlen_le, hlip⟩ :=
    exists_limit_loop (IM := IM) γ₀ hq_closed hl_tendsto hq_len hq_lip hq_mem
  let γ : C(Circle, M) := mkLoop qlim hcl
  have hγcomp : γ.comp TauCeti.unitToCircle = qlim := mkLoop_comp_unitToCircle qlim hcl
  have hγ_len_le : freeLoopLength γ ≤ (L : ℝ≥0∞) := by
    rw [freeLoopLength_def, hγcomp]
    exact hlen_le
  have hγ_len_eq : freeLoopLength γ = (L : ℝ≥0∞) :=
    freeLoopLength_eq_of_lower_bound hL_le_of_mem hmem hγ_len_le
  have hmin : ∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ :=
    fun δ hδ => freeLoopLength_le_of_mem hL_le_of_mem hγ_len_eq hδ
  have hγ_lip : LipschitzOnWith L (γ.comp TauCeti.unitToCircle) univ := by
    rw [hγcomp]
    exact hlip
  exact ⟨γ, hmem, hγ_len_eq, hmin, hγ_lip⟩

/-- **Existence of a shortest loop in a free homotopy class.** Let `M` be a compact Riemannian
manifold (with the Riemannian distance) and `γ₀ : Circle → M` a free loop. Then the path component
of `γ₀` in the free loop space contains a loop `γ` of minimal length. Moreover, the minimal length
is represented as a nonnegative real number `L : ℝ≥0`, the unit-interval representative of `γ` is
`L`-Lipschitz, and its
total variation on every subinterval `[s, t]` is exactly `L * (t - s)`. -/
theorem exists_length_minimizer_mem_pathComponent
    (γ₀ : C(Circle, M)) :
    ∃ γ ∈ pathComponent γ₀, ∃ L : ℝ≥0,
      freeLoopLength γ = (L : ℝ≥0∞) ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ) ∧
      LipschitzOnWith L (γ.comp TauCeti.unitToCircle) univ ∧
      (∀ s t : I, s ≤ t →
        eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
          (L : ℝ≥0∞) * ENNReal.ofReal ((t : ℝ) - (s : ℝ))) := by
  classical
  obtain ⟨L, l, q, hq_closed, hl_tendsto, hq_len, hq_lip, hq_mem, hL_le⟩ :=
    exists_lipschitz_sequence (IM := IM) γ₀
  obtain ⟨γ, hγ_mem, hγ_len_eq, hmin, hγ_lip⟩ :=
    exists_minimizer_of_lipschitz_sequence (IM := IM) γ₀ hq_closed hl_tendsto hq_len
      hq_lip hq_mem hL_le
  have htotal : eVariationOn (γ.comp TauCeti.unitToCircle) univ = (L : ℝ≥0∞) := by
    simpa [freeLoopLength_def] using hγ_len_eq
  refine ⟨γ, hγ_mem, L, hγ_len_eq, hmin, hγ_lip, ?_⟩
  intro s t hst
  exact eVariationOn_Icc_unitInterval_eq_of_lipschitzOnWith hγ_lip htotal s t hst

end Minimizer

end TauCeti.Manifold
