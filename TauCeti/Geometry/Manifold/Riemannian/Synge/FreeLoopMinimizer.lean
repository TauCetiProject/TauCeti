/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Synge.FreeLoopReparam
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.SampledSmoothApproximation
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Topology.Homotopy.Homotopic.With
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Length
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Existence of a shortest loop in a free homotopy class

Let `M` be a compact Riemannian manifold (with the Riemannian distance, `[MetricSpace M]` and
`[IsRiemannianManifold I M]`). A free loop is a continuous map `γ : Circle → M`; its length is the
total variation of its unit-interval representative,
`freeLoopLength γ = eVariationOn (γ ∘ unitToCircle) univ`.

We prove the direct-method existence theorem: every path component of the free loop space contains
a loop of minimal length. The argument is:

* every loop is homotopic to a smooth loop, so the path component contains a loop of finite length
  and the infimum of the lengths is finite;
* a minimizing sequence is reparametrized, inside its free homotopy class, to Lipschitz loops with
  bounded Lipschitz constant (`exists_lipschitz_reparam_of_finite_length`);
* Arzelà–Ascoli extracts a uniformly convergent subsequence in `C(I, M)`;
* the limit stays in the free homotopy class because uniformly close loops are homotopic through
  short geodesics (`exists_pos_forall_homotopic_of_edist_lt`);
* lower semicontinuity of total variation (`eVariationOn_le_liminf_of_eventually_le`) shows that
  the limit has minimal length.

The resulting minimizer `γ` has finite length `L`, is `L`-Lipschitz after reading it on the unit
interval, and its total variation on each subinterval `[s, t]` is exactly `L * (t - s)`.

## Main results

* `TauCeti.Manifold.Synge.exists_length_minimizer_in_pathComponent`: existence of a length
  minimizer in `pathComponent γ₀`, with finite length `L`, `L`-Lipschitz regularity, and
  subinterval variation equal to `L * (t - s)`.
* `TauCeti.Manifold.Synge.exists_finiteLength_mem_pathComponent`: every free loop is homotopic
  to a loop of finite length.
* `TauCeti.Manifold.Synge.freeLoopLength_eq_pathELength_of_contMDiff`: for a smooth loop the
  total variation is the Riemannian path length of one period `[0, 2π]` and is finite.
-/

public section

open Set Metric Function Filter
open Bundle Manifold
open scoped ENNReal NNReal unitInterval Topology ContDiff Manifold

namespace TauCeti.Manifold.Synge

/-! ### Compactness of uniformly Lipschitz loops -/

section Topological

variable {M : Type*} [MetricSpace M] [CompactSpace M]

/-- A family of maps from the unit interval into a compact metric space that is uniformly
`B`-Lipschitz has compact closure in the space of bounded continuous functions. -/
private lemma isCompact_closure_range_equivBounded_of_lipschitz {B : ℝ≥0} {u : ℕ → C(I, M)}
    (hu : ∀ n, LipschitzOnWith B (u n) univ) :
    IsCompact (closure (range fun n => ContinuousMap.equivBoundedOfCompact I M (u n))) := by
  classical
  let b : ℕ → BoundedContinuousFunction I M :=
    fun n => ContinuousMap.equivBoundedOfCompact I M (u n)
  let A : Set (BoundedContinuousFunction I M) := range b
  change IsCompact (closure A)
  refine BoundedContinuousFunction.arzela_ascoli univ isCompact_univ A ?_ ?_
  · intro f x _
    exact mem_univ _
  · refine Metric.equicontinuous_of_continuity_modulus (fun δ : ℝ => (B : ℝ) * δ) ?_
      (fun f : A => (f : I → M)) ?_
    · simpa using (tendsto_const_nhds (x := (B : ℝ))).mul
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    · intro x y f
      rcases f.property with ⟨n, hn⟩
      have hx : (f : I → M) x = u n x := by
        rw [← hn]
        rfl
      have hy : (f : I → M) y = u n y := by
        rw [← hn]
        rfl
      rw [hx, hy]
      exact (hu n).dist_le_mul x (mem_univ x) y (mem_univ y)

/-- A family of uniformly Lipschitz maps from the unit interval into a compact metric space has a
uniformly convergent subsequence. -/
lemma exists_tendsto_subseq_of_lipschitz {B : ℝ≥0} {u : ℕ → C(I, M)}
    (hu : ∀ n, LipschitzOnWith B (u n) univ) :
    ∃ (φ : ℕ → ℕ) (q : C(I, M)), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 q) := by
  classical
  let b : ℕ → BoundedContinuousFunction I M :=
    fun n => ContinuousMap.equivBoundedOfCompact I M (u n)
  have hA : IsCompact (closure (range b)) :=
    isCompact_closure_range_equivBounded_of_lipschitz hu
  obtain ⟨a, -, φ, hφ, hb⟩ :=
    hA.tendsto_subseq (x := b) (fun n => subset_closure (mem_range_self n))
  let q : C(I, M) := a.toContinuousMap
  refine ⟨φ, q, hφ, ?_⟩
  have hb_to : ∀ n, (b n).toContinuousMap = u n := by
    intro n
    change (ContinuousMap.equivBoundedOfCompact I M (u n)).toContinuousMap = u n
    rfl
  have h := ((ContinuousMap.isometryEquivBoundedOfCompact I M).symm.continuous.tendsto a).comp hb
  simpa [q, Function.comp_def, hb_to] using h

/-- For a sequence of unit-interval paths that is uniformly `l n`-Lipschitz, with `l n` tending to
`L` and bounded above by `L + 1`, a subsequence converges uniformly to a limit path and the
Lipschitz constants converge to `L`. -/
private lemma exists_uniform_limit_of_lipschitz_sequence
    {L : ℝ} (hL : 0 ≤ L) {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) {q : ℕ → C(I, M)}
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hl_bdd : ∀ n, l n ≤ L + 1)
    (hq_lip : ∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ) :
    ∃ (φ : ℕ → ℕ) (qlim : C(I, M)), StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 qlim) ∧
      Tendsto (fun k => l (φ k)) atTop (𝓝 L) := by
  let B : ℝ≥0 := NNReal.mk (L + 1) (by linarith)
  have hqB : ∀ n, LipschitzOnWith B (q n) univ := by
    intro n
    refine (hq_lip n).weaken ?_
    exact NNReal.coe_le_coe.mp (by simpa [B] using hl_bdd n)
  obtain ⟨φ, qlim, hφ, hconv⟩ := exists_tendsto_subseq_of_lipschitz (B := B) hqB
  exact ⟨φ, qlim, hφ, hconv, hl_tendsto.comp hφ.tendsto_atTop⟩

end Topological

section CircleCovering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map out of the circle is smooth as soon as its composition with the covering
`Circle.exp` is smooth. -/
private lemma contMDiff_circle_of_comp_circleExp {γ : C(Circle, M)}
    (hγ : ContMDiff 𝓘(ℝ) IM 1 (γ ∘ Circle.exp)) :
    ContMDiff (𝓡 1) IM 1 (γ : Circle → M) := by
  have hExp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp :=
    fun t => TauCeti.isLocalDiffeomorphAt_circleExp t
  exact (IsLocalDiffeomorph.contMDiff_comp_iff hExp Circle.exp_surjective le_rfl).mp hγ

end CircleCovering

/-! ### Finite-length representatives -/

section FiniteLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
  [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
  [IsRiemannianManifold IM M]

omit [FiniteDimensional ℝ E] [IM.Boundaryless] in
/-- The path length of a smooth `2π`-periodic curve over `[-π, π]` equals its path length over
`[0, 2π]`. -/
private lemma pathELength_neg_pi_pi_eq {G : ℝ → M} (hG : ContMDiff 𝓘(ℝ) IM 1 G)
    (hper : Function.Periodic G (2 * Real.pi)) :
    Manifold.pathELength IM G (-Real.pi) Real.pi =
      Manifold.pathELength IM G 0 (2 * Real.pi) := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IM) (n := ∞)
  have h1 : eVariationOn G (Icc (-Real.pi) Real.pi) = eVariationOn G (Icc 0 (2 * Real.pi)) := by
    have h := hper.eVariationOn_Icc_add (-Real.pi)
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
  rw [← TauCeti.Manifold.eVariationOn_eq_pathELength («I» := IM) (γ := G) (a := -Real.pi)
      (b := Real.pi) ((hG.contMDiffOn).mono (subset_univ _)),
    ← TauCeti.Manifold.eVariationOn_eq_pathELength («I» := IM) (γ := G) (a := 0)
      (b := 2 * Real.pi) ((hG.contMDiffOn).mono (subset_univ _))]
  exact h1

omit [FiniteDimensional ℝ E] [IM.Boundaryless] in
/-- For a smooth loop, the total variation of its unit-interval representative is the Riemannian
path length of one period `[0, 2π]` of `γ ∘ Circle.exp`, and is finite. -/
lemma freeLoopLength_eq_pathELength_of_contMDiff {γ : C(Circle, M)}
    (hγ : ContMDiff 𝓘(ℝ) IM 1 (γ ∘ Circle.exp)) :
    freeLoopLength γ = Manifold.pathELength IM (γ ∘ Circle.exp) 0 (2 * Real.pi) ∧
      freeLoopLength γ < ⊤ := by
  let G : ℝ → M := γ ∘ Circle.exp
  have hG : ContMDiff 𝓘(ℝ) IM 1 G := hγ
  have hper : Function.Periodic G (2 * Real.pi) := by
    intro t
    exact congrArg γ (Circle.exp_add_two_pi t)
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IM x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IM) (n := ∞)
  have hlen : freeLoopLength γ = Manifold.pathELength IM G 0 (2 * Real.pi) := by
    have h1 : freeLoopLength γ = Manifold.pathELength IM G (-Real.pi) Real.pi := by
      simpa [freeLoopLength, G, Function.comp_def] using
        (TauCeti.Manifold.eVariationOn_comp_unitToCircle_eq_pathELength («I» := IM)
          (contMDiff_circle_of_comp_circleExp hγ))
    exact h1.trans (pathELength_neg_pi_pi_eq hG hper)
  refine ⟨hlen, ?_⟩
  rw [hlen]
  have hfin : Manifold.pathELength IM G 0 (2 * Real.pi) =
      ENNReal.ofReal
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖TauCeti.Manifold.curveVelocityWithin IM G (Icc 0 (2 * Real.pi)) t‖) :=
    ((hG.contMDiffOn).mono (subset_univ _)).pathELength_eq_ofReal_integral_norm_curveVelocityWithin
      subset_rfl
  rw [hfin]
  exact ENNReal.ofReal_lt_top

end FiniteLength

section FiniteLengthRepresentative

/-- Every free loop is homotopic to a smooth loop, hence its path component contains a loop of
finite length. -/
lemma exists_finiteLength_mem_pathComponent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
    (γ₀ : C(Circle, M)) :
    ∃ γ ∈ pathComponent γ₀, freeLoopLength γ < ⊤ := by
  let f : C(Unit, C(Circle, M)) := ContinuousMap.const Unit γ₀
  obtain ⟨N, -, hN⟩ :=
    TauCeti.Manifold.exists_smoothLoopFamily_dist_lt_homotopicRel («I» := IM) (f := f)
      (ε := 1) (by norm_num)
  obtain ⟨g, hgsmooth, -, -, -, hhom⟩ := hN N le_rfl
  let γ : C(Circle, M) := g ()
  have hhom' : γ₀.Homotopic γ := by
    obtain ⟨F⟩ := hhom.homotopic
    refine ⟨{
      toFun := fun p : I × Circle => F (p.1, ((), p.2))
      continuous_toFun := F.continuous.comp (by fun_prop)
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }⟩
    · simp [f, ContinuousMap.uncurry_apply]
    · simp [γ, ContinuousMap.uncurry_apply]
  have hmem : γ ∈ pathComponent γ₀ :=
    mem_pathComponent_iff.mpr (ContinuousMap.homotopic_iff_joined.mp hhom')
  have hfin : freeLoopLength γ < ⊤ :=
    (freeLoopLength_eq_pathELength_of_contMDiff ((hgsmooth ()).of_le (by simp))).2
  exact ⟨γ, hmem, hfin⟩

end FiniteLengthRepresentative

/-- If `0 ≤ L`, `0 ≤ a`, `0 ≤ c`, a sum of three extended reals equals `L`, the first and last
terms are bounded by `L * a` and `L * c`, the middle term is bounded by `L * b`, and
`L * a + L * b + L * c = L`, then the middle term equals `L * b`. -/
private lemma eq_of_add_eq_and_le {V0 V1 V2 : ℝ≥0∞} {L a b c : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hsum : V0 + V1 + V2 = ENNReal.ofReal L)
    (hV0 : V0 ≤ ENNReal.ofReal (L * a)) (hV1 : V1 ≤ ENNReal.ofReal (L * b))
    (hV2 : V2 ≤ ENNReal.ofReal (L * c))
    (habc : L * a + L * b + L * c = L) :
    V1 = ENNReal.ofReal (L * b) := by
  have hV0top : V0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hV0
  have hV1top : V1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hV1
  have hV2top : V2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hV2
  have hV01top : V0 + V1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hV0top, hV1top⟩
  have hsum_real : V0.toReal + V1.toReal + V2.toReal = L := by
    have h := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add hV01top hV2top, ENNReal.toReal_add hV0top hV1top,
      ENNReal.toReal_ofReal hL] at h
    linarith
  have hV0le : V0.toReal ≤ L * a := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hV0
    rwa [ENNReal.toReal_ofReal (mul_nonneg hL ha)] at h
  have hV2le : V2.toReal ≤ L * c := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hV2
    rwa [ENNReal.toReal_ofReal (mul_nonneg hL hc)] at h
  have hV1ge : L * b ≤ V1.toReal := by
    linarith
  have hV1ge' : ENNReal.ofReal (L * b) ≤ V1 := by
    have h := ENNReal.ofReal_le_ofReal hV1ge
    rwa [ENNReal.ofReal_toReal hV1top] at h
  exact le_antisymm hV1 hV1ge'

/-! ### Total variation of subintervals of the unit interval -/

section Variation

variable {M : Type*} [MetricSpace M]

/-- The identity of the unit interval has total variation `t - s` on `[s, t]`. -/
lemma eVariationOn_id_Icc_unitInterval (a b : I) :
    eVariationOn (id : I → I) (Icc a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  have himage : (Subtype.val : I → ℝ) '' Icc a b = Icc (a : ℝ) (b : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu.1, hu.2⟩
    · intro hx
      have hx0 : 0 ≤ x := le_trans a.property.1 hx.1
      have hx1 : x ≤ 1 := le_trans hx.2 b.property.2
      refine ⟨⟨x, hx0, hx1⟩, ?_, rfl⟩
      exact ⟨hx.1, hx.2⟩
  calc eVariationOn (id : I → I) (Icc a b)
      = eVariationOn (Subtype.val : I → ℝ) (Icc a b) := by
        rw [TauCeti.eVariationOn_subtypeVal_comp (f := (id : I → I)) (t := Icc a b),
          Function.comp_id]
    _ = eVariationOn ((id : ℝ → ℝ) ∘ (Subtype.val : I → ℝ)) (Icc a b) := rfl
    _ = eVariationOn (id : ℝ → ℝ) ((Subtype.val : I → ℝ) '' Icc a b) :=
        eVariationOn.comp_eq_of_monotoneOn (id : ℝ → ℝ) (Subtype.val : I → ℝ)
          ((Subtype.val_monotone _).monotoneOn (Icc a b))
    _ = eVariationOn (id : ℝ → ℝ) (Icc (a : ℝ) (b : ℝ)) := by rw [himage]
    _ = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := eVariationOn_id_Icc (a : ℝ) (b : ℝ)

/-- A unit-interval path `q` that is `L`-Lipschitz has total variation at most `L * (b - a)` on
every subinterval `[a, b]`. -/
private lemma eVariationOn_Icc_le_of_lipschitz {q : C(I, M)} {L : ℝ} (hL : 0 ≤ L)
    (hlip : LipschitzOnWith (NNReal.mk L hL) q univ) (a b : I) :
    eVariationOn q (Icc a b) ≤ ENNReal.ofReal (L * ((b : ℝ) - (a : ℝ))) := by
  have h := hlip.comp_eVariationOn_le (g := id) (s := Icc a b)
    (by intro x _; exact mem_univ x)
  have h' : eVariationOn q (Icc a b) ≤
      (NNReal.mk L hL : ℝ≥0) * eVariationOn (id : I → I) (Icc a b) := by
    simpa [Function.comp_def] using h
  rw [eVariationOn_id_Icc_unitInterval a b] at h'
  have hK : ((NNReal.mk L hL : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal L :=
    ENNReal.coe_nnreal_eq (NNReal.mk L hL)
  rw [hK] at h'
  have hcast : ENNReal.ofReal L * ENNReal.ofReal ((b : ℝ) - (a : ℝ)) =
      ENNReal.ofReal (L * ((b : ℝ) - (a : ℝ))) := by
    rw [← ENNReal.ofReal_mul hL]
  rwa [hcast] at h'

/-- For `s ≤ t`, the variation on the unit interval splits at `s` and `t`. -/
private lemma eVariationOn_Icc_add_Icc_eq {q : C(I, M)} {s t : I} (hst : s ≤ t) :
    eVariationOn q (Icc (0 : I) s) + eVariationOn q (Icc s t) +
      eVariationOn q (Icc t 1) = eVariationOn q univ := by
  have hIcc : (Icc (0 : I) 1) = univ := by
    ext u
    simp only [mem_Icc, mem_univ, iff_true]
    exact ⟨u.property.1, u.property.2⟩
  have h0s : (0 : I) ≤ s := by
    change (0 : ℝ) ≤ (s : ℝ)
    exact s.property.1
  have ht1 : t ≤ 1 := by
    change (t : ℝ) ≤ (1 : ℝ)
    exact t.property.2
  have hadd1 : eVariationOn q (Icc (0 : I) s) + eVariationOn q (Icc s t) =
      eVariationOn q (Icc (0 : I) t) := by
    have := eVariationOn.Icc_add_Icc (f := q) (s := univ) (a := (0 : I)) (b := s)
      (c := t) h0s hst (mem_univ s)
    simpa using this
  have hadd2 : eVariationOn q (Icc (0 : I) t) + eVariationOn q (Icc t 1) =
      eVariationOn q univ := by
    have := eVariationOn.Icc_add_Icc (f := q) (s := univ) (a := (0 : I)) (b := t)
      (c := 1) (by
        change (0 : ℝ) ≤ (t : ℝ); exact t.property.1) ht1 (mem_univ t)
    simpa [hIcc] using this
  rw [hadd1, hadd2]

/-- A unit-interval path `q : C(I, M)` of total variation `L` that is `L`-Lipschitz has total
variation `L * (t - s)` on every subinterval `[s, t]`. -/
private lemma eVariationOn_Icc_eq_of_lipschitz {q : C(I, M)} {L : ℝ} (hL : 0 ≤ L)
    (hlip : LipschitzOnWith (NNReal.mk L hL) q univ)
    (htotal : eVariationOn q univ = ENNReal.ofReal L) :
    ∀ s t : I, s ≤ t →
      eVariationOn q (Icc s t) = ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) := by
  intro s t hst
  have hsum : eVariationOn q (Icc (0 : I) s) + eVariationOn q (Icc s t) +
      eVariationOn q (Icc t 1) = ENNReal.ofReal L := by
    rw [eVariationOn_Icc_add_Icc_eq (q := q) hst, htotal]
  have hle0 : eVariationOn q (Icc (0 : I) s) ≤
      ENNReal.ofReal (L * ((s : ℝ) - (0 : ℝ))) :=
    eVariationOn_Icc_le_of_lipschitz hL hlip 0 s
  have hle1 : eVariationOn q (Icc s t) ≤
      ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) :=
    eVariationOn_Icc_le_of_lipschitz hL hlip s t
  have hle2 : eVariationOn q (Icc t 1) ≤
      ENNReal.ofReal (L * ((1 : ℝ) - (t : ℝ))) :=
    eVariationOn_Icc_le_of_lipschitz hL hlip t 1
  have ha : 0 ≤ (s : ℝ) - (0 : ℝ) := by
    simpa using s.property.1
  have hc : 0 ≤ (1 : ℝ) - (t : ℝ) := by
    linarith [t.property.2]
  have hring : L * ((s : ℝ) - (0 : ℝ)) + L * ((t : ℝ) - (s : ℝ)) +
      L * ((1 : ℝ) - (t : ℝ)) = L := by
    ring
  exact eq_of_add_eq_and_le hL ha hc hsum hle0 hle1 hle2 hring

end Variation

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
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := M)
  refine ⟨ENNReal.toReal_nonneg, (e δ).val, (e δ).property, ?_, ?_⟩
  · have hloop : mkLoop (e δ).val (e δ).property = δ := e.symm_apply_apply δ
    rw [hloop]
    exact hδ
  · rw [TauCeti.coe_circleMapHomeomorphClosedUnitPath δ, freeLoopLength]
    exact (ENNReal.ofReal_toReal hδfin).symm

/-- If `L` is a lower bound for the finite lengths in the class of `γ₀`, then any loop in the
class whose length is at most `L` has length exactly `L`. -/
private lemma freeLoopLength_eq_of_lower_bound {γ₀ γ : C(Circle, M)} {L : ℝ}
    (hL : ∀ η ∈ pathComponent γ₀, freeLoopLength η ≠ ⊤ → L ≤ (freeLoopLength η).toReal)
    (hγ_mem : γ ∈ pathComponent γ₀) (hγ_len_le : freeLoopLength γ ≤ ENNReal.ofReal L) :
    freeLoopLength γ = ENNReal.ofReal L := by
  have hγ_fin : freeLoopLength γ < ⊤ := lt_of_le_of_lt hγ_len_le ENNReal.ofReal_lt_top
  have hL_le_real : L ≤ (freeLoopLength γ).toReal :=
    hL γ hγ_mem (ne_of_lt hγ_fin)
  have h := ENNReal.ofReal_le_ofReal hL_le_real
  rw [ENNReal.ofReal_toReal (ne_of_lt hγ_fin)] at h
  exact le_antisymm hγ_len_le h

/-- A loop of length `L` in the class is minimal among all loops in the class, provided `L` is a
lower bound for all finite lengths in the class. -/
private lemma freeLoopLength_le_of_mem {γ₀ γ δ : C(Circle, M)} {L : ℝ}
    (hL : ∀ η ∈ pathComponent γ₀, freeLoopLength η ≠ ⊤ → L ≤ (freeLoopLength η).toReal)
    (hγ_len : freeLoopLength γ = ENNReal.ofReal L) (hδ : δ ∈ pathComponent γ₀) :
    freeLoopLength γ ≤ freeLoopLength δ := by
  by_cases hδtop : freeLoopLength δ = ⊤
  · rw [hδtop]
    exact le_top
  · have hL_le_real : L ≤ (freeLoopLength δ).toReal := hL δ hδ hδtop
    rw [hγ_len]
    calc ENNReal.ofReal L ≤ ENNReal.ofReal (freeLoopLength δ).toReal :=
          ENNReal.ofReal_le_ofReal hL_le_real
      _ = freeLoopLength δ := ENNReal.ofReal_toReal hδtop

/-- Choose a sequence of finite lengths approaching `L` from above and closed paths in the class
with those lengths. -/
private lemma exists_length_sequence_of_approx {γ₀ : C(Circle, M)} {L : ℝ}
    (hL_le : ∀ x ∈ finiteLoopLengths γ₀, L ≤ x)
    (happrox : ∀ n : ℕ, ∃ x ∈ finiteLoopLengths γ₀, x < L + 1 / ((n : ℝ) + 1)) :
    ∃ (l : ℕ → ℝ) (p : ℕ → C(I, M)) (hp : ∀ n, p n 0 = p n 1),
      Tendsto l atTop (𝓝 L) ∧ (∀ n, 0 ≤ l n) ∧ (∀ n, l n ≤ L + 1) ∧
      (∀ n, eVariationOn (p n) univ = ENNReal.ofReal (l n)) ∧
      (∀ n, mkLoop (p n) (hp n) ∈ pathComponent γ₀) := by
  choose x hxmem hxlt using happrox
  choose p hp hpmem hplen using fun n => (hxmem n).2
  have hlge : ∀ n, L ≤ x n := fun n => hL_le (x n) (hxmem n)
  have hl_nonneg : ∀ n, 0 ≤ x n := fun n => (hxmem n).1
  have hl_bdd : ∀ n, x n ≤ L + 1 := by
    intro n
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith [hxlt n]
  have hl_tendsto : Tendsto x atTop (𝓝 L) := by
    have hupper : Tendsto (fun n : ℕ => L + 1 / ((n : ℝ) + 1)) atTop (𝓝 L) := by
      simpa using (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper hlge
      (fun n => (hxlt n).le)
  exact ⟨x, p, hp, hl_tendsto, hl_nonneg, hl_bdd, hplen, hpmem⟩

/-- Reparametrize a sequence of closed paths of lengths `l n` inside their free homotopy classes to
`l n`-Lipschitz paths. -/
private lemma exists_lipschitz_reparam_sequence {γ₀ : C(Circle, M)} {l : ℕ → ℝ}
    (hl : ∀ n, 0 ≤ l n) (p : ℕ → C(I, M)) (hp : ∀ n, p n 0 = p n 1)
    (hplen : ∀ n, eVariationOn (p n) univ = ENNReal.ofReal (l n))
    (hpmem : ∀ n, mkLoop (p n) (hp n) ∈ pathComponent γ₀) :
    ∃ (q : ℕ → C(I, M)) (hq_closed : ∀ n, q n 0 = q n 1),
      (∀ n, eVariationOn (q n) univ ≤ ENNReal.ofReal (l n)) ∧
      (∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ) ∧
      (∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) := by
  have hpfin : ∀ n, eVariationOn (p n) univ < ⊤ := by
    intro n
    rw [hplen n]
    exact ENNReal.ofReal_lt_top
  have hq_exists : ∀ n : ℕ, ∃ q : C(I, M), ∃ hq : q 0 = q 1,
      eVariationOn q univ ≤ ENNReal.ofReal (l n) ∧
      LipschitzOnWith (NNReal.mk (l n) (hl n)) q univ ∧
      Joined (mkLoop q hq) (mkLoop (p n) (hp n)) := by
    intro n
    obtain ⟨q, hq, hlen, hlip, hj⟩ :=
      exists_lipschitz_reparam_of_finite_length (p := p n) (hp n) (hpfin n)
    refine ⟨q, hq, ?_, ?_, hj⟩
    · simpa [hplen n] using hlen
    · have hto : (eVariationOn (p n) univ).toReal = l n := by
        rw [hplen n, ENNReal.toReal_ofReal (hl n)]
      simpa [hto] using hlip
  choose q hq_closed hq_len hq_lip hq_joined using hq_exists
  have hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀ := by
    intro n
    rw [mem_pathComponent_iff]
    exact (mem_pathComponent_iff.mp (hpmem n)).trans (hq_joined n).symm
  exact ⟨q, hq_closed, hq_len, hq_lip, hq_mem⟩

/-- A uniform limit of paths that are `l n`-Lipschitz with `l n → L` is `L`-Lipschitz. -/
private lemma lipschitzOnWith_of_tendsto_uniformly {L : ℝ} (hL : 0 ≤ L) {l : ℕ → ℝ}
    (hl : ∀ n, 0 ≤ l n) {q : ℕ → C(I, M)} {qlim : C(I, M)} {φ : ℕ → ℕ}
    (hconv : Tendsto (q ∘ φ) atTop (𝓝 qlim))
    (hlφ : Tendsto (fun k => l (φ k)) atTop (𝓝 L))
    (hq_lip : ∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ) :
    LipschitzOnWith (NNReal.mk L hL) qlim univ := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro s _ t _
  have hval : ((NNReal.mk L hL : ℝ≥0) : ℝ) = L := rfl
  rw [hval]
  have hleft : Tendsto (fun k => dist (q (φ k) s) (q (φ k) t)) atTop
      (𝓝 (dist (qlim s) (qlim t))) := by
    have hc : Continuous fun f : C(I, M) => dist (f s) (f t) :=
      (continuous_eval_const s).dist (continuous_eval_const t)
    exact (hc.tendsto qlim).comp hconv
  have hright : Tendsto (fun k => l (φ k) * dist s t) atTop (𝓝 (L * dist s t)) :=
    hlφ.mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun k => ?_)
  have hk : dist (q (φ k) s) (q (φ k) t) ≤ l (φ k) * dist s t := by
    have hle := (hq_lip (φ k)).dist_le_mul s (mem_univ s) t (mem_univ t)
    have hval : ((NNReal.mk (l (φ k)) (hl (φ k)) : ℝ≥0) : ℝ) = l (φ k) := rfl
    rwa [hval] at hle
  exact hk

/-- A uniform limit of closed paths is closed. -/
private lemma eq_zero_one_of_tendsto {q : ℕ → C(I, M)} {qlim : C(I, M)} {φ : ℕ → ℕ}
    (hconv : Tendsto (q ∘ φ) atTop (𝓝 qlim)) (hq_closed : ∀ n, q n 0 = q n 1) :
    qlim 0 = qlim 1 := by
  have heval0 : Tendsto (fun k => q (φ k) 0) atTop (𝓝 (qlim 0)) :=
    ((continuous_eval_const (0 : I)).tendsto qlim).comp hconv
  have heval1 : Tendsto (fun k => q (φ k) 1) atTop (𝓝 (qlim 1)) :=
    ((continuous_eval_const (1 : I)).tendsto qlim).comp hconv
  have heq : (fun k => q (φ k) 0) = (fun k => q (φ k) 1) :=
    funext fun k => hq_closed (φ k)
  rw [heq] at heval0
  exact tendsto_nhds_unique heval0 heval1

end MinimalLengths

/-! ### The minimizer theorem -/

section Minimizer

/-- The path component of `γ₀` contains a loop of finite length, so there is a finite length in
`finiteLoopLengths γ₀`. -/
private lemma finiteLoopLengths_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
    (γ₀ : C(Circle, M)) : (finiteLoopLengths γ₀).Nonempty := by
  obtain ⟨γ, hγ_mem, hγ_fin⟩ := exists_finiteLength_mem_pathComponent (IM := IM) γ₀
  exact ⟨_, toReal_mem_finiteLoopLengths hγ_mem (ne_of_lt hγ_fin)⟩

/-- The infimum `L` of the finite loop lengths in the path component is a lower bound for those
lengths, and finite lengths approach `L` from above. -/
private lemma exists_sInf_finiteLoopLengths
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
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
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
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
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
    (γ₀ : C(Circle, M))
    {L : ℝ} (hL : 0 ≤ L) {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) {q : ℕ → C(I, M)}
    (hq_closed : ∀ n, q n 0 = q n 1)
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hl_bdd : ∀ n, l n ≤ L + 1)
    (hq_len : ∀ n, eVariationOn (q n) univ ≤ ENNReal.ofReal (l n))
    (hq_lip : ∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ)
    (hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) :
    ∃ (qlim : C(I, M)) (hcl : qlim 0 = qlim 1),
      mkLoop qlim hcl ∈ pathComponent γ₀ ∧
      eVariationOn qlim univ ≤ ENNReal.ofReal L ∧
      LipschitzOnWith (NNReal.mk L hL) qlim univ := by
  obtain ⟨φ, qlim, -, hconv, hlφ⟩ :=
    exists_uniform_limit_of_lipschitz_sequence hL hl hl_tendsto hl_bdd hq_lip
  have hcl := eq_zero_one_of_tendsto hconv hq_closed
  refine ⟨qlim, hcl,
    mem_pathComponent_of_tendsto_uniformly (IM := IM) hconv hq_closed hcl hq_mem, ?_, ?_⟩
  · have hle : eVariationOn qlim univ ≤
        liminf (fun k => ENNReal.ofReal (l (φ k))) atTop :=
      TauCeti.eVariationOn_le_liminf_of_eventually_le (s := univ)
        (u := fun k => ENNReal.ofReal (l (φ k)))
        (F := fun k => q (φ k)) (f := qlim)
        (Eventually.of_forall fun k => hq_len (φ k))
        (fun t _ => ((continuous_eval_const t).tendsto qlim).comp hconv)
    have hof : Tendsto (fun k => ENNReal.ofReal (l (φ k))) atTop (𝓝 (ENNReal.ofReal L)) :=
      (ENNReal.continuous_ofReal.tendsto L).comp hlφ
    rwa [hof.liminf_eq] at hle
  · exact lipschitzOnWith_of_tendsto_uniformly hL hl hconv hlφ hq_lip

/-- From a free loop `γ₀`, extract a sequence of lengths `l n` tending to the infimum `L` of
the finite lengths in the path component of `γ₀`, together with `l n`-Lipschitz closed paths `q n`
in that path component whose lengths are at most `l n`. Moreover, every finite length in the path
component is at least `L`. -/
private lemma exists_lipschitz_sequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
    (γ₀ : C(Circle, M)) :
    ∃ (L : ℝ) (hL : 0 ≤ L) (l : ℕ → ℝ) (hl : ∀ n, 0 ≤ l n) (q : ℕ → C(I, M))
      (hq_closed : ∀ n, q n 0 = q n 1),
      Tendsto l atTop (𝓝 L) ∧
      (∀ n, l n ≤ L + 1) ∧
      (∀ n, eVariationOn (q n) univ ≤ ENNReal.ofReal (l n)) ∧
      (∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ) ∧
      (∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀) ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength δ ≠ ⊤ → L ≤ (freeLoopLength δ).toReal) := by
  obtain ⟨L, hL, hL_le, happrox⟩ := exists_sInf_finiteLoopLengths (IM := IM) γ₀
  obtain ⟨l, p, hp, hl_tendsto, hl_nonneg, hl_bdd, hplen, hpmem⟩ :=
    exists_length_sequence_of_approx hL_le happrox
  obtain ⟨q, hq_closed, hq_len, hq_lip, hq_mem⟩ :=
    exists_lipschitz_reparam_sequence hl_nonneg p hp hplen hpmem
  refine ⟨L, hL, l, hl_nonneg, q, hq_closed, hl_tendsto, hl_bdd, hq_len, hq_lip, hq_mem, ?_⟩
  intro δ hδ hδtop
  exact hL_le _ (toReal_mem_finiteLoopLengths hδ hδtop)

/-- Given a sequence of `l n`-Lipschitz closed paths with lengths bounded by `l n` tending to `L`,
and such that `L` is a lower bound for all finite lengths in the path component,
Arzelà–Ascoli produces a limit loop of minimal length `L` which is `L`-Lipschitz. -/
private lemma exists_minimizer_of_lipschitz_sequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
    (γ₀ : C(Circle, M))
    {L : ℝ} (hL : 0 ≤ L) {l : ℕ → ℝ} (hl : ∀ n, 0 ≤ l n) {q : ℕ → C(I, M)}
    (hq_closed : ∀ n, q n 0 = q n 1)
    (hl_tendsto : Tendsto l atTop (𝓝 L))
    (hl_bdd : ∀ n, l n ≤ L + 1)
    (hq_len : ∀ n, eVariationOn (q n) univ ≤ ENNReal.ofReal (l n))
    (hq_lip : ∀ n, LipschitzOnWith (NNReal.mk (l n) (hl n)) (q n) univ)
    (hq_mem : ∀ n, mkLoop (q n) (hq_closed n) ∈ pathComponent γ₀)
    (hL_le_of_mem : ∀ δ ∈ pathComponent γ₀, freeLoopLength δ ≠ ⊤ →
      L ≤ (freeLoopLength δ).toReal) :
    ∃ γ ∈ pathComponent γ₀,
      freeLoopLength γ = ENNReal.ofReal L ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ) ∧
      LipschitzOnWith (NNReal.mk L hL) (γ.comp TauCeti.unitToCircle) univ := by
  obtain ⟨qlim, hcl, hmem, hlen_le, hlip⟩ :=
    exists_limit_loop (IM := IM) γ₀ hL hl hq_closed hl_tendsto hl_bdd hq_len hq_lip hq_mem
  let γ : C(Circle, M) := mkLoop qlim hcl
  have hγcomp : γ.comp TauCeti.unitToCircle = qlim := by
    ext t
    exact mkLoop_unitToCircle qlim hcl t
  have hγ_len_le : freeLoopLength γ ≤ ENNReal.ofReal L := by
    rw [freeLoopLength, hγcomp]
    exact hlen_le
  have hγ_len_eq : freeLoopLength γ = ENNReal.ofReal L :=
    freeLoopLength_eq_of_lower_bound hL_le_of_mem hmem hγ_len_le
  have hmin : ∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ :=
    fun δ hδ => freeLoopLength_le_of_mem hL_le_of_mem hγ_len_eq hδ
  have hγ_lip : LipschitzOnWith (NNReal.mk L hL)
      (γ.comp TauCeti.unitToCircle) univ := by
    rw [hγcomp]
    exact hlip
  exact ⟨γ, hmem, hγ_len_eq, hmin, hγ_lip⟩

/-- **Existence of a shortest loop in a free homotopy class.** Let `M` be a compact Riemannian
manifold (with the Riemannian distance) and `γ₀ : Circle → M` a free loop. Then the path component
of `γ₀` in the free loop space contains a loop `γ` of minimal length. Moreover, the minimal length
is a finite real number `L ≥ 0`, the unit-interval representative of `γ` is `L`-Lipschitz, and its
total variation on every subinterval `[s, t]` is exactly `L * (t - s)`. -/
theorem exists_length_minimizer_in_pathComponent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace IM x)]
    [IsContMDiffRiemannianBundle IM ∞ E (fun x : M ↦ TangentSpace IM x)]
    [IsRiemannianManifold IM M]
    (γ₀ : C(Circle, M)) :
    ∃ γ ∈ pathComponent γ₀, ∃ L : ℝ, ∃ hL : 0 ≤ L,
      freeLoopLength γ = ENNReal.ofReal L ∧
      (∀ δ ∈ pathComponent γ₀, freeLoopLength γ ≤ freeLoopLength δ) ∧
      LipschitzOnWith (NNReal.mk L hL) (γ.comp TauCeti.unitToCircle) univ ∧
      (∀ s t : I, s ≤ t →
        eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
          ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) := by
  classical
  obtain ⟨L, hL, l, hl, q, hq_closed, hl_tendsto, hl_bdd, hq_len, hq_lip, hq_mem, hL_le⟩ :=
    exists_lipschitz_sequence (IM := IM) γ₀
  obtain ⟨γ, hγ_mem, hγ_len_eq, hmin, hγ_lip⟩ :=
    exists_minimizer_of_lipschitz_sequence (IM := IM) γ₀ hL hl hq_closed hl_tendsto hl_bdd hq_len
      hq_lip hq_mem hL_le
  have htotal : eVariationOn (γ.comp TauCeti.unitToCircle) univ = ENNReal.ofReal L := by
    simpa [freeLoopLength] using hγ_len_eq
  refine ⟨γ, hγ_mem, L, hL, hγ_len_eq, hmin, hγ_lip, ?_⟩
  exact eVariationOn_Icc_eq_of_lipschitz hL hγ_lip htotal

end Minimizer

end TauCeti.Manifold.Synge
