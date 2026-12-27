/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import Mathlib.Probability.Distributions.Geometric
import TauCeti.Data.Set.Pairwise
import TauCeti.MeasureTheory.Function.Lp.Atom

/-!
# Sequence spaces inside `Lᵖ` along disjoint sets

Let `s i` be pairwise disjoint measurable sets of finite positive measure. For `1 ≤ q < ∞`,
spreading the `i`-th coordinate of a sequence evenly over `s i` embeds the sequence space
`ℓ^q(ι; E)` isometrically into `L^q(μ; E)`: the sequence `x` goes to
`∑' i, μ(s i) ^ (-1 / q) • 1_(s i) x i`. On finite sums this is the norm formula
`TauCeti.norm_sum_indicatorConstLp` for indicator classes of disjoint sets; for sets of one common
measure `m` it says that `∑ i, 1_(s i) x i` has norm `m ^ (1 / q)` times the `ℓ^q` norm of `x`
(`TauCeti.eNorm_sum_indicatorConstLp_of_forall_measure_eq`). The series converges because its
partial sums are Cauchy exactly when the `q`-th powers of the coordinate norms are summable.

An atomless standard Borel probability space, such as the unit interval with Lebesgue measure,
has a sequence of disjoint sets of positive measure, so its `L^q` space contains an isometric copy
of `ℓ^q(ι; E)` for every countable index type `ι`. Together with the identity of `L^q`, this
gives the classical isometric embeddings of `L^q(0, 1)` and `ℓ^q` into `L^q(0, 1)`.

More generally, for `r < ∞` the scalar space `Lʳ(μ)` is infinite-dimensional exactly when `μ`
carries a sequence of pairwise disjoint measurable sets of finite positive measure. Their
indicators are linearly independent. Conversely, starting from the whole space, remove one set of
finite positive measure at a time from a measurable set `u` off which the vanishing classes still
form an infinite-dimensional space. A nonzero such class supplies a set `a ⊆ u` of finite positive
measure. If the classes living on `a` form a finite-dimensional space, remove `a`. Otherwise `a`
is not an atom, since the classes living on a finite atom are multiples of its indicator, so `a`
splits into two parts of positive measure, and one of them is removed while the classes living on
the other still form an infinite-dimensional space. So every infinite-dimensional `L^q`,
`1 ≤ q < ∞`, contains an isometric copy of `ℓ^q(ι; E)`, which is how sequence-space
counterexamples transfer to such spaces, for instance for the Fourier type of an
infinite-dimensional `L^q` fibre.

## Main definitions and results

* `TauCeti.eNorm_sum_indicatorConstLp_of_forall_measure_eq`: the norm of a finite sum of indicator
  classes of pairwise disjoint sets of equal measure, for `0 < q < ∞`.
* `TauCeti.disjointIndicatorₗᵢ`: the isometry `ℓ^q(ι; E) → L^q(μ; E)` attached to the sets
  `s i`, with `TauCeti.hasSum_disjointIndicatorₗᵢ` and `TauCeti.disjointIndicatorₗᵢ_single`.
* `TauCeti.exists_linearIsometry_lp_Lp_of_nullSingleton`: on an atomless standard Borel
  probability space, `ℓ^q(ι; E)` embeds isometrically into `L^q(μ; E)` for countable `ι`.
* `TauCeti.not_finiteDimensional_Lp_iff_exists_pairwise_disjoint`: for `r < ∞`, `Lʳ(μ)` is
  infinite-dimensional if and only if `μ` carries a sequence of pairwise disjoint measurable sets
  of finite positive measure.
* `TauCeti.exists_linearIsometry_lp_Lp_of_not_finiteDimensional`: if `L^q(μ)`, `1 ≤ q < ∞`, is
  infinite-dimensional, `ℓ^q(ι; E)` embeds isometrically into `L^q(μ; E)` for countable `ι`.
* `TauCeti.exists_norm_sum_smul_eq_of_not_finiteDimensional`: the finite form of the previous
  embedding, with no completeness assumption on `E` and for all `0 < q < ∞`: for every `n`, an
  infinite-dimensional `L^q(μ)` gives `n` vectors of `L^q(μ; E)` spanning `ℓ^q_n` isometrically.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {α 𝕜 ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {q : ℝ≥0∞} {s : ι → Set α}

/-- For `0 < q < ∞`, the extended `L^q` norm of a finite sum of indicator classes of pairwise
disjoint sets of one common finite measure `m` is `m ^ (1 / q)` times the `ℓ^q` norm of the
constants. -/
theorem eNorm_sum_indicatorConstLp_of_forall_measure_eq [Fintype ι] (hq₀ : q ≠ 0) (hq : q ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) {m : ℝ≥0∞} (hm : ∀ i, μ (s i) = m) (x : ι → E) :
    ‖∑ i, indicatorConstLp q (hs i) (hμs i) (x i)‖ₑ =
      m ^ (1 / q.toReal) * ENNReal.ofReal ‖WithLp.toLp q x‖ := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [eNorm_sum_indicatorConstLp hq₀ hq hs hμs hd]
  simp only [hm, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), PiLp.norm_eq_sum hq',
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq'.le]

/-- On sets of finite positive measure, the normalized indicator classes
`μ(s i) ^ (-1 / q) • 1_(s i) x i` of pairwise disjoint sets have `L^q` norm
`(∑ i ∈ t, ‖x i‖ ^ q) ^ (1 / q)` on every finite sum. -/
private theorem norm_sum_indicatorConstLp_normalized (hq₀ : q ≠ 0) (hq : q ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint s)) (t : Finset ι) (x : ι → E) :
    ‖∑ i ∈ t, indicatorConstLp q (hs i) (hμs i)
        (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • x i : E)‖ =
      (∑ i ∈ t, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  have hpos (i : ι) : 0 < μ.real (s i) ^ q.toReal⁻¹ :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (hμs₀ i) (hμs i)) _
  rw [← Finset.sum_coe_sort t, ← norm_toLp_smul_eq_norm_sum_indicatorConstLp hq₀ hq
    (fun i : t ↦ hs i) (fun i : t ↦ hμs i) (fun i j hij ↦ hd (Subtype.coe_injective.ne hij))
    (c := fun i : t ↦ algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹))
    (fun i ↦ by rw [norm_algebraMap', Real.norm_of_nonneg (hpos i).le]),
    PiLp.norm_eq_sum hq', ← Finset.sum_coe_sort t]
  simp [smul_smul, (hpos _).ne']

/-- The normalized indicator classes `μ(s i) ^ (-1 / q) • 1_(s i) f i` of an `ℓ^q` sequence `f`
along pairwise disjoint sets of finite positive measure are summable in `L^q`. -/
private theorem summable_indicatorConstLp_normalized [Fact (1 ≤ q)] [CompleteSpace E]
    (hq : q ≠ ∞) (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hμs₀ : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Function.onFun Disjoint s))
    (f : lp (fun _ : ι ↦ E) q) :
    Summable fun i ↦ indicatorConstLp q (hs i) (hμs i)
      (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E) := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := summable_iff_vanishing_norm.1 ((lp.memℓp f).summable hq')
    (ε ^ q.toReal) (by positivity)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have h := ht₀ t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h
  rw [norm_sum_indicatorConstLp_normalized (𝕜 := 𝕜) hq₀ hq hs hμs hμs₀ hd]
  calc (∑ i ∈ t, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal)
      < (ε ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h (by positivity)
    _ = ε := by rw [one_div, Real.rpow_rpow_inv hε.le hq'.ne']

variable (𝕜) in
/-- **Sequence spaces along disjoint sets.** For `1 ≤ q < ∞` and pairwise disjoint measurable
sets `s i` of finite positive measure, `x ↦ ∑' i, μ(s i) ^ (-1 / q) • 1_(s i) x i` is a linear
isometry from `ℓ^q(ι; E)` into `L^q(μ; E)`. -/
noncomputable def disjointIndicatorₗᵢ [Fact (1 ≤ q)] [CompleteSpace E] (hq : q ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint s)) :
    lp (fun _ : ι ↦ E) q →ₗᵢ[𝕜] Lp E q μ where
  toFun f := ∑' i, indicatorConstLp q (hs i) (hμs i)
    (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E)
  map_add' f g := by
    simp only [FunLike.coe_add, Pi.add_apply, smul_add, ← indicatorConstLp_add]
    exact (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).tsum_add
      (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd g)
  map_smul' a f := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_comm _ a, indicatorConstLp_smul (a := a),
      RingHom.id_apply]
    exact (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).tsum_const_smul a
  norm_map' f := by
    have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
    -- The norms of the partial sums converge both to the norm of the series and to `‖f‖`.
    have h₁ := (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).hasSum.norm
    have h₂ := (lp.hasSum_norm hq' f).rpow_const (p := 1 / q.toReal) (.inr (by positivity))
    simp only [norm_sum_indicatorConstLp_normalized (𝕜 := 𝕜) hq₀ hq hs hμs hμs₀ hd, one_div,
      Real.rpow_rpow_inv (norm_nonneg f) hq'.ne'] at h₁ h₂
    exact tendsto_nhds_unique h₁ h₂

section DisjointIndicator

variable [Fact (1 ≤ q)] [CompleteSpace E] (hq : q ≠ ∞) (hs : ∀ i, MeasurableSet (s i))
  (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Function.onFun Disjoint s))

/-- `TauCeti.disjointIndicatorₗᵢ` evaluates to the series of the normalized indicator classes. -/
theorem disjointIndicatorₗᵢ_apply (f : lp (fun _ : ι ↦ E) q) :
    disjointIndicatorₗᵢ 𝕜 hq hs hμs hμs₀ hd f =
      ∑' i, indicatorConstLp q (hs i) (hμs i)
        (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E) :=
  (rfl)

/-- The normalized indicator classes of an `ℓ^q` sequence sum unconditionally to its image under
`TauCeti.disjointIndicatorₗᵢ`. -/
theorem hasSum_disjointIndicatorₗᵢ (f : lp (fun _ : ι ↦ E) q) :
    HasSum (fun i ↦ indicatorConstLp q (hs i) (hμs i)
        (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E))
      (disjointIndicatorₗᵢ 𝕜 hq hs hμs hμs₀ hd f) :=
  (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).hasSum

/-- `TauCeti.disjointIndicatorₗᵢ` sends the sequence `lp.single q i x` to the indicator class of
`s i` with the value `μ(s i) ^ (-1 / q) • x`. -/
@[simp]
theorem disjointIndicatorₗᵢ_single [DecidableEq ι] (i : ι) (x : E) :
    disjointIndicatorₗᵢ 𝕜 hq hs hμs hμs₀ hd (lp.single q i x) =
      indicatorConstLp q (hs i) (hμs i) (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • x : E) := by
  rw [disjointIndicatorₗᵢ_apply, tsum_eq_single i fun j hj ↦ by simp [hj]]
  simp

end DisjointIndicator

variable (𝕜 E ι) in
/-- **Sequence spaces in `L^q` of an atomless space.** On an atomless standard Borel probability
space, for instance the unit interval with Lebesgue measure, and for `1 ≤ q < ∞`, the sequence
space `ℓ^q(ι; E)` over a countable index type embeds isometrically into `L^q(μ; E)`. -/
theorem exists_linearIsometry_lp_Lp_of_nullSingleton [StandardBorelSpace α]
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [Countable ι] [Fact (1 ≤ q)]
    [CompleteSpace E] (hq : q ≠ ∞) :
    Nonempty (lp (fun _ : ι ↦ E) q →ₗᵢ[𝕜] Lp E q μ) := by
  -- Pull back the singletons of a geometric law on `ℕ`, which all have positive mass.
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let r : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  have hr₀ : r ≠ 0 := fun h ↦ by simpa [r] using congrArg Subtype.val h
  have hr₁ : r ≠ 1 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [r] at this
  obtain ⟨T, hT⟩ :=
    Measure.exists_measurePreserving_of_nullSingleton μ (ProbabilityTheory.geometricMeasure r)
  have hs (i : ι) : MeasurableSet (T ⁻¹' {e i}) := hT.measurable (measurableSet_singleton _)
  have hμs (i : ι) : μ (T ⁻¹' {e i}) = ENNReal.ofReal ((1 - r) ^ e i * r) := by
    rw [hT.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      ProbabilityTheory.geometricMeasure_singleton hr₀]
  exact ⟨disjointIndicatorₗᵢ 𝕜 hq hs (fun i ↦ by simp [hμs])
    (fun i ↦ by simp [hμs, ProbabilityTheory.geometricMeasure_pos hr₀ hr₁])
    fun i j hij ↦ (Set.disjoint_singleton.2 (he.ne hij)).preimage T⟩

section InfiniteDimensional

omit [NormedAlgebra ℝ 𝕜]

/-- One step of the construction: inside a measurable set `u` off which the vanishing scalar `Lʳ`
classes form an infinite-dimensional space, there is a set of finite positive measure whose
removal from `u` keeps that space infinite-dimensional. -/
private theorem exists_subset_not_finiteDimensional_vanishingOn_compl_diff {r : ℝ≥0∞}
    (hr : r ≠ ∞) {u : Set α} (hu : MeasurableSet u)
    (h : ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ uᶜ)) :
    ∃ s ⊆ u, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞ ∧
      ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ (u \ s)ᶜ) := by
  set V : Set α → Submodule 𝕜 (Lp 𝕜 r μ) := fun u ↦ Lp.vanishingOn 𝕜 𝕜 r μ uᶜ
  replace h : ¬ FiniteDimensional 𝕜 (V u) := h
  -- Infinite dimension passes to larger sets, and to one of the two parts of a split.
  have hup {a b : Set α} (hab : a ⊆ b) (ha : ¬ FiniteDimensional 𝕜 (V a)) :
      ¬ FiniteDimensional 𝕜 (V b) := fun _ ↦
    ha (Submodule.finiteDimensional_of_le (Lp.vanishingOn_anti (Set.compl_subset_compl.2 hab)))
  have hsplit {a b : Set α} (hb : MeasurableSet b) (ha : ¬ FiniteDimensional 𝕜 (V a)) :
      ¬ FiniteDimensional 𝕜 (V (a \ b)) ∨ ¬ FiniteDimensional 𝕜 (V (a ∩ b)) :=
    Lp.not_finite_vanishingOn_compl_diff_or_inter hb.nullMeasurableSet ha
  -- A nonzero class vanishing off `u` lives on a subset `a` of finite positive measure.
  obtain ⟨f, hfV, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V u) fun h₀ ↦
    h (by rw [h₀]; infer_instance)
  obtain ⟨a, hau, ha, ha₀, hatop⟩ : ∃ a ⊆ u, MeasurableSet a ∧ μ a ≠ 0 ∧ μ a ≠ ∞ := by
    by_contra! hall
    have hfu := (Lp.memLp f).ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top hr
      hu.nullMeasurableSet fun t htu ht ↦ or_iff_not_imp_left.2 (hall t htu ht)
    rw [EventuallyEq, ae_restrict_iff' hu] at hfu
    refine hf₀ (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    filter_upwards [hfu, Lp.mem_vanishingOn_iff.1 hfV] with x hxu hxc
    by_cases hx : x ∈ u
    · exact hxu hx
    · exact hxc hx
  -- Either removing `a` keeps the dimension infinite, or the classes on `a` already have it.
  rcases hsplit ha h with hdiff | hinter
  · exact ⟨a, hau, ha, ha₀, hatop, hdiff⟩
  rw [Set.inter_eq_right.2 hau] at hinter
  -- Classes on an atom are multiples of its indicator, so `a` is not an atom and splits into two
  -- parts of positive measure, one of which carries an infinite-dimensional space.
  have hnatom : ¬ μ.IsAtom a := fun hatom ↦
    hinter (hatom.finiteDimensional_vanishingOn_compl hatop)
  obtain ⟨b, hba, hb, hb₀, hblt⟩ :=
    (Measure.IsAtom.not_isAtom_iff_exists ha (pos_iff_ne_zero.2 ha₀)).1 hnatom
  have hbtop : μ b ≠ ∞ := ne_top_of_le_ne_top hatop (measure_mono hba)
  rcases hsplit hb hinter with hdiff | hinter'
  · exact ⟨b, hba.trans hau, hb, hb₀.ne', hbtop, hup (Set.sdiff_subset_sdiff_left hau) hdiff⟩
  · rw [Set.inter_eq_right.2 hba] at hinter'
    refine ⟨a \ b, Set.sdiff_subset.trans hau, ha.diff hb, ?_,
      ne_top_of_le_ne_top hatop (measure_mono Set.sdiff_subset),
      hup (fun x hx ↦ ⟨hau (hba hx), fun hx' ↦ hx'.2 hx⟩) hinter'⟩
    rw [measure_sdiff hba hb.nullMeasurableSet hbtop]
    exact (tsub_pos_of_lt hblt).ne'

/-- An infinite-dimensional scalar `Lʳ`, `r < ∞`, gives a sequence of pairwise disjoint
measurable sets of finite positive measure: they are removed one at a time from a measurable set
off which the vanishing classes still form an infinite-dimensional space. -/
private theorem exists_pairwise_disjoint_of_not_finiteDimensional {r : ℝ≥0∞}
    (hr : r ≠ ∞) (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ)) :
    ∃ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) ∧ (∀ n, μ (s n) ≠ 0) ∧ (∀ n, μ (s n) ≠ ∞) ∧
      Pairwise (Function.onFun Disjoint s) := by
  obtain ⟨s, -, hs, hd⟩ := Set.exists_pairwise_disjoint_of_forall_exists_diff
    (P := fun u ↦ MeasurableSet u ∧ ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ uᶜ))
    (Q := fun s ↦ MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞) (u := Set.univ)
    ⟨MeasurableSet.univ, by
      rw [Set.compl_univ, Lp.vanishingOn_empty]
      exact fun _ ↦ h (Module.Finite.equiv Submodule.topEquiv)⟩
    fun u ⟨hu, hV⟩ ↦
      let ⟨s, hsu, hs, hs₀, hstop, hsV⟩ :=
        exists_subset_not_finiteDimensional_vanishingOn_compl_diff hr hu hV
      ⟨s, hsu, ⟨hs, hs₀, hstop⟩, hu.diff hs, hsV⟩
  exact ⟨s, fun n ↦ (hs n).1, fun n ↦ (hs n).2.1, fun n ↦ (hs n).2.2, hd⟩

/-- **Infinite-dimensional `Lʳ` spaces.** For `r < ∞`, the scalar space `Lʳ(μ)` is
infinite-dimensional exactly when `μ` carries a sequence of pairwise disjoint measurable sets of
finite positive measure. -/
theorem not_finiteDimensional_Lp_iff_exists_pairwise_disjoint {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ) ↔ ∃ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) ∧
      (∀ n, μ (s n) ≠ 0) ∧ (∀ n, μ (s n) ≠ ∞) ∧ Pairwise (Function.onFun Disjoint s) :=
  ⟨exists_pairwise_disjoint_of_not_finiteDimensional hr, fun ⟨_, hs, hs₀, hstop, hd⟩ ↦
    not_finiteDimensional_Lp_of_pairwise_disjoint hs hstop hs₀ hd⟩

end InfiniteDimensional

variable (E ι) in
/-- **Sequence spaces in an infinite-dimensional `L^q`.** For `1 ≤ q < ∞`, if the scalar space
`L^q(μ)` is infinite-dimensional, then for every countable index type `ι` the sequence space
`ℓ^q(ι; E)` embeds isometrically into `L^q(μ; E)`, along normalized indicators of pairwise
disjoint sets of finite positive measure. -/
theorem exists_linearIsometry_lp_Lp_of_not_finiteDimensional [Countable ι] [Fact (1 ≤ q)]
    [CompleteSpace E] (hq : q ≠ ∞) (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 q μ)) :
    Nonempty (lp (fun _ : ι ↦ E) q →ₗᵢ[𝕜] Lp E q μ) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨s, hs, hs₀, hstop, hd⟩ := (not_finiteDimensional_Lp_iff_exists_pairwise_disjoint
    hq).1 h
  exact ⟨disjointIndicatorₗᵢ 𝕜 hq (fun i ↦ hs (e i)) (fun i ↦ hstop (e i)) (fun i ↦ hs₀ (e i))
    fun i j hij ↦ hd (he.ne hij)⟩

/-- **Copies of `ℓʳₙ` in an infinite-dimensional `Lʳ`.** For `0 < r < ∞`, if the scalar space
`Lʳ(μ)` is infinite-dimensional and `E` is nonzero, then for every `n` the Bochner space
`Lʳ(μ; E)` contains `n` vectors spanning `ℓʳₙ` isometrically: `‖∑ i, c i • y i‖` is the `ℓʳ` norm
of `c` for every scalar tuple `c`. The vectors are normalized indicators of pairwise disjoint sets
of finite positive measure times a common unit vector of `E`; `E` need not be complete. -/
theorem exists_norm_sum_smul_eq_of_not_finiteDimensional [Nontrivial E] {r : ℝ≥0∞}
    (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ)) (hr₀ : r ≠ 0) (hr : r ≠ ∞) (n : ℕ) :
    ∃ y : Fin n → Lp E r μ, ∀ c : Fin n → 𝕜, ‖∑ i, c i • y i‖ = ‖WithLp.toLp r c‖ := by
  obtain ⟨A, hA, hA₀, hA₁, hd⟩ := (not_finiteDimensional_Lp_iff_exists_pairwise_disjoint hr).1 h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- Spread the unit vector `u = ‖v‖⁻¹ v` over `A i`, normalized by `μ(A i) ^ (-1 / r)`.
  set u : E := algebraMap ℝ 𝕜 ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
  refine ⟨fun i ↦ indicatorConstLp r (hA i) (hA₁ i)
    (algebraMap ℝ 𝕜 (μ.real (A i) ^ r.toReal⁻¹)⁻¹ • u), fun c ↦ ?_⟩
  simp_rw [← indicatorConstLp_smul, smul_comm (c _)]
  rw [norm_sum_indicatorConstLp_normalized (𝕜 := 𝕜) hr₀ hr (fun i : Fin n ↦ hA i)
    (fun i ↦ hA₁ i) (fun i ↦ hA₀ i) (hd.comp_of_injective Fin.val_injective),
    PiLp.norm_eq_sum (ENNReal.toReal_pos hr₀ hr)]
  simp [norm_smul, hu]

end TauCeti
