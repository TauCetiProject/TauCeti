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
import TauCeti.MeasureTheory.Function.Lp.Atom
import TauCeti.MeasureTheory.Function.Lp.VanishingOn

/-!
# Sequence spaces inside `Lᵖ` along disjoint sets

Let `s i` be pairwise disjoint measurable sets of finite positive measure. For `1 ≤ q < ∞`,
spreading the `i`-th coordinate of a sequence evenly over `s i` embeds the sequence space
`ℓ^q(ι; E)` isometrically into `L^q(μ; E)`: the sequence `x` goes to
`∑' i, μ(s i) ^ (-1 / q) • 1_(s i) x i`. On finite sums this is the norm formula
`TauCeti.norm_sum_indicatorConstLp` for indicator classes of disjoint sets, and the series
converges because its partial sums are Cauchy exactly when the `q`-th powers of the coordinate
norms are summable.

An atomless standard Borel probability space, such as the unit interval with Lebesgue measure,
has a sequence of disjoint sets of positive measure, so its `L^q` space contains an isometric copy
of `ℓ^q(ι; E)` for every countable index type `ι`. Together with the identity of `L^q`, this
gives the classical isometric embeddings of `L^q(0, 1)` and `ℓ^q` into `L^q(0, 1)`.

More generally, for `0 < r < ∞` the scalar space `Lʳ(μ)` is infinite-dimensional exactly when `μ`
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

* `TauCeti.disjointIndicatorₗᵢ`: the isometry `ℓ^q(ι; E) → L^q(μ; E)` attached to the sets
  `s i`, with `TauCeti.hasSum_disjointIndicatorₗᵢ` and `TauCeti.disjointIndicatorₗᵢ_single`.
* `TauCeti.exists_linearIsometry_lp_Lp_of_nullSingleton`: on an atomless standard Borel
  probability space, `ℓ^q(ι; E)` embeds isometrically into `L^q(μ; E)` for countable `ι`.
* `TauCeti.not_finiteDimensional_Lp_iff_exists_pairwise_disjoint`: for `0 < r < ∞`, `Lʳ(μ)` is
  infinite-dimensional if and only if `μ` carries a sequence of pairwise disjoint measurable sets
  of finite positive measure.
* `TauCeti.exists_linearIsometry_lp_Lp_of_not_finiteDimensional`: if `L^q(μ)`, `1 ≤ q < ∞`, is
  infinite-dimensional, `ℓ^q(ι; E)` embeds isometrically into `L^q(μ; E)` for countable `ι`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {α 𝕜 ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {q : ℝ≥0∞} {s : ι → Set α}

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
  rw [← Finset.sum_coe_sort t, norm_sum_indicatorConstLp hq₀ hq (fun i : t ↦ hs i)
    (fun i : t ↦ hμs i) (fun i j hij ↦ hd (Subtype.coe_injective.ne hij)), ← Finset.sum_coe_sort t]
  congr 2 with i
  have hpos : 0 < μ.real (s i) := ENNReal.toReal_pos (hμs₀ i) (hμs i)
  rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow (by positivity),
    Real.rpow_inv_rpow hpos.le hq'.ne', ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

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
    simp only [lp.coeFn_add, Pi.add_apply, smul_add, ← indicatorConstLp_add]
    exact (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).tsum_add
      (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd g)
  map_smul' a f := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_comm _ a, indicatorConstLp_smul (a := a),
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

/-- The scalar `Lʳ` classes vanishing off an atom of finite measure are the multiples of its
indicator, so they form a finite-dimensional space. -/
private theorem finiteDimensional_vanishingOn_compl_of_isAtom {r : ℝ≥0∞} {a : Set α}
    (ha : μ.IsAtom a) (hatop : μ a ≠ ∞) : FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ aᶜ) :=
  Submodule.finiteDimensional_of_le
    (S₂ := 𝕜 ∙ indicatorConstLp r ha.measurableSet hatop (1 : 𝕜)) fun g hg ↦ by
      obtain ⟨c, rfl⟩ :=
        Lp.exists_eq_indicatorConstLp_of_isAtom ha hatop (Lp.mem_vanishingOn_iff.1 hg)
      exact Submodule.mem_span_singleton.2 ⟨c, (indicatorConstLp_eq_smul_one _ hatop c).symm⟩

/-- One step of the construction: inside a measurable set `u` off which the vanishing scalar `Lʳ`
classes form an infinite-dimensional space, there is a set of finite positive measure whose
removal from `u` keeps that space infinite-dimensional. -/
private theorem exists_subset_not_finiteDimensional_vanishingOn_compl_diff {r : ℝ≥0∞}
    (hr₀ : r ≠ 0) (hr : r ≠ ∞) {u : Set α} (hu : MeasurableSet u)
    (h : ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ uᶜ)) :
    ∃ s ⊆ u, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞ ∧
      ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ (u \ s)ᶜ) := by
  set V : Set α → Submodule 𝕜 (Lp 𝕜 r μ) := fun u ↦ Lp.vanishingOn 𝕜 𝕜 r μ uᶜ with hV
  replace h : ¬ FiniteDimensional 𝕜 (V u) := h
  -- Infinite dimension passes to larger sets, and to one of the two parts of a split.
  have hup {a b : Set α} (hab : a ⊆ b) (ha : ¬ FiniteDimensional 𝕜 (V a)) :
      ¬ FiniteDimensional 𝕜 (V b) := fun _ ↦
    ha (Submodule.finiteDimensional_of_le (Lp.vanishingOn_anti (Set.compl_subset_compl.2 hab)))
  have hsplit {a b : Set α} (hb : MeasurableSet b) (ha : ¬ FiniteDimensional 𝕜 (V a)) :
      ¬ FiniteDimensional 𝕜 (V (a \ b)) ∨ ¬ FiniteDimensional 𝕜 (V (a ∩ b)) := by
    by_contra! hfin
    obtain ⟨h₁, h₂⟩ := hfin
    have hab : V a = V (a \ b) ⊔ V (a ∩ b) := by
      simp only [hV, Set.sdiff_eq, Set.compl_inter, compl_compl]
      exact (Lp.vanishingOn_union_sup_vanishingOn_union_compl hb).symm
    exact ha (by rw [hab]; infer_instance)
  -- A nonzero class vanishing off `u` lives on a subset `a` of finite positive measure.
  obtain ⟨f, hfV, hf₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V u) fun h₀ ↦
    h (by rw [h₀]; infer_instance)
  obtain ⟨a, hau, ha, ha₀, hatop⟩ : ∃ a ⊆ u, MeasurableSet a ∧ μ a ≠ 0 ∧ μ a ≠ ∞ := by
    by_contra! hall
    have hfu := (Lp.memLp f).ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top hr₀ hr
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
    hinter (finiteDimensional_vanishingOn_compl_of_isAtom hatom hatop)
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

/-- An infinite-dimensional scalar `Lʳ`, `0 < r < ∞`, gives a sequence of pairwise disjoint
measurable sets of finite positive measure: they are removed one at a time from a measurable set
off which the vanishing classes still form an infinite-dimensional space. -/
private theorem exists_pairwise_disjoint_of_not_finiteDimensional {r : ℝ≥0∞} (hr₀ : r ≠ 0)
    (hr : r ≠ ∞) (h : ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ)) :
    ∃ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) ∧ (∀ n, μ (s n) ≠ 0) ∧ (∀ n, μ (s n) ≠ ∞) ∧
      Pairwise (Function.onFun Disjoint s) := by
  let P : Set α → Prop := fun u ↦
    MeasurableSet u ∧ ¬ FiniteDimensional 𝕜 (Lp.vanishingOn 𝕜 𝕜 r μ uᶜ)
  have step (u : {u // P u}) :=
    exists_subset_not_finiteDimensional_vanishingOn_compl_diff hr₀ hr u.property.1 u.property.2
  choose S hSu hS hS₀ hStop hSV using step
  have huniv : P Set.univ := ⟨MeasurableSet.univ, by
    rw [Set.compl_univ, Lp.vanishingOn_empty]
    exact fun _ ↦ h (Module.Finite.equiv Submodule.topEquiv)⟩
  let U : ℕ → {u // P u} := fun n ↦
    Nat.rec ⟨Set.univ, huniv⟩ (fun _ u ↦ ⟨u.val \ S u, u.property.1.diff (hS u), hSV u⟩) n
  have hsucc (n : ℕ) : (U (n + 1)).val = (U n).val \ S (U n) := rfl
  have hU : Antitone fun n ↦ (U n).val :=
    antitone_nat_of_succ_le fun n ↦ (hsucc n).trans_subset Set.sdiff_subset
  refine ⟨fun n ↦ S (U n), fun _ ↦ hS _, fun _ ↦ hS₀ _, fun _ ↦ hStop _,
    (pairwise_disjoint_on _).2 fun m n hmn ↦ Set.disjoint_left.2 fun x hxm hxn ↦ ?_⟩
  -- `S (U n) ⊆ U n ⊆ U (m + 1) = U m \ S (U m)` for `m < n`.
  have hx : x ∈ (U (m + 1)).val := hU (Nat.succ_le_of_lt hmn) (hSu _ hxn)
  rw [hsucc] at hx
  exact hx.2 hxm

/-- **Infinite-dimensional `Lʳ` spaces.** For `0 < r < ∞`, the scalar space `Lʳ(μ)` is
infinite-dimensional exactly when `μ` carries a sequence of pairwise disjoint measurable sets of
finite positive measure. -/
theorem not_finiteDimensional_Lp_iff_exists_pairwise_disjoint {r : ℝ≥0∞} (hr₀ : r ≠ 0)
    (hr : r ≠ ∞) :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 r μ) ↔ ∃ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) ∧
      (∀ n, μ (s n) ≠ 0) ∧ (∀ n, μ (s n) ≠ ∞) ∧ Pairwise (Function.onFun Disjoint s) :=
  ⟨exists_pairwise_disjoint_of_not_finiteDimensional hr₀ hr, fun ⟨_, hs, hs₀, hstop, hd⟩ ↦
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
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq).1 h
  exact ⟨disjointIndicatorₗᵢ 𝕜 hq (fun i ↦ hs (e i)) (fun i ↦ hstop (e i)) (fun i ↦ hs₀ (e i))
    fun i j hij ↦ hd (he.ne hij)⟩

end TauCeti
