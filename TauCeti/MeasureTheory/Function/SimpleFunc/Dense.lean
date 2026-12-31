/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.One
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Uniform approximation by simple functions

Mathlib's `MeasureTheory.SimpleFunc.approxOn f hf s y₀ h₀` is a sequence of simple functions with
values in `s` converging pointwise to a measurable function `f` whose values lie in the closure of
the separable set `s` (`MeasureTheory.SimpleFunc.tendsto_approxOn`). When `s` is totally bounded
the convergence is uniform: finitely many points of the dense sequence underlying `approxOn`
already form an `ε`-net of `closure s`, and from then on every approximant is within `ε` of `f`.

Thus a measurable function with totally bounded range, such as a bounded measurable function into
a finite-dimensional normed space, is a uniform limit of measurable finite-range functions whose
values stay in any prescribed totally bounded set containing its range. This is the
approximation behind integration of bounded measurable functions against projection-valued
measures, where uniform rather than pointwise control is needed. It also shows that simple
functions are dense in `L∞` with values in a proper normed group, such as a finite-dimensional
normed space, for any measure: an essentially bounded function has a bounded measurable
representative.

## Main statements

* `MeasureTheory.SimpleFunc.tendstoUniformlyOn_nearestPt` — nearest-point projections onto the
  initial segments of a sequence converge uniformly to the identity on every totally bounded set
  in the closure of the sequence.
* `MeasureTheory.SimpleFunc.tendstoUniformly_approxOn` — for totally bounded `s`, the simple
  approximants `approxOn f hf s y₀ h₀ n` converge to `f` uniformly.
* `MeasureTheory.SimpleFunc.toLpTop μ 𝕜`, `MeasureTheory.SimpleFunc.toLpTop_one`: the class in
  `L∞(μ)` of a simple function as a linear map, sending the constant simple function `1` to `1`.
* `MeasureTheory.SimpleFunc.denseRange_toLpTop` — simple functions are dense in `L∞` with values
  in a proper normed group.
* `MeasureTheory.SimpleFunc.memLp_of_support_subset` — a simple function supported in a set of
  finite measure lies in every `Lᵖ`.
* `MeasureTheory.SimpleFunc.integrable_toLp` — the class in `Lᵖ`, `p < ∞`, of a simple
  function is integrable.
* `MeasureTheory.SimpleFunc.eLpNorm_eq_top_of_not_memLp` — a simple function outside `Lᵖ` for one
  exponent `p` has infinite `L^q` norm for every `0 < q < ∞`.
* `MeasureTheory.Lp.simpleFunc.memLp_toSimpleFunc_of_ne_top` — a simple function of `Lᵖ`,
  `p < ∞`, lies in every `Lʳ`.
* `MeasureTheory.Lp.simpleFunc.memLp_of_ne_top` — the same statement for the function itself.
* `MeasureTheory.Lp.dense_setOf_memLp` — for `1 ≤ p < ∞`, the functions of `Lᵖ` that also lie in
  `Lʳ` are dense in `Lᵖ`.
* `MeasureTheory.Lp.dense_setOf_memLp_and_memLp` — the functions of `Lᵖ` that lie in
  `L^{p₀} ∩ L^{p₁}` are dense in `Lᵖ` for `1 ≤ p < ∞`, and are all of `Lᵖ` for `p₀ = p₁ = p = ∞`.
* `MeasureTheory.Lp.continuousLinearMap_ext_of_memLp` — two continuous semilinear maps out of
  `Lᵖ` that agree on `Lᵖ ∩ Lʳ` are equal, for every `r` if `p < ∞` and for `r = ∞` if `p = ∞`.
* `MeasureTheory.SimpleFunc.eNorm_approxOn_zero_le` — the simple approximants based at `0` of a
  measurable function `φ` into a seminormed group are bounded in norm by `2 ‖φ‖`.
* `MeasureTheory.SimpleFunc.tendsto_eLpNorm_approxOn_range` — for `p < ∞`, the `Lᵖ` norms of the
  simple approximants of a measurable function converge to its `Lᵖ` norm, finite or not.
* `MeasureTheory.MemLp.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm` — a function in `Lʳ`,
  `r < ∞`, is the limit in `Lʳ` of simple functions whose `Lᵖ` norms converge to its own for every
  exponent `p`.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory.SimpleFunc

variable {α β : Type*} [MeasurableSpace α] [PseudoEMetricSpace α] [OpensMeasurableSpace α]

/-- The nearest-point projections `nearestPt e N` onto `{e 0, …, e N}` converge to the identity
uniformly on every totally bounded set contained in the closure of the range of `e`. -/
theorem tendstoUniformlyOn_nearestPt {e : ℕ → α} {S : Set α} (hS : TotallyBounded S)
    (hSe : S ⊆ closure (range e)) :
    TendstoUniformlyOn (fun N ↦ ⇑(nearestPt e N)) id atTop S := by
  refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨t, htS, ht, hSt⟩ := EMetric.totallyBounded_iff'.1 hS (ε / 2) (ENNReal.half_pos hε.ne')
  -- each point `z` of the finite `ε / 2`-net is within `ε / 2` of some `e k`; once `N ≥ k`, the
  -- nearest point to any `y` within `ε / 2` of `z` is at least as close to `y` as `e k` is
  have hnet : ∀ z ∈ t, ∀ᶠ N in atTop, ∀ y ∈ Metric.eball z (ε / 2),
      edist y (nearestPt e N y) < ε := by
    intro z hz
    obtain ⟨-, ⟨k, rfl⟩, hk⟩ :=
      EMetric.mem_closure_iff.1 (hSe (htS hz)) (ε / 2) (ENNReal.half_pos hε.ne')
    filter_upwards [eventually_ge_atTop k] with N hN y hy
    calc edist y (nearestPt e N y) = edist (nearestPt e N y) y := edist_comm _ _
      _ ≤ edist (e k) y := edist_nearestPt_le e y hN
      _ ≤ edist (e k) z + edist z y := edist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        gcongr
        · rwa [edist_comm]
        · rwa [edist_comm, ← Metric.mem_eball]
      _ = ε := ENNReal.add_halves ε
  filter_upwards [(eventually_all_finite ht).2 hnet] with N hN y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hSt hy)
  exact hN z hz y hyz

variable [MeasurableSpace β]

/-- If `s` is totally bounded, the simple approximants `approxOn f hf s y₀ h₀ n` of a measurable
function `f` with values in the closure of `s` converge to `f` uniformly. -/
theorem tendstoUniformly_approxOn {f : β → α} (hf : Measurable f) {s : Set α} {y₀ : α}
    (h₀ : y₀ ∈ s) [SeparableSpace s] (hs : TotallyBounded s) (hfs : ∀ x, f x ∈ closure s) :
    TendstoUniformly (fun n ↦ ⇑(approxOn f hf s y₀ h₀ n)) f atTop := by
  have : Nonempty s := ⟨⟨y₀, h₀⟩⟩
  -- the points used by `approxOn` are `y₀` followed by the dense sequence of `s`
  have hsub : closure s ⊆ closure (range fun k ↦ (Nat.casesOn k y₀ ((↑) ∘ denseSeq s) : α)) := by
    rw [Nat.range_casesOn, range_comp]
    exact closure_minimal ((Subtype.dense_iff.1 (denseRange_denseSeq s)).trans
      (closure_mono subset_union_right)) isClosed_closure
  rw [← tendstoUniformlyOn_univ]
  simpa only [approxOn, coe_comp, Function.id_comp] using
    ((tendstoUniformlyOn_nearestPt hs.closure hsub).comp f).mono fun x _ ↦ hfs x

end MeasureTheory.SimpleFunc

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace SimpleFunc

variable {𝕜 E : Type*} [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

variable (μ 𝕜) in
/-- The class in `L∞(μ)` of a simple function, as a linear map. This is Mathlib's
`MeasureTheory.SimpleFunc.toLp` at exponent `∞`, where every simple function is essentially
bounded whatever the measure. -/
noncomputable def toLpTop : SimpleFunc α E →ₗ[𝕜] Lp E ∞ μ where
  toFun f := (f.memLp_top μ).toLp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The class of a simple function in `L∞` is almost everywhere the function. -/
theorem coeFn_toLpTop (f : SimpleFunc α E) : toLpTop μ 𝕜 f =ᵐ[μ] f :=
  MemLp.coeFn_toLp (f.memLp_top μ)

/-- The class in `L∞` of the constant simple function `1` is `1`. -/
@[simp]
theorem toLpTop_one {𝕜 E : Type*} [NormedAddCommGroup E] [One E]
    [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
    toLpTop μ 𝕜 (1 : SimpleFunc α E) = 1 :=
  Lp.ext <| by
    filter_upwards [coeFn_toLpTop (μ := μ) (𝕜 := 𝕜) (1 : SimpleFunc α E),
      Lp.coeFn_one (E := E) (μ := μ)] with x h₁ h₂
    rw [h₁, FunLike.coe_one, h₂]

/-- Simple functions are dense in `L∞` with values in a proper normed group, such as a
finite-dimensional normed space, for any measure: an essentially bounded function has a bounded
measurable representative, which is a uniform limit of simple functions. -/
theorem denseRange_toLpTop [ProperSpace E] :
    DenseRange (toLpTop μ 𝕜 : SimpleFunc α E →ₗ[𝕜] Lp E ∞ μ) := by
  borelize E
  intro φ
  set C := ‖φ‖
  -- A measurable representative of `φ`, replaced by `0` where it exceeds the bound `C`.
  have hφ := Lp.aestronglyMeasurable φ
  have hg : Measurable (hφ.mk φ) := hφ.stronglyMeasurable_mk.measurable
  set f : α → E := fun x => if ‖hφ.mk φ x‖ ≤ C then hφ.mk φ x else 0
  have hf : Measurable f := hg.ite (measurableSet_le hg.norm measurable_const) measurable_const
  have hfC (x : α) : f x ∈ Metric.closedBall (0 : E) C := by
    simp only [f, mem_closedBall_zero_iff]
    split_ifs with h
    exacts [h, norm_zero.le.trans (norm_nonneg φ)]
  have hφf : φ =ᵐ[μ] f := by
    filter_upwards [hφ.ae_eq_mk, Lp.ae_norm_le_norm_top φ] with x h hx
    exact h.trans (ite_eq_left (h ▸ hx)).symm
  -- The simple approximants of `f` converge to it uniformly.
  have h₀ : (0 : E) ∈ Metric.closedBall 0 C := Metric.mem_closedBall_self (norm_nonneg φ)
  have hunif := tendstoUniformly_approxOn hf h₀ (isCompact_closedBall (0 : E) C).totallyBounded
    fun x => subset_closure (hfC x)
  refine mem_closure_of_tendsto (b := atTop) (f := fun n => toLpTop μ 𝕜 (approxOn f hf _ 0 h₀ n)) ?_
    (Eventually.of_forall fun n => Set.mem_range_self _)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (Lp.norm_le_of_ae_bound_top (by positivity) ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (toLpTop μ 𝕜 (approxOn f hf _ 0 h₀ n)) φ,
    coeFn_toLpTop (μ := μ) (𝕜 := 𝕜) (approxOn f hf _ 0 h₀ n), hφf] with x hsub hx hφx
  rw [hsub, Pi.sub_apply, hx, hφx, ← dist_eq_norm, dist_comm]
  exact (hN n hn x).le

/-- A simple function supported in a set of finite measure lies in `Lᵖ` for every exponent. -/
theorem memLp_of_support_subset {p : ℝ≥0∞} {f : SimpleFunc α E} {T : Set α}
    (hfT : Function.support f ⊆ T) (hμT : μ T ≠ ∞) : MemLp f p μ :=
  memLp_of_finite_measure_preimage p fun w hw ↦ by
    have hwT : f ⁻¹' {w} ⊆ T := fun x hx ↦ hfT fun h ↦ hw ((mem_singleton_iff.1 hx).symm.trans h)
    exact (measure_mono hwT).trans_lt hμT.lt_top

/-- The class in `Lᵖ`, `p < ∞`, of a simple function is integrable: a simple function in `Lᵖ`
has support of finite measure. -/
theorem integrable_toLp {p : ℝ≥0∞} {f : SimpleFunc α E} (hp : p ≠ ∞)
    (hf : MemLp f p μ) : Integrable (hf.toLp f) μ :=
  ((memLp_iff_integrable hp).1 hf).congr hf.coeFn_toLp.symm

/-- A simple function outside `Lᵖ` for one exponent `p` has infinite `L^q` norm for every
`0 < q < ∞`. -/
theorem eLpNorm_eq_top_of_not_memLp {p q : ℝ≥0∞} {f : SimpleFunc α E} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hf : ¬MemLp f p μ) : eLpNorm f q μ = ∞ := by
  by_contra h
  refine hf ?_
  rcases eq_or_ne p ∞ with rfl | hp
  · exact f.memLp_top μ
  exact (SimpleFunc.memLp_iff hp).2
    ((SimpleFunc.memLp_iff hq).1 ((memLp_iff_eLpNorm_of_ne_zero hq0).2 (Ne.lt_top h)))

end SimpleFunc

/-- A simple function of `Lᵖ`, `p < ∞`, has support of finite measure, so it lies in every
`Lʳ`. -/
theorem Lp.simpleFunc.memLp_toSimpleFunc_of_ne_top {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) (r : ℝ≥0∞) (f : Lp.simpleFunc E p μ) :
    MemLp (Lp.simpleFunc.toSimpleFunc f) r μ :=
  SimpleFunc.memLp_of_finite_measure_preimage r <|
    SimpleFunc.measure_preimage_lt_top_of_memLp hp _ (Lp.simpleFunc.memLp f)

/-- A simple function of `Lᵖ`, `p < ∞`, lies in every `Lʳ` as a function. -/
theorem Lp.simpleFunc.memLp_of_ne_top {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (hp : p ≠ ∞) (r : ℝ≥0∞) (f : Lp.simpleFunc E p μ) :
    MemLp (f : α → E) r μ :=
  (memLp_toSimpleFunc_of_ne_top hp r f).ae_eq (toSimpleFunc_eq_toFun f)

/-- For `1 ≤ p < ∞`, the functions of `Lᵖ` that also lie in `Lʳ` are dense in `Lᵖ`: they contain
the simple functions. -/
theorem Lp.dense_setOf_memLp {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (r : ℝ≥0∞) : Dense {f : Lp E p μ | MemLp f r μ} :=
  (Lp.simpleFunc.denseRange hp).mono <| range_subset_iff.2 <|
    Lp.simpleFunc.memLp_of_ne_top hp r

/-- The `Lᵖ` functions lying in `L^{p₀} ∩ L^{p₁}` are dense in `Lᵖ` when `p < ∞`, and they are all
of `Lᵖ` when `p₀ = p₁ = p = ∞`. -/
theorem Lp.dense_setOf_memLp_and_memLp {E : Type*} [NormedAddCommGroup E] {p p₀ p₁ : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞ ∨ p₀ = ∞ ∧ p₁ = ∞) :
    Dense {f : Lp E p μ | MemLp f p₀ μ ∧ MemLp f p₁ μ} := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨rfl, rfl⟩ := hp.resolve_left (· rfl)
    exact dense_univ.mono fun f _ ↦ ⟨Lp.memLp f, Lp.memLp f⟩
  · -- A simple function in `Lᵖ` lies in every Lebesgue space.
    refine (Lp.simpleFunc.denseRange hp_top).mono ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨Lp.simpleFunc.memLp_of_ne_top hp_top p₀ g, Lp.simpleFunc.memLp_of_ne_top hp_top p₁ g⟩

/-- Two continuous semilinear maps out of `Lᵖ`, `1 ≤ p ≤ ∞`, that agree on `Lᵖ ∩ Lʳ` are equal,
for every `r` if `p < ∞` and for `r = ∞` if `p = ∞`. For `p < ∞` the simple functions of `Lᵖ` lie
in `Lʳ` and are dense in `Lᵖ`; for `p = r = ∞` the intersection is all of `Lᵖ`. -/
theorem Lp.continuousLinearMap_ext_of_memLp {𝕜 R E G : Type*} [NormedRing 𝕜] [Semiring R]
    {σ : 𝕜 →+* R} [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [AddCommMonoid G]
    [Module R G] [TopologicalSpace G] [T2Space G] {p r : ℝ≥0∞} [Fact (1 ≤ p)]
    (hr : p = ∞ → r = ∞) {S S' : Lp E p μ →SL[σ] G}
    (h : ∀ f : Lp E p μ, MemLp f r μ → S f = S' f) : S = S' := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain rfl := hr rfl
    exact ContinuousLinearMap.ext fun f => h f (Lp.memLp f)
  · exact DFunLike.coe_injective <|
      S.continuous.ext_on (Lp.dense_setOf_memLp hp r) S'.continuous fun f hf => h f hf

section ApproxOnNorm

open scoped Topology

variable {E : Type*} {p r : ℝ≥0∞}

/-- The simple approximants of `φ` based at `0` are bounded in norm by `2 ‖φ‖`. This is Mathlib's
`MeasureTheory.SimpleFunc.norm_approxOn_zero_le` in a seminormed group. -/
theorem SimpleFunc.eNorm_approxOn_zero_le [SeminormedAddGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : α → E} (hφ : Measurable φ) {s : Set E} (h₀ : (0 : E) ∈ s)
    [SeparableSpace s] (x : α) (n : ℕ) :
    ‖SimpleFunc.approxOn φ hφ s 0 h₀ n x‖ₑ ≤ 2 * ‖φ x‖ₑ := by
  simpa [two_mul, eNorm_eq_nnNorm] using SimpleFunc.edist_approxOn_y0_le hφ h₀ x n

/-- For measurable `φ` and `p < ∞`, the `Lᵖ` norms of the simple approximants of `φ` converge to
that of `φ`, which may be infinite. In the limit they are at least `‖φ‖_p` by Fatou's lemma. For
`φ ∈ Lᵖ` and `p ≠ 0` they are at most `‖φ‖_p` by dominated convergence: the approximants converge
to `φ` pointwise and are bounded in norm by `2 ‖φ‖`. -/
theorem SimpleFunc.tendsto_eLpNorm_approxOn_range [SeminormedAddGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {φ : α → E} (hφ : Measurable φ)
    [SeparableSpace (range φ ∪ {0} : Set E)] (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (SimpleFunc.approxOn φ hφ (range φ ∪ {0}) 0 (by simp) n) p μ) atTop
      (𝓝 (eLpNorm φ p μ)) := by
  set g : ℕ → SimpleFunc α E := fun n ↦ SimpleFunc.approxOn φ hφ (range φ ∪ {0}) 0 (by simp) n
  have hg (x : α) : Tendsto (fun n ↦ g n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hφ (by simp) (subset_closure (by simp))
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) μ := (g n).aestronglyMeasurable
  have hφm : AEStronglyMeasurable φ μ := aestronglyMeasurable_of_tendsto_ae _ hgm (.of_forall hg)
  refine tendsto_of_le_liminf_of_limsup_le
    (Lp.eLpNorm_lim_le_liminf_eLpNorm hgm φ hφm (.of_forall hg)) ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · exact limsup_le_of_le (h := .of_forall fun n ↦
      (eLpNorm_exponent_zero (hgm n)).trans_le zero_le)
  by_cases hφp : MemLp φ p μ
  swap
  · exact le_top.trans_eq
      (top_unique (not_lt.1 ((memLp_iff_eLpNorm_of_ne_zero hp0).not.1 hφp))).symm
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hle (n : ℕ) (x : α) : ‖g n x‖ₑ ≤ 2 * ‖φ x‖ₑ :=
    SimpleFunc.eNorm_approxOn_zero_le hφ (by simp) x n
  have h2 : (2 : ℝ≥0∞) ^ p.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp'.le ENNReal.ofNat_ne_top
  have hfin : ∫⁻ x, (2 * ‖φ x‖ₑ) ^ p.toReal ∂μ ≠ ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le]
    rw [lintegral_const_mul' _ _ h2]
    exact ENNReal.mul_ne_top h2
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hφp.eLpNorm_lt_top).ne
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ ‖g n x‖ₑ ^ p.toReal) (fun x ↦ (2 * ‖φ x‖ₑ) ^ p.toReal)
    (fun n ↦ (g n).measurable.eNorm.pow_const _)
    (fun n ↦ .of_forall fun x ↦ ENNReal.rpow_le_rpow (hle n x) hp'.le) hfin
    (.of_forall fun x ↦ (hg x).eNorm.ennrpow_const _)
  refine (Tendsto.limsup_eq ?_).le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hφm]
  exact (h.ennrpow_const (1 / p.toReal)).congr fun n ↦
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hgm n)).symm

/-- A function `f ∈ Lʳ`, `r < ∞`, is the limit in `Lʳ` of simple functions `gₙ ∈ Lʳ` whose `Lᵖ`
norms converge to that of `f` for every exponent `p` at once; this includes `p = ∞` and
`‖f‖_p = ∞`. The `gₙ` are the simple approximants of a strongly measurable representative `φ` of
`f` with `‖φ‖ ≤ ‖f‖_∞` everywhere. Their norms converge for `p < ∞` by
`MeasureTheory.SimpleFunc.tendsto_eLpNorm_approxOn_range`. For `p = ∞` they are at least
`‖f‖_∞` in the limit by Fatou's lemma, and at most `‖f‖_∞` because every value of `gₙ` is a value
of `φ` or `0`. -/
theorem MemLp.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm [SeminormedAddCommGroup E]
    {f : α → E} (hf : MemLp f r μ) (hr : r ≠ ∞) :
    ∃ g : ℕ → SimpleFunc α E, (∀ n, MemLp (g n) r μ) ∧
      Tendsto (fun n ↦ eLpNorm (⇑(g n) - f) r μ) atTop (𝓝 0) ∧
      ∀ p : ℝ≥0∞, Tendsto (fun n ↦ eLpNorm (g n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  borelize E
  have hfm := hf.aestronglyMeasurable
  set φ : α → E := {x | ‖hfm.mk f x‖ₑ ≤ eLpNormEssSup f μ}.indicator (hfm.mk f)
  have hφs : StronglyMeasurable φ := hfm.stronglyMeasurable_mk.indicator
    (measurableSet_le hfm.stronglyMeasurable_mk.eNorm measurable_const)
  have hfφ : f =ᵐ[μ] φ := by
    filter_upwards [hfm.ae_eq_mk, ae_le_eLpNormEssSup (f := f) (μ := μ)] with x h₁ h₂
    exact h₁.trans (indicator_of_mem
      (show ‖hfm.mk f x‖ₑ ≤ eLpNormEssSup f μ from h₁ ▸ h₂) _).symm
  have hφle (x : α) : ‖φ x‖ₑ ≤ eLpNormEssSup f μ := by
    simp only [φ, indicator_apply]
    split_ifs with hx
    exacts [hx, by simp]
  have hφ : Measurable φ := hφs.measurable
  have := hφs.separableSpace_range_union_singleton (b := 0)
  set g : ℕ → SimpleFunc α E := fun n ↦ SimpleFunc.approxOn φ hφ (range φ ∪ {0}) 0 (by simp) n
  have hφr : MemLp φ r μ := hf.ae_eq hfφ
  have hg (x : α) : Tendsto (fun n ↦ g n x) atTop (𝓝 (φ x)) :=
    SimpleFunc.tendsto_approxOn hφ (by simp) (subset_closure (by simp))
  -- Dominated convergence in `Lʳ`: `‖gₙ - φ‖ ≤ ‖φ‖`.
  have hgφ (n : ℕ) (x : α) : ‖g n x - φ x‖ₑ ≤ (1 : ℝ≥0) * ‖φ x‖ₑ := by
    have h : edist (g n x) (φ x) ≤ edist 0 (φ x) := SimpleFunc.edist_approxOn_le hφ _ x n
    rwa [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, zero_sub, eNorm_neg, ← one_mul ‖φ x‖ₑ,
      ← ENNReal.coe_one] at h
  have hsub : Tendsto (fun n ↦ eLpNorm (⇑(g n) - φ) r μ) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (f := fun n ↦ ⇑(g n)) (g := φ) hr
      (.of_forall fun n ↦ (g n).aestronglyMeasurable) hφr
      (.of_forall fun n ↦ .of_forall (hgφ n)) (.of_forall hg)
  refine ⟨g, fun n ↦ hφr.of_eNorm_le_mul (c := 2) (g n).aestronglyMeasurable (.of_forall fun x ↦
    SimpleFunc.eNorm_approxOn_zero_le hφ (by simp) x n), ?_, fun p ↦ ?_⟩
  · exact hsub.congr fun n ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hfφ.symm)
  rw [eLpNorm_congr_ae hfφ]
  rcases eq_or_ne p ∞ with rfl | hp
  swap
  · exact SimpleFunc.tendsto_eLpNorm_approxOn_range hφ hp
  refine tendsto_of_le_liminf_of_limsup_le (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ (g n).aestronglyMeasurable) φ hφs.aestronglyMeasurable (.of_forall hg))
    (limsup_le_of_le (h := .of_forall fun n ↦ ?_))
  rw [eLpNorm_exponent_top (g n).aestronglyMeasurable,
    eLpNorm_exponent_top hφs.aestronglyMeasurable, ← eLpNormEssSup_congr_ae hfφ]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rcases (SimpleFunc.approxOn_mem hφ _ n x : g n x ∈ range φ ∪ {0}) with ⟨y, hy⟩ | h0
  · exact hy ▸ hφle y
  · rw [mem_singleton_iff.1 h0, eNorm_zero]
    exact zero_le

end ApproxOnNorm

end MeasureTheory
