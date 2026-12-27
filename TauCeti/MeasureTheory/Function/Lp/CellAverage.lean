/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.MeasureTheory.Integral.Average

/-!
# Averaging over the cells of a finite partition in `Lᵖ`

Let `s i`, for `i` in a finite type `ι`, be measurable sets of finite measure. Replacing an
`Lᵖ` class `f` by its average `⨍_{s i} f` on each cell `s i`, and by zero off the cells, gives the
continuous linear operator

`TauCeti.cellAverageLp 𝕜 p μ hs hμs : Lp E p μ →L[𝕜] Lp E p μ`,
`f ↦ ∑ i, 𝟙_{s i} ⨍_{s i} f`.

The ambient measure is arbitrary and the exponent `1 ≤ p ≤ ∞` may be infinite. When the cells are
pairwise disjoint, this operator `P` is a contractive projection: `‖P f‖_p ≤ ‖f‖_p`
(`TauCeti.norm_cellAverageLp_le`), it fixes the indicator classes `𝟙_{s j} c`
(`TauCeti.cellAverageLp_indicatorConstLp`) and hence is idempotent
(`TauCeti.isIdempotentElem_cellAverageLp`), and it keeps the integral of `f` on every cell
(`TauCeti.setIntegral_cellAverageLp`). For finite `p`, on each cell the contraction is Hölder's
inequality for the average, `μ s * ‖⨍_s f‖ₑ ^ p ≤ ∫⁻_s ‖f‖ₑ ^ p`
(`TauCeti.measure_mul_enorm_setAverage_rpow_le`); the cells being disjoint, these bounds add up.
For `p = ∞`, each cell average is bounded by the essential supremum of `f` on that cell,
`‖⨍_s f‖ₑ ≤ ‖f‖_{L^∞(μ|_s)}` (`TauCeti.enorm_setAverage_le_eLpNorm_top`), hence by `‖f‖_∞`.
For disjoint cells covering a space of finite measure, `P` is the conditional expectation onto the
σ-algebra they generate, which `TauCeti.MeasureTheory.condExpLp` provides on finite measure spaces;
the operator here is built directly from the set averages `Set.setAverageLp` and needs no
finiteness of the ambient measure.

The contraction also holds in mixed norms. For a family `V t` of `Lᵖ(μ; E)` classes depending on
a parameter `t` of a second measure space `(β, ν)` and a weight `w` on `β`, the `Lᵖ(μ)` seminorm of
the function equal on `s i` to `‖t ↦ w t ‖⨍_{s i} V t‖‖_{Lᵖ(ν)}` is at most
`‖t ↦ w t ‖V t‖_{Lᵖ(μ)}‖_{Lᵖ(ν)}` (`TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_enorm_setAverage_le`):
interchanging the two seminorms turns the left side into the `Lᵖ(ν)` seminorm of
`t ↦ w t ‖P (V t)‖_{Lᵖ(μ)}`. With `ν = dt / t` and power weights, this bounds the weighted norms of
cellwise averaged mean representations in real interpolation of Bochner spaces.

The representative of `P f` is `∑ i, 𝟙_{s i} ⨍_{s i} f` almost everywhere
(`TauCeti.coeFn_cellAverageLp`), which does not involve the exponent. Hence, for a fixed fibre `E`,
almost everywhere equal inputs `f : Lp E p μ` and `g : Lp E q μ` have almost everywhere equal
output representatives (`TauCeti.coeFn_cellAverageLp_ae_eq_of_ae_eq`). Separately, a change of
fibre commutes with the operator: for a continuous real-linear map `L : E →L[ℝ] F` between complete
fibres, `L ∘ P f = P (L ∘ f)` (`ContinuousLinearMap.compLp_cellAverageLp`). The averages over a
finite measurable partition therefore act as one contractive projection on both endpoints of a
Bochner couple `(L^{p₀}(μ; X₀), L^{p₁}(μ; X₁))`, compatibly with the embeddings into the sum.

This is the step of the identification of the complex interpolation space of a Bochner couple with
the Bochner space of the interpolated fibre that reduces simple functions to finite sequences of
their cell values (Bergh–Löfström, proof of Theorem 5.1.2; Lions–Peetre, Chapter I).

## Main declarations

* `TauCeti.cellAverageLp`: the averaging operator on the cells `s i`.
* `TauCeti.cellAverageLp_apply`: `P f = ∑ i, 𝟙_{s i} ⨍_{s i} f` as `Lᵖ` classes.
* `TauCeti.norm_cellAverageLp_le`, `TauCeti.eNorm_cellAverageLp_le`,
  `TauCeti.opNorm_cellAverageLp_le`: the contraction bounds.
* `TauCeti.cellAverageLp_indicatorConstLp`, `TauCeti.cellAverageLp_cellAverageLp`,
  `TauCeti.isIdempotentElem_cellAverageLp`, `TauCeti.mem_range_cellAverageLp_iff`: `P` is a
  projection onto the classes constant on each cell and zero off the cells.
* `TauCeti.setIntegral_cellAverageLp`: `P` keeps the integral on each cell.
* `TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_enorm_setAverage_le`: the contraction in mixed
  norms.
* `ContinuousLinearMap.compLp_cellAverageLp`: `P` commutes with maps of the fibre.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §5.1.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α ι E 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] {s : ι → Set α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure α}

variable (𝕜 p μ) in
/-- **Averaging over the cells `s i`.** The operator sending an `Lᵖ` class `f` to
`∑ i, 𝟙_{s i} ⨍_{s i} f`. For pairwise disjoint cells it is a contractive projection
(`TauCeti.norm_cellAverageLp_le`, `TauCeti.cellAverageLp_cellAverageLp`). -/
def cellAverageLp (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) :
    Lp E p μ →L[𝕜] Lp E p μ :=
  ∑ i, (indicatorConstLpL 𝕜 p (hs i) (hμs i)).comp (Set.setAverageLp (s i) (hμs i).lt_top)

variable (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)

/-- The cell averaging operator replaces `f` by its average on each cell. -/
theorem cellAverageLp_apply (f : Lp E p μ) :
    cellAverageLp 𝕜 p μ hs hμs f = ∑ i, indicatorConstLp p (hs i) (hμs i) (⨍ x in s i, f x ∂μ) := by
  simp [cellAverageLp]

/-- A representative of the cell average of `f` is `∑ i, 𝟙_{s i} ⨍_{s i} f`. -/
theorem coeFn_cellAverageLp (f : Lp E p μ) :
    cellAverageLp 𝕜 p μ hs hμs f =ᵐ[μ]
      fun x ↦ ∑ i, (s i).indicator (fun _ ↦ ⨍ y in s i, f y ∂μ) x := by
  rw [cellAverageLp_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun i ↦ indicatorConstLp p (hs i) (hμs i) (⨍ y in s i, f y ∂μ),
    ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (p := p) (hs := hs i) (hμs := hμs i)
      (c := ⨍ y in s i, f y ∂μ)] with x h₁ h₂
  simp only [h₁, h₂]

/-- The cell average does not depend on the exponent: almost everywhere equal classes at two
exponents have almost everywhere equal cell averages. -/
theorem coeFn_cellAverageLp_ae_eq_of_ae_eq {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : Lp E p μ}
    {g : Lp E q μ} (hfg : f =ᵐ[μ] g) :
    cellAverageLp 𝕜 p μ hs hμs f =ᵐ[μ] cellAverageLp 𝕜 q μ hs hμs g := by
  filter_upwards [coeFn_cellAverageLp (𝕜 := 𝕜) hs hμs f, coeFn_cellAverageLp (𝕜 := 𝕜) hs hμs g]
    with x h₁ h₂
  rw [h₁, h₂]
  congr 1 with i
  rw [average_congr (ae_restrict_of_ae hfg)]

variable {hs hμs}

/-- **The cell averaging operator is a contraction** for pairwise disjoint cells, in extended
norm. -/
theorem eNorm_cellAverageLp_le (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ) :
    ‖cellAverageLp 𝕜 p μ hs hμs f‖ₑ ≤ ‖f‖ₑ := by
  rw [cellAverageLp_apply]
  set c : ι → E := fun i ↦ ⨍ y in s i, f y ∂μ
  rcases eq_or_ne p ∞ with rfl | hp
  · -- At `p = ∞` every cell average is bounded by the essential supremum of `f`.
    have hU : μ (⋃ i, s i) ≠ ∞ :=
      ((measure_iUnion_fintype_le μ s).trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ (hμs i).lt_top)).ne
    have hci (i : ι) : ‖c i‖ ≤ ‖f‖ := by
      rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
      exact enorm_setAverage_le_eLpNorm_top.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [eNorm_le_iff_norm_le]
    simpa using norm_sum_indicatorConstLp_le (p := ∞) hs hμs hd hU
      (subset_iUnion s) (norm_nonneg f) hci
  -- For finite `p`, the `p`-th powers of the bounds on the disjoint cells add up.
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [eNorm_sum_indicatorConstLp hp₀ hp hs hμs hd, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (Lp.aestronglyMeasurable f)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  -- On each cell, Hölder's inequality for the average: `μ(s) ‖⨍_s f‖ ^ p ≤ ∫_s ‖f‖ ^ p`.
  calc ∑ i, μ (s i) * ‖c i‖ₑ ^ p.toReal
      ≤ ∑ i, ∫⁻ x in s i, ‖f x‖ₑ ^ p.toReal ∂μ :=
        Finset.sum_le_sum fun i _ ↦ measure_mul_enorm_setAverage_rpow_le hq
    _ = ∫⁻ x in ⋃ i, s i, ‖f x‖ₑ ^ p.toReal ∂μ := by
        rw [lintegral_iUnion hs hd, tsum_fintype]
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := setLIntegral_le_lintegral _ _

/-- **The cell averaging operator is a contraction** for pairwise disjoint cells. -/
theorem norm_cellAverageLp_le (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ) :
    ‖cellAverageLp 𝕜 p μ hs hμs f‖ ≤ ‖f‖ := by
  simpa only [eNorm_le_iff_norm_le] using eNorm_cellAverageLp_le hd f

/-- **Cell averaging contracts mixed norms.** Let `V t` be `Lᵖ(μ; E)` classes depending on a
parameter `t` of a measure space `(β, ν)`, and `w` a weight on `β`. For pairwise disjoint cells, the
`Lᵖ(μ)` seminorm of the function equal on `s i` to `‖t ↦ w t ‖⨍_{s i} V t‖‖_{Lᵖ(ν)}` is at most
`‖t ↦ w t ‖V t‖_{Lᵖ(μ)}‖_{Lᵖ(ν)}`. -/
theorem eLpNorm_sum_indicator_eLpNorm_mul_enorm_setAverage_le {β : Type*} [MeasurableSpace β]
    {ν : Measure β} (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) {w : β → ℝ≥0∞} (hw : AEMeasurable w ν)
    {V : β → Lp E p μ} (hV : AEStronglyMeasurable V ν) :
    eLpNorm (fun a ↦ ∑ i, (s i).indicator
        (fun _ ↦ eLpNorm (fun t ↦ w t * ‖⨍ x in s i, V t x ∂μ‖ₑ) p ν) a) p μ ≤
      eLpNorm (fun t ↦ w t * ‖V t‖ₑ) p ν := by
  have hP (t : β) : ∑ i, indicatorConstLp p (hs i) (hμs i) (⨍ x in s i, V t x ∂μ) =
      cellAverageLp ℝ p μ hs hμs (V t) :=
    (cellAverageLp_apply hs hμs (V t)).symm
  rw [← eLpNorm_mul_eNorm_sum_indicatorConstLp hs hμs hd hw fun i ↦ by
    simpa [Function.comp_def] using
      (Set.setAverageLp (𝕜 := ℝ) (s i) (hμs i).lt_top).continuous.comp_aestronglyMeasurable hV]
  simp_rw [hP]
  have hm := (cellAverageLp ℝ p μ hs hμs).continuous.comp_aestronglyMeasurable hV
  refine eLpNorm_mono_eNorm (hw.mul hm.eNorm).aestronglyMeasurable fun t ↦ ?_
  simp only [eNorm_eq_self]
  gcongr
  exact eNorm_cellAverageLp_le hd (V t)

omit [Fintype ι] [Fact (1 ≤ p)] in
/-- The average on a cell `s i` of an indicator class `𝟙_{s j} c` of a pairwise disjoint family is
`c` if `i = j` and the cell has positive measure, and zero otherwise. -/
private theorem setAverage_indicatorConstLp [DecidableEq ι]
    (hd : Pairwise (Function.onFun Disjoint s)) (i j : ι) (c : E) :
    indicatorConstLp p (hs i) (hμs i) (⨍ x in s i, indicatorConstLp p (hs j) (hμs j) c x ∂μ) =
      if i = j then indicatorConstLp p (hs j) (hμs j) c else 0 := by
  have hae : ∀ᵐ x ∂μ.restrict (s i),
      indicatorConstLp p (hs j) (hμs j) c x = (s j).indicator (fun _ ↦ c) x :=
    ae_restrict_of_ae indicatorConstLp_coeFn
  rw [average_congr hae]
  split_ifs with hij
  · subst hij
    rcases eq_or_ne (μ (s i)) 0 with h0 | h0
    · rw [indicatorConstLp_eq_zero_iff.2 (Or.inl h0), indicatorConstLp_eq_zero_iff.2 (Or.inl h0)]
    · rw [setAverage_congr_fun (hs i) (Filter.Eventually.of_forall fun x hx ↦
        Set.indicator_of_mem hx _), setAverage_const h0 (hμs i)]
  · rw [setAverage_congr_fun (hs i) (Filter.Eventually.of_forall fun x hx ↦
      Set.indicator_of_notMem (Set.disjoint_left.1 (hd hij) hx) _)]
    simp

/-- **The cell averaging operator fixes the indicator classes of the cells.** For pairwise
disjoint cells, `P (𝟙_{s j} c) = 𝟙_{s j} c`. -/
@[simp]
theorem cellAverageLp_indicatorConstLp (hd : Pairwise (Function.onFun Disjoint s)) (j : ι)
    (c : E) :
    cellAverageLp 𝕜 p μ hs hμs (indicatorConstLp p (hs j) (hμs j) c) =
      indicatorConstLp p (hs j) (hμs j) c := by
  classical
  simp [cellAverageLp_apply, setAverage_indicatorConstLp hd]

/-- **The cell averaging operator is idempotent** for pairwise disjoint cells. -/
@[simp]
theorem cellAverageLp_cellAverageLp (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ) :
    cellAverageLp 𝕜 p μ hs hμs (cellAverageLp 𝕜 p μ hs hμs f) = cellAverageLp 𝕜 p μ hs hμs f := by
  conv_lhs => rw [cellAverageLp_apply hs hμs f]
  simp [map_sum, cellAverageLp_indicatorConstLp hd, cellAverageLp_apply]

/-- **The cell averaging operator is a projection** for pairwise disjoint cells. -/
theorem isIdempotentElem_cellAverageLp (hd : Pairwise (Function.onFun Disjoint s)) :
    IsIdempotentElem (cellAverageLp 𝕜 p μ hs hμs : Lp E p μ →L[𝕜] Lp E p μ) :=
  ContinuousLinearMap.ext fun f ↦ cellAverageLp_cellAverageLp hd f

/-- **The range of the cell averaging operator.** For pairwise disjoint cells it consists of the
classes that are constant on each cell and zero off the cells. -/
theorem mem_range_cellAverageLp_iff (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ) :
    f ∈ (cellAverageLp 𝕜 p μ hs hμs : Lp E p μ →L[𝕜] Lp E p μ).range ↔
      ∃ c : ι → E, f = ∑ i, indicatorConstLp p (hs i) (hμs i) (c i) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, cellAverageLp_apply hs hμs g⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ i, indicatorConstLp p (hs i) (hμs i) (c i), ?_⟩
    simp [map_sum, cellAverageLp_indicatorConstLp hd]

/-- **The cell averaging operator keeps the integral on each cell** of a pairwise disjoint
family. -/
@[simp]
theorem setIntegral_cellAverageLp (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ)
    (j : ι) :
    ∫ x in s j, cellAverageLp 𝕜 p μ hs hμs f x ∂μ = ∫ x in s j, f x ∂μ := by
  have hae : ∀ᵐ x ∂μ.restrict (s j), cellAverageLp 𝕜 p μ hs hμs f x = ⨍ y in s j, f y ∂μ := by
    filter_upwards [ae_restrict_of_ae (coeFn_cellAverageLp (𝕜 := 𝕜) hs hμs f),
      ae_restrict_mem (hs j)] with x h₁ hx
    have hne (i : ι) (hi : i ≠ j) : x ∉ s i := fun hxi ↦ Set.disjoint_left.1 (hd hi) hxi hx
    rw [h₁, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hne i hi]) (by simp)]
    simp [hx]
  rw [integral_congr_ae hae, setIntegral_const]
  exact measure_smul_setAverage (fun x ↦ f x) (hμs j)

section NontriviallyNormedField

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' E] [SMulCommClass ℝ 𝕜' E]

/-- The cell averaging operator of pairwise disjoint cells has operator norm at most one. -/
theorem opNorm_cellAverageLp_le (hd : Pairwise (Function.onFun Disjoint s)) :
    ‖(cellAverageLp 𝕜' p μ hs hμs : Lp E p μ →L[𝕜'] Lp E p μ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_cellAverageLp_le (𝕜 := 𝕜') hd f

end NontriviallyNormedField

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {α ι E F 𝕜 : Type*} [MeasurableSpace α] [Fintype ι] {s : ι → Set α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α} (hs : ∀ i, MeasurableSet (s i))
  (hμs : ∀ i, μ (s i) ≠ ∞)

/-- **Cell averages commute with maps of the fibre.** For a continuous real-linear map
`L : E → F`, averaging `L ∘ f` over the cells gives `L` applied to the cell average of `f`. -/
theorem compLp_cellAverageLp (L : E →L[ℝ] F) (f : Lp E p μ) :
    L.compLp (cellAverageLp 𝕜 p μ hs hμs f) = cellAverageLp 𝕜 p μ hs hμs (L.compLp f) := by
  rw [cellAverageLp_apply, cellAverageLp_apply, ← compLpₗ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint : Integrable f (μ.restrict (s i)) := by
    have := isFiniteMeasure_restrict.2 (hμs i)
    exact (Lp.memLp f).restrict (s i) |>.integrable Fact.out
  rw [compLpₗ_apply, compLp_indicatorConstLp, average_congr (ae_restrict_of_ae (L.coeFn_compLp f)),
    setAverage_eq, setAverage_eq, map_smul, L.integral_comp_comm hint]

end ContinuousLinearMap
