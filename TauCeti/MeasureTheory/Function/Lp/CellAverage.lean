/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Restriction
public import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Indicator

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
the operator here is built directly from set averages and needs no finiteness of the ambient
measure.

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

The same averages also contract mixed norms. Let `A i` be finitely many pairwise disjoint
measurable sets, and let `v : β → Lᵖ(μ; X)` and the real weight `w` be almost everywhere strongly
measurable with respect to `ν`. Take the `Lᵖ(ν)` norm in `t` of `w t ‖⨍_{A i} v t‖` on each cell,
and form the function equal to this value on `A i` and to zero off the cells. Its `Lᵖ(μ)` norm is
at most the `Lᵖ(ν)` norm of `t ↦ w t ‖v t‖`
(`TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le`), for every exponent `1 ≤ p ≤ ∞`
and without finiteness of the cells, since an average over a set of infinite measure is `0`. For
finite `p` it follows from the single-function inequality
`∑ i, μ (A i) ‖⨍_{A i} f‖ₑ ^ p ≤ ∫⁻ ‖f‖ₑ ^ p dμ`
(`TauCeti.sum_measure_mul_eNorm_setAverage_rpow_le`) applied to each `v t`. This is the estimate
that passes from a representing function with values in a Bochner space to representing functions
of its cell averages, as in real interpolation of Bochner spaces.

## Main declarations

* `TauCeti.cellAverageLp`: the averaging operator on the cells `s i`.
* `TauCeti.cellAverageLp_apply`: `P f = ∑ i, 𝟙_{s i} ⨍_{s i} f` as `Lᵖ` classes.
* `TauCeti.norm_cellAverageLp_le`, `TauCeti.eNorm_cellAverageLp_le`,
  `TauCeti.opNorm_cellAverageLp_le`: the contraction bounds.
* `TauCeti.cellAverageLp_indicatorConstLp`, `TauCeti.cellAverageLp_cellAverageLp`,
  `TauCeti.isIdempotentElem_cellAverageLp`: `P` is a projection onto the classes constant on each
  cell and zero off the cells.
* `TauCeti.setIntegral_cellAverageLp`: `P` keeps the integral on each cell.
* `ContinuousLinearMap.compLp_cellAverageLp`: `P` commutes with maps of the fibre.
* `TauCeti.eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le`: cell averages contract mixed
  norms.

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
  haveI : SMulCommClass 𝕜 ℝ E := .symm ℝ 𝕜 E
  ∑ i, (μ.real (s i))⁻¹ •
    (indicatorConstLpL 𝕜 p (hs i) (hμs i)).comp (Set.setIntegralLp (s i) (hμs i).lt_top)

variable (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)

/-- The cell averaging operator replaces `f` by its average on each cell. -/
theorem cellAverageLp_apply (f : Lp E p μ) :
    cellAverageLp 𝕜 p μ hs hμs f = ∑ i, indicatorConstLp p (hs i) (hμs i) (⨍ x in s i, f x ∂μ) := by
  simp [cellAverageLp, setAverage_eq, indicatorConstLp_smul]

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
    simpa using norm_sum_indicatorConstLp_le (p := ∞) hs hμs hd (MeasurableSet.iUnion hs) hU
      (subset_iUnion s) (norm_nonneg f) hci
  -- For finite `p`, the `p`-th powers of the bounds on the disjoint cells add up.
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rw [eNorm_sum_indicatorConstLp hp₀ hp hs hμs hd, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (Lp.aestronglyMeasurable f)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  exact sum_measure_mul_eNorm_setAverage_rpow_le hs hd hq _

/-- **The cell averaging operator is a contraction** for pairwise disjoint cells. -/
theorem norm_cellAverageLp_le (hd : Pairwise (Function.onFun Disjoint s)) (f : Lp E p μ) :
    ‖cellAverageLp 𝕜 p μ hs hμs f‖ ≤ ‖f‖ := by
  simpa only [eNorm_le_iff_norm_le] using eNorm_cellAverageLp_le hd f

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

namespace TauCeti

section MixedNorm

variable {α ι X : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι] {A : ι → Set α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- The finite-exponent form of the mixed-norm estimate, for the `p`-th powers of the norms. -/
private theorem sum_measure_mul_lintegral_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) {w : β → ℝ}
    (hw : AEStronglyMeasurable w ν) {v : β → Lp X p μ} (hv : AEStronglyMeasurable v ν) :
    ∑ i, μ (A i) * ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal ∂ν ≤
      ∫⁻ t, ‖w t * ‖v t‖‖ₑ ^ p.toReal ∂ν := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  have hmeas (i : ι) : AEMeasurable (fun t ↦
      ‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal) ν :=
    (hw.eNorm.pow_const _).mul ((aestronglyMeasurable_setAverage (A i) hv).eNorm.pow_const _)
  calc ∑ i, μ (A i) * ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal ∂ν
      = ∫⁻ t, ∑ i, μ (A i) * (‖w t‖ₑ ^ p.toReal * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal) ∂ν := by
        rw [lintegral_finsetSum' _ fun i _ ↦ (hmeas i).const_mul _]
        exact Finset.sum_congr rfl fun i _ ↦ (lintegral_const_mul'' _ (hmeas i)).symm
    _ = ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ∑ i, μ (A i) * ‖⨍ x in A i, v t x ∂μ‖ₑ ^ p.toReal ∂ν := by
        simp_rw [Finset.mul_sum]
        exact lintegral_congr fun t ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∫⁻ t, ‖w t‖ₑ ^ p.toReal * ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂μ ∂ν := by
        gcongr with t
        exact sum_measure_mul_eNorm_setAverage_rpow_le hA hd hr _
    _ = ∫⁻ t, ‖w t * ‖v t‖‖ₑ ^ p.toReal ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, Lp.eNorm_def,
          lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable _)]

/-- **Cell averages in a mixed norm.** Let `A i` be finitely many pairwise disjoint measurable
sets, `1 ≤ p ≤ ∞`, and let the real weight `w` and the family `v` in `Lᵖ(μ; X)` be almost
everywhere strongly measurable with respect to `ν`. The function equal on `A i` to the `Lᵖ(ν)`
norm of `t ↦ w t ‖⨍_{A i} v t‖`, and to zero off the cells, has `Lᵖ(μ)` norm at most the `Lᵖ(ν)`
norm of `t ↦ w t ‖v t‖`. -/
theorem eLpNorm_sum_indicator_eLpNorm_mul_norm_setAverage_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) {w : β → ℝ}
    (hw : AEStronglyMeasurable w ν) {v : β → Lp X p μ} (hv : AEStronglyMeasurable v ν) :
    eLpNorm (fun s ↦ ∑ i, (A i).indicator
        (fun _ ↦ eLpNorm (fun t ↦ w t * ‖⨍ x in A i, v t x ∂μ‖) p ν) s) p μ ≤
      eLpNorm (fun t ↦ w t * ‖v t‖) p ν := by
  have hwa (i : ι) : AEStronglyMeasurable (fun t ↦ w t * ‖⨍ x in A i, v t x ∂μ‖) ν :=
    hw.mul (aestronglyMeasurable_setAverage (A i) hv).norm
  have hp1 : 1 ≤ p := Fact.out
  rcases eq_or_ne p ∞ with rfl | hp
  · -- At `p = ∞` each cell value is at most the right side, since averages are contractive.
    refine (eLpNorm_top_sum_indicator_const hA hd _).trans_le
      (iSup₂_le fun i _ ↦ eLpNorm_mono (hwa i) fun t ↦ ?_)
    simp only [norm_mul, norm_norm]
    gcongr
    rw [← eNorm_le_iff_norm_le, Lp.eNorm_def]
    exact enorm_setAverage_le_eLpNorm_top.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  -- For finite `p` compare the integrals of the `p`-th powers.
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine eLpNorm_le_of_lintegral_rpow_le hp0 hp
    (measurable_sum_indicator_const hA _).aestronglyMeasurable ?_
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow (f := fun t ↦ w t * ‖v t‖) hp0 hp (hw.mul hv.norm),
    lintegral_enorm_rpow_sum_indicator_const μ (fun i _ ↦ hA i) (fun i _ k _ hik ↦ hd hik) _ hr0]
  simp_rw [eNorm_eq_self, mul_comm _ (μ _)]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_)
    (sum_measure_mul_lintegral_rpow_le hp hA hd hw hv)
  rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (hwa i)]
  simp_rw [eNorm_mul, eNorm_norm, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]

end MixedNorm

end TauCeti
