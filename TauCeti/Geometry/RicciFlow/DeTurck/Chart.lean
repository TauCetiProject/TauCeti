/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck
public import TauCeti.Geometry.RicciFlow.DeTurck.CoordinateDerivatives
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.NondegenerateMetric
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# The Ricci–DeTurck source in a manifold chart

`chartRicciDeTurck` defines a coordinate expression for `-2 Ric + L_W g`
using ambient derivatives of the chart representatives. At an interior chart
point the comparison with `ricciDeTurckOfJet` of the current and background
metric jets identifies its principal part as the contraction of the inverse
metric with the second metric derivatives. For fixed background, the remainder
depends on the current metric's value and first derivatives.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Set TauCeti.Manifold TauCeti.RicciDeTurck Riemannian.Tensor
open scoped BigOperators ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {ι : Type*}

section

variable [IsManifold I 2 M]

/-- The DeTurck field read in chart coordinates, in the model-space basis. -/
def chartDeTurckVector {n nbar : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (gbar : ContMDiffRiemannianMetric I nbar E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ E) (hg : 1 ≤ n) (hgbar : 1 ≤ nbar) (x₀ : M) (k : ι) (z : E) : ℝ :=
  let y := (extChartAt I x₀).symm z
  (b).repr ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y
    (g.deTurckVectorField gbar hg hgbar y)) k

/-- The coordinates of the native DeTurck vector field. -/
theorem chartDeTurckVector_def {n nbar : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (gbar : ContMDiffRiemannianMetric I nbar E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ E) (hg : 1 ≤ n) (hgbar : 1 ≤ nbar) (x₀ : M) (k : ι) (z : E) :
    g.chartDeTurckVector gbar b hg hgbar x₀ k z =
    let y := (extChartAt I x₀).symm z
    (b).repr ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y
      (g.deTurckVectorField gbar hg hgbar y)) k := by
  simp only [chartDeTurckVector]

/-- The chart gauge of a metric relative to itself is the zero function. -/
@[simp] theorem chartDeTurckVector_self {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (b : Module.Basis ι ℝ E) (hg : 1 ≤ n) (x₀ : M) (k : ι) :
    g.chartDeTurckVector g b hg hg x₀ k = 0 := by
  funext z
  simp only [chartDeTurckVector_def, deTurckVectorField_self, Pi.zero_apply, map_zero,
    zero_apply]

end

variable [IsManifold I ∞ M] {x₀ y : M}

local notation "e" => trivializationAt E (TangentSpace I) x₀
local notation "χ" => extChartAt I x₀

section Gauge

variable [Fintype ι] [DecidableEq ι]

variable {n nbar : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
  (gbar : ContMDiffRiemannianMetric I nbar E (TangentSpace I : M → Type _))
  (b : Module.Basis ι ℝ E)

local notation "G" => g.toNondegenerateMetric.chartMetric x₀
local notation "B" => gbar.toNondegenerateMetric.chartMetric x₀

/-- At interior chart points, the chart coordinates of the native DeTurck field are the
inverse-metric contraction of the difference of the two Christoffel maps. -/
theorem chartDeTurckVector_eq_modelDeTurckVector (hg : 1 ≤ n) (hgbar : 1 ≤ nbar)
    (hy : y ∈ (χ).source) (hint : χ y ∈ interior (range I)) (k : ι) :
    g.chartDeTurckVector gbar b hg hgbar x₀ k (χ y) =
      Module.Basis.modelDeTurckVector b B G k (χ y) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hg
  let cov := CovariantDerivative.leviCivitaConnection I M
  let covbar :=
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨gbar.toRiemannianMetric⟩
    let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
      IsContMDiffRiemannianBundle.of_le hgbar
    CovariantDerivative.leviCivitaConnection I M
  have hbase : y ∈ (e).baseSet := by simpa using hy
  rw [chartDeTurckVector, (χ).left_inv hy]
  dsimp only
  let d := (e).basisAt b hbase
  rw [g.deTurckVectorField_eq_metricTrace gbar hg hgbar y,
    LinearMap.BilinMap.metricTrace_eq_sum_inv_gram _ d,
    g.gram_basisAt_eq_chartMetric b hy]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Module.Basis.modelDeTurckVector_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  -- Expose the two evaluations of the bundled difference tensor for the frame identities.
  change _ * b.repr ((e).continuousLinearMapAt ℝ y (cov.difference covbar y (d i) (d j))) k = _
  rw [show d i = (e).symmL ℝ y (b i) from basisAt_apply b hbase i,
    show d j = (e).symmL ℝ y (b j) from basisAt_apply b hbase j,
    ← symmL_christoffelMap_sub_christoffelMap b cov covbar hbase,
    Trivialization.continuousLinearMapAt_symmL _ hbase]
  have hgLC := g.isLeviCivitaConnection_toNondegenerateMetric hg
  have hgbarLC := gbar.isLeviCivitaConnection_toNondegenerateMetric hgbar
  rw [hgLC.christoffelMap_apply_eq_christoffelSecondKind b hg hy hint,
    hgbarLC.christoffelMap_apply_eq_christoffelSecondKind b hgbar hy hint,
    christoffelSecondKind_comm
      (g.toNondegenerateMetric.eventually_isSymm_chartMetric_nhds hy hint) (b j) (b i),
    christoffelSecondKind_comm
      (gbar.toNondegenerateMetric.eventually_isSymm_chartMetric_nhds hy hint) (b j) (b i),
    map_sub, sub_apply]

private theorem chartDeTurckVector_eventuallyEq_modelDeTurckVector (hg : 1 ≤ n) (hgbar : 1 ≤ nbar)
    (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (k : ι) :
    g.chartDeTurckVector gbar b hg hgbar x₀ k =ᶠ[𝓝 (χ y)]
      Module.Basis.modelDeTurckVector b B G k := by
  filter_upwards [TauCeti.extChartAt_target_mem_nhds_of_mem_interior ((χ).map_source hy) hint,
    isOpen_interior.mem_nhds hint] with z hz hz'
  have h := g.chartDeTurckVector_eq_modelDeTurckVector gbar b hg hgbar ((χ).map_target hz)
    (((χ).right_inv hz).symm ▸ hz') k
  rwa [(χ).right_inv hz] at h

/-- The derivative of the native DeTurck field in a chart is the derivative of its coordinate
jet contraction for two metrics of class `C²` or higher. -/
theorem fderiv_chartDeTurckVector_apply (hg : 2 ≤ n) (hgbar : 2 ≤ nbar) (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (a k : ι) :
    fderiv ℝ (g.chartDeTurckVector gbar b ((by decide : (1 : ℕ∞ω) ≤ 2).trans hg)
      ((by decide : (1 : ℕ∞ω) ≤ 2).trans hgbar) x₀ k) (χ y) (b a) =
      deTurckVectorDerivOfJet (coordinateMetricJet b (fun z ↦
        LinearMap.toMatrix₂Aux ℝ b b (B z).toBilinForm) (χ y))
        (coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b (G z).toBilinForm) (χ y))
        a k := by
  have h₁₂ : (1 : ℕ∞ω) ≤ 2 := by decide
  rw [(g.chartDeTurckVector_eventuallyEq_modelDeTurckVector gbar b
    (h₁₂.trans hg) (h₁₂.trans hgbar) hy hint k).fderiv_eq]
  have hz := (χ).map_source hy
  have hG := g.toNondegenerateMetric.contDiffAt_chartMetric_of_le hg hy hint
  have hB := gbar.toNondegenerateMetric.contDiffAt_chartMetric_of_le hgbar hy hint
  exact Module.Basis.fderiv_modelDeTurckVector_apply b
    hG hB
    (g.toNondegenerateMetric.isSymm_chartMetric hz)
    (gbar.toNondegenerateMetric.isSymm_chartMetric hz)
    (g.toNondegenerateMetric.nondegenerate_chartMetric hz)
    (gbar.toNondegenerateMetric.nondegenerate_chartMetric hz) a k

end Gauge

variable [T2Space M] [Fintype ι] {nbar : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (gbar : ContMDiffRiemannianMetric I nbar E (TangentSpace I : M → Type _))
  (b : Module.Basis ι ℝ E)

local notation "G" => g.toNondegenerateMetric.chartMetric x₀
local notation "B" => gbar.toNondegenerateMetric.chartMetric x₀

/-- The ambient-derivative expression for the Ricci–DeTurck source in a chart.
At interior chart points the term for the Lie derivative has the coordinate formula
`Wᵏ ∂ₖ gᵢⱼ + gₖⱼ ∂ᵢ Wᵏ + gᵢₖ ∂ⱼ Wᵏ`, with the native DeTurck field read in the chart.
A `C¹` background defines `W`; the expression uses the totalized `fderiv` of its coordinates. -/
def chartRicciDeTurck (hgbar : 1 ≤ nbar) (hy : y ∈ (χ).source)
    (i j : ι) : ℝ :=
  let hbase : y ∈ (e).baseSet := by simpa using hy
  let d := (e).basisAt b hbase
  let z := χ y
  let W := g.chartDeTurckVector gbar b (by simp) hgbar x₀
  (-2 : ℝ) * g.ricciTensor y (d i) (d j) +
    ∑ k, (W k z * fderiv ℝ (fun p ↦ G p (b i) (b j)) z (b k) +
      G z (b k) (b j) * fderiv ℝ (W k) z (b i) +
      G z (b i) (b k) * fderiv ℝ (W k) z (b j))

/-- The Ricci and Lie derivative terms of the chart source. -/
theorem chartRicciDeTurck_def (hgbar : 1 ≤ nbar) (hy : y ∈ (χ).source)
    (i j : ι) :
    g.chartRicciDeTurck gbar b hgbar hy i j =
    let hbase : y ∈ (e).baseSet := by simpa using hy
    let d := (e).basisAt b hbase
    let z := χ y
    let W := g.chartDeTurckVector gbar b (by simp) hgbar x₀
    (-2 : ℝ) * g.ricciTensor y (d i) (d j) +
      ∑ k, (W k z * fderiv ℝ (fun p ↦ G p (b i) (b j)) z (b k) +
        G z (b k) (b j) * fderiv ℝ (W k) z (b i) +
        G z (b i) (b k) * fderiv ℝ (W k) z (b j)) := by
  simp only [chartRicciDeTurck]

/-- In a chart the source at the background metric is minus twice its Ricci tensor. -/
@[simp] theorem chartRicciDeTurck_self (hy : y ∈ (χ).source)
    (i j : ι) :
    g.chartRicciDeTurck g b (by simp) hy i j =
      let hbase : y ∈ (e).baseSet := by simpa using hy
      let d := (e).basisAt b hbase
      (-2 : ℝ) * g.ricciTensor y (d i) (d j) := by
  simp [chartRicciDeTurck_def]

variable [DecidableEq ι]

/-- At interior chart points, the native chart right-hand side with a `C²` background agrees
with the algebraic source of the two metric jets. -/
theorem chartRicciDeTurck_eq_ricciDeTurckOfJet (hgbar : 2 ≤ nbar) (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : ι) :
    g.chartRicciDeTurck gbar b ((by decide : (1 : ℕ∞ω) ≤ 2).trans hgbar) hy i j =
      ricciDeTurckOfJet (coordinateMetricJet b (fun z ↦
        LinearMap.toMatrix₂Aux ℝ b b (B z).toBilinForm) (χ y))
        (coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b (G z).toBilinForm) (χ y))
        i j := by
  have hgbar' := (by decide : (1 : ℕ∞ω) ≤ 2).trans hgbar
  have hB := gbar.toNondegenerateMetric.contDiffAt_chartMetric_of_le hgbar' hy hint
  have hvec (k : ι) :=
    (g.chartDeTurckVector_eq_modelDeTurckVector gbar b (by simp) hgbar' hy hint k).trans
      (Module.Basis.modelDeTurckVector_eq_deTurckVectorOfJet b
        ((g.toNondegenerateMetric.contDiffAt_chartMetric hy hint).differentiableAt (by simp))
        (hB.differentiableAt (by simp))
        (g.toNondegenerateMetric.isSymm_chartMetric ((χ).map_source hy))
        (gbar.toNondegenerateMetric.isSymm_chartMetric ((χ).map_source hy)) k)
  simp only [chartRicciDeTurck_def, g.ricciTensor_basisAt_eq_ricciOfJet b hy hint, hvec,
    g.fderiv_chartDeTurckVector_apply gbar b (by simp) hgbar hy hint, ricciDeTurckOfJet_def,
    lieDerivativeOfJet_def,
    coordinateMetricJet_value, coordinateMetricJet_first,
    LinearMap.toMatrix₂Aux_apply, ContinuousLinearMap.toBilinForm_apply]

/-- At interior chart points, the principal part of the Ricci–DeTurck source is the
inverse-metric contraction of the second metric derivatives. For fixed background,
the remainder is a function of the current metric and its first derivatives. -/
theorem chartRicciDeTurck_eq_principal_add (hgbar : 2 ≤ nbar) (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : ι) :
    let q := coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b (G z).toBilinForm)
      (χ y)
    let qbar := coordinateMetricJet b (fun z ↦ LinearMap.toMatrix₂Aux ℝ b b (B z).toBilinForm)
      (χ y)
    g.chartRicciDeTurck gbar b ((by decide : (1 : ℕ∞ω) ≤ 2).trans hgbar) hy i j =
      (∑ a, ∑ c, q.value⁻¹ a c * q.second a c i j) +
        ricciDeTurckOfJet qbar (eraseSecondJet q) i j := by
  have hsymm : ∀ᶠ z in 𝓝 (χ y), (LinearMap.toMatrix₂Aux ℝ b b (G z).toBilinForm).IsSymm := by
    filter_upwards [g.toNondegenerateMetric.eventually_isSymm_chartMetric_nhds hy hint] with z hz
    rw [LinearMap.toMatrix₂Aux_eq]
    exact (LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr hz
  have hg : ContDiffAt ℝ 2 G (χ y) :=
    (g.toNondegenerateMetric.contDiffAt_chartMetric hy hint).of_le (by simp)
  have hentry (a c : ι) :
      ContDiffAt ℝ 2 (fun p ↦ LinearMap.toMatrix₂Aux ℝ b b (G p).toBilinForm a c) (χ y) := by
    simpa only [LinearMap.toMatrix₂Aux_apply, ContinuousLinearMap.toBilinForm_apply]
      using (hg.clm_apply (g := fun _ ↦ b a) contDiffAt_const).clm_apply
        (g := fun _ ↦ b c) contDiffAt_const
  dsimp only
  rw [g.chartRicciDeTurck_eq_ricciDeTurckOfJet gbar b hgbar hy hint i j, coordinateMetricJet_value]
  exact ricciDeTurckOfJet_coordinateMetricJet_eq_principal_add b _ hsymm hentry i j

end Bundle.ContMDiffRiemannianMetric
