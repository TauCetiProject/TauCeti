/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.AtomTree
public import TauCeti.Probability.IdentDistrib.Conditional
public import TauCeti.Probability.Martingale.OnCover
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Trim

/-!
# Resampling within the cells of an atom tree

Let `A` be an atom tree for a measure `μ` on `Ω` (`TauCeti.AtomTree`), with countable index type,
and let `(y i)` be independent random points on a probability space `(T, ν)`, the point `y i`
having the normalized restriction of `μ` to the cell `A.cell i` as law. On `Ω × T`, the point
`x` and the sample `y (A.cellIndex k x)` of its cell of level `k` are exchangeable, jointly with
the cell and with the samples of cells of other levels.

For a finite set `s` of cells and functions `ψ i` supported in the cell `i`, of mean zero and
constant on each child of the cell, the sums of the terms of each level, evaluated at `x` or at
the sample of the cell of `x`, are the increments of two martingales for the filtration whose
level `n` reveals the cell of level `k₀ + n` of `x` and the samples of the cells of `s` of lower
level. Their increments are conditionally exchangeable given the past.

## Main definitions

* `TauCeti.AtomTree.resampleFiltration`: the filtration revealing the cells and earlier samples.
* `TauCeti.AtomTree.levelSum`, `TauCeti.AtomTree.resampledLevelSum`: the sums of the terms of a
  level, evaluated at the point or at the samples of the cells.

## Main results

* `TauCeti.AtomTree.identDistrib_resample`: the point and its resample are exchangeable.
* `TauCeti.AtomTree.measurePreserving_resample`: the resampled point has law `μ`.
* `TauCeti.AtomTree.eLpNorm_indicator_resample`, `TauCeti.AtomTree.memLp_indicator_resample`:
  evaluating a function supported in a cell at the sample of that cell, on the event that the point
  lies in the cell, preserves its `Lᵖ` seminorm.
* `TauCeti.AtomTree.martingaleOnCover_levelSum`,
  `TauCeti.AtomTree.martingaleOnCover_resampledLevelSum`: the partial sums of the level sums form
  martingales on a cover.
* `TauCeti.AtomTree.condIdentDistrib_levelSum`: their increments are conditionally exchangeable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, 4.4.15, pp. 328–329.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.AtomTree

variable {ι Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure T}
  (A : AtomTree ι Ω μ) {y : ι → T → Ω}

section Law

variable [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The sample of the cell of level `k` of the first coordinate is measurable. -/
theorem measurable_resample (hy : ∀ i, Measurable (y i)) (k : ℤ) :
    Measurable fun w : Ω × T ↦ y (A.cellIndex k w.1) w.2 := by
  have h : Measurable fun q : T × ι ↦ y q.2 q.1 :=
    measurable_from_prod_countable_left fun i ↦ hy i
  exact h.comp (measurable_snd.prodMk ((A.measurable_cellIndex k).comp measurable_fst))

omit [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- On a cell `i`, a point distributed according to `μ` restricted to the cell and the sample
`y i` form an exchangeable pair, jointly with samples of cells independent of `y i`. Indeed their
joint law is `M ⊗ (μ (cell i))⁻¹ M ⊗ L` for `M` the restriction and `L` the law of the other
samples. -/
private theorem map_pair_sample_swap [IsProbabilityMeasure ν] (hy : ∀ i, Measurable (y i))
    (hlaw : ∀ i, ν.map (y i) = (μ (A.cell i))⁻¹ • μ.restrict (A.cell i))
    {i : ι} (J : Finset ι) (hind : IndepFun (y i) (fun t (j : J) ↦ y j t) ν) :
    (((μ.restrict (A.cell i)).prod ν).map
      fun w : Ω × T ↦ ((w.1, y i w.2), fun j : J ↦ y j w.2)).map (Prod.map Prod.swap id) =
      ((μ.restrict (A.cell i)).prod ν).map
        fun w : Ω × T ↦ ((w.1, y i w.2), fun j : J ↦ y j w.2) := by
  set M := μ.restrict (A.cell i)
  have : IsFiniteMeasure M := isFiniteMeasure_restrict.2 (A.measure_cell_lt_top i).ne
  have hY : Measurable fun t (j : J) ↦ y j t := measurable_pi_iff.2 fun j ↦ hy j
  have hmap : ν.map (fun t ↦ (y i t, fun j : J ↦ y j t)) =
      (ν.map (y i)).prod (ν.map fun t (j : J) ↦ y j t) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hy i).aemeasurable hY.aemeasurable).1 hind
  have hQeq : (M.prod ν).map (fun w : Ω × T ↦ ((w.1, y i w.2), fun j : J ↦ y j w.2)) =
      (M.prod (ν.map (y i))).prod (ν.map fun t (j : J) ↦ y j t) := by
    have h1 : (M.prod ν).map (Prod.map id fun t ↦ (y i t, fun j : J ↦ y j t)) =
        M.prod ((ν.map (y i)).prod (ν.map fun t (j : J) ↦ y j t)) := by
      rw [← hmap, ← Measure.map_prod_map _ _ measurable_id ((hy i).prodMk hY), Measure.map_id]
    have h2 := Measure.prodAssoc_prod (μ := M) (ν := ν.map (y i))
      (τ := ν.map fun t (j : J) ↦ y j t)
    rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq] at h2
    rw [h2, ← h1, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap ((hy i).prodMk hY))]
    -- `prodAssoc.symm` sends `(w.1, (y i w.2, Y w.2))` to `((w.1, y i w.2), Y w.2)` by definition.
    rfl
  rw [hQeq, ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.map_id,
    Measure.prod_swap, hlaw i, Measure.prod_smul_left, Measure.prod_smul_right]

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- The product of `μ` with an s-finite measure is the sum of the products of the restrictions
of `μ` to the cells of one level. -/
theorem prod_eq_sum_prod_restrict_cell [SFinite ν] (k : ℤ) :
    μ.prod ν = Measure.sum fun i : {i // A.level i = k} ↦ (μ.restrict (A.cell i)).prod ν := by
  rw [← Measure.prod_sum_left, A.sum_restrict_cell k]

omit [Countable ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- Under the product of the restriction of `μ` to a cell of level `k` with any measure, the
first coordinate almost surely has that cell as its cell of level `k`. -/
theorem ae_prod_restrict_cell_cellIndex_eq {i : ι} {k : ℤ} (hi : A.level i = k) :
    ∀ᵐ w ∂(μ.restrict (A.cell i)).prod ν, A.cellIndex k w.1 = i :=
  Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem (A.measurableSet_cell i)).mono fun _ hx ↦ A.cellIndex_eq_of_mem hi hx)

/-- The original point and the point resampled in its cell of level `k` are exchangeable,
jointly with the cell and with samples of cells `J` that are independent of the samples of the
cells of level `k`. -/
private theorem identDistrib_resample_of_indepFun [IsProbabilityMeasure ν]
    (hy : ∀ i, Measurable (y i))
    (hlaw : ∀ i, ν.map (y i) = (μ (A.cell i))⁻¹ • μ.restrict (A.cell i)) (k : ℤ) (J : Finset ι)
    (hind : ∀ i, A.level i = k → IndepFun (y i) (fun t (j : J) ↦ y j t) ν) :
    IdentDistrib
      (fun w : Ω × T ↦ ((w.1, y (A.cellIndex k w.1) w.2),
        (A.cellIndex k w.1, fun j : J ↦ y j w.2)))
      (fun w : Ω × T ↦ ((y (A.cellIndex k w.1) w.2, w.1),
        (A.cellIndex k w.1, fun j : J ↦ y j w.2)))
      (μ.prod ν) (μ.prod ν) := by
  have := A.sigmaFinite
  have hR := measurable_resample A hy k
  have hK : Measurable fun w : Ω × T ↦ A.cellIndex k w.1 :=
    (A.measurable_cellIndex k).comp measurable_fst
  have hY : Measurable fun t (j : J) ↦ y j t := measurable_pi_iff.2 fun j ↦ hy j
  have hP : Measurable fun w : Ω × T ↦ ((w.1, y (A.cellIndex k w.1) w.2),
      (A.cellIndex k w.1, fun j : J ↦ y j w.2)) :=
    (measurable_fst.prodMk hR).prodMk (hK.prodMk (hY.comp measurable_snd))
  have hP' : Measurable fun w : Ω × T ↦ ((y (A.cellIndex k w.1) w.2, w.1),
      (A.cellIndex k w.1, fun j : J ↦ y j w.2)) :=
    (hR.prodMk measurable_fst).prodMk (hK.prodMk (hY.comp measurable_snd))
  refine ⟨hP.aemeasurable, hP'.aemeasurable, ?_⟩
  -- Split the base measure along the cells of level `k`.
  rw [A.prod_eq_sum_prod_restrict_cell k, Measure.map_sum hP.aemeasurable,
    Measure.map_sum hP'.aemeasurable]
  congr 1
  funext ⟨i, hi⟩
  set M := μ.restrict (A.cell i)
  have hae : ∀ᵐ w ∂M.prod ν, A.cellIndex k w.1 = i := A.ae_prod_restrict_cell_cellIndex_eq hi
  -- On the cell `i`, both maps factor through the pair of points and the other samples.
  set Q : Ω × T → (Ω × Ω) × (J → Ω) := fun w ↦ ((w.1, y i w.2), fun j : J ↦ y j w.2)
  set H : (Ω × Ω) × (J → Ω) → (Ω × Ω) × (ι × (J → Ω)) := fun z ↦ (z.1, (i, z.2))
  have hQ : Measurable Q := (measurable_fst.prodMk ((hy i).comp measurable_snd)).prodMk
    (hY.comp measurable_snd)
  have hH : Measurable H := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hS : Measurable (Prod.map Prod.swap id : (Ω × Ω) × (J → Ω) → (Ω × Ω) × (J → Ω)) :=
    measurable_swap.prodMap measurable_id
  have e₁ : (M.prod ν).map (fun w : Ω × T ↦ ((w.1, y (A.cellIndex k w.1) w.2),
      (A.cellIndex k w.1, fun j : J ↦ y j w.2))) = (M.prod ν).map (H ∘ Q) :=
    Measure.map_congr (hae.mono fun w hw ↦ by simp [H, Q, hw])
  have e₂ : (M.prod ν).map (fun w : Ω × T ↦ ((y (A.cellIndex k w.1) w.2, w.1),
      (A.cellIndex k w.1, fun j : J ↦ y j w.2))) =
        (M.prod ν).map (H ∘ Prod.map Prod.swap id ∘ Q) :=
    Measure.map_congr (hae.mono fun w hw ↦ by simp [H, Q, hw])
  rw [e₁, e₂, ← Measure.map_map hH hQ, ← Measure.map_map hH (hS.comp hQ),
    ← Measure.map_map hS hQ]
  congr 1
  exact (map_pair_sample_swap A hy hlaw J (hind i hi)).symm

/-- The original point and the point resampled in its cell of level `k` are exchangeable,
jointly with the cell and with samples of cells of other levels. -/
theorem identDistrib_resample [IsProbabilityMeasure ν] (hy : ∀ i, Measurable (y i))
    (hind : iIndepFun y ν) (hlaw : ∀ i, ν.map (y i) = (μ (A.cell i))⁻¹ • μ.restrict (A.cell i))
    (k : ℤ) (J : Finset ι) (hJ : ∀ j ∈ J, A.level j ≠ k) :
    IdentDistrib
      (fun w : Ω × T ↦ ((w.1, y (A.cellIndex k w.1) w.2),
        (A.cellIndex k w.1, fun j : J ↦ y j w.2)))
      (fun w : Ω × T ↦ ((y (A.cellIndex k w.1) w.2, w.1),
        (A.cellIndex k w.1, fun j : J ↦ y j w.2)))
      (μ.prod ν) (μ.prod ν) :=
  identDistrib_resample_of_indepFun A hy hlaw k J fun i hi ↦ by
    have h := hind.indepFun_finset {i} J (Finset.disjoint_singleton_left.2 fun h ↦ hJ i h hi) hy
    exact h.comp (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩) measurable_id

/-- Without other samples, the original point and the point resampled in its cell of level `k`
are exchangeable, jointly with the cell, whether or not the samples are independent. -/
private theorem identDistrib_resample_empty [IsProbabilityMeasure ν] (hy : ∀ i, Measurable (y i))
    (hlaw : ∀ i, ν.map (y i) = (μ (A.cell i))⁻¹ • μ.restrict (A.cell i)) (k : ℤ) :
    IdentDistrib
      (fun w : Ω × T ↦ ((w.1, y (A.cellIndex k w.1) w.2),
        (A.cellIndex k w.1, fun j : (∅ : Finset ι) ↦ y j w.2)))
      (fun w : Ω × T ↦ ((y (A.cellIndex k w.1) w.2, w.1),
        (A.cellIndex k w.1, fun j : (∅ : Finset ι) ↦ y j w.2)))
      (μ.prod ν) (μ.prod ν) :=
  identDistrib_resample_of_indepFun A hy hlaw k ∅ fun i _ ↦ by
    -- There are no other samples, so their family is constant.
    have hc : (fun t (j : (∅ : Finset ι)) ↦ y j t) =
        fun _ j ↦ absurd j.property (Finset.notMem_empty _) := by
      funext t j
      exact absurd j.property (Finset.notMem_empty _)
    rw [hc]
    exact indepFun_const_right _ _

end Law

/-! ### The filtration revealing cells and earlier samples -/

section Filtration

variable [Countable ι]

/-- The filtration on `Ω × T` whose level `n` reveals the cell of level `k₀ + n` of the first
coordinate and the samples of the cells of `s` of level below `k₀ + n`. -/
def resampleFiltration (hy : ∀ i, Measurable (y i)) (s : Finset ι) (k₀ : ℤ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × T)) where
  seq n := MeasurableSpace.comap Prod.fst (MeasurableSpace.comap (A.cellIndex (k₀ + n)) ⊤) ⊔
    ⨆ j ∈ s, ⨆ (_ : A.level j < k₀ + n),
      MeasurableSpace.comap (fun w : Ω × T ↦ y j w.2) inferInstance
  mono' n m hnm := sup_le_sup
    (MeasurableSpace.comap_mono (A.monotone_comap_cellIndex (by omega)))
    (iSup₂_mono fun _ _ ↦ iSup_mono' fun h ↦ ⟨h.trans_le (by omega), le_rfl⟩)
  le' n := by
    let : MeasurableSpace ι := ⊤
    refine sup_le ?_ (iSup₂_le fun j _ ↦ iSup_le fun _ ↦ ((hy j).comp measurable_snd).comap_le)
    rw [MeasurableSpace.comap_comp]
    exact ((A.measurable_cellIndex (k₀ + n)).comp measurable_fst).comap_le

variable (hy : ∀ i, Measurable (y i)) (s : Finset ι) (k₀ : ℤ)

/-- The cells of level at most `k₀ + n` of the first coordinate are revealed at time `n`. -/
theorem comap_fst_le_resampleFiltration {n : ℕ} {k : ℤ} (hk : k ≤ k₀ + n) :
    MeasurableSpace.comap Prod.fst (MeasurableSpace.comap (A.cellIndex k) ⊤) ≤
      resampleFiltration A hy s k₀ n :=
  (MeasurableSpace.comap_mono (A.monotone_comap_cellIndex hk)).trans le_sup_left

/-- The sample of a cell of `s` of level below `k₀ + n` is revealed at time `n`. -/
theorem comap_sample_le_resampleFiltration {n : ℕ} {j : ι} (hj : j ∈ s)
    (hlt : A.level j < k₀ + n) :
    MeasurableSpace.comap (fun w : Ω × T ↦ y j w.2) inferInstance ≤
      resampleFiltration A hy s k₀ n :=
  calc _ ≤ ⨆ (_ : A.level j < k₀ + n),
        MeasurableSpace.comap (fun w : Ω × T ↦ y j w.2) inferInstance := le_iSup_of_le hlt le_rfl
    _ ≤ ⨆ j ∈ s, ⨆ (_ : A.level j < k₀ + n),
        MeasurableSpace.comap (fun w : Ω × T ↦ y j w.2) inferInstance := le_iSup₂_of_le j hj le_rfl
    _ ≤ _ := le_sup_right

/-- Each level of the filtration is contained in the σ-algebra generated by the cell of level
`k₀ + n` of the first coordinate and the samples of the cells of `s` of lower level. -/
theorem resampleFiltration_le_comap [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (n : ℕ) :
    resampleFiltration A hy s k₀ n ≤ MeasurableSpace.comap
      (fun w : Ω × T ↦ (A.cellIndex (k₀ + n) w.1,
        fun j : {j ∈ s | A.level j < k₀ + n} ↦ y j w.2)) inferInstance := by
  set Φ := fun w : Ω × T ↦ (A.cellIndex (k₀ + n) w.1,
    fun j : {j ∈ s | A.level j < k₀ + n} ↦ y j w.2)
  have hΦ : Measurable[MeasurableSpace.comap Φ inferInstance] Φ := comap_measurable Φ
  refine sup_le ?_ (iSup₂_le fun j hj ↦ iSup_le fun hlt ↦ ?_)
  · rw [MeasurableSpace.comap_comp]
    calc MeasurableSpace.comap (A.cellIndex (k₀ + n) ∘ Prod.fst) ⊤
        ≤ MeasurableSpace.comap (A.cellIndex (k₀ + n) ∘ Prod.fst) inferInstance :=
          MeasurableSpace.comap_mono fun t _ ↦ DiscreteMeasurableSpace.forall_measurableSet t
      _ ≤ _ := (measurable_fst.comp hΦ).comap_le
  · have hj' : j ∈ {j ∈ s | A.level j < k₀ + n} := Finset.mem_filter.2 ⟨hj, hlt⟩
    have h : Measurable[MeasurableSpace.comap Φ inferInstance] fun w : Ω × T ↦ y j w.2 :=
      (measurable_pi_apply (⟨j, hj'⟩ : ({j ∈ s | A.level j < k₀ + n} : Finset ι))).comp
        (measurable_snd.comp hΦ)
    exact h.comap_le

/-- The measure on `Ω × T` is σ-finite on the initial σ-algebra of the filtration. -/
instance sigmaFinite_trim_resampleFiltration [IsProbabilityMeasure ν] :
    SigmaFinite ((μ.prod ν).trim ((resampleFiltration A hy s k₀).le 0)) := by
  -- The initial σ-algebra reveals the cell of level `k₀`, a set of finite measure.
  have hm : MeasurableSpace.comap (fun w : Ω × T ↦ A.cellIndex k₀ w.1) ⊤ ≤
      resampleFiltration A hy s k₀ 0 := by
    have h : (fun w : Ω × T ↦ A.cellIndex k₀ w.1) = A.cellIndex k₀ ∘ Prod.fst := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact comap_fst_le_resampleFiltration A hy s k₀ (by simp)
  have : SigmaFinite ((μ.prod ν).trim (hm.trans ((resampleFiltration A hy s k₀).le 0))) := by
    refine (sigmaFinite_trim_comap_iff _).2 fun i ↦ ?_
    have hpre : (fun w : Ω × T ↦ A.cellIndex k₀ w.1) ⁻¹' {i} =
        (A.cellIndex k₀ ⁻¹' {i}) ×ˢ univ := by
      ext; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
    refine (lt_of_le_of_lt (measure_mono fun x hx ↦ ?_) (A.measure_cell_lt_top i)).ne
    exact (A.cellIndex_eq_iff.1 hx).2
  exact sigmaFiniteTrim_mono _ hm

/-- A function of the cell of level `k₀ + n` of the first coordinate is strongly measurable at
time `n`. -/
theorem stronglyMeasurable_comp_cellIndex_fst {β : Type*} [TopologicalSpace β] (c : ι → β)
    (n : ℕ) :
    StronglyMeasurable[resampleFiltration A hy s k₀ n]
      fun w : Ω × T ↦ c (A.cellIndex (k₀ + n) w.1) := by
  let : MeasurableSpace ι := ⊤
  exact ((StronglyMeasurable.of_discrete (f := c)).comp_measurable ((comap_measurable
    (A.cellIndex (k₀ + n))).comp (comap_measurable Prod.fst))).mono
      (comap_fst_le_resampleFiltration A hy s k₀ le_rfl)

end Filtration

/-! ### The original and the resampled martingales -/

section Martingale

variable [Countable ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of the terms of `s` of level `k`. -/
def levelSum (s : Finset ι) (ψ : ι → Ω → E) (k : ℤ) (x : Ω) : E :=
  ∑ i ∈ s with A.level i = k, ψ i x

/-- The sum of the terms of `s` of level `k`, each evaluated at the sample of its cell, on the
event that the first coordinate lies in that cell. -/
def resampledLevelSum (y : ι → T → Ω) (s : Finset ι) (ψ : ι → Ω → E) (k : ℤ)
    (w : Ω × T) : E :=
  ∑ i ∈ s with A.level i = k, (A.cell i).indicator (fun _ ↦ ψ i (y i w.2)) w.1

omit [Countable ι] [NormedSpace ℝ E] in
/-- The defining formula of `TauCeti.AtomTree.levelSum`. -/
theorem levelSum_def (s : Finset ι) (ψ : ι → Ω → E) (k : ℤ) (x : Ω) :
    levelSum A s ψ k x = ∑ i ∈ s with A.level i = k, ψ i x :=
  -- `(rfl)` rather than `rfl`: this lemma is the supported unfolding interface, so the body of
  -- `levelSum` need not be exposed.
  (rfl)

omit [MeasurableSpace T] [Countable ι] [NormedSpace ℝ E] in
/-- The defining formula of `TauCeti.AtomTree.resampledLevelSum`. -/
theorem resampledLevelSum_def (y : ι → T → Ω) (s : Finset ι) (ψ : ι → Ω → E) (k : ℤ)
    (w : Ω × T) :
    resampledLevelSum A y s ψ k w =
      ∑ i ∈ s with A.level i = k, (A.cell i).indicator (fun _ ↦ ψ i (y i w.2)) w.1 :=
  -- `(rfl)` rather than `rfl`: this lemma is the supported unfolding interface, so the body of
  -- `resampledLevelSum` need not be exposed.
  (rfl)

variable {s : Finset ι} {ψ : ι → Ω → E}

omit [Countable ι] [NormedSpace ℝ E] in
/-- On a cell of level `k`, the level sum is the term of that cell. -/
theorem levelSum_eq_ite [DecidableEq ι] (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i) {i : ι}
    {k : ℤ} (hi : A.level i = k) {x : Ω} (hx : x ∈ A.cell i) :
    levelSum A s ψ k x = if i ∈ s then ψ i x else 0 := by
  have hzero : ∀ j ∈ s.filter (A.level · = k), j ≠ i → ψ j x = 0 := fun j hj hji ↦
    Function.notMem_support.1 fun h ↦
      (A.disjoint_cell ((Finset.mem_filter.1 hj).2.trans hi.symm) hji).notMem_of_mem_right hx
        (hsupp j (Finset.mem_filter.1 hj).1 h)
  rw [levelSum_def]
  split_ifs with his
  · exact Finset.sum_eq_single i hzero fun h ↦ (h (Finset.mem_filter.2 ⟨his, hi⟩)).elim
  · exact Finset.sum_eq_zero fun j hj ↦ hzero j hj fun h ↦ his (h ▸ (Finset.mem_filter.1 hj).1)

omit [Countable ι] [NormedSpace ℝ E] in
/-- Multiplying the level sum by a coefficient read off the cell of level `k` multiplies each
term by the coefficient of its cell. -/
theorem smul_levelSum {𝕜 : Type*} [DistribSMul 𝕜 E]
    (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i) (c : ι → 𝕜) (k : ℤ) (x : Ω) :
    c (A.cellIndex k x) • levelSum A s ψ k x = levelSum A s (fun i x ↦ c i • ψ i x) k x := by
  rw [levelSum_def, levelSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hx : x ∈ A.cell i
  · rw [A.cellIndex_eq_of_mem (Finset.mem_filter.1 hi).2 hx]
  · simp [Function.notMem_support.1 fun h ↦ hx (hsupp i (Finset.mem_filter.1 hi).1 h)]

omit [MeasurableSpace T] [Countable ι] [NormedSpace ℝ E] in
/-- Multiplying the resampled level sum by a coefficient read off the cell of level `k` of the
first coordinate multiplies each term by the coefficient of its cell. -/
theorem smul_resampledLevelSum {𝕜 : Type*} [DistribSMul 𝕜 E] (c : ι → 𝕜)
    (k : ℤ) (w : Ω × T) :
    c (A.cellIndex k w.1) • resampledLevelSum A y s ψ k w =
      resampledLevelSum A y s (fun i x ↦ c i • ψ i x) k w := by
  rw [resampledLevelSum_def, resampledLevelSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hx : w.1 ∈ A.cell i
  · simp [hx, A.cellIndex_eq_of_mem (Finset.mem_filter.1 hi).2 hx]
  · simp [hx]

omit [Countable ι] in
/-- Regrouping a sum over `s` by the levels, when all levels lie in `[k₀, k₀ + N)`. -/
private theorem sum_range_sum_level {M : Type*} [AddCommMonoid M] {k₀ : ℤ} {N : ℕ}
    (hs : ∀ i ∈ s, k₀ ≤ A.level i ∧ A.level i < k₀ + N) (F : ι → M) :
    ∑ m ∈ Finset.range N, ∑ i ∈ s with A.level i = k₀ + m, F i = ∑ i ∈ s, F i := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ (A.level i - k₀).toNat)
    (t := Finset.range N) fun i hi ↦ Finset.mem_range.2 (by have := hs i hi; omega)]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr (Finset.filter_congr fun i hi ↦ ?_)
    fun _ _ ↦ rfl
  have := hs i hi
  omega

omit [Countable ι] [NormedSpace ℝ E] in
/-- When all levels of `s` lie in `[k₀, k₀ + N)`, the level sums of the levels `k₀ + m` for
`m < N` add up to the sum over `s`. -/
theorem sum_range_levelSum {k₀ : ℤ} {N : ℕ}
    (hs : ∀ i ∈ s, k₀ ≤ A.level i ∧ A.level i < k₀ + N) (x : Ω) :
    ∑ m ∈ Finset.range N, levelSum A s ψ (k₀ + m) x = ∑ i ∈ s, ψ i x :=
  sum_range_sum_level A hs _

omit [MeasurableSpace T] [Countable ι] [NormedSpace ℝ E] in
/-- When all levels of `s` lie in `[k₀, k₀ + N)`, the resampled level sums of the levels `k₀ + m`
for `m < N` add up to the resampled sum over `s`. -/
theorem sum_range_resampledLevelSum {k₀ : ℤ} {N : ℕ}
    (hs : ∀ i ∈ s, k₀ ≤ A.level i ∧ A.level i < k₀ + N) (w : Ω × T) :
    ∑ m ∈ Finset.range N, resampledLevelSum A y s ψ (k₀ + m) w =
      ∑ i ∈ s, (A.cell i).indicator (fun _ ↦ ψ i (y i w.2)) w.1 :=
  sum_range_sum_level A hs _

omit [NormedSpace ℝ E] in
/-- The level sum is determined by the cells of the next level. -/
theorem stronglyMeasurable_levelSum (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (k : ℤ) :
    StronglyMeasurable[MeasurableSpace.comap (A.cellIndex (k + 1)) ⊤] (levelSum A s ψ k) := by
  rw [funext (levelSum_def A s ψ k)]
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
  rw [← (Finset.mem_filter.1 hi).2]
  exact A.stronglyMeasurable_comap_cellIndex_level_add_one (hsupp i (Finset.mem_filter.1 hi).1)
    (hconst i (Finset.mem_filter.1 hi).1)

variable [IsProbabilityMeasure ν] (hy : ∀ i, Measurable (y i)) (hind : iIndepFun y ν)
  (hlaw : ∀ i, ν.map (y i) = (μ (A.cell i))⁻¹ • μ.restrict (A.cell i))

include hy hlaw in
/-- Almost surely the resampled point lies in the cell of the original point. -/
theorem ae_resample_mem (k : ℤ) :
    ∀ᵐ w ∂μ.prod ν, y (A.cellIndex k w.1) w.2 ∈ A.cell (A.cellIndex k w.1) := by
  let : MeasurableSpace ι := ⊤
  have h := identDistrib_resample_empty A hy hlaw k
  set B : Set ((Ω × Ω) × (ι × ((∅ : Finset ι) → Ω))) := {z | z.1.1 ∈ A.cell z.2.1}
  have hB : MeasurableSet B := by
    have : B = ⋃ i, {z | z.2.1 = i} ∩ {z | z.1.1 ∈ A.cell i} := by
      ext z
      simp [B]
    rw [this]
    exact MeasurableSet.iUnion fun i ↦ ((measurable_fst.comp measurable_snd)
      (measurableSet_singleton i)).inter ((measurable_fst.comp measurable_fst)
        (A.measurableSet_cell i))
  rw [ae_iff]
  convert (h.measure_mem_eq hB.compl).symm using 1
  · -- The event of `ae_iff` is the preimage of `Bᶜ` under the pair map, by definition of `B`.
    rfl
  · have : (fun w : Ω × T ↦ ((w.1, y (A.cellIndex k w.1) w.2),
        (A.cellIndex k w.1, fun j : (∅ : Finset ι) ↦ y j w.2))) ⁻¹' Bᶜ = ∅ := by
      ext w
      simp [B, A.mem_cell_cellIndex]
    rw [this, measure_empty]

include hy hlaw in
/-- The resampled point has the law of the original point. -/
theorem measurePreserving_resample (k : ℤ) :
    MeasurePreserving (fun w : Ω × T ↦ y (A.cellIndex k w.1) w.2) (μ.prod ν) μ := by
  let : MeasurableSpace ι := ⊤
  have h := (identDistrib_resample_empty A hy hlaw k).comp
    (measurable_fst.comp measurable_fst)
  exact ⟨measurable_resample A hy k, h.map_eq.symm.trans (Measure.map_fst_prod.trans (by simp))⟩

include hy hlaw in
omit [NormedSpace ℝ E] in
/-- The resampled level sum is the level sum at the resampled point. -/
theorem resampledLevelSum_ae_eq (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (k : ℤ) :
    resampledLevelSum A y s ψ k =ᵐ[μ.prod ν]
      fun w ↦ levelSum A s ψ k (y (A.cellIndex k w.1) w.2) := by
  filter_upwards [ae_resample_mem A hy hlaw k] with w hw
  rw [resampledLevelSum_def, levelSum_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik := (Finset.mem_filter.1 hi).2
  by_cases hx : w.1 ∈ A.cell i
  · rw [indicator_of_mem hx, A.cellIndex_eq_of_mem hik hx]
  · have hne : A.cellIndex k w.1 ≠ i := fun h ↦ hx (h ▸ A.mem_cell_cellIndex k w.1)
    have hnot : y (A.cellIndex k w.1) w.2 ∉ A.cell i :=
      (A.disjoint_cell ((A.level_cellIndex k w.1).trans hik.symm) hne).notMem_of_mem_left hw
    rw [indicator_of_notMem hx,
      Function.notMem_support.1 fun h ↦ hnot (hsupp i (Finset.mem_filter.1 hi).1 h)]

variable (s) (k₀ : ℤ)

omit [NormedSpace ℝ E] in
/-- The resampled level sum of level `k₀ + n` is revealed at time `n + 1`. -/
theorem stronglyMeasurable_resampledLevelSum
    (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (n : ℕ) :
    StronglyMeasurable[resampleFiltration A hy s k₀ (n + 1)]
      (resampledLevelSum A y s ψ (k₀ + n)) := by
  let : MeasurableSpace ι := ⊤
  rw [funext (resampledLevelSum_def A y s ψ (k₀ + n))]
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
  have hik := (Finset.mem_filter.1 hi).2
  have hψ : StronglyMeasurable (ψ i) :=
    (A.stronglyMeasurable_comap_cellIndex_level_add_one (hsupp i (Finset.mem_filter.1 hi).1)
      (hconst i (Finset.mem_filter.1 hi).1)).mono
      (A.measurable_cellIndex _).comap_le
  have h : (fun w : Ω × T ↦ (A.cell i).indicator (fun _ ↦ ψ i (y i w.2)) w.1) =
      (Prod.fst ⁻¹' A.cell i).indicator fun w ↦ ψ i (y i w.2) := by
    funext w
    by_cases hw : w.1 ∈ A.cell i <;> simp [hw]
  rw [h]
  refine StronglyMeasurable.indicator ?_ ?_
  · exact (hψ.comp_measurable (comap_measurable fun w : Ω × T ↦ y i w.2)).mono
      (comap_sample_le_resampleFiltration A hy s k₀ (Finset.mem_filter.1 hi).1
        (by push_cast; omega))
  · refine comap_fst_le_resampleFiltration A hy s k₀ (k := k₀ + n) (by push_cast; omega) _ ?_
    exact MeasurableSpace.measurableSet_comap.2 ⟨A.cell i, MeasurableSpace.measurableSet_comap.2
      ⟨{i}, trivial, A.cellIndex_preimage_singleton hik⟩, rfl⟩

omit [NormedSpace ℝ E] in
/-- The level sum of level `k₀ + n`, read on the first coordinate, is revealed at time `n + 1`. -/
theorem stronglyMeasurable_levelSum_fst
    (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (n : ℕ) :
    StronglyMeasurable[resampleFiltration A hy s k₀ (n + 1)]
      (fun w : Ω × T ↦ levelSum A s ψ (k₀ + n) w.1) :=
  ((stronglyMeasurable_levelSum A hsupp hconst (k₀ + n)).comp_measurable
    (comap_measurable Prod.fst)).mono
      (comap_fst_le_resampleFiltration A hy s k₀ (by push_cast; omega))

/-- The level sum of level `k₀ + n`, read on the first coordinate, has relative conditional
expectation zero given `resampleFiltration A hy s k₀ n`. -/
theorem isRelativeCondExp_levelSum (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hmean : ∀ i ∈ s, ∫ x, ψ i x ∂μ = 0) (n : ℕ) :
    IsRelativeCondExp ((resampleFiltration A hy s k₀).le n) (μ.prod ν)
      (fun w ↦ levelSum A s ψ (k₀ + n) w.1) 0 := by
  -- On each cell of level `k₀ + n` the level sum has integral zero, and the past adds only
  -- samples independent of the first coordinate.
  let : MeasurableSpace ι := ⊤
  have := A.sigmaFinite
  refine ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun S hS hSint _ ↦ ?_⟩
  simp only [Pi.zero_apply, integral_zero]
  set k := k₀ + n
  set J : Finset ι := {j ∈ s | A.level j < k}
  obtain ⟨U, hU, rfl⟩ := resampleFiltration_le_comap A hy s k₀ n S hS
  set Φ : Ω × T → ι × (J → Ω) := fun w ↦ (A.cellIndex k w.1, fun j : J ↦ y j w.2)
  have hY : Measurable fun t (j : J) ↦ y j t := measurable_pi_iff.2 fun j ↦ hy j
  have hSm : MeasurableSet (Φ ⁻¹' U) :=
    (((A.measurable_cellIndex k).comp measurable_fst).prodMk (hY.comp measurable_snd)) hU
  have hint := hSint.integrable_indicator hSm
  have hρ := A.prod_eq_sum_prod_restrict_cell (ν := ν) k
  rw [hρ] at hint
  rw [← integral_indicator hSm, hρ, integral_sum_measure hint]
  refine ((tsum_congr fun i ↦ ?_).trans (tsum_zero (α := E))).symm
  obtain ⟨i, hi⟩ := i
  set M := μ.restrict (A.cell i)
  have hae : ∀ᵐ w ∂M.prod ν, A.cellIndex k w.1 = i := A.ae_prod_restrict_cell_cellIndex_eq hi
  set Ui : Set T := (fun t ↦ (i, fun j : J ↦ y j t)) ⁻¹' U
  -- The cell sum has integral zero on the cell `i`.
  have hcell : ∫ x, levelSum A s ψ k x ∂M = 0 := by
    classical
    rw [setIntegral_congr_fun (A.measurableSet_cell i) fun x hx ↦ levelSum_eq_ite A hsupp hi hx]
    split_ifs with his
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        Function.notMem_support.1 fun h ↦ hx (hsupp i his h), hmean i his]
    · exact integral_zero _ _
  calc ∫ w, (Φ ⁻¹' U).indicator (fun w ↦ levelSum A s ψ k w.1) w ∂M.prod ν
      = ∫ w, Ui.indicator (1 : T → ℝ) w.2 • levelSum A s ψ k w.1 ∂M.prod ν := by
        refine integral_congr_ae (hae.mono fun w hw ↦ ?_)
        have hmem : w ∈ Φ ⁻¹' U ↔ w.2 ∈ Ui := by simp only [mem_preimage, Φ, Ui, hw]
        by_cases h : w.2 ∈ Ui
        · simp [indicator_of_mem (hmem.2 h), indicator_of_mem h]
        · simp [indicator_of_notMem (mt hmem.1 h), indicator_of_notMem h]
    _ = (∫ t, Ui.indicator (1 : T → ℝ) t ∂ν) • ∫ x, levelSum A s ψ k x ∂M := by
        rw [← integral_prod_swap]
        exact integral_prod_smul _ _
    _ = 0 := by rw [hcell, smul_zero]

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
include hind hlaw in
/-- The level sum and the resampled level sum are conditionally exchangeable given the past. -/
theorem condIdentDistrib_levelSum (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (n : ℕ) :
    CondIdentDistrib (resampleFiltration A hy s k₀ n)
      (fun w ↦ (levelSum A s ψ (k₀ + n) w.1, resampledLevelSum A y s ψ (k₀ + n) w))
      (fun w ↦ (resampledLevelSum A y s ψ (k₀ + n) w, levelSum A s ψ (k₀ + n) w.1))
      (μ.prod ν) := by
  let : MeasurableSpace ι := ⊤
  have hpts := ((identDistrib_resample A hy hind hlaw (k₀ + n) {j ∈ s | A.level j < k₀ + n}
    fun j hj ↦ (Finset.mem_filter.1 hj).2.ne).condIdentDistrib_comap).mono
      (resampleFiltration_le_comap A hy s k₀ n)
  have hΨ : Measurable (levelSum A s ψ (k₀ + n)) :=
    ((stronglyMeasurable_levelSum A hsupp hconst (k₀ + n)).mono
      (A.measurable_cellIndex _).comap_le).measurable
  have he := resampledLevelSum_ae_eq A hy hlaw (s := s) hsupp (k₀ + n)
  exact (hpts.comp (hΨ.prodMap hΨ)).congr (he.mono fun w hw ↦ Prod.ext rfl hw.symm)
    (he.mono fun w hw ↦ Prod.ext hw.symm rfl)

include hind hlaw in
/-- The resampled level sum has relative conditional mean zero given the past. -/
theorem isRelativeCondExp_resampledLevelSum
    (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (hmean : ∀ i ∈ s, ∫ x, ψ i x ∂μ = 0)
    (n : ℕ) :
    IsRelativeCondExp ((resampleFiltration A hy s k₀).le n) (μ.prod ν)
      (resampledLevelSum A y s ψ (k₀ + n)) 0 := by
  refine ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun S hS hSint _ ↦ ?_⟩
  have h := (condIdentDistrib_iff.1
    (condIdentDistrib_levelSum A s hy hind hlaw k₀ hsupp hconst n) S hS).comp measurable_fst
  exact ((isRelativeCondExp_levelSum A s hy k₀ hsupp hmean n).setIntegral_eq hS
    (h.integrable_iff.2 hSint) integrableOn_zero).trans h.integral_eq

omit [MeasurableSpace E] [BorelSpace E] in
variable [CompleteSpace E] in
/-- The partial sums of the level sums form a martingale on a cover. -/
theorem martingaleOnCover_levelSum {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hmem : ∀ i ∈ s, MemLp (ψ i) p μ) (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (hmean : ∀ i ∈ s, ∫ x, ψ i x ∂μ = 0) :
    MartingaleOnCover (fun n w ↦ ∑ m ∈ Finset.range n, levelSum A s ψ (k₀ + m) w.1)
      (resampleFiltration A hy s k₀) (μ.prod ν) := by
  have hL (k : ℤ) : MemLp (fun w : Ω × T ↦ levelSum A s ψ k w.1) p (μ.prod ν) :=
    (memLp_finsetSum _ fun i hi ↦ hmem i (Finset.mem_filter.1 hi).1).comp_measurePreserving
      measurePreserving_fst
  simpa using martingaleOnCover_sum_range (u := fun _ ↦ (0 : E)) stronglyMeasurable_const
    (integrable_zero _ _ _).sigmaIntegrable
    (stronglyMeasurable_levelSum_fst A s hy k₀ hsupp hconst)
    (fun n ↦ (hL (k₀ + n)).sigmaIntegrable _ hp)
    (isRelativeCondExp_levelSum A s hy k₀ hsupp hmean)

variable [CompleteSpace E] in
include hind hlaw in
/-- The partial sums of the resampled level sums form a martingale on a cover. -/
theorem martingaleOnCover_resampledLevelSum {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hmem : ∀ i ∈ s, MemLp (ψ i) p μ) (hsupp : ∀ i ∈ s, Function.support (ψ i) ⊆ A.cell i)
    (hconst : ∀ i ∈ s, A.ConstOnChildren i (ψ i)) (hmean : ∀ i ∈ s, ∫ x, ψ i x ∂μ = 0) :
    MartingaleOnCover (fun n w ↦ ∑ m ∈ Finset.range n, resampledLevelSum A y s ψ (k₀ + m) w)
      (resampleFiltration A hy s k₀) (μ.prod ν) := by
  have hL (k : ℤ) : MemLp (resampledLevelSum A y s ψ k) p (μ.prod ν) :=
    ((memLp_finsetSum _ fun i hi ↦ hmem i (Finset.mem_filter.1 hi).1).comp_measurePreserving
      (measurePreserving_resample A hy hlaw k)).ae_eq
        (resampledLevelSum_ae_eq A hy hlaw hsupp k).symm
  simpa using martingaleOnCover_sum_range (u := fun _ ↦ (0 : E)) stronglyMeasurable_const
    (integrable_zero _ _ _).sigmaIntegrable
    (stronglyMeasurable_resampledLevelSum A s hy k₀ hsupp hconst)
    (fun n ↦ (hL (k₀ + n)).sigmaIntegrable _ hp)
    (isRelativeCondExp_resampledLevelSum A s hy hind hlaw k₀ hsupp hconst hmean)

end Martingale

/-! ### A single resampled term -/

section Single

variable [Countable ι] {E : Type*} [Zero E] [IsProbabilityMeasure ν] (hy : ∀ i, Measurable (y i))
  (hlaw : ∀ i, ν.map (y i) = (μ (A.cell i))⁻¹ • μ.restrict (A.cell i))

include hy hlaw in
/-- A function supported in the cell `i`, evaluated at the sample of that cell on the event that
the point lies in the cell, is almost surely the function evaluated at the resampled point of
the level of `i`. -/
theorem indicator_resample_ae_eq {φ : Ω → E} {i : ι} (hsupp : Function.support φ ⊆ A.cell i) :
    (fun w : Ω × T ↦ (A.cell i).indicator (fun _ ↦ φ (y i w.2)) w.1) =ᵐ[μ.prod ν]
      fun w ↦ φ (y (A.cellIndex (A.level i) w.1) w.2) := by
  filter_upwards [ae_resample_mem A hy hlaw (A.level i)] with w hw
  by_cases hx : w.1 ∈ A.cell i
  · rw [indicator_of_mem hx, A.cellIndex_eq_of_mem rfl hx]
  · have hne : A.cellIndex (A.level i) w.1 ≠ i := fun h ↦ hx (h ▸ A.mem_cell_cellIndex _ w.1)
    have hnot : y (A.cellIndex (A.level i) w.1) w.2 ∉ A.cell i :=
      (A.disjoint_cell (A.level_cellIndex _ w.1) hne).notMem_of_mem_left hw
    rw [indicator_of_notMem hx, Function.notMem_support.1 fun h ↦ hnot (hsupp h)]

variable [TopologicalSpace E] [ContinuousENorm E]

include hy hlaw in
/-- Evaluating a function supported in the cell `i` at the sample of that cell, on the event that
the point lies in the cell, preserves its `Lᵖ` seminorm. -/
theorem eLpNorm_indicator_resample {φ : Ω → E} {i : ι} (hφ : AEStronglyMeasurable φ μ)
    (hsupp : Function.support φ ⊆ A.cell i) (p : ℝ≥0∞) :
    eLpNorm (fun w : Ω × T ↦ (A.cell i).indicator (fun _ ↦ φ (y i w.2)) w.1) p (μ.prod ν) =
      eLpNorm φ p μ := by
  rw [eLpNorm_congr_ae (A.indicator_resample_ae_eq hy hlaw hsupp)]
  exact eLpNorm_comp_measurePreserving hφ (A.measurePreserving_resample hy hlaw _)

include hy hlaw in
/-- A function in `Lᵖ(μ)` supported in the cell `i`, evaluated at the sample of that cell on the
event that the point lies in the cell, belongs to `Lᵖ(μ ⊗ ν)`. -/
theorem memLp_indicator_resample {φ : Ω → E} {i : ι} {p : ℝ≥0∞} (hφ : MemLp φ p μ)
    (hsupp : Function.support φ ⊆ A.cell i) :
    MemLp (fun w : Ω × T ↦ (A.cell i).indicator (fun _ ↦ φ (y i w.2)) w.1) p (μ.prod ν) :=
  (hφ.comp_measurePreserving (A.measurePreserving_resample hy hlaw (A.level i))).ae_eq
    (A.indicator_resample_ae_eq hy hlaw hsupp).symm

end Single

end TauCeti.AtomTree
