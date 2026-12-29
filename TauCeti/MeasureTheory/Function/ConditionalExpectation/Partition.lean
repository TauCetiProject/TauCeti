/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Average
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.MeasurableSpace.CountablePartition
import TauCeti.MeasureTheory.MeasurableSpace.Discrete
import TauCeti.MeasureTheory.Measure.Trim

/-!
# The conditional expectation for a partition

The σ-algebra pulled back along a map `q : α → β` is the σ-algebra of the partition of `α` into
the fibres of `q`. The conditional expectation with respect to it averages over each fibre. On a
finite discrete space with counting measure this holds exactly. For a countable partition into
fibres of finite measure, the nonnegative conditional expectation `MeasureTheory.condLExp` agrees
almost everywhere with the average over the fibre of each point; dyadic filtrations are of this
kind.

More generally, let `a` be a sub-σ-algebra containing countably many disjoint cells `D i` of finite
measure such that every set of `a` agrees almost everywhere with a union of cells, for instance the
levels of a dyadic filtration (`TauCeti.DyadicLevel`) or a countable cylinder partition. Then the
conditional expectation of an integrable Banach-valued `f` with respect to `a` is almost everywhere
the `tsum` over the cells of the indicator of the average of `f` over each cell
(`TauCeti.condExp_ae_eq_tsum_indicator_setAverage`), hence agrees almost everywhere on each cell
`D i` with `⨍ x in D i, f x ∂μ` (`TauCeti.condExp_ae_restrict_eq_setAverage`). When `ι` is finite
this specializes to a finite sum (`TauCeti.condExp_ae_eq_sum_indicator_setAverage`), giving a
version with finitely many values. The σ-algebra `a` may contain further null sets, so it need not
be the σ-algebra pulled back along the index of the cells.

The same cell averages produce operator-measurable representatives of operator fields. Let
`v : Ω → E →L[𝕜] Y` be an operator field whose orbits `ω ↦ v ω x` are almost everywhere strongly
`a`-measurable and bounded by `C ‖x‖`, where the exceptional null set may depend on `x`. Such a
field need not be strongly measurable as a map into the operators. Averaging each orbit over each
cell gives a field that is strongly `a`-measurable as a map into the operators, is bounded by `C`
everywhere, and has the same orbits as `v` almost everywhere. Continuous images of it, such as its
field of Banach-space adjoints, are then strongly `a`-measurable as well.

For an arbitrary finite measure and sub-σ-algebra of a finite discrete space, the conditional
expectation is still given by a single real matrix, the conditional expectations of the point
masses, for functions with values in every real Banach space. Operators assembled from conditional
expectations, such as martingale differences, therefore act on every Banach space by the same
scalar matrix.

## Main declarations

* `TauCeti.measurable_fiberAverage`: the fibre average `Function.fiberAverage q g` is
  measurable for the σ-algebra of the fibres of `q`.
* `TauCeti.condExp_comap_count`: on a finite discrete space with counting measure, the
  conditional expectation `μ[g | comap q ⊤]` of any function `g` is `fiberAverage q g`.
* `TauCeti.condLExp_comap_ae_eq_setLAverage`: for a countable partition into fibres of finite
  measure, the nonnegative conditional expectation of any `[0, ∞]`-valued function agrees almost
  everywhere with its average over the fibre of each point.
* `TauCeti.ae_eq_biUnion_of_measurableSet_generateFrom_range`: when a pairwise-disjoint family
  covers a conull domain, every set measurable for its generated σ-algebra agrees almost everywhere
  with a union of cells.
* `TauCeti.condExp_ae_eq_tsum_indicator_setAverage`, `TauCeti.condExp_ae_restrict_eq_setAverage`,
  `TauCeti.condExp_indicator_ae_restrict_eq_div`, `TauCeti.ae_le_condExp_indicator_of_forall_cell`:
  for countably many finite-measure disjoint cells generating `a` up to null sets, `μ[f | a]` is
  almost everywhere the `tsum` of indicator cell averages, equals `⨍ x in D i, f x ∂μ` on each
  cell, and satisfies cellwise density lower bounds for indicators.
* `TauCeti.condExp_ae_eq_sum_indicator_setAverage`: finite-index specialization of
  `TauCeti.condExp_ae_eq_tsum_indicator_setAverage`.
* `TauCeti.exists_finite_range_ae_eq_condExp`: in the finite-index situation, `μ[f | a]` has an
  `a`-strongly measurable version with finitely many values.
* `TauCeti.exists_stronglyMeasurable_clm_ae_apply_eq`: for cells generating `a` up to null sets,
  an operator field with almost everywhere strongly `a`-measurable bounded orbits agrees orbitwise
  almost everywhere with the strongly `a`-measurable field of its cell averages.
* `TauCeti.condExp_ae_eq_sum_smul`: on a finite discrete space, `μ[g | m]` is almost everywhere
  `x ↦ ∑ y, μ[Set.indicator {y} (fun _ ↦ 1) | m] x • g y`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5, pp. 232–234 (atom averages of operator-valued multipliers on finite
  filtrations, which make their adjoints predictable).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Partition

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

open Function

/-- The fibre average of `g` is measurable for the σ-algebra of the fibres of `q`. -/
theorem measurable_fiberAverage [MeasurableSpace E] (g : α → E) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
  rw [fiberAverage_eq_comp]
  exact measurable_from_top.comp (comap_measurable q)

variable [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation with respect to the σ-algebra
pulled back along `q` averages over each fibre. -/
@[simp]
theorem condExp_comap_count (g : α → F) :
    (Measure.count : Measure α)[g | MeasurableSpace.comap q ⊤] = fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine funext (Measure.ae_count_iff.1 (ae_eq_condExp_of_forall_setIntegral_eq
    (MeasurableSpace.le_of_discrete _) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm)
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

end Partition

section CountablePartition

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [Countable ι] {cell : Ω → ι}

/-- **Conditioning on a countable partition.** Let the sub-σ-algebra be generated by the
partition of the space into the fibres of a map `cell` to a countable type, and let every fibre
have finite measure. Then the nonnegative conditional expectation of `X` is almost everywhere the
average of `X` over the fibre of each point. No measurability of `X` is needed. Without the
finiteness of the fibres the statement fails: the trimmed measure is then not σ-finite, so the
conditional expectation is `0`, while the averages over the fibres of finite measure need not be.

This is the nonnegative counterpart of `TauCeti.isRelativeCondExp_comap_iff` for relative
conditional expectations of Banach-valued functions. -/
theorem condLExp_comap_ae_eq_setLAverage (hm : MeasurableSpace.comap cell ⊤ ≤ m₀)
    (hfin : ∀ i, P (cell ⁻¹' {i}) ≠ ∞) (X : Ω → ℝ≥0∞) :
    P⁻[X | MeasurableSpace.comap cell ⊤] =ᵐ[P] fun x => ⨍⁻ y in cell ⁻¹' {cell x}, X y ∂P := by
  have : SigmaFinite (P.trim hm) := (sigmaFinite_trim_comap_iff hm).2 hfin
  have hfib (i : ι) : MeasurableSet (cell ⁻¹' {i}) :=
    hm _ (MeasurableSpace.measurableSet_comap.2 ⟨{i}, trivial, rfl⟩)
  refine (ae_eq_condLExp hm P X
    ((measurable_from_top (f := fun i => ⨍⁻ y in cell ⁻¹' {i}, X y ∂P)).comp
      (comap_measurable cell)) ?_).symm
  intro s hs
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  -- Split both integrals along the fibres; on each fibre the average integrates to the integral.
  rw [← Set.biUnion_preimage_singleton cell S,
    lintegral_biUnion S.to_countable (fun i _ => hfib i) (Set.pairwiseDisjoint_fiber cell S),
    lintegral_biUnion S.to_countable (fun i _ => hfib i) (Set.pairwiseDisjoint_fiber cell S)]
  refine tsum_congr fun ⟨i, _⟩ => ?_
  rw [setLIntegral_congr_fun (g := fun _ => ⨍⁻ y in cell ⁻¹' {i}, X y ∂P) (hfib i)
    fun x hx => by simp [Set.mem_singleton_iff.1 hx], setLIntegral_const, mul_comm,
    measure_mul_setLAverage _ (hfin i)]

end CountablePartition

section AePartition

open Filter Function Set

variable {Ω ι E : Type*} {a m : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Set Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- When a pairwise-disjoint family `C` covers a conull domain, every set measurable for
`MeasurableSpace.generateFrom (Set.range C)` agrees almost everywhere with a union of cells. No
countability assumption on `ι` is needed. -/
theorem ae_eq_biUnion_of_measurableSet_generateFrom_range {C : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on C)) (hcov : μ (⋃ i, C i)ᶜ = 0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.generateFrom (range C)] A) :
    ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, C i := by
  obtain ⟨I, rfl | rfl⟩ :=
    exists_eq_biUnion_or_union_compl_of_measurableSet_generateFrom_range hdisj hA
  · exact ⟨I, .rfl⟩
  · refine ⟨I, ?_⟩
    filter_upwards [mem_ae_iff.mpr hcov] with x hx
    exact ⟨fun h ↦ h.resolve_right fun h' ↦ h' hx, Or.inl⟩

private theorem tsum_indicator_apply_of_mem {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (hdisj : Pairwise (Disjoint on D)) (c : ι → E) {i : ι} {ω : Ω} (hω : ω ∈ D i) :
    (∑' j, (D j).indicator (fun _ ↦ c j) ω) = c i := by
  rw [tsum_eq_single i fun j hji ↦ indicator_of_notMem ((hdisj hji.symm).notMem_of_mem_left hω) _,
    indicator_of_mem hω]

private theorem tsum_indicator_apply_of_notMem {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (c : ι → E) {ω : Ω} (hω : ∀ i, ω ∉ D i) :
    (∑' j, (D j).indicator (fun _ ↦ c j) ω) = 0 := by
  rw [tsum_congr fun j ↦ indicator_of_notMem (hω j) _, tsum_zero]

private theorem measure_compl_iUnion_eq_zero_of_ae_biUnion
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) :
    μ (⋃ i, D i)ᶜ = 0 := by
  obtain ⟨I, hI⟩ := hae univ MeasurableSet.univ
  exact measure_mono_null (compl_subset_compl.mpr (iUnion₂_subset fun i _ ↦ subset_iUnion D i))
    (ae_eq_univ.mp hI.symm)

private theorem sigmaFinite_trim_of_ae_biUnion [Countable ι] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hfin : ∀ i, μ (D i) ≠ ∞)
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) :
    SigmaFinite (μ.trim ha) := by
  let _ := Encodable.ofCountable (Option ι)
  let S : ℕ → Set Ω := fun n ↦ match Encodable.decode₂ (Option ι) n with
    | none => ∅
    | some none => (⋃ i, D i)ᶜ
    | some (some i) => D i
  have hSfin (n : ℕ) : μ.trim ha (S n) < ∞ := by
    dsimp only [S]
    cases Encodable.decode₂ (Option ι) n with
    | none => simp
    | some o => cases o with
      | none =>
        rw [trim_measurableSet_eq ha (MeasurableSet.iUnion hD).compl,
          measure_compl_iUnion_eq_zero_of_ae_biUnion hae]
        exact ENNReal.zero_lt_top
      | some i => rw [trim_measurableSet_eq ha (hD i)]; exact (hfin i).lt_top
  refine ⟨⟨{ set := S, set_mem := fun _ ↦ mem_univ _, finite := hSfin, spanning := ?_ }⟩⟩
  refine eq_univ_of_forall fun ω ↦ mem_iUnion.mpr ?_
  by_cases hω : ∃ i, ω ∈ D i
  · obtain ⟨i, hi⟩ := hω
    exact ⟨Encodable.encode (some i), by simpa [S, Encodable.decode₂_encode] using hi⟩
  · exact ⟨Encodable.encode (none : Option ι), by simpa [S, Encodable.decode₂_encode] using hω⟩

private theorem integrable_tsum_indicator_setAverage [Countable ι] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun ω ↦ ∑' i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω) μ := by
  let g : Ω → E := fun ω ↦ ∑' i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω
  have hsm : StronglyMeasurable[a] g :=
    @StronglyMeasurable.tsum Ω E ι a _ _ _ _ _ _ _ _ _ fun i ↦
      stronglyMeasurable_const.indicator (hD i)
  refine ⟨(hsm.mono ha).aestronglyMeasurable, ?_⟩
  have hU : MeasurableSet[m] (⋃ i, D i) := MeasurableSet.iUnion fun i ↦ ha _ (hD i)
  have h0 : ∫⁻ ω in (⋃ i, D i)ᶜ, ‖g ω‖ₑ ∂μ = 0 :=
    setLIntegral_eq_zero hU.compl fun ω hω ↦ by
      have hnot : ∀ i, ω ∉ D i := fun i hi ↦ hω (mem_iUnion.mpr ⟨i, hi⟩)
      simp [g, tsum_indicator_apply_of_notMem _ hnot]
  have hcell (i : ι) : ∫⁻ ω in D i, ‖g ω‖ₑ ∂μ ≤ ∫⁻ ω in D i, ‖f ω‖ₑ ∂μ := by
    rw [setLIntegral_congr_fun (ha _ (hD i)) (fun _ hω ↦ by
        rw [show g _ = ⨍ x in D i, f x ∂μ from tsum_indicator_apply_of_mem hdisj _ hω]),
      setLIntegral_const, mul_comm]
    exact TauCeti.measure_mul_enorm_setAverage_le μ f (D i)
  have hle : ∫⁻ ω, ‖g ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖f ω‖ₑ ∂μ := calc
    ∫⁻ ω, ‖g ω‖ₑ ∂μ = ∑' i, ∫⁻ ω in D i, ‖g ω‖ₑ ∂μ := by
      rw [← lintegral_add_compl _ hU, h0, add_zero, lintegral_iUnion (fun i ↦ ha _ (hD i)) hdisj]
    _ ≤ ∑' i, ∫⁻ ω in D i, ‖f ω‖ₑ ∂μ := tsum_le_tsum hcell
    _ ≤ ∫⁻ ω, ‖f ω‖ₑ ∂μ := by
      rw [← lintegral_iUnion (fun i ↦ ha _ (hD i)) hdisj]
      exact setLIntegral_le_lintegral _ _
  exact hle.trans_lt hf.hasFiniteIntegral

/-- **The conditional expectation for countably many cells generating a σ-algebra up to null
sets.** Let countably many disjoint finite-measure cells `D i` of a sub-σ-algebra `a` generate `a`
up to `μ`-null sets: every set of `a` agrees almost everywhere with a union of cells. Then the
conditional expectation of an integrable Banach-valued `f` is almost everywhere the `tsum` over the
cells of the indicator of the average of `f` over each cell. -/
theorem condExp_ae_eq_tsum_indicator_setAverage [Countable ι] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hfin : ∀ i, μ (D i) ≠ ∞)
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {f : Ω → E}
    (hf : Integrable f μ) :
    μ[f | a] =ᵐ[μ] fun ω ↦ ∑' i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω := by
  have : SigmaFinite (μ.trim ha) := sigmaFinite_trim_of_ae_biUnion ha hD hfin hae
  set g : Ω → E := fun ω ↦ ∑' i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω
  have hg : Integrable g μ := integrable_tsum_indicator_setAverage ha hD hdisj hf
  have hcell (i : ι) : ∫ x in D i, g x ∂μ = ∫ x in D i, f x ∂μ := by
    rw [setIntegral_congr_fun (ha _ (hD i)) fun _ hω ↦ tsum_indicator_apply_of_mem hdisj _ hω,
      setIntegral_const, setAverage_eq]
    rcases eq_or_ne (μ (D i)) 0 with h0 | hpos
    · rw [measureReal_def, h0, ENNReal.toReal_zero, zero_smul, setIntegral_measure_zero _ h0]
    · rw [smul_smul, mul_inv_cancel₀ (show μ.real (D i) ≠ 0 from
        (ENNReal.toReal_pos hpos (hfin i)).ne'), one_smul]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := g) ha hf (fun _ _ _ ↦ hg.integrableOn)
    (fun s hs _ ↦ ?_) (@StronglyMeasurable.tsum Ω E ι a _ _ _ _ _ _ _ _ _ fun i ↦
      stronglyMeasurable_const.indicator (hD i)).aestronglyMeasurable).symm
  obtain ⟨I, hI⟩ := hae s hs
  have hsplit (u : Ω → E) (hu : Integrable u μ) :
      ∫ x in s, u x ∂μ = ∑' j : I, ∫ x in D j, u x ∂μ := by
    rw [setIntegral_congr_set hI, biUnion_eq_iUnion,
      integral_iUnion (fun j : I ↦ ha _ (hD j))
        (fun _ _ hjk ↦ hdisj (Subtype.coe_ne_coe.mpr hjk)) hu.integrableOn]
  rw [hsplit g hg, hsplit f hf]
  exact tsum_congr fun j ↦ hcell j

/-- **Cellwise conditional expectation for a countable partition.** In the situation of
`TauCeti.condExp_ae_eq_tsum_indicator_setAverage`, `μ[f | a]` agrees almost everywhere on each cell
`D i` with the set average `⨍ x in D i, f x ∂μ`. -/
theorem condExp_ae_restrict_eq_setAverage [Countable ι] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hfin : ∀ i, μ (D i) ≠ ∞)
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {f : Ω → E}
    (hf : Integrable f μ) (i : ι) :
    ∀ᵐ ω ∂μ.restrict (D i), μ[f | a] ω = ⨍ x in D i, f x ∂μ := by
  filter_upwards [ae_restrict_of_ae
      (condExp_ae_eq_tsum_indicator_setAverage ha hD hdisj hfin hae hf),
    ae_restrict_mem (ha _ (hD i))] with ω hω hωi
  rw [hω, tsum_indicator_apply_of_mem hdisj _ hωi]

/-- **Conditional expectation of an indicator on a partition cell.** Under a countable
finite-measure partition generating `a` modulo null sets, `μ[1_B | a]` equals
`μ.real (B ∩ D i) / μ.real (D i)` almost everywhere on each cell `D i`. -/
theorem condExp_indicator_ae_restrict_eq_div [Countable ι] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hfin : ∀ i, μ (D i) ≠ ∞)
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i)
    {B : Set Ω} (hB : MeasurableSet[m] B) (hBfin : μ B ≠ ∞) (i : ι) :
    ∀ᵐ ω ∂μ.restrict (D i),
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | a] ω = μ.real (B ∩ D i) / μ.real (D i) := by
  have hint : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const hBfin).integrable_indicator hB
  filter_upwards [condExp_ae_restrict_eq_setAverage ha hD hdisj hfin hae hint i] with ω hω
  rw [hω, setAverage_eq, setIntegral_indicator hB, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, div_eq_inv_mul, inter_comm]

/-- A uniform lower bound `c * μ.real (D i) ≤ μ.real (B ∩ D i)` across every cell of a countable
finite-measure partition generating `a` modulo null sets yields `c ≤ μ[1_B | a]` almost
everywhere. -/
theorem ae_le_condExp_indicator_of_forall_cell [Countable ι] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hfin : ∀ i, μ (D i) ≠ ∞)
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i)
    {B : Set Ω} (hB : MeasurableSet[m] B) (hBfin : μ B ≠ ∞) {c : ℝ}
    (hc : ∀ i, c * μ.real (D i) ≤ μ.real (B ∩ D i)) :
    ∀ᵐ ω ∂μ, c ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | a] ω := by
  suffices ∀ᵐ ω ∂μ.restrict (⋃ i, D i), c ≤ μ[B.indicator (fun _ ↦ (1 : ℝ)) | a] ω by
    rwa [Measure.restrict_eq_self_of_ae_mem
      (mem_ae_iff.mpr (measure_compl_iUnion_eq_zero_of_ae_biUnion hae))] at this
  refine (ae_restrict_iUnion_iff D _).mpr fun i ↦ ?_
  rcases eq_or_ne (μ (D i)) 0 with h0 | hpos
  · rw [Measure.restrict_eq_zero.mpr h0]; simp
  · filter_upwards [condExp_indicator_ae_restrict_eq_div ha hD hdisj hfin hae hB hBfin i] with ω hω
    rw [hω, le_div_iff₀ (show 0 < μ.real (D i) from ENNReal.toReal_pos hpos (hfin i))]
    exact hc i

/-- **The conditional expectation for cells generating a σ-algebra up to null sets.** Let the
disjoint cells `D i` of a sub-σ-algebra `a` generate `a` up to `μ`-null sets: every set of `a`
agrees almost everywhere with a union of cells. For a finite measure, the conditional expectation
of an integrable `f` is almost everywhere equal on each cell to the average of `f` over it. -/
theorem condExp_ae_eq_sum_indicator_setAverage [Fintype ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {f : Ω → E}
    (hf : Integrable f μ) :
    μ[f | a] =ᵐ[μ] fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω := by
  simpa only [tsum_fintype] using
    condExp_ae_eq_tsum_indicator_setAverage ha hD hdisj (fun _ ↦ measure_ne_top μ _) hae hf

/-- In the situation of `TauCeti.condExp_ae_eq_sum_indicator_setAverage`, the conditional
expectation of any function has an `a`-strongly measurable version with finitely many values. -/
theorem exists_finite_range_ae_eq_condExp [Finite ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) (f : Ω → E) :
    ∃ g : Ω → E, StronglyMeasurable[a] g ∧ (range g).Finite ∧ g =ᵐ[μ] μ[f | a] := by
  classical
  have := Fintype.ofFinite ι
  by_cases hf : Integrable f μ
  swap
  · exact ⟨0, stronglyMeasurable_zero, finite_range_const, by rw [condExp_of_not_integrable hf]⟩
  refine ⟨_, Finset.stronglyMeasurable_fun_sum (m := a) _
      fun i _ ↦ stronglyMeasurable_const.indicator (hD i),
    ((finite_range fun i ↦ ⨍ x in D i, f x ∂μ).insert 0).subset ?_,
    (condExp_ae_eq_sum_indicator_setAverage ha hD hdisj hae hf).symm⟩
  -- Each value is the average over the cell of the point, or zero off the cells.
  rintro _ ⟨ω, rfl⟩
  by_cases hω : ∃ i, ω ∈ D i
  · obtain ⟨i, hi⟩ := hω
    exact mem_insert_of_mem _ ⟨i, (Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _)
      (Finset.mem_univ i) hi fun j _ ↦ ⨍ x in D j, f x ∂μ).symm⟩
  · exact mem_insert_iff.2 (Or.inl (Finset.sum_eq_zero fun j _ ↦
      indicator_of_notMem (fun hj ↦ hω ⟨j, hj⟩) _))

end AePartition

section OperatorField

open Function Set
open scoped ENNReal NNReal

variable {Ω ι 𝕜 E Y : Type*} {a m : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Set Ω}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y]

/-- **Cell averages of an operator field.** Let finitely many disjoint cells `D i` of a
sub-σ-algebra `a` generate `a` up to `μ`-null sets, for a finite measure `μ`. Let `v` be an
operator field whose orbits `ω ↦ v ω x` are almost everywhere strongly `a`-measurable and bounded
by `C ‖x‖`, with an exceptional set that may depend on `x`. Then there is a field `w` that equals
the operator `x ↦ ⨍ y in D i, v y x ∂μ` on each cell `D i`, is strongly `a`-measurable as a map
into the operators, is bounded by `C` everywhere, and has the same orbits as `v` almost
everywhere.

Strong measurability of `w` itself, rather than of its orbits, makes every continuous image of
`w` strongly `a`-measurable too (`Continuous.comp_stronglyMeasurable`). An example is the field of
Banach-space adjoints `ω ↦ (ContinuousLinearMap.compL 𝕜 E Y 𝕜).flip (w ω)`, which sends a
functional `ℓ` to `ℓ ∘L w ω`. -/
theorem exists_stronglyMeasurable_clm_ae_apply_eq [Finite ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {v : Ω → E →L[𝕜] Y}
    (hv : ∀ x, AEStronglyMeasurable[a] (fun ω ↦ v ω x) μ) {C : ℝ≥0}
    (hC : ∀ x, ∀ᵐ ω ∂μ, ‖v ω x‖ ≤ C * ‖x‖) :
    ∃ w : Ω → E →L[𝕜] Y, StronglyMeasurable[a] w ∧ (∀ ω, ‖w ω‖ ≤ C) ∧
      (∀ i, ∀ ω ∈ D i, ∀ x, w ω x = ⨍ y in D i, v y x ∂μ) ∧
      ∀ x, ∀ᵐ ω ∂μ, w ω x = v ω x := by
  classical
  have := Fintype.ofFinite ι
  have hint (x : E) : Integrable (fun ω ↦ v ω x) μ :=
    (MemLp.of_bound ((hv x).mono ha) _ (hC x)).integrable le_top
  -- On each cell, the averages of the orbits are the values of one operator of norm at most `C`.
  have hcell (i : ι) : ∃ A : E →L[𝕜] Y, (∀ x, A x = ⨍ y in D i, v y x ∂μ) ∧ ‖A‖ ≤ C := by
    let B := ContinuousLinearMap.pointwiseIntegral (μ.restrict (D i)) v
    have hB := ContinuousLinearMap.pointwiseIntegral_apply_of_bound (μ := μ.restrict (D i))
      (fun x ↦ (hint x).integrableOn) fun x ↦ ae_restrict_of_ae (hC x)
    have hBC := ContinuousLinearMap.norm_pointwiseIntegral_le (μ := μ.restrict (D i))
      (fun x ↦ (hint x).integrableOn) fun x ↦ ae_restrict_of_ae (hC x)
    -- Real multiples of `𝕜`-linear operators need the scalar actions to commute this way round.
    have : SMulCommClass 𝕜 ℝ Y := .symm _ _ _
    refine ⟨(μ.real (D i))⁻¹ • B, fun x ↦ by rw [FunLike.coe_smul, Pi.smul_apply, hB,
      setAverage_eq], ?_⟩
    rw [measureReal_restrict_apply_univ] at hBC
    rw [norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
    rcases (measureReal_nonneg (μ := μ) (s := D i)).eq_or_lt' with h | h
    · rw [h, inv_zero, zero_mul]
      exact C.coe_nonneg
    · rw [inv_mul_le_iff₀ h, mul_comm]
      exact hBC
  choose A hA hAC using hcell
  set w : Ω → E →L[𝕜] Y := fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ A i) ω with hw_def
  have hw (i : ι) {ω : Ω} (hω : ω ∈ D i) : w ω = A i :=
    Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _) (Finset.mem_univ i) hω
      fun j _ ↦ A j
  have hw' {ω : Ω} (hω : ∀ i, ω ∉ D i) : w ω = 0 := by
    simp [hw_def, indicator_of_notMem (hω _)]
  refine ⟨w,
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyMeasurable_const.indicator (hD i),
    fun ω ↦ ?_, fun i ω hω x ↦ by rw [hw i hω, hA], fun x ↦ ?_⟩
  · by_cases h : ∃ i, ω ∈ D i
    · obtain ⟨i, hi⟩ := h
      rw [hw i hi]
      exact hAC i
    · rw [hw' (not_exists.1 h), norm_zero]
      exact C.coe_nonneg
  -- Each orbit is its own conditional expectation, which averages over the cells.
  filter_upwards [(condExp_of_aestronglyMeasurable' ha (hv x) (hint x)).symm.trans
    (condExp_ae_eq_sum_indicator_setAverage ha hD hdisj hae (hint x))] with ω hω
  rw [hω]
  by_cases h : ∃ i, ω ∈ D i
  · obtain ⟨i, hi⟩ := h
    rw [hw i hi, hA, Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _) (Finset.mem_univ i)
      hi fun j _ ↦ ⨍ y in D j, v y x ∂μ]
  · simp [hw' (not_exists.1 h), indicator_of_notMem (not_exists.1 h _)]

end OperatorField

section Matrix

variable {α F : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The conditional expectation on a finite discrete space is a scalar matrix.** For a finite
measure `μ` and a sub-σ-algebra `m`, the conditional expectation of every function `g` with values
in a real Banach space is almost everywhere `x ↦ ∑ y, a x y • g y`, where
`a x y = μ[Set.indicator {y} (fun _ ↦ 1) | m] x` is the conditional expectation of each
singleton indicator. The matrix
`a` depends neither on `g` nor on its target space. -/
theorem condExp_ae_eq_sum_smul (μ : Measure α) [IsFiniteMeasure μ] (m : MeasurableSpace α)
    (g : α → F) :
    μ[g | m] =ᵐ[μ] fun x ↦ ∑ y, μ[Set.indicator {y} (fun _ ↦ (1 : ℝ)) | m] x • g y := by
  classical
  -- `g` is the image of the point masses under the linear map `c ↦ ∑ y, c y • g y`.
  set L : (α → ℝ) →L[ℝ] F := ∑ y, (ContinuousLinearMap.proj y).smulRight (g y)
  have hL (c : α → ℝ) : L c = ∑ y, c y • g y := by simp [L]
  have hg : L ∘ (fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ)) = g := by
    funext z
    simp [hL, Pi.single_apply, ite_smul]
  have h := L.comp_condExp_comm (m := m) (μ := μ) (f := fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ))
    Integrable.of_finite
  rw [hg] at h
  have hproj : ∀ᵐ x ∂μ, ∀ y : α,
      μ[fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ) | m] x y =
        μ[Set.indicator {y} (fun _ ↦ (1 : ℝ)) | m] x := by
    rw [ae_all_iff]
    intro y
    have hind : (fun z : α ↦ (Pi.single z (1 : ℝ) : α → ℝ) y) =
        Set.indicator {y} (fun _ ↦ (1 : ℝ)) := by
      funext z
      simp [Pi.single_apply, Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
    have hp := (ContinuousLinearMap.proj y : (α → ℝ) →L[ℝ] ℝ).comp_condExp_comm
      (m := m) (μ := μ) (f := fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ))
      Integrable.of_finite
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, hind] at hp
    filter_upwards [hp] with x hx using hx
  filter_upwards [h, hproj] with x hx hp
  rw [← hx, Function.comp_apply, hL]
  simp_rw [hp]

end Matrix

end TauCeti
