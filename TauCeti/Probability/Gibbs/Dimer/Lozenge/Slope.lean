/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Height
public import TauCeti.Probability.Gibbs.Dimer.Lozenge
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The slope of a measure on lozenge configurations

For a measure `μ` on configurations `ω : TriEdge → Bool`, `TauCeti.edgeDensity μ k` is the mass of
the configurations containing the edge `⟨0, k⟩` of direction `k`, and the slope
`TauCeti.lozengeSlope μ` is the pair of the densities of the directions `0` and `1`: the
probabilities of lozenges of types `1` and `2` at the origin.

For a translation-invariant `μ` the mass of `{ω | ω e = true}` only depends on the direction of `e`
(`TauCeti.measureReal_setOf_apply_eq_true_eq_edgeDensity`). When `μ` is a probability measure
carried by plane tilings, the three densities sum to one, since every face contains exactly one
edge of a plane tiling (`TauCeti.sum_measureReal_setOf_edge_apply_eq_true`,
`TauCeti.sum_edgeDensity`); so every face lies in a lozenge of type `1`, `2` or `3` with
probabilities `s`, `t` and `1 − s − t` for `lozengeSlope μ = (s, t)`, and the slope lies in the
closed triangle `0 ≤ s`, `0 ≤ t`, `s + t ≤ 1` (`TauCeti.lozengeSlope_mem_triangle`).

The expected height is linear: `E_μ[H_M(x, y)] = s x + t y`
(`TauCeti.integral_tilingHeight`), the height being integrable
(`TauCeti.integrable_tilingHeight`). The slope is additive and homogeneous in `μ`
(`TauCeti.lozengeSlope_add`, `TauCeti.lozengeSlope_smul`), hence affine on probability measures,
and it is weakly continuous on probability measures, since it evaluates clopen cylinder events
(`TauCeti.continuous_lozengeSlope`).

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 13.10 and Remark 13.11.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Edge densities and the slope -/

/-- The density of edges of direction `k` under `μ`: the mass of the configurations containing the
edge `⟨0, k⟩`. -/
def edgeDensity (μ : Measure (TriEdge → Bool)) (k : Fin 3) : ℝ :=
  μ.real {ω | ω ⟨0, k⟩ = true}

theorem edgeDensity_def (μ : Measure (TriEdge → Bool)) (k : Fin 3) :
    edgeDensity μ k = μ.real {ω | ω ⟨0, k⟩ = true} :=
  (rfl)

/-- **The slope** of a measure on lozenge configurations: the masses of the configurations
containing the edges `⟨0, 0⟩` and `⟨0, 1⟩`, the probabilities of lozenges of types `1` and `2` at
the origin. -/
def lozengeSlope (μ : Measure (TriEdge → Bool)) : ℝ × ℝ :=
  (edgeDensity μ 0, edgeDensity μ 1)

theorem lozengeSlope_def (μ : Measure (TriEdge → Bool)) :
    lozengeSlope μ = (μ.real {ω | ω ⟨0, 0⟩ = true}, μ.real {ω | ω ⟨0, 1⟩ = true}) :=
  (rfl)

@[simp] theorem lozengeSlope_fst (μ : Measure (TriEdge → Bool)) :
    (lozengeSlope μ).1 = edgeDensity μ 0 :=
  (rfl)

@[simp] theorem lozengeSlope_snd (μ : Measure (TriEdge → Bool)) :
    (lozengeSlope μ).2 = edgeDensity μ 1 :=
  (rfl)

theorem measurableSet_setOf_apply_eq_true (e : TriEdge) :
    MeasurableSet {ω : TriEdge → Bool | ω e = true} :=
  measurableSet_eq_fun (measurable_pi_apply e) measurable_const

theorem isClopen_setOf_apply_eq_true (e : TriEdge) :
    IsClopen {ω : TriEdge → Bool | ω e = true} :=
  (isClopen_discrete {true}).preimage (continuous_apply e)

theorem edgeDensity_nonneg (μ : Measure (TriEdge → Bool)) (k : Fin 3) : 0 ≤ edgeDensity μ k :=
  measureReal_nonneg

theorem edgeDensity_le_one (μ : Measure (TriEdge → Bool)) [IsProbabilityMeasure μ] (k : Fin 3) :
    edgeDensity μ k ≤ 1 :=
  measureReal_le_one

/-! ### Invariance -/

section Invariant

variable (μ : Measure (TriEdge → Bool)) [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]

/-- For a translation-invariant measure, the mass of the configurations containing an edge only
depends on the direction of the edge. -/
theorem measureReal_setOf_apply_eq_true_eq_edgeDensity (e : TriEdge) :
    μ.real {ω | ω e = true} = edgeDensity μ e.k := by
  have h : {ω : TriEdge → Bool | ω e = true} =
      (fun ω => -e.v +ᵥ ω) ⁻¹' {ω | ω ⟨0, e.k⟩ = true} := by
    ext ω
    simp
  rw [h, edgeDensity_def, measureReal_def, measureReal_def,
    VAddInvariantMeasure.measure_preimage_vadd _ (measurableSet_setOf_apply_eq_true _)]

end Invariant

/-! ### The densities of a measure carried by plane tilings -/

section Tiling

variable {μ : Measure (TriEdge → Bool)}

/-- **Every face lies in exactly one lozenge.** For a probability measure carried by plane tilings,
the masses of the configurations containing the three edges of a face sum to one. -/
theorem sum_measureReal_setOf_edge_apply_eq_true [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (f : TriFace) :
    ∑ k : Fin 3, μ.real {ω | ω (f.edge k) = true} = 1 := by
  have hae : (fun ω => ∑ k : Fin 3, {ω : TriEdge → Bool | ω (f.edge k) = true}.indicator 1 ω)
      =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [hμ] with ω hω
    obtain ⟨j, hj, hu⟩ := (TriFace.existsUnique_mem_edges_iff f _).1 (isTiling_univ_iff.1 hω f)
    rw [Finset.sum_eq_single j (fun k _ hk => by
      simp only [indicator_apply_eq_zero, mem_ofPred_eq]
      exact fun h => absurd (hu k h) hk) (by simp)]
    exact indicator_of_mem (s := {ω : TriEdge → Bool | ω (f.edge j) = true}) hj _
  have hint := integral_congr_ae hae
  rw [integral_finsetSum (f := fun k ω =>
      {ω : TriEdge → Bool | ω (f.edge k) = true}.indicator (1 : (TriEdge → Bool) → ℝ) ω) _
    fun k _ => (integrable_const (1 : ℝ)).indicator (measurableSet_setOf_apply_eq_true _)] at hint
  simpa [integral_indicator_one (measurableSet_setOf_apply_eq_true _)] using hint

variable [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]

/-- For a translation-invariant probability measure carried by plane tilings, the three edge
densities sum to one. -/
theorem sum_edgeDensity [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) : ∑ k : Fin 3, edgeDensity μ k = 1 := by
  rw [← sum_measureReal_setOf_edge_apply_eq_true hμ ⟨0, true⟩]
  simp [measureReal_setOf_apply_eq_true_eq_edgeDensity μ]

/-- **The face probabilities.** For a translation-invariant probability measure carried by plane
tilings with `lozengeSlope μ = (s, t)`, every face lies in a lozenge of type `1`, `2` or `3` with
probabilities `s`, `t` and `1 − s − t`. -/
theorem measureReal_setOf_edge_apply_eq_true [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (f : TriFace) :
    μ.real {ω | ω (f.edge 0) = true} = (lozengeSlope μ).1 ∧
      μ.real {ω | ω (f.edge 1) = true} = (lozengeSlope μ).2 ∧
      μ.real {ω | ω (f.edge 2) = true} = 1 - (lozengeSlope μ).1 - (lozengeSlope μ).2 := by
  have h := sum_edgeDensity hμ
  simp only [Fin.sum_univ_three] at h
  simp only [measureReal_setOf_apply_eq_true_eq_edgeDensity μ, TriFace.edge_k, lozengeSlope_fst,
    lozengeSlope_snd, true_and]
  linarith

/-- **The slope lies in the closed triangle** `0 ≤ s`, `0 ≤ t`, `s + t ≤ 1`. -/
theorem lozengeSlope_mem_triangle [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    0 ≤ (lozengeSlope μ).1 ∧ 0 ≤ (lozengeSlope μ).2 ∧
      (lozengeSlope μ).1 + (lozengeSlope μ).2 ≤ 1 := by
  have h := sum_edgeDensity hμ
  simp only [Fin.sum_univ_three] at h
  have := edgeDensity_nonneg μ 2
  exact ⟨edgeDensity_nonneg μ 0, edgeDensity_nonneg μ 1, by simp; linarith⟩

/-! ### The expected height -/

/-- Along the directions `0` and `1`, the height of a plane tiling increases by the indicator of
the edge. -/
theorem IsTiling.tilingHeight_add_latticeDir_real {ω : TriEdge → Bool}
    (hω : IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2) :
    (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ) =
      tilingHeight {e | ω e = true} v +
        {η : TriEdge → Bool | η ⟨v, k⟩ = true}.indicator 1 ω := by
  have h := hω.tilingHeight_add_latticeDir_sub_of_ne_two v hk
  simp only [mem_ofPred_eq] at h
  by_cases hv : ω ⟨v, k⟩ = true
  · simp only [hv, ↓reduceIte] at h
    rw [indicator_of_mem (s := {η : TriEdge → Bool | η ⟨v, k⟩ = true}) hv, Pi.one_apply]
    exact_mod_cast (by omega : tilingHeight {e | ω e = true} (v + latticeDir k) =
      tilingHeight {e | ω e = true} v + 1)
  · simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
    rw [indicator_of_notMem (s := {η : TriEdge → Bool | η ⟨v, k⟩ = true}) (by simp [hv]),
      add_zero]
    exact_mod_cast (by omega : tilingHeight {e | ω e = true} (v + latticeDir k) =
      tilingHeight {e | ω e = true} v)

/-- One step of the expected height along `latticeDir k`, `k ∈ {0, 1}`, in both directions. -/
private theorem integral_tilingHeight_step [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2)
    {c : ℝ} :
    (Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ ∧
        ∫ ω, (tilingHeight {e | ω e = true} v : ℝ) ∂μ = c) ↔
      (Integrable (fun ω => (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ)) μ ∧
        ∫ ω, (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ) ∂μ = c + edgeDensity μ k) := by
  have hae : (fun ω => (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ)) =ᵐ[μ]
      fun ω => (tilingHeight {e | ω e = true} v : ℝ) +
        {η : TriEdge → Bool | η ⟨v, k⟩ = true}.indicator 1 ω := by
    filter_upwards [hμ] with ω hω using hω.tilingHeight_add_latticeDir_real v hk
  have hind : Integrable
      ({η : TriEdge → Bool | η ⟨v, k⟩ = true}.indicator (1 : (TriEdge → Bool) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_setOf_apply_eq_true _)
  have hd : ∫ ω, {η : TriEdge → Bool | η ⟨v, k⟩ = true}.indicator (1 : (TriEdge → Bool) → ℝ) ω ∂μ =
      edgeDensity μ k := by
    rw [integral_indicator_one (measurableSet_setOf_apply_eq_true _),
      measureReal_setOf_apply_eq_true_eq_edgeDensity μ]
  rw [integrable_congr hae, integral_congr_ae hae]
  constructor
  · rintro ⟨hi, hc⟩
    refine ⟨hi.add hind, ?_⟩
    rw [integral_add hi hind, hc, hd]
  · rintro ⟨hi, hc⟩
    have hi' : Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ := by
      convert hi.sub hind using 1
      funext ω
      simp
    refine ⟨hi', ?_⟩
    rw [integral_add hi' hind, hd] at hc
    linarith

/-- The height is integrable with expectation linear in the point. -/
private theorem integrable_and_integral_tilingHeight [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) :
    Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ ∧
      ∫ ω, (tilingHeight {e | ω e = true} v : ℝ) ∂μ =
        (lozengeSlope μ).1 * v.1 + (lozengeSlope μ).2 * v.2 := by
  obtain ⟨x, y⟩ := v
  have hy : ∀ y : ℤ, Integrable (fun ω => (tilingHeight {e | ω e = true} (0, y) : ℝ)) μ ∧
      ∫ ω, (tilingHeight {e | ω e = true} (0, y) : ℝ) ∂μ = edgeDensity μ 1 * y := by
    intro y
    induction y using Int.induction_on with
    | zero => rw [Prod.mk_zero_zero]; simp
    | succ i ih =>
      have := (integral_tilingHeight_step hμ (0, (i : ℤ)) (k := 1) (by decide)).1 ih
      simp only [latticeDir_one, Prod.mk_add_mk, add_zero] at this
      exact ⟨this.1, by rw [this.2]; push_cast; ring⟩
    | pred i ih =>
      have := (integral_tilingHeight_step hμ (0, -(i : ℤ) - 1) (k := 1) (by decide)
        (c := edgeDensity μ 1 * ((-(i : ℤ) - 1 : ℤ) : ℝ))).2
      simp only [latticeDir_one, Prod.mk_add_mk, add_zero, sub_add_cancel] at this
      refine this ⟨ih.1, ?_⟩
      rw [ih.2]
      push_cast
      ring
  induction x using Int.induction_on with
  | zero => simpa using hy y
  | succ i ih =>
    have := (integral_tilingHeight_step hμ ((i : ℤ), y) (k := 0) (by decide)).1 ih
    simp only [latticeDir_zero, Prod.mk_add_mk, add_zero] at this
    exact ⟨this.1, by rw [this.2]; simp only [lozengeSlope_fst, lozengeSlope_snd]; push_cast; ring⟩
  | pred i ih =>
    have := (integral_tilingHeight_step hμ (-(i : ℤ) - 1, y) (k := 0) (by decide)
      (c := (lozengeSlope μ).1 * (-(i : ℤ) - 1 : ℤ) + (lozengeSlope μ).2 * y)).2
    simp only [latticeDir_zero, Prod.mk_add_mk, add_zero, sub_add_cancel] at this
    refine this ⟨ih.1, ?_⟩
    rw [ih.2]
    simp only [lozengeSlope_fst, lozengeSlope_snd]
    push_cast
    ring

/-- For a translation-invariant probability measure carried by plane tilings, the height
`H_M(x, y)` is integrable (it is bounded by `|x| + |y|`). -/
theorem integrable_tilingHeight [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) :
    Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ :=
  (integrable_and_integral_tilingHeight hμ v).1

/-- **The expected height is linear.** For a translation-invariant probability measure carried by
plane tilings with `lozengeSlope μ = (s, t)`, `E_μ[H_M(x, y)] = s x + t y`. -/
theorem integral_tilingHeight [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) :
    ∫ ω, (tilingHeight {e | ω e = true} v : ℝ) ∂μ =
      (lozengeSlope μ).1 * v.1 + (lozengeSlope μ).2 * v.2 :=
  (integrable_and_integral_tilingHeight hμ v).2

end Tiling

/-! ### Affinity and continuity -/

theorem lozengeSlope_add (μ ν : Measure (TriEdge → Bool)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : lozengeSlope (μ + ν) = lozengeSlope μ + lozengeSlope ν := by
  simp [lozengeSlope_def, measureReal_add_apply]

theorem lozengeSlope_smul (c : ℝ≥0∞) (μ : Measure (TriEdge → Bool)) :
    lozengeSlope (c • μ) = c.toReal • lozengeSlope μ := by
  simp [lozengeSlope_def, measureReal_def, ENNReal.toReal_mul]

/-- **The slope is affine** on finite measures. -/
theorem lozengeSlope_add_smul (μ ν : Measure (TriEdge → Bool)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (a b : ℝ≥0) :
    lozengeSlope (a • μ + b • ν) = (a : ℝ) • lozengeSlope μ + (b : ℝ) • lozengeSlope ν := by
  rw [lozengeSlope_add, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, lozengeSlope_smul,
    lozengeSlope_smul, ENNReal.coe_toReal, ENNReal.coe_toReal]

theorem continuous_measureReal_setOf_apply_eq_true (e : TriEdge) :
    Continuous fun μ : ProbabilityMeasure (TriEdge → Bool) =>
      (μ : Measure (TriEdge → Bool)).real {ω | ω e = true} := by
  have h : (fun μ : ProbabilityMeasure (TriEdge → Bool) =>
      (μ : Measure (TriEdge → Bool)).real {ω | ω e = true}) =
      fun μ => ((μ {ω | ω e = true} : ℝ≥0) : ℝ) := by
    funext μ
    rw [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toReal]
  rw [h]
  exact NNReal.continuous_coe.comp (continuous_iff_continuousAt.2 fun μ =>
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
      (isClopen_setOf_apply_eq_true e))

/-- **The slope is weakly continuous** on probability measures: it evaluates the clopen cylinder
events `{ω | ω ⟨0, k⟩ = true}`. -/
theorem continuous_lozengeSlope :
    Continuous fun μ : ProbabilityMeasure (TriEdge → Bool) => lozengeSlope μ :=
  (continuous_measureReal_setOf_apply_eq_true _).prodMk
    (continuous_measureReal_setOf_apply_eq_true _)

end TauCeti
