/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Height
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Basic
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Compact
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Symmetry
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cylinder
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic

/-!
# The slope of a measure on lozenge configurations

For a measure `μ` on configurations `ω : TriEdge → Bool`, `TauCeti.lozengeEdgeDensity μ k` is the
mass of the configurations containing the edge `⟨0, k⟩` of direction `k`, and the slope
`TauCeti.lozengeSlope μ` is the pair of the densities of the directions `0` and `1`: the
probabilities of lozenges of types `1` and `2` at the origin.

For a translation-invariant `μ` the mass of `{ω | ω e = true}` only depends on the direction of `e`
(`TauCeti.measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity`). When `μ` is a probability
measure carried by plane tilings, the three densities sum to one, since every face contains exactly
one edge of a plane tiling (`TauCeti.sum_measureReal_setOf_edge_apply_eq_true`,
`TauCeti.sum_lozengeEdgeDensity`); so every face lies in a lozenge of type `1`, `2` or `3` with
probabilities `s`, `t` and `1 − s − t` for `lozengeSlope μ = (s, t)`, and the slope lies in the
closed slope triangle `TauCeti.slopeTriangle` of the `(s, t)` with `0 ≤ s`, `0 ≤ t`, `s + t ≤ 1`
(`TauCeti.lozengeSlope_mem_slopeTriangle`).

For a finite measure carried by plane tilings the height is integrable
(`TauCeti.integrable_tilingHeight`), and for a translation-invariant one the expected height is
linear: `E_μ[H_M(x, y)] = s x + t y` (`TauCeti.integral_tilingHeight`).

The edge densities, hence the slope, are additive and homogeneous in `μ`
(`TauCeti.lozengeEdgeDensity_add`, `TauCeti.lozengeEdgeDensity_smul`, `TauCeti.lozengeSlope_add`,
`TauCeti.lozengeSlope_smul`), hence affine on probability measures, and they are weakly continuous
on probability measures, since they evaluate clopen cylinder events
(`TauCeti.continuous_lozengeEdgeDensity`, `TauCeti.continuous_lozengeSlope`).

The rotation `ρ` carries `𝒢_inv` to itself
(`TauCeti.map_edgePermConfig_rot_mem_lozengeGibbsInvariant`) and permutes the three densities, so
it turns the slope `(s, t)` of a translation-invariant probability measure carried by plane tilings
into `(1 − s − t, s)` (`TauCeti.lozengeSlope_map_edgePermConfig_rot`).

For every `p`, the slope fibre of the invariant lozenge Gibbs measures over `p` is weakly compact
(`TauCeti.isCompact_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq`) and convex
(`TauCeti.convex_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq`).

## References

* A. Aggarwal, *Universality for lozenge tiling local statistics*, Ann. of Math. 198 (2023),
  Section 1.2 (the slope and the triangle).
* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 13.10 and Remark 13.11.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009).
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Section 2 (the slope and the expected height).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Edge densities and the slope -/

/-- The density of edges of direction `k` under `μ`: the mass of the configurations containing the
edge `⟨0, k⟩`. -/
def lozengeEdgeDensity (μ : Measure (TriEdge → Bool)) (k : Fin 3) : ℝ :=
  μ.real {ω | ω ⟨0, k⟩ = true}

theorem lozengeEdgeDensity_def (μ : Measure (TriEdge → Bool)) (k : Fin 3) :
    lozengeEdgeDensity μ k = μ.real {ω | ω ⟨0, k⟩ = true} :=
  (rfl)

/-- **The slope** of a measure on lozenge configurations: the masses of the configurations
containing the edges `⟨0, 0⟩` and `⟨0, 1⟩`, the probabilities of lozenges of types `1` and `2` at
the origin. -/
def lozengeSlope (μ : Measure (TriEdge → Bool)) : ℝ × ℝ :=
  (lozengeEdgeDensity μ 0, lozengeEdgeDensity μ 1)

theorem lozengeSlope_def (μ : Measure (TriEdge → Bool)) :
    lozengeSlope μ = (μ.real {ω | ω ⟨0, 0⟩ = true}, μ.real {ω | ω ⟨0, 1⟩ = true}) :=
  (rfl)

@[simp] theorem lozengeSlope_fst (μ : Measure (TriEdge → Bool)) :
    (lozengeSlope μ).1 = lozengeEdgeDensity μ 0 :=
  (rfl)

@[simp] theorem lozengeSlope_snd (μ : Measure (TriEdge → Bool)) :
    (lozengeSlope μ).2 = lozengeEdgeDensity μ 1 :=
  (rfl)

theorem lozengeEdgeDensity_nonneg (μ : Measure (TriEdge → Bool)) (k : Fin 3) :
    0 ≤ lozengeEdgeDensity μ k :=
  measureReal_nonneg

theorem lozengeEdgeDensity_le_one (μ : Measure (TriEdge → Bool)) [IsProbabilityMeasure μ]
    (k : Fin 3) :
    lozengeEdgeDensity μ k ≤ 1 :=
  measureReal_le_one

/-- The closed **slope triangle** of the pairs `(s, t)` with `0 ≤ s`, `0 ≤ t` and `s + t ≤ 1`. It
contains the slopes of the translation-invariant probability measures carried by plane tilings
(`TauCeti.lozengeSlope_mem_slopeTriangle`). -/
def slopeTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

@[simp] theorem mem_slopeTriangle {p : ℝ × ℝ} :
    p ∈ slopeTriangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 :=
  Iff.rfl

/-! ### Invariance -/

section Invariant

variable (μ : Measure (TriEdge → Bool)) [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]

/-- For a translation-invariant measure, the mass of the configurations containing an edge only
depends on the direction of the edge. -/
theorem measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity (e : TriEdge) :
    μ.real {ω | ω e = true} = lozengeEdgeDensity μ e.k := by
  have h : {ω : TriEdge → Bool | ω e = true} =
      (fun ω => -e.v +ᵥ ω) ⁻¹' {ω | ω ⟨0, e.k⟩ = true} := by
    ext ω
    simp
  rw [h, lozengeEdgeDensity_def, measureReal_def, measureReal_def,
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

/-! ### Integrability of the height -/

/-- A point of the lattice is `x e₁ + y e₂` from the origin. -/
private theorem eq_zero_add_zsmul_latticeDir (v : ℤ × ℤ) :
    v = 0 + v.1 • latticeDir 0 + v.2 • latticeDir 1 := by
  ext <;> simp

/-- `v + (-i - 1) d + d = v + (-i) d`, the step of the downward induction. -/
private theorem add_zsmul_sub_one_add (v d : ℤ × ℤ) (i : ℤ) :
    v + (-i - 1) • d + d = v + (-i) • d := by
  rw [sub_smul, one_smul]
  abel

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

/-- Along `latticeDir k`, `k ∈ {0, 1}`, the height of a configuration carried by plane tilings
is almost everywhere the height at `v` plus the indicator of the edge `⟨v, k⟩`. -/
private theorem tilingHeight_add_latticeDir_ae (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true})
    (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2) :
    (fun ω => (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ)) =ᵐ[μ]
      fun ω => (tilingHeight {e | ω e = true} v : ℝ) +
        {η : TriEdge → Bool | η ⟨v, k⟩ = true}.indicator 1 ω := by
  filter_upwards [hμ] with ω hω using hω.tilingHeight_add_latticeDir_real v hk

/-- One step along `latticeDir k`, `k ∈ {0, 1}`, preserves integrability of the height. -/
private theorem integrable_tilingHeight_add_latticeDir_iff [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2) :
    Integrable (fun ω => (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ)) μ ↔
      Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ := by
  rw [integrable_congr (tilingHeight_add_latticeDir_ae hμ v hk)]
  exact integrable_add_iff_integrable_left'
    ((integrable_const (1 : ℝ)).indicator (measurableSet_setOf_apply_eq_true _))

/-- Any number of steps along `latticeDir k`, `k ∈ {0, 1}`, preserves integrability of the
height. -/
private theorem integrable_tilingHeight_add_zsmul_latticeDir_iff [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2)
    (n : ℤ) :
    Integrable (fun ω => (tilingHeight {e | ω e = true} (v + n • latticeDir k) : ℝ)) μ ↔
      Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_smul, one_smul, ← add_assoc, integrable_tilingHeight_add_latticeDir_iff hμ _ hk, ih]
  | pred i ih =>
    rw [← ih, ← integrable_tilingHeight_add_latticeDir_iff hμ _ hk,
      add_zsmul_sub_one_add]

/-- For a finite measure carried by plane tilings, the height `H_M(x, y)` is integrable: it
changes by an edge indicator at each step along `e₁` and `e₂`. -/
theorem integrable_tilingHeight [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) :
    Integrable (fun ω => (tilingHeight {e | ω e = true} v : ℝ)) μ := by
  rw [eq_zero_add_zsmul_latticeDir v, integrable_tilingHeight_add_zsmul_latticeDir_iff hμ _
    (by decide), integrable_tilingHeight_add_zsmul_latticeDir_iff hμ _ (by decide)]
  simp

variable [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]

/-! ### The face probabilities -/

/-- For a translation-invariant probability measure carried by plane tilings, the three edge
densities sum to one. -/
theorem sum_lozengeEdgeDensity [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    ∑ k : Fin 3, lozengeEdgeDensity μ k = 1 := by
  rw [← sum_measureReal_setOf_edge_apply_eq_true hμ ⟨0, true⟩]
  simp [measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity μ]

/-- **The face probabilities.** For a translation-invariant probability measure carried by plane
tilings with `lozengeSlope μ = (s, t)`, every face lies in a lozenge of type `1`, `2` or `3` with
probabilities `s`, `t` and `1 − s − t`. -/
theorem measureReal_setOf_edge_apply_eq_true_eq_lozengeSlope [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (f : TriFace) :
    μ.real {ω | ω (f.edge 0) = true} = (lozengeSlope μ).1 ∧
      μ.real {ω | ω (f.edge 1) = true} = (lozengeSlope μ).2 ∧
      μ.real {ω | ω (f.edge 2) = true} = 1 - (lozengeSlope μ).1 - (lozengeSlope μ).2 := by
  have h := sum_lozengeEdgeDensity hμ
  simp only [Fin.sum_univ_three] at h
  simp only [measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity μ, TriFace.edge_k,
    lozengeSlope_fst, lozengeSlope_snd, true_and]
  linarith

/-- **The slope lies in the closed slope triangle.** -/
theorem lozengeSlope_mem_slopeTriangle [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) : lozengeSlope μ ∈ slopeTriangle := by
  have h := sum_lozengeEdgeDensity hμ
  simp only [Fin.sum_univ_three] at h
  have := lozengeEdgeDensity_nonneg μ 2
  exact ⟨lozengeEdgeDensity_nonneg μ 0, lozengeEdgeDensity_nonneg μ 1, by
    rw [lozengeSlope_fst, lozengeSlope_snd]; linarith⟩

/-! ### The expected height -/

/-- One step along `latticeDir k`, `k ∈ {0, 1}`, adds `lozengeEdgeDensity μ k` to the expected
height. -/
private theorem integral_tilingHeight_add_latticeDir [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2) :
    ∫ ω, (tilingHeight {e | ω e = true} (v + latticeDir k) : ℝ) ∂μ =
      ∫ ω, (tilingHeight {e | ω e = true} v : ℝ) ∂μ + lozengeEdgeDensity μ k := by
  have hind : Integrable
      ({η : TriEdge → Bool | η ⟨v, k⟩ = true}.indicator (1 : (TriEdge → Bool) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_setOf_apply_eq_true _)
  rw [integral_congr_ae (tilingHeight_add_latticeDir_ae hμ v hk),
    integral_add (integrable_tilingHeight hμ v) hind,
    integral_indicator_one (measurableSet_setOf_apply_eq_true _),
    measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity μ]

/-- `n` steps along `latticeDir k`, `k ∈ {0, 1}`, add `n * lozengeEdgeDensity μ k` to the expected
height. -/
private theorem integral_tilingHeight_add_zsmul_latticeDir [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) {k : Fin 3} (hk : k ≠ 2)
    (n : ℤ) :
    ∫ ω, (tilingHeight {e | ω e = true} (v + n • latticeDir k) : ℝ) ∂μ =
      ∫ ω, (tilingHeight {e | ω e = true} v : ℝ) ∂μ + n * lozengeEdgeDensity μ k := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_smul, one_smul, ← add_assoc, integral_tilingHeight_add_latticeDir hμ _ hk, ih]
    push_cast
    ring
  | pred i ih =>
    have h := integral_tilingHeight_add_latticeDir hμ (v + (-(i : ℤ) - 1) • latticeDir k) hk
    rw [add_zsmul_sub_one_add, ih] at h
    push_cast at h ⊢
    linarith

/-- **The expected height is linear.** For a translation-invariant finite measure carried by plane
tilings with `lozengeSlope μ = (s, t)`, `E_μ[H_M(x, y)] = s x + t y`. -/
theorem integral_tilingHeight [IsFiniteMeasure μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (v : ℤ × ℤ) :
    ∫ ω, (tilingHeight {e | ω e = true} v : ℝ) ∂μ =
      (lozengeSlope μ).1 * v.1 + (lozengeSlope μ).2 * v.2 := by
  conv_lhs => rw [eq_zero_add_zsmul_latticeDir v]
  rw [integral_tilingHeight_add_zsmul_latticeDir hμ _ (by decide),
    integral_tilingHeight_add_zsmul_latticeDir hμ _ (by decide)]
  simp only [tilingHeight_zero, Int.cast_zero, integral_zero, lozengeSlope_fst, lozengeSlope_snd]
  ring

end Tiling

/-! ### Affinity and continuity -/

/-- The edge densities are additive on finite measures. -/
theorem lozengeEdgeDensity_add (μ ν : Measure (TriEdge → Bool)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (k : Fin 3) :
    lozengeEdgeDensity (μ + ν) k = lozengeEdgeDensity μ k + lozengeEdgeDensity ν k :=
  measureReal_add_apply

/-- The edge densities are homogeneous: `lozengeEdgeDensity (c • μ) k = c.toReal *
lozengeEdgeDensity μ k`. -/
theorem lozengeEdgeDensity_smul (c : ℝ≥0∞) (μ : Measure (TriEdge → Bool)) (k : Fin 3) :
    lozengeEdgeDensity (c • μ) k = c.toReal * lozengeEdgeDensity μ k := by
  simp [lozengeEdgeDensity_def, measureReal_def, ENNReal.toReal_mul]

/-- **The edge densities are weakly continuous** on probability measures: they evaluate the clopen
cylinder events `{ω | ω ⟨0, k⟩ = true}`. -/
theorem continuous_lozengeEdgeDensity (k : Fin 3) :
    Continuous fun μ : ProbabilityMeasure (TriEdge → Bool) => lozengeEdgeDensity μ k :=
  ProbabilityMeasure.continuous_measureReal_of_isClopen (isClopen_setOf_apply_eq_true _)

/-- The slope is additive on finite measures. -/
theorem lozengeSlope_add (μ ν : Measure (TriEdge → Bool)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : lozengeSlope (μ + ν) = lozengeSlope μ + lozengeSlope ν := by
  simp [lozengeSlope, lozengeEdgeDensity_add]

/-- The slope is homogeneous: `slope (c • μ) = c.toReal • slope μ`. -/
theorem lozengeSlope_smul (c : ℝ≥0∞) (μ : Measure (TriEdge → Bool)) :
    lozengeSlope (c • μ) = c.toReal • lozengeSlope μ := by
  simp [lozengeSlope, lozengeEdgeDensity_smul]

/-- **The slope is affine** on finite measures. -/
theorem lozengeSlope_add_smul (μ ν : Measure (TriEdge → Bool)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (a b : ℝ≥0) :
    lozengeSlope (a • μ + b • ν) = (a : ℝ) • lozengeSlope μ + (b : ℝ) • lozengeSlope ν := by
  rw [lozengeSlope_add, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, lozengeSlope_smul,
    lozengeSlope_smul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- **The slope is weakly continuous** on probability measures. -/
theorem continuous_lozengeSlope :
    Continuous fun μ : ProbabilityMeasure (TriEdge → Bool) => lozengeSlope μ :=
  (continuous_lozengeEdgeDensity 0).prodMk (continuous_lozengeEdgeDensity 1)

/-! ### The rotation -/

/-- `ρ` commutes with the translations of configurations up to `ρ` on the translation vector. -/
theorem edgePermConfig_rot_vadd (w : ℤ × ℤ) (ω : TriEdge → Bool) :
    edgePermConfig TriEdge.rot (w +ᵥ ω) = latticeRot w +ᵥ edgePermConfig TriEdge.rot ω := by
  funext e
  obtain ⟨e, rfl⟩ := TriEdge.rot.surjective e
  rw [vadd_config_apply, edgePermConfig_apply, edgePermConfig_apply, Equiv.symm_apply_apply,
    ← map_neg, ← TriEdge.rot_vadd, Equiv.symm_apply_apply, vadd_config_apply]

/-- The rotation `ρ` carries translation-invariant measures to translation-invariant measures. -/
theorem vaddInvariantMeasure_map_edgePermConfig_rot (μ : Measure (TriEdge → Bool))
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (μ.map (edgePermConfig TriEdge.rot)) := by
  refine ⟨fun w s hs => ?_⟩
  have hpre : edgePermConfig TriEdge.rot ⁻¹' ((w +ᵥ ·) ⁻¹' s) =
      (latticeRot.symm w +ᵥ ·) ⁻¹' (edgePermConfig TriEdge.rot ⁻¹' s) := by
    ext ω
    simp [edgePermConfig_rot_vadd]
  rw [Measure.map_apply (edgePermConfig TriEdge.rot).measurable (measurable_const_vadd w hs),
    hpre, VAddInvariantMeasure.measure_preimage_vadd _
      ((edgePermConfig TriEdge.rot).measurable hs),
    Measure.map_apply (edgePermConfig TriEdge.rot).measurable hs]

/-- **The rotation preserves `𝒢_inv`.** -/
theorem map_edgePermConfig_rot_mem_lozengeGibbsInvariant {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) :
    μ.map (edgePermConfig TriEdge.rot) ∈ lozengeGibbsInvariant := by
  obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
  exact mem_lozengeGibbsInvariant_iff.2
    ⟨hG.map_rot, vaddInvariantMeasure_map_edgePermConfig_rot μ⟩

/-- The rotation `ρ` turns the density of the direction `k` of a translation-invariant measure into
that of the direction `k + 1`. -/
theorem lozengeEdgeDensity_map_edgePermConfig_rot (μ : Measure (TriEdge → Bool))
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] (k : Fin 3) :
    lozengeEdgeDensity (μ.map (edgePermConfig TriEdge.rot)) (k + 1) = lozengeEdgeDensity μ k := by
  rw [lozengeEdgeDensity_def, map_measureReal_apply (edgePermConfig TriEdge.rot).measurable
    (measurableSet_setOf_apply_eq_true _)]
  have h : edgePermConfig TriEdge.rot ⁻¹' {ω | ω ⟨0, k + 1⟩ = true} =
      {ω | ω (TriEdge.rot.symm ⟨0, k + 1⟩) = true} := by
    ext ω
    simp
  rw [h, measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity μ, TriEdge.rot_symm_apply]
  congr 1
  simp only
  abel

/-- **The slope of a rotated measure.** For a translation-invariant probability measure carried by
plane tilings with `lozengeSlope μ = (s, t)`, the slope of `ρ_* μ` is `(1 − s − t, s)`. -/
theorem lozengeSlope_map_edgePermConfig_rot {μ : Measure (TriEdge → Bool)}
    [IsProbabilityMeasure μ] [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]
    (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    lozengeSlope (μ.map (edgePermConfig TriEdge.rot)) =
      (1 - (lozengeSlope μ).1 - (lozengeSlope μ).2, (lozengeSlope μ).1) := by
  have h := sum_lozengeEdgeDensity hμ
  simp only [Fin.sum_univ_three] at h
  have h0 := lozengeEdgeDensity_map_edgePermConfig_rot μ 2
  have h1 := lozengeEdgeDensity_map_edgePermConfig_rot μ 0
  simp only [show (2 : Fin 3) + 1 = 0 from rfl, zero_add] at h0 h1
  rw [lozengeSlope, h0, h1, lozengeSlope_fst, lozengeSlope_snd]
  congr 1
  linarith

/-! ### Slope fibres -/

/-- **The slope fibres are weakly compact.** For every `p`, the invariant lozenge Gibbs probability
measures of slope `p` form a weakly compact set: a closed subset of the compact set
`𝒢_inv`, the slope being continuous. -/
theorem isCompact_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq (p : ℝ × ℝ) :
    IsCompact {μ : ProbabilityMeasure (TriEdge → Bool) |
      (μ : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = p} :=
  isCompact_setOf_mem_lozengeGibbsInvariant.inter_right
    (isClosed_eq continuous_lozengeSlope continuous_const)

/-- **The slope fibres are convex.** For every `p`, the invariant lozenge Gibbs measures of slope
`p` form a convex set: the slope is affine on probability measures. -/
theorem convex_setOf_mem_lozengeGibbsInvariant_lozengeSlope_eq (p : ℝ × ℝ) :
    Convex ℝ≥0∞
      {μ : Measure (TriEdge → Bool) | μ ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = p} := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨convex_lozengeGibbsInvariant hμ.1 hν.1 ha hb hab, ?_⟩
  have := (mem_lozengeGibbsInvariant_iff.1 hμ.1).1.isProbabilityMeasure
  have := (mem_lozengeGibbsInvariant_iff.1 hν.1).1.isProbabilityMeasure
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  rw [Measure.coe_nnreal_smul, Measure.coe_nnreal_smul, lozengeSlope_add_smul, hμ.2, hν.2,
    ← add_smul, hab', one_smul]

end TauCeti
