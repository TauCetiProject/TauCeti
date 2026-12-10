/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic

/-!
# Cubes and the topology of local convergence for laws of point processes

This file sets up the windows and the topology in which infinite-volume Gibbs point processes
in `ℝ^d` are studied.

* `TauCeti.cube d n`: the closed cube `[-n, n]^d` in `ℝ^d`, of volume `(2n)^d`
  (`TauCeti.volume_cube`). In dimension `0` it is the whole space (`TauCeti.cube_zero_left`), and
  for `n = 0` it is `{0}` (`TauCeti.cube_zero_right`).
* `TauCeti.IsLocalBounded F`: a function `F` of point measures on `S` is measurable, bounded,
  and depends only on the restriction of the point measure to some bounded measurable set.
  Examples: constants (`TauCeti.isLocalBounded_const`), the indicator of `{γ | k ≤ γ(Δ)}` and the
  truncated number of points `min(γ(Δ), M)` for a bounded measurable `Δ`
  (`TauCeti.isLocalBounded_indicator_le_apply`, `TauCeti.isLocalBounded_min_apply`).
* `TauCeti.lawLocalConvergence S`: the **topology of local convergence** on measures on point
  measures, the coarsest topology making `P ↦ ∫ F dP` continuous for every bounded local `F`.
  It is a definition, not an instance, to be used as a local instance or through the notation
  `Continuous[t₁, t₂]`.

## Main results

* `TauCeti.volume_cube`: the cube `[-n, n]^d` has Lebesgue measure `(2n)^d`.
* `TauCeti.continuous_integral_lawLocalConvergence`: for a bounded local `F`, `P ↦ ∫ F dP` is
  continuous for the topology of local convergence.
* `TauCeti.tendsto_lawLocalConvergence_iff`: convergence for the topology of local convergence
  is convergence of `∫ F dP` for every bounded local `F`.
* `TauCeti.isClosed_setOf_isProbabilityMeasure_lawLocalConvergence`: the probability measures
  form a closed set for the topology of local convergence.

The finite configuration of the atoms of a measure in a window is
`MeasureTheory.Measure.localConfig`.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in *Stochastic Geometry*,
  Lecture Notes in Mathematics 2237, Springer, 2019, Definition 5.6, p. 195.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter, 2011,
  Definition (4.2), p. 59.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti

/-! ### Cubes -/

section Cube

variable {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)}

/-- The closed cube `[-n, n]^d` in `ℝ^d`. -/
def cube (d n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (-(n : ℝ)) n}

@[simp]
theorem mem_cube : x ∈ cube d n ↔ ∀ i, x i ∈ Icc (-(n : ℝ)) n :=
  Iff.rfl

/-- The cube `[-n, n]^d` is the preimage of the box `[-n, n]^d` of `Fin d → ℝ` under the
identification of `ℝ^d` with `Fin d → ℝ`. -/
theorem cube_eq_preimage_Icc (d n : ℕ) :
    cube d n = WithLp.ofLp ⁻¹' Icc (fun _ : Fin d ↦ -(n : ℝ)) fun _ ↦ (n : ℝ) := by
  ext x
  simp [Pi.le_def, forall_and]

theorem isClosed_cube (d n : ℕ) : IsClosed (cube d n) := by
  rw [cube_eq_preimage_Icc]
  exact isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

/-- The cube is measurable, being closed. -/
theorem measurableSet_cube (d n : ℕ) : MeasurableSet (cube d n) :=
  (isClosed_cube d n).measurableSet

theorem isCompact_cube (d n : ℕ) : IsCompact (cube d n) := by
  rw [cube_eq_preimage_Icc]
  exact (PiLp.homeomorph 2 _).isCompact_preimage.2 isCompact_Icc

theorem isBounded_cube (d n : ℕ) : Bornology.IsBounded (cube d n) :=
  (isCompact_cube d n).isBounded

/-- The cube `[-n, n]^d` has Lebesgue measure `(2n)^d`. -/
theorem volume_cube (d n : ℕ) : volume (cube d n) = (2 * n : ℝ≥0∞) ^ d := by
  rw [cube_eq_preimage_Icc, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

/-- In dimension `0`, where `ℝ^0` is a point, every cube is the whole space. -/
@[simp]
theorem cube_zero_left (n : ℕ) : cube 0 n = univ :=
  eq_univ_of_forall fun _ ↦ mem_cube.2 finZeroElim

/-- The cube of side `0` is the origin. -/
@[simp]
theorem cube_zero_right (d : ℕ) : cube d 0 = {0} := by
  ext x
  simp only [mem_cube, Nat.cast_zero, neg_zero, Icc_self, mem_singleton_iff]
  exact ⟨fun h ↦ by ext i; simpa using h i, fun h i ↦ by simp [h]⟩

end Cube

/-! ### Bounded local functions -/

section Local

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S]
  {F : PointMeasure S → ℝ}

/-- A function `F` of point measures on `S` is **bounded local** if it is measurable, bounded,
and depends only on the restriction of the point measure to some bounded measurable set `Δ`. -/
def IsLocalBounded (F : PointMeasure S → ℝ) : Prop :=
  Measurable F ∧ (∃ C : ℝ, ∀ γ, |F γ| ≤ C) ∧
    ∃ Δ : Set S, Bornology.IsBounded Δ ∧ MeasurableSet Δ ∧
      ∀ γ γ' : PointMeasure S, (γ : Measure S).restrict Δ = (γ' : Measure S).restrict Δ →
        F γ = F γ'

theorem isLocalBounded_iff : IsLocalBounded F ↔
    Measurable F ∧ (∃ C : ℝ, ∀ γ, |F γ| ≤ C) ∧
      ∃ Δ : Set S, Bornology.IsBounded Δ ∧ MeasurableSet Δ ∧
        ∀ γ γ' : PointMeasure S, (γ : Measure S).restrict Δ = (γ' : Measure S).restrict Δ →
          F γ = F γ' :=
  Iff.rfl

theorem IsLocalBounded.measurable (hF : IsLocalBounded F) : Measurable F :=
  hF.1

theorem IsLocalBounded.exists_abs_le (hF : IsLocalBounded F) : ∃ C : ℝ, ∀ γ, |F γ| ≤ C :=
  hF.2.1

/-- A bounded local function is integrable for every finite measure on point measures. -/
theorem IsLocalBounded.integrable (hF : IsLocalBounded F) (P : Measure (PointMeasure S))
    [IsFiniteMeasure P] : Integrable F P := by
  obtain ⟨C, hC⟩ := hF.exists_abs_le
  exact Integrable.of_bound hF.measurable.aestronglyMeasurable C
    (ae_of_all _ fun γ ↦ (Real.norm_eq_abs _).trans_le (hC γ))

/-- Constant functions are bounded local, with the empty window. -/
theorem isLocalBounded_const (c : ℝ) : IsLocalBounded fun _ : PointMeasure S ↦ c :=
  ⟨measurable_const, ⟨|c|, fun _ ↦ le_rfl⟩, ∅, Bornology.isBounded_empty, .empty,
    fun _ _ _ ↦ rfl⟩

/-- For a bounded measurable `Δ` and `k ∈ [0, ∞]`, the indicator of the event `k ≤ γ(Δ)` that
`Δ` holds at least `k` points, counted with multiplicity, is bounded local. -/
theorem isLocalBounded_indicator_le_apply {Δ : Set S} (hΔb : Bornology.IsBounded Δ)
    (hΔ : MeasurableSet Δ) (k : ℝ≥0∞) :
    IsLocalBounded ({γ : PointMeasure S | k ≤ (γ : Measure S) Δ}.indicator 1) := by
  have hm : Measurable fun γ : PointMeasure S ↦ (γ : Measure S) Δ :=
    (Measure.measurable_coe hΔ).comp PointMeasure.measurable_toMeasure
  refine ⟨measurable_one.indicator (measurableSet_le measurable_const hm), ⟨1, fun γ ↦ ?_⟩,
    Δ, hΔb, hΔ, fun γ γ' h ↦ ?_⟩
  · by_cases hγ : k ≤ (γ : Measure S) Δ <;> simp [hγ]
  · have hγ : (γ : Measure S) Δ = (γ' : Measure S) Δ := by
      rw [← Measure.restrict_apply_self, h, Measure.restrict_apply_self]
    simp only [indicator, mem_ofPred_eq, hγ, Pi.one_apply]

/-- For a bounded measurable `Δ` and a real `M`, the truncated number of points `min(γ(Δ), M)`
is bounded local; for `M < 0` it is the constant `M`. -/
theorem isLocalBounded_min_apply {Δ : Set S} (hΔb : Bornology.IsBounded Δ)
    (hΔ : MeasurableSet Δ) (M : ℝ) :
    IsLocalBounded fun γ : PointMeasure S ↦ min ((γ : Measure S) Δ).toReal M := by
  refine ⟨?_, ⟨|M|, fun γ ↦ ?_⟩, Δ, hΔb, hΔ, fun γ γ' h ↦ ?_⟩
  · exact (ENNReal.measurable_toReal.comp ((Measure.measurable_coe hΔ).comp
      PointMeasure.measurable_toMeasure)).min measurable_const
  · refine abs_le.2 ⟨le_min ?_ (neg_abs_le M), (min_le_right _ _).trans (le_abs_self M)⟩
    linarith [abs_nonneg M, ((γ : Measure S) Δ).toReal_nonneg]
  · have hγ : (γ : Measure S) Δ = (γ' : Measure S) Δ := by
      rw [← Measure.restrict_apply_self, h, Measure.restrict_apply_self]
    simp only [hγ]

end Local

/-! ### The topology of local convergence -/

section Topology

variable (S : Type*) [TopologicalSpace S] [MeasurableSpace S] [Bornology S]

/-- The **topology of local convergence** on measures on point measures: the coarsest topology
for which `P ↦ ∫ F dP` is continuous for every bounded local function `F`. It is a definition,
not an instance, since it differs from the weak topology. -/
@[instance_reducible]
def lawLocalConvergence : TopologicalSpace (Measure (PointMeasure S)) :=
  ⨅ (F : PointMeasure S → ℝ) (_ : IsLocalBounded F),
    TopologicalSpace.induced (fun P : Measure (PointMeasure S) ↦ ∫ γ, F γ ∂P) inferInstance

variable {S}

theorem lawLocalConvergence_def : lawLocalConvergence S =
    ⨅ (F : PointMeasure S → ℝ) (_ : IsLocalBounded F),
      TopologicalSpace.induced (fun P : Measure (PointMeasure S) ↦ ∫ γ, F γ ∂P) inferInstance :=
  (rfl)

/-- For a bounded local `F`, the map `P ↦ ∫ F dP` is continuous for the topology of local
convergence. -/
theorem continuous_integral_lawLocalConvergence {F : PointMeasure S → ℝ}
    (hF : IsLocalBounded F) :
    Continuous[lawLocalConvergence S, _] fun P : Measure (PointMeasure S) ↦ ∫ γ, F γ ∂P :=
  continuous_iInf_dom (i := F) (continuous_iInf_dom (i := hF) continuous_induced_dom)

/-- A map into measures on point measures is continuous for the topology of local convergence
exactly when its compositions with `P ↦ ∫ F dP` are continuous for every bounded local `F`. -/
theorem continuous_lawLocalConvergence_iff {X : Type*} [TopologicalSpace X]
    {u : X → Measure (PointMeasure S)} :
    Continuous[_, lawLocalConvergence S] u ↔
      ∀ F : PointMeasure S → ℝ, IsLocalBounded F → Continuous fun x ↦ ∫ γ, F γ ∂(u x) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, Function.comp_def]

/-- **Convergence for the topology of local convergence**: `u` tends to `P` exactly when
`∫ F d(u i)` tends to `∫ F dP` for every bounded local `F`. -/
theorem tendsto_lawLocalConvergence_iff {ι : Type*} {l : Filter ι}
    {u : ι → Measure (PointMeasure S)} {P : Measure (PointMeasure S)} :
    Tendsto u l (@nhds _ (lawLocalConvergence S) P) ↔
      ∀ F : PointMeasure S → ℝ, IsLocalBounded F →
        Tendsto (fun i ↦ ∫ γ, F γ ∂(u i)) l (𝓝 (∫ γ, F γ ∂P)) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff, Function.comp_def]

/-- The probability measures on point measures form a closed set for the topology of local
convergence: they are the measures `P` with `∫ 1 dP = 1`. -/
theorem isClosed_setOf_isProbabilityMeasure_lawLocalConvergence :
    IsClosed[lawLocalConvergence S] {P : Measure (PointMeasure S) | IsProbabilityMeasure P} := by
  have h : {P : Measure (PointMeasure S) | IsProbabilityMeasure P} =
      (fun P : Measure (PointMeasure S) ↦ ∫ _, (1 : ℝ) ∂P) ⁻¹' {1} := by
    ext P
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, integral_const, smul_eq_mul,
      mul_one, measureReal_def, ENNReal.toReal_eq_one_iff, isProbabilityMeasure_iff]
  rw [h]
  exact @IsClosed.preimage _ _ (lawLocalConvergence S) _ _
    (continuous_integral_lawLocalConvergence (isLocalBounded_const 1)) _ isClosed_singleton

end Topology

end TauCeti
