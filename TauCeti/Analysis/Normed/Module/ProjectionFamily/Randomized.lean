/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Multiplier
public import TauCeti.Analysis.Normed.Module.RademacherSum.Contraction

/-!
# Randomized tests for unconditional decompositions

For a family of pairwise annihilating projections, compare the norm of a vector with the
supremum of the Rademacher moments of its finite component sums. If the component ranges
span densely, upper and lower bounds for this randomized quantity characterize unconditional
convergence on a complete real or complex seminormed space
(`unconditional_iff_dense_and_rademacherMoment_bounds`). Without completeness the bounds
still imply unconditional convergence (`unconditional_of_dense_of_rademacherMoment_bounds`).
The projections may have arbitrary rank and the index set need not be countable.

The quantitative converse bounds every finite projection by the product of the two
randomized bounds. Its key identity is that applying a finite projection to a vector
restricts its randomized components to the intersection of the two finite index sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 277–280.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace TauCeti.ProjectionFamily

section General

variable {ι 𝕜 E : Type*} [DecidableEq ι] [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

/-- A finite projection restricts the randomized components to the intersection of the index
sets. This identity holds at every real exponent. -/
theorem rademacherMoment_partialSum (p : ℝ) (s t : Finset ι) (x : E) :
    rademacherMoment p (fun i : t ↦ D.component i (D.partialSum s x)) =
      rademacherMoment p (fun i : (s ∩ t : Finset ι) ↦ D.component i x) := by
  classical
  rw [rademacherMoment_subtype_eq_ite (s := s ∩ t) (t := t)
    Finset.inter_subset_right p (fun i : ι ↦ D.component i x)]
  congr 1
  ext i
  simp [i.property]

/-- A finite projection cannot increase the randomized moment beyond the moment on its own
index set. -/
theorem rademacherMoment_partialSum_le [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (s t : Finset ι) (x : E) :
    rademacherMoment p (fun i : t ↦ D.component i (D.partialSum s x)) ≤
      rademacherMoment p (fun i : s ↦ D.component i x) := by
  rw [D.rademacherMoment_partialSum]
  exact rademacherMoment_subtype_monotone hp (fun i : ι ↦ D.component i x)
    Finset.inter_subset_left

omit [DecidableEq ι] in
/-- A component of a finite integer-weighted component sum is its weighted component. -/
theorem component_sum_zsmul_component (s : Finset ι) (a : s → ℤ) (i : s) (x : E) :
    D.component i (∑ j : s, a j • D.component j x) = a i • D.component i x := by
  classical
  rw [map_sum, Fintype.sum_eq_single i]
  · simp [D.component_component]
  · intro j hji
    have hij : (i : ι) ≠ j := fun h ↦ hji (Subtype.ext h.symm)
    simp [D.component_component, hij]

omit [DecidableEq ι] in
/-- A finite projection fixes every integer-weighted sum of its components. -/
theorem partialSum_sum_zsmul_component (s : Finset ι) (a : s → ℤ) (x : E) :
    D.partialSum s (∑ i : s, a i • D.component i x) =
      ∑ i : s, a i • D.component i x := by
  classical
  simp [map_sum, D.partialSum_component]

omit [DecidableEq ι] in
/-- Applying the same finite sign transform twice recovers the finite projection. -/
theorem sum_units_smul_component_sum_units_smul_component
    (s : Finset ι) (ε : s → ℤˣ) (x : E) :
    ∑ i : s, ε i • D.component i (∑ j : s, ε j • D.component j x) =
      D.partialSum s x := by
  simp_rw [Units.smul_def, D.component_sum_zsmul_component, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [D.partialSum_apply]
  exact s.sum_coe_sort (fun i ↦ D.component i x)

omit [DecidableEq ι] in
/-- A closed-unit-ball coefficient bound controls finite integer-unit sign transforms with
exactly the same constant. -/
theorem norm_sum_units_smul_component_le_of_coefficient_bound {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (a : ι → 𝕜), (∀ i, ‖a i‖ ≤ 1) →
      ‖∑ i ∈ s, a i • D.component i x‖ ≤ C * ‖D.partialSum s x‖)
    (s : Finset ι) (x : E) (ε : s → ℤˣ) :
    ‖∑ i : s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖ := by
  classical
  let a : ι → 𝕜 := fun i ↦ if hi : i ∈ s then ((ε ⟨i, hi⟩ : ℤ) : 𝕜) else 1
  have ha (i : ι) : ‖a i‖ ≤ 1 := by
    dsimp only [a]
    split_ifs with hi
    · rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [h]
    · simp
  have heq : ∑ i : s, ε i • D.component i x = ∑ i ∈ s, a i • D.component i x := by
    rw [← s.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro i _
    simp [a, i.property, Units.smul_def, Int.cast_smul_eq_zsmul]
  rw [heq]
  exact hC s x a ha

/-- A uniform finite sign bound gives the reverse randomized estimate with the same
constant, at every moment of order at least one. -/
theorem norm_partialSum_le_mul_rademacherMoment_of_sign_bound {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0}
    (hC : ∀ (s : Finset ι) (x : E) (ε : s → ℤˣ),
      ‖∑ i : s, ε i • D.component i x‖ ≤ C * ‖D.partialSum s x‖)
    (s : Finset ι) (x : E) :
    ‖D.partialSum s x‖ ≤ C * rademacherMoment p (fun i : s ↦ D.component i x) := by
  classical
  have hinv (ε : s → ℤˣ) :
      ‖D.partialSum s x‖ ≤ C * ‖∑ i : s, ε i • D.component i x‖ := by
    have h := hC s (∑ j : s, ε j • D.component j x) ε
    rw [D.sum_units_smul_component_sum_units_smul_component] at h
    simpa only [Units.smul_def, D.partialSum_sum_zsmul_component] using h
  have havg := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hinv ε
  rw [Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect,
    ← rademacherMoment_one] at havg
  exact havg.trans (mul_le_mul_of_nonneg_left
    (rademacherMoment_mono_exponent zero_lt_one hp _) C.coe_nonneg)

/-- Two-sided randomized bounds control each finite projection by the product of their
constants. The lower bound uses the supremum of all finite randomized moments. -/
theorem norm_partialSum_le_of_rademacherMoment_bounds [NormedSpace ℝ E] {p : ℝ}
    (hp : 1 ≤ p) {A B : ℝ≥0}
    (hupper : ∀ (s : Finset ι) (x : E),
      rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖)
    (hlower : ∀ x : E, ‖x‖ ≤ B *
      ⨆ s : Finset ι, rademacherMoment p (fun i : s ↦ D.component i x))
    (s : Finset ι) : ‖D.partialSum s‖ ≤ A * B := by
  refine (D.partialSum s).opNorm_le_bound (by positivity) fun x ↦ ?_
  calc
    ‖D.partialSum s x‖ ≤ B *
        ⨆ t : Finset ι, rademacherMoment p (fun i : t ↦ D.component i (D.partialSum s x)) :=
      hlower _
    _ ≤ B * rademacherMoment p (fun i : s ↦ D.component i x) :=
      mul_le_mul_of_nonneg_left (ciSup_le fun t ↦ D.rademacherMoment_partialSum_le hp s t x)
        B.coe_nonneg
    _ ≤ B * (A * ‖x‖) := mul_le_mul_of_nonneg_left (hupper s x) B.coe_nonneg
    _ = (A * B) * ‖x‖ := by ring

/-- For densely spanning projections, two-sided randomized bounds imply unconditional
convergence. This implication needs no completeness assumption. -/
theorem unconditional_of_dense_of_rademacherMoment_bounds [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p)
    (hd : Dense D.finiteSumsOfRanges) {A B : ℝ≥0}
    (hupper : ∀ (s : Finset ι) (x : E),
      rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖)
    (hlower : ∀ x : E, ‖x‖ ≤ B *
      ⨆ s : Finset ι, rademacherMoment p (fun i : s ↦ D.component i x)) : D.Unconditional :=
  D.unconditional_of_dense_of_bound hd
    (D.norm_partialSum_le_of_rademacherMoment_bounds hp hupper hlower)

end General

variable {ι 𝕜 E : Type*} [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] (D : ProjectionFamily ι 𝕜 E)

namespace Unconditional

variable [CompleteSpace E] {D} (hD : D.Unconditional)

include hD

/-- An unconditional decomposition has upper and lower randomized bounds, uniformly over
finite index sets. The lower estimate is taken against the supremum of all finite moments. -/
theorem exists_rademacherMoment_bounds {p : ℝ} (hp : 1 ≤ p) :
    ∃ A B : ℝ≥0, (∀ (s : Finset ι) (x : E),
      rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖) ∧
      ∀ x : E, ‖x‖ ≤ B *
        ⨆ s : Finset ι, rademacherMoment p (fun i : s ↦ D.component i x) := by
  obtain ⟨_, C, hC⟩ := D.unconditional_iff_dense_and_coefficient_bound.1 hD
  have hsign := D.norm_sum_units_smul_component_le_of_coefficient_bound hC
  have hupper (s : Finset ι) (x : E) :
      rademacherMoment p (fun i : s ↦ D.component i x) ≤ (C * C : ℝ≥0) * ‖x‖ := by
    calc
      _ ≤ C * ‖D.partialSum s x‖ :=
        rademacherMoment_le_of_rpow_le (zero_lt_one.trans_le hp) (by positivity)
          (Finset.expect_le Finset.univ_nonempty fun ε _ ↦
            Real.rpow_le_rpow (norm_nonneg _) (hsign s x ε) (by positivity))
      _ ≤ C * (C * ‖x‖) := mul_le_mul_of_nonneg_left
        ((D.partialSum s).le_of_opNorm_le
          (D.norm_partialSum_le_of_coefficient_bound hD.dense hC s) x) C.coe_nonneg
      _ = _ := by simp only [NNReal.coe_mul]; ring
  refine ⟨C * C, C, hupper, fun x ↦ ?_⟩
  have hbdd : BddAbove (range fun s : Finset ι ↦
      rademacherMoment p (fun i : s ↦ D.component i x)) :=
    ⟨(C * C : ℝ≥0) * ‖x‖, by rintro _ ⟨s, rfl⟩; exact hupper s x⟩
  refine le_of_tendsto' (hD.hasSum x).norm fun s ↦ ?_
  rw [← D.partialSum_apply]
  exact (D.norm_partialSum_le_mul_rademacherMoment_of_sign_bound hp hsign s x).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hbdd s) C.coe_nonneg)

end Unconditional

/-- On a complete real or complex seminormed space, densely spanning projections form an
unconditional decomposition exactly when the supremum of the finite randomized moments is
equivalent to the original seminorm. Both constants are independent of the finite index set. -/
theorem unconditional_iff_dense_and_rademacherMoment_bounds [CompleteSpace E]
    {p : ℝ} (hp : 1 ≤ p) :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧ ∃ A B : ℝ≥0,
      (∀ (s : Finset ι) (x : E),
        rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖) ∧
      ∀ x : E, ‖x‖ ≤ B *
        ⨆ s : Finset ι, rademacherMoment p (fun i : s ↦ D.component i x) := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  constructor
  · intro hD
    exact ⟨hD.dense, hD.exists_rademacherMoment_bounds hp⟩
  · rintro ⟨hd, A, B, hupper, hlower⟩
    exact D.unconditional_of_dense_of_rademacherMoment_bounds hp hd hupper hlower

end TauCeti.ProjectionFamily
