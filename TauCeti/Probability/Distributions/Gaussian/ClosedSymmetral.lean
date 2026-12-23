/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.MeasureTheory.Measure.SectionSemicontinuity

/-!
# Closed Gaussian symmetrals

The closed Gaussian symmetral replaces each section parallel to a subspace by a
closed sublevel half-space of the same Gaussian measure. The definition uses the
Gaussian distribution function rather than its quantile, so empty and full sections
are treated correctly. For a closed input the symmetral is closed: the section-mass
function is upper semicontinuous. Decreasing intersections commute with this operation.

This is the closed-set symmetrization used to study convexity and Gaussian
Brunn–Minkowski inequalities.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983),
  281–301, Définition 1.1 and Proposition 1.2. We use sublevel half-spaces;
  Ehrhard's superlevel convention corresponds to replacing the direction by its negative.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The closed Gaussian symmetral parallel to `F` in direction `u`. A section of mass `v`
is replaced by the sublevel half-space `Φ ⟪x, u⟫ ≤ v`. For a unit `u ∈ F`, this preserves
section masses, including at the endpoint masses zero and one. -/
def closedGaussianSymmetral (F : Submodule ℝ E) (u : E) (C : Set E) : Set E :=
  {x | cdf (gaussianReal 0 1) ⟪x, u⟫ ≤
    (stdGaussian F).real {y : F | x - F.starProjection x + (y : E) ∈ C}}

omit [BorelSpace E] in
/-- Membership in a closed Gaussian symmetral is the comparison with the mass of the
section over the orthogonal component of the point. -/
@[simp] theorem mem_closedGaussianSymmetral (F : Submodule ℝ E) (u : E) (C : Set E) (x : E) :
    x ∈ closedGaussianSymmetral F u C ↔ cdf (gaussianReal 0 1) ⟪x, u⟫ ≤
      (stdGaussian F).real {y : F | x - F.starProjection x + (y : E) ∈ C} := Iff.rfl

/-- A closed set has a closed Gaussian symmetral. No condition on the direction is needed
for this topological assertion. -/
theorem isClosed_closedGaussianSymmetral (F : Submodule ℝ E) (u : E) {C : Set E}
    (hC : IsClosed C) : IsClosed (closedGaussianSymmetral F u C) := by
  have hm : UpperSemicontinuous (fun x : E ↦ (stdGaussian F).real
      {y : F | x - F.starProjection x + (y : E) ∈ C}) :=
    (stdGaussian F).upperSemicontinuous_measureReal_preimage
      (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) hC
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hΦ := Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have h := ((hΦ.comp (by fun_prop : Continuous (fun x : E ↦ ⟪x, u⟫))).lowerSemicontinuous.add
    hm.neg).isClosed_preimage 0
  have heq : closedGaussianSymmetral F u C =
      (fun x : E ↦ cdf (gaussianReal 0 1) ⟪x, u⟫ +
        -((stdGaussian F).real {y : F | x - F.starProjection x + (y : E) ∈ C})) ⁻¹' Iic 0 := by
    ext x
    simp only [mem_closedGaussianSymmetral, mem_preimage, mem_Iic,
      add_neg_le_iff_le_add, zero_add]
  rw [heq]
  exact h

omit [BorelSpace E] in
/-- Closed Gaussian symmetrization is monotone, even on arbitrary sets. -/
theorem closedGaussianSymmetral_mono (F : Submodule ℝ E) (u : E) :
    Monotone (closedGaussianSymmetral F u) := by
  intro C D hCD x hx
  rw [mem_closedGaussianSymmetral] at hx ⊢
  exact hx.trans (measureReal_mono (μ := stdGaussian F) (fun _ hy ↦ hCD hy))

omit [BorelSpace E] in
/-- The empty set has empty closed Gaussian symmetral, including for a zero direction. -/
@[simp] theorem closedGaussianSymmetral_empty (F : Submodule ℝ E) (u : E) :
    closedGaussianSymmetral F u ∅ = ∅ := by
  ext x
  simp only [mem_closedGaussianSymmetral, mem_empty_iff_false, ofPred_false, measureReal_empty,
    iff_false, not_le]
  exact Probability.cdf_gaussianReal_pos 0 one_ne_zero _

omit [BorelSpace E] in
/-- The whole space is fixed by closed Gaussian symmetrization. -/
@[simp] theorem closedGaussianSymmetral_univ (F : Submodule ℝ E) (u : E) :
    closedGaussianSymmetral F u univ = univ := by
  ext x
  simp [Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ⟪x, u⟫ |>.le]

omit [BorelSpace E] in
/-- On an orthogonal section, membership is a sublevel condition on the coordinate in `F`. -/
theorem mem_closedGaussianSymmetral_add {F : Submodule ℝ E} {u : E} (hu : u ∈ F)
    (C : Set E) (z : Fᗮ) (y : F) :
    (z : E) + y ∈ closedGaussianSymmetral F u C ↔
      cdf (gaussianReal 0 1) ⟪(y : E), u⟫ ≤
        (stdGaussian F).real {v : F | (z : E) + v ∈ C} := by
  have hz : F.starProjection (z : E) = 0 := F.starProjection_apply_eq_zero_iff.2 z.property
  have hi : ⟪(z : E), u⟫ = 0 := F.inner_left_of_mem_orthogonal hu z.property
  simp only [mem_closedGaussianSymmetral, map_add, hz,
    Submodule.starProjection_mem_subspace_eq_self, zero_add, add_sub_cancel_right,
    inner_add_left, hi]

/-- Every orthogonal section retains its Gaussian measure under closed symmetrization,
including sections of measure zero or one and sections of arbitrary input sets. -/
theorem measureReal_stdGaussian_section_closedGaussianSymmetral {F : Submodule ℝ E} {u : E}
    (hu : u ∈ F) (hu₁ : ‖u‖ = 1) (C : Set E) (z : Fᗮ) :
    (stdGaussian F).real {y : F | (z : E) + y ∈ closedGaussianSymmetral F u C} =
      (stdGaussian F).real {y : F | (z : E) + y ∈ C} := by
  simp_rw [mem_closedGaussianSymmetral_add hu]
  simpa only [Submodule.coe_inner] using
    Probability.measureReal_stdGaussian_setOf_cdf_inner_le
      (ν := (⟨u, hu⟩ : F)) hu₁ measureReal_nonneg measureReal_le_one

/-- A closed Gaussian symmetral of a closed set has the same Gaussian measure as that set. -/
theorem stdGaussian_closedGaussianSymmetral {F : Submodule ℝ E} {u : E}
    (hu : u ∈ F) (hu₁ : ‖u‖ = 1) {C : Set E} (hC : IsClosed C) :
    stdGaussian E (closedGaussianSymmetral F u C) = stdGaussian E C := by
  have hm : Measurable (fun p : F × Fᗮ ↦ (p.1 : E) + p.2) := by fun_prop
  rw [← F.map_add_prod_stdGaussian,
    Measure.map_apply hm (isClosed_closedGaussianSymmetral F u hC).measurableSet,
    Measure.map_apply hm hC.measurableSet,
    Measure.prod_apply_symm ((isClosed_closedGaussianSymmetral F u hC).measurableSet.preimage hm),
    Measure.prod_apply_symm (hC.measurableSet.preimage hm)]
  apply lintegral_congr
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  simpa only [Set.preimage, mem_ofPred_eq, add_comm, measureReal_def] using
    measureReal_stdGaussian_section_closedGaussianSymmetral hu hu₁ C z

/-- Closed Gaussian symmetrization is idempotent. This pointwise identity needs no
measurability assumption on the original set. -/
@[simp] theorem closedGaussianSymmetral_closedGaussianSymmetral {F : Submodule ℝ E} {u : E}
    (hu : u ∈ F) (hu₁ : ‖u‖ = 1) (C : Set E) :
    closedGaussianSymmetral F u (closedGaussianSymmetral F u C) =
      closedGaussianSymmetral F u C := by
  ext x
  rw [mem_closedGaussianSymmetral, mem_closedGaussianSymmetral]
  rw [measureReal_stdGaussian_section_closedGaussianSymmetral hu hu₁ C
    (⟨x - F.starProjection x, F.sub_starProjection_mem_orthogonal x⟩ : Fᗮ)]

/-- A closed half-space in the symmetrization direction is fixed pointwise. -/
@[simp] theorem closedGaussianSymmetral_setOf_inner_le {F : Submodule ℝ E} {u : E}
    (hu : u ∈ F) (hu₁ : ‖u‖ = 1) (a : ℝ) :
    closedGaussianSymmetral F u {x : E | ⟪x, u⟫ ≤ a} = {x : E | ⟪x, u⟫ ≤ a} := by
  ext x
  have hsection : {y : F | x - F.starProjection x + (y : E) ∈ {v : E | ⟪v, u⟫ ≤ a}} =
      {y : F | ⟪(y : E), u⟫ ≤ a} := by
    ext y
    simp only [mem_ofPred_eq, inner_add_left, F.starProjection_inner_eq_zero x u hu, zero_add]
  have hmass : (stdGaussian F).real {y : F | ⟪(y : E), u⟫ ≤ a} =
      cdf (gaussianReal 0 1) a := by
    simpa only [Submodule.coe_inner] using
      Probability.measureReal_stdGaussian_setOf_inner_le (ν := (⟨u, hu⟩ : F)) hu₁ a
  rw [mem_closedGaussianSymmetral, hsection, hmass]
  exact (Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le

/-- Closed Gaussian symmetrization commutes with countable directed decreasing intersections
of measurable sets. Closed inputs are a particular case; mere measurability suffices. -/
theorem closedGaussianSymmetral_iInter {ι : Type*} [Countable ι]
    (F : Submodule ℝ E) (u : E) {C : ι → Set E} (hC : ∀ i, MeasurableSet (C i))
    (hdir : Directed (· ⊇ ·) C) :
    closedGaussianSymmetral F u (⋂ i, C i) = ⋂ i, closedGaussianSymmetral F u (C i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · ext x
    have hpre : {y : F | x - F.starProjection x + (y : E) ∈ ⋂ i, C i} =
        ⋂ i, {y : F | x - F.starProjection x + (y : E) ∈ C i} := by ext y; simp
    have hm (i : ι) : MeasurableSet {y : F | x - F.starProjection x + (y : E) ∈ C i} :=
      (hC i).preimage (by fun_prop)
    have hd : Directed (· ⊇ ·) (fun i ↦ {y : F | x - F.starProjection x + (y : E) ∈ C i}) :=
      fun i j ↦ (hdir i j).imp fun k hk ↦ ⟨fun _ hy ↦ hk.1 hy, fun _ hy ↦ hk.2 hy⟩
    rw [mem_closedGaussianSymmetral, measureReal_def, hpre,
      Directed.measure_iInter (fun i ↦ (hm i).nullMeasurableSet) hd
      ⟨Classical.arbitrary ι, measure_ne_top _ _⟩, ENNReal.toReal_iInf (fun _ ↦ measure_ne_top _ _)]
    simp only [mem_iInter, mem_closedGaussianSymmetral, measureReal_def]
    exact le_ciInf_iff ⟨0, by rintro _ ⟨i, rfl⟩; exact ENNReal.toReal_nonneg⟩

end TauCeti
