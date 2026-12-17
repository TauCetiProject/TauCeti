/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Moments of finite sums with a common coefficient law

`TauCeti.lawNorm ν s x` is the extended Lˢ norm of a finite linear combination with
independent coefficients of law `ν`. The product model makes sense for arbitrary laws,
including laws without finite moments. It provides the random norm used in type and
cotype tests. A finite scalar moment makes every finite-vector test finite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.2 and 7.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TauCeti

variable {𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ι : Type*} [Fintype ι] {ν : Measure 𝕜} {s t : ℝ≥0∞}

/-- The extended Lˢ norm of a finite sum with independent coefficients of law `ν`. -/
def lawNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι → E) : ℝ≥0∞ :=
  eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν)

/-- The product-measure formula for the random norm. -/
theorem lawNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι → E) :
    lawNorm ν s x = eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s
      (Measure.pi fun _ : ι ↦ ν) := (rfl)

/-- The zero tuple has random norm zero at every exponent. -/
@[simp]
theorem lawNorm_zero : lawNorm ν s (0 : ι → E) = 0 := by
  simp [lawNorm_def]

/-- Scaling a tuple scales its random norm by the norm of the scalar. -/
@[simp]
theorem lawNorm_smul (c : 𝕜) (x : ι → E) :
    lawNorm ν s (c • x) = ‖c‖ₑ * lawNorm ν s x := by
  simp_rw [lawNorm_def, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]
  exact eLpNorm_const_smul c _ s _

/-- Negating a tuple preserves its random norm. -/
@[simp]
theorem lawNorm_neg (x : ι → E) : lawNorm ν s (-x) = lawNorm ν s x := by
  simp_rw [lawNorm_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
  exact eLpNorm_neg _ s _

/-- The random norm satisfies the triangle inequality at moments at least one. -/
theorem lawNorm_add_le (hs : 1 ≤ s) (x y : ι → E) :
    lawNorm ν s (x + y) ≤ lawNorm ν s x + lawNorm ν s y := by
  simp_rw [lawNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le hs

/-- An empty sum has random norm zero. -/
@[simp]
theorem lawNorm_of_isEmpty [IsEmpty ι] (x : ι → E) : lawNorm ν s x = 0 := by
  simp [lawNorm_def]

/-- Increasing the moment exponent increases the random norm on a probability space. -/
theorem lawNorm_mono_exponent [IsProbabilityMeasure ν] (hst : s ≤ t) (x : ι → E) :
    lawNorm ν s x ≤ lawNorm ν t x :=
  eLpNorm_le_eLpNorm_of_exponent_le hst

/-- A finite scalar moment makes every finite synthesis map belong to Lˢ. -/
theorem memLp_sum_smul_pi [IsProbabilityMeasure ν] (hν : MemLp id s ν) (x : ι → E) :
    MemLp (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  refine memLp_finsetSum Finset.univ (f := fun i (z : ι → 𝕜) ↦ z i • x i) ?_
  intro i _
  have hi : MemLp (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  exact hi.of_le_mul (hi.aestronglyMeasurable.smul_const (x i))
    (c := ‖x i‖) (Filter.Eventually.of_forall fun z ↦ by simp [norm_smul, mul_comm])

/-- A finite scalar moment `MemLp id s ν` makes the random norm of every finite tuple finite,
including at `s = ∞` for bounded laws. -/
theorem lawNorm_ne_top [IsProbabilityMeasure ν] (hν : MemLp id s ν) (x : ι → E) :
    lawNorm ν s x ≠ ∞ :=
  (memLp_sum_smul_pi hν x).eLpNorm_ne_top

variable [BorelSpace 𝕜] [SecondCountableTopology 𝕜]

/-- A tuple supported at one coordinate has random norm equal to the scalar moment
times the norm of its vector. -/
@[simp]
theorem lawNorm_single [DecidableEq ι] [IsProbabilityMeasure ν] (i : ι) (x : E) :
    lawNorm ν s (Pi.single i x) = eLpNorm id s ν * ‖x‖ₑ := by
  rw [lawNorm_def]
  have heq : (fun z : ι → 𝕜 ↦ ∑ j, z j • Pi.single i x j) =
      fun z ↦ z i • x := by
    funext z
    simp [Pi.single_apply]
  rw [heq]
  have hm : StronglyMeasurable (fun z : ι → 𝕜 ↦ z i) :=
    (measurable_pi_apply i).stronglyMeasurable
  calc
    _ = eLpNorm (‖x‖ • (fun z : ι → 𝕜 ↦ ‖z i‖)) s (Measure.pi fun _ : ι ↦ ν) := by
      apply eLpNorm_congr_norm_ae (hm.smul_const x).aestronglyMeasurable
        (hm.norm.const_smul ‖x‖).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun z ↦ by simp [norm_smul, mul_comm]
    _ = eLpNorm (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) * ‖x‖ₑ := by
      rw [eLpNorm_const_smul, eLpNorm_norm _ hm.aestronglyMeasurable]
      simp [mul_comm]
    _ = _ := by
      congr 1
      exact eLpNorm_comp_measurePreserving
        measurable_id.stronglyMeasurable.aestronglyMeasurable
        (measurePreserving_eval (fun _ : ι ↦ ν) i)

/-- Over an index type with at most one element, the random norm is the scalar moment
times the norm of the vector at any coordinate. -/
theorem lawNorm_of_subsingleton [Subsingleton ι] [IsProbabilityMeasure ν]
    (i : ι) (x : ι → E) : lawNorm ν s x = eLpNorm id s ν * ‖x i‖ₑ := by
  classical
  have hx : x = Pi.single i (x i) := by
    ext j
    simp [Subsingleton.elim j i]
  rw [hx, lawNorm_single, Pi.single_eq_same]

end TauCeti
