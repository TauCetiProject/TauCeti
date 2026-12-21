/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# Moments of finite sums with a common coefficient law

`MeasureTheory.Measure.lawNorm ν s x` is the extended Lˢ norm of a finite linear combination with
independent coefficients of law `ν`. The product model makes sense for arbitrary laws,
including laws without finite moments. It provides the random norm used in type and
cotype tests. A finite scalar moment makes every finite-vector test finite
(`MeasureTheory.MemLp.lawNorm_ne_top`), and a tuple supported at one coordinate has the scalar
moment times the norm of its vector (`MeasureTheory.Measure.lawNorm_single`). With a finite
scalar moment of order at least one, the random norm is continuous on tuples
(`MeasureTheory.MemLp.continuous_lawNorm`).

The definition and its basic API adapt an earlier formalization by Emiel Lorist in Tau Ceti pull
request 61691.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.2 and 7.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  {ι : Type*} [Fintype ι] {ν : Measure 𝕜} {s t : ℝ≥0∞}

section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The extended Lˢ norm of a finite sum with independent coefficients of law `ν`. -/
def lawNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι → E) : ℝ≥0∞ :=
  eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν)

/-- The product-measure formula for the random norm. -/
theorem lawNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι → E) :
    lawNorm ν s x = eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s
      (Measure.pi fun _ : ι ↦ ν) := (rfl)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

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
theorem _root_.MeasureTheory.MemLp.sum_smul_pi [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (x : ι → E) :
    MemLp (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  refine memLp_finsetSum Finset.univ (f := fun i (z : ι → 𝕜) ↦ z i • x i) ?_
  intro i _
  have hi : MemLp (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  exact hi.smul (memLp_top_const (x i))

/-- A finite scalar moment `MemLp id s ν` makes the random norm of every finite tuple finite,
including at `s = ∞` for bounded laws. -/
theorem _root_.MeasureTheory.MemLp.lawNorm_ne_top [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (x : ι → E) :
    lawNorm ν s x ≠ ∞ :=
  (hν.sum_smul_pi x).eLpNorm_ne_top

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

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
  rw [hm.aestronglyMeasurable.eLpNorm_smul_const x s]
  congr 1
  exact eLpNorm_comp_measurePreserving
    measurable_id.stronglyMeasurable.aestronglyMeasurable
    (measurePreserving_eval (fun _ : ι ↦ ν) i)

/-- Over an index type with at most one element, the random norm is the scalar moment
times the norm of the vector at any coordinate, for every coefficient law. -/
theorem lawNorm_of_subsingleton [Subsingleton ι] (i : ι) (x : ι → E) :
    lawNorm ν s x = eLpNorm id s ν * ‖x i‖ₑ := by
  let : Unique ι := uniqueOfSubsingleton i
  have hsum : (fun z : ι → 𝕜 ↦ ∑ j, z j • x j) =
      (fun c : 𝕜 ↦ c • x i) ∘ MeasurableEquiv.funUnique ι 𝕜 := by
    funext z
    simp [Subsingleton.elim default i]
  have hm : AEStronglyMeasurable (fun c : 𝕜 ↦ c • x i) ν :=
    measurable_id.aestronglyMeasurable.smul_const (x i)
  -- `measurePreserving_funUnique` builds the product over the `Fintype ι` coming from `Unique ι`;
  -- `convert` identifies it with the ambient `Fintype ι` instance.
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique ι 𝕜) (Measure.pi fun _ : ι ↦ ν) ν := by
    convert measurePreserving_funUnique ν ι
  rw [lawNorm_def, hsum, eLpNorm_comp_measurePreserving hm hmp]
  exact measurable_id.aestronglyMeasurable.eLpNorm_smul_const (x i) s

/-- With a finite scalar moment of order `s ≥ 1`, the random norm is continuous on tuples:
it moves by at most `card ι` times the scalar moment times the distance of the tuples. -/
theorem _root_.MeasureTheory.MemLp.continuous_lawNorm [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (hs : 1 ≤ s) : Continuous (lawNorm ν s : (ι → E) → ℝ≥0∞) := by
  classical
  refine continuous_of_le_add_edist (Fintype.card ι * eLpNorm id s ν)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hν.eLpNorm_ne_top) fun x y ↦ ?_
  have hsum : lawNorm ν s (x - y) ≤ ∑ i, lawNorm ν s (Pi.single i ((x - y) i)) := by
    conv_lhs => rw [← Finset.univ_sum_single (x - y)]
    exact Finset.le_sum_of_subadditive _ lawNorm_zero.le (lawNorm_add_le hs) _ _
  calc lawNorm ν s x = lawNorm ν s (y + (x - y)) := by rw [add_sub_cancel]
    _ ≤ lawNorm ν s y + lawNorm ν s (x - y) := lawNorm_add_le hs _ _
    _ ≤ lawNorm ν s y + ∑ _i : ι, eLpNorm id s ν * edist x y := by
        gcongr
        refine hsum.trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [lawNorm_single, Pi.sub_apply, ← eDist_eq_eNorm_sub]
        gcongr
        exact edist_le_pi_edist x y i
    _ = lawNorm ν s y + Fintype.card ι * eLpNorm id s ν * edist x y := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end MeasureTheory.Measure
