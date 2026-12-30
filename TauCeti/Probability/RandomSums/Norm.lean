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
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Moments of finite sums with a common coefficient law

`MeasureTheory.Measure.lawNorm ν s x` is the extended Lˢ norm of a finite linear combination with
independent coefficients of law `ν`. The product model makes sense for arbitrary laws, including
laws without finite moments. It provides the random norm used in type and cotype tests. A finite
scalar moment makes every finite-vector test finite (`MeasureTheory.MemLp.lawNorm_ne_top`), a tuple
supported at one coordinate has the scalar moment times the norm of its vector
(`MeasureTheory.AEStronglyMeasurable.lawNorm_single`), and a tuple of multiples of one vector has
the random norm of its scalar coefficients times the norm of that vector
(`MeasureTheory.Measure.lawNorm_smul_const`). Keeping the entries of one fiber of a map and
replacing the others by zero leaves the random sum over that fiber
(`MeasureTheory.Measure.lawNorm_ite_eq_eLpNorm_sum_fiber`). If the scalar moment of some nonzero
order vanishes, then the random norm of every tuple vanishes at every exponent
(`MeasureTheory.Measure.lawNorm_eq_zero_of_eLpNorm_eq_zero`). A measure-preserving change of
coefficients that acts on the vectors in the same way preserves the random norm
(`MeasureTheory.MeasurePreserving.lawNorm_eq_of_smul`). In particular, pushing a real coefficient
law into the scalar field of a real or complex space leaves the random norm unchanged
(`MeasureTheory.Measure.lawNorm_map_ofReal`).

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

/-- Keeping the entries of one fiber of a map `σ : ι → κ` and replacing the others by zero
leaves the random sum over that fiber. -/
theorem lawNorm_ite_eq_eLpNorm_sum_fiber {κ : Type*} [DecidableEq κ] (σ : ι → κ) (y : ι → E)
    (j : κ) :
    lawNorm ν s (fun i ↦ if σ i = j then y i else 0) =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i with σ i = j, z i • y i) s (Measure.pi fun _ ↦ ν) := by
  simp only [lawNorm_def, Finset.sum_filter, smul_ite_zero]

/-- If the scalar moment of some order `t ≠ 0` vanishes, then the coefficient law is concentrated
at zero, so every tuple has random norm zero at every exponent `s`. -/
theorem lawNorm_eq_zero_of_eLpNorm_eq_zero (ht : t ≠ 0) (h : eLpNorm id t ν = 0) (x : ι → E) :
    lawNorm ν s x = 0 := by
  rw [lawNorm_def]
  refine eLpNorm_eq_zero_of_ae_zero ?_
  filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ (eLpNorm_eq_zero_iff ht).1 h] with z hz
  simp_all

/-- The zero tuple has random norm zero at every exponent. -/
@[simp]
theorem lawNorm_zero : lawNorm ν s (0 : ι → E) = 0 := by
  simp [lawNorm_def]

/-- Scaling a tuple scales its random norm by the norm of the scalar. -/
@[simp]
theorem lawNorm_smul (c : 𝕜) (x : ι → E) :
    lawNorm ν s (c • x) = ‖c‖ₑ * lawNorm ν s x := by
  simp_rw [lawNorm_def, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]
  exact eLpNorm_const_smul' c _ s _

/-- Negating a tuple preserves its random norm. -/
@[simp]
theorem lawNorm_neg (x : ι → E) : lawNorm ν s (-x) = lawNorm ν s x := by
  rw [← neg_one_smul 𝕜 x, lawNorm_smul, eNorm_neg, eNorm_one, one_mul]

/-- The random norm satisfies the triangle inequality at moments at least one. -/
theorem lawNorm_add_le (hs : 1 ≤ s) (x y : ι → E) :
    lawNorm ν s (x + y) ≤ lawNorm ν s x + lawNorm ν s y := by
  simp_rw [lawNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le hs

/-- At every exponent the random norm satisfies the triangle inequality up to the factor
`ENNReal.LpAddConst s`, which is `2 ^ (1 / s - 1)` for `0 < s < 1` and one otherwise. -/
theorem lawNorm_add_le' (s : ℝ≥0∞) (x y : ι → E) :
    lawNorm ν s (x + y) ≤ ENNReal.LpAddConst s * (lawNorm ν s x + lawNorm ν s y) := by
  simp_rw [lawNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le' s

/-- An empty sum has random norm zero. -/
@[simp]
theorem lawNorm_of_isEmpty [IsEmpty ι] (x : ι → E) : lawNorm ν s x = 0 := by
  simp [lawNorm_def]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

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

/-- For an a.e. strongly measurable scalar law, a tuple supported at one coordinate has random
norm equal to the scalar moment times the norm of its vector. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.lawNorm_single [DecidableEq ι]
    [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) (i : ι) (x : E) :
    lawNorm ν s (Pi.single i x) = eLpNorm id s ν * ‖x‖ₑ := by
  rw [lawNorm_def]
  have heq : (fun z : ι → 𝕜 ↦ ∑ j, z j • Pi.single i x j) =
      fun z ↦ z i • x := by
    funext z
    simp [Pi.single_apply]
  rw [heq]
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving
  rw [hm.eLpNorm_smul_const x s]
  congr 1
  exact eLpNorm_comp_measurePreserving hν (measurePreserving_eval (fun _ : ι ↦ ν) i)

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- At every moment at least one, including infinity, the random norm of a tuple is at most the
scalar moment of the coefficient law times the sum of the norms of the vectors. Neither
symmetry nor finiteness of the scalar moment is assumed. -/
theorem lawNorm_le_eLpNorm_mul_sum_eNorm [IsProbabilityMeasure ν] (hs : 1 ≤ s)
    (x : ι → E) :
    lawNorm ν s x ≤ eLpNorm id s ν * ∑ i, ‖x i‖ₑ := by
  classical
  calc
    lawNorm ν s x = lawNorm ν s (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ ≤ ∑ i, lawNorm ν s (Pi.single i (x i)) :=
      Finset.le_sum_of_subadditive _ lawNorm_zero.le (lawNorm_add_le hs) _ _
    _ = _ := by simp_rw [measurable_id.aestronglyMeasurable.lawNorm_single, Finset.mul_sum]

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

/-- Random sums of multiples of a single vector: the random norm of `(aᵢ • v)ᵢ` is the random
norm of the scalar tuple `a` times the norm of `v`, for every coefficient law and moment. -/
@[simp]
theorem lawNorm_smul_const (a : ι → 𝕜) (v : E) :
    lawNorm ν s (fun i ↦ a i • v) = lawNorm ν s a * ‖v‖ₑ := by
  have hsum : (fun z : ι → 𝕜 ↦ ∑ i, z i • a i • v) = fun z ↦ (∑ i, z i • a i) • v := by
    funext z
    simp [Finset.sum_smul, smul_smul]
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • a i) (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : StronglyMeasurable _).aestronglyMeasurable
  rw [lawNorm_def, lawNorm_def, hsum, hm.eLpNorm_smul_const v s]

/-- A measure-preserving change of coefficients preserves every random norm when the
new coefficients act on the vectors in the same way as the original ones. -/
theorem _root_.MeasureTheory.MeasurePreserving.lawNorm_eq_of_smul
    {𝕜 𝕜' E : Type*} [NormedField 𝕜] [NormedField 𝕜'] [MeasurableSpace 𝕜]
    [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜'] [SecondCountableTopology 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
    {μ : Measure 𝕜} {ν : Measure 𝕜'} [SigmaFinite ν] {e : 𝕜 → 𝕜'}
    (he : MeasurePreserving e μ ν) (h : ∀ a (v : E), e a • v = a • v) (s : ℝ≥0∞) (x : ι → E) :
    lawNorm ν s x = lawNorm μ s x := by
  have hm : Continuous (fun z : ι → 𝕜' ↦ ∑ i, z i • x i) := by fun_prop
  have hp := measurePreserving_pi (fun _ : ι ↦ μ) (fun _ ↦ ν) (f := fun _ ↦ e) fun _ ↦ he
  rw [lawNorm_def, lawNorm_def, ← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp]
  simp only [Function.comp_def, h]

/-- Pushing a real coefficient law into the scalar field of a real or complex seminormed
space does not change the random norm of a tuple. -/
@[simp]
theorem lawNorm_map_ofReal {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (μ : Measure ℝ) [SigmaFinite μ] (x : ι → E) :
    (μ.map (RCLike.ofReal : ℝ → 𝕜)).lawNorm s x = μ.lawNorm s x := by
  have hm : Measurable (RCLike.ofReal : ℝ → 𝕜) := RCLike.continuous_ofReal.measurable
  have : SigmaFinite (μ.map (RCLike.ofReal : ℝ → 𝕜)) :=
    (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).isometry.isClosedEmbedding.measurableEmbedding.sigmaFinite_map
  exact (hm.measurePreserving μ).lawNorm_eq_of_smul
    (fun a v ↦ (RCLike.real_smul_eq_coe_smul (K := 𝕜) a v).symm) s x

end MeasureTheory.Measure
