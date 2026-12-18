/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Riemann sums over the integer lattice

Let `H : ℝᵈ → E` be continuous almost everywhere and dominated by a polynomially decaying
majorant `A (1 + ‖ξ‖) ^ (-s)` with `s > d`. Sampling `H` on the dilated lattice `ε ℤᵈ` and
weighting each sample by the volume `εᵈ` of its cell gives Riemann sums

`εᵈ ∑_{k ∈ ℤᵈ} H (ε k) → ∫ H`  as `ε → 0⁺`

(`TauCeti.tendsto_pow_smul_tsum_comp_smul_latticePoint`), and the sampled values are absolutely
summable at each mesh (`TauCeti.summable_norm_comp_smul_latticePoint`). The sum is the integral
of the step function equal to `H (ε k)` on the cell `ε (k + [0, 1)ᵈ)`. These step functions
converge to `H` at every point of continuity, and the decay of the majorant survives the shift
by at most `ε d` of each point to the corner of its cell, which gives an integrable dominating
function.

Mathlib's `tendsto_tsum_div_pow_atTop_integral` treats continuous functions on a bounded set at
the meshes `1 / n`. Here the domain is all of `ℝᵈ`, continuity is only required almost
everywhere, and the mesh tends to zero through all positive reals. Such sums appear when
trigonometric polynomials on the torus with coefficients sampled from a Fourier transform are
compared with the inverse Fourier transform on `ℝᵈ`, as in transference of Fourier multipliers.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.7.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Module Set

namespace TauCeti

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E]

/-- The integer parts of the coordinates of a point of `ℝᵈ`. -/
private def coordFloor (η : EuclideanSpace ℝ d) : d → ℤ := fun i ↦ ⌊η i⌋

omit [Fintype d] in
private theorem measurable_coordFloor [Finite d] : Measurable (coordFloor (d := d)) :=
  have := Fintype.ofFinite d
  Measurable.of_eval fun i ↦
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.floor

/-- Each integer cell `k + [0, 1)ᵈ` has volume one. -/
private theorem volume_coordFloor_preimage (k : d → ℤ) :
    volume (coordFloor ⁻¹' {k} : Set (EuclideanSpace ℝ d)) = 1 := by
  have hset : (coordFloor ⁻¹' {k} : Set (EuclideanSpace ℝ d)) =
      (MeasurableEquiv.toLp 2 (d → ℝ)).symm ⁻¹' univ.pi fun i ↦ Ico (k i : ℝ) (k i + 1) := by
    ext η
    simp only [mem_preimage, mem_singleton_iff, coordFloor, funext_iff, mem_univ_pi, mem_Ico,
      Int.floor_eq_iff]
    rfl
  rw [hset, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp d).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

/-- The integral of a step function constant on the integer cells is the sum of its values. -/
private theorem hasSum_integral_comp_coordFloor [NormedSpace ℝ E] [CompleteSpace E]
    {F : (d → ℤ) → E}
    (hF : Integrable fun η : EuclideanSpace ℝ d ↦ F (coordFloor η)) :
    HasSum F (∫ η, F (coordFloor η)) := by
  have hU : (⋃ k, coordFloor ⁻¹' {k} : Set (EuclideanSpace ℝ d)) = univ := by
    ext η
    simp
  have h := hasSum_integral_iUnion (μ := volume) (f := fun η ↦ F (coordFloor η))
    (fun k ↦ measurable_coordFloor (measurableSet_singleton k))
    (fun k l hkl ↦ Disjoint.preimage _ (disjoint_singleton.2 hkl))
    (by rw [hU]; exact hF.integrableOn)
  rw [hU, Measure.restrict_univ] at h
  convert h using 1
  funext k
  rw [setIntegral_congr_fun (measurable_coordFloor (measurableSet_singleton k))
    (g := fun _ ↦ F k) fun η hη ↦ by rw [mem_preimage, mem_singleton_iff] at hη; rw [hη],
    setIntegral_const, measureReal_def, volume_coordFloor_preimage, ENNReal.toReal_one, one_smul]

omit [Fintype d] in
/-- A step function constant on the integer cells is strongly measurable. -/
private theorem stronglyMeasurable_comp_coordFloor [Finite d] (F : (d → ℤ) → E) :
    StronglyMeasurable fun η : EuclideanSpace ℝ d ↦ F (coordFloor η) :=
  StronglyMeasurable.of_discrete.comp_measurable measurable_coordFloor

/-- The corner of the cell of `η` is within distance `card d` of `η`. -/
private theorem norm_latticePoint_coordFloor_sub_le (η : EuclideanSpace ℝ d) :
    ‖latticePoint (coordFloor η) - η‖ ≤ Fintype.card d := by
  have hcoord (i : d) : ‖(latticePoint (coordFloor η) - η) i‖ ≤ 1 := by
    simp only [PiLp.sub_apply, latticePoint_apply, coordFloor, Real.norm_eq_abs]
    rw [abs_sub_comm, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖(latticePoint (coordFloor η) - η) i‖ ^ 2)
      ≤ √((∑ i, ‖(latticePoint (coordFloor η) - η) i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
    _ = ∑ i, ‖(latticePoint (coordFloor η) - η) i‖ :=
        Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    _ ≤ ∑ _i : d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = Fintype.card d := by simp

/-- Moving a point by at most `D` changes the polynomial weight by at most the factor
`(1 + D) ^ s`. -/
private theorem one_add_norm_rpow_neg_le {ξ η : EuclideanSpace ℝ d} {D s : ℝ} (hD : 0 ≤ D)
    (hs : 0 ≤ s) (h : ‖η - ξ‖ ≤ D) :
    (1 + ‖η‖) ^ (-s) ≤ (1 + D) ^ s * (1 + ‖ξ‖) ^ (-s) := by
  have hξ : 1 + ‖ξ‖ ≤ (1 + D) * (1 + ‖η‖) := by
    have := norm_sub_norm_le ξ η
    rw [norm_sub_rev] at this
    nlinarith [norm_nonneg η]
  have hsplit : (1 + ‖η‖) ^ (-s) = (1 + D) ^ s * ((1 + D) * (1 + ‖η‖)) ^ (-s) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc, ← Real.rpow_add (by positivity),
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hξ (neg_nonpos.2 hs)) (by positivity)

/-- The samples of `H` at the corners of the cells of `ℝᵈ / ε` are dominated by a dilate of the
polynomial majorant of `H`. -/
private theorem norm_comp_smul_latticePoint_coordFloor_le {H : EuclideanSpace ℝ d → E} {A s : ℝ}
    (hs : 0 ≤ s) (hH : ∀ ξ, ‖H ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ} (hε : 0 ≤ ε)
    (η : EuclideanSpace ℝ d) :
    ‖H (ε • latticePoint (coordFloor η))‖ ≤
      A * (1 + ε * Fintype.card d) ^ s * (1 + ‖ε • η‖) ^ (-s) := by
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hH 0)) (by positivity)
  have hdist : ‖ε • latticePoint (coordFloor η) - ε • η‖ ≤ ε * Fintype.card d := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (norm_latticePoint_coordFloor_sub_le η) hε
  calc ‖H (ε • latticePoint (coordFloor η))‖
      ≤ A * (1 + ‖ε • latticePoint (coordFloor η)‖) ^ (-s) := hH _
    _ ≤ A * ((1 + ε * Fintype.card d) ^ s * (1 + ‖ε • η‖) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (one_add_norm_rpow_neg_le (by positivity) hs hdist) hA
    _ = _ := by ring

/-- The step function of the samples on the cells of `ℝᵈ / ε` is integrable. -/
private theorem integrable_comp_smul_latticePoint_coordFloor {H : EuclideanSpace ℝ d → E}
    {A s : ℝ} (hs : (Fintype.card d : ℝ) < s) (hH : ∀ ξ, ‖H ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ}
    (hε : 0 < ε) :
    Integrable fun η : EuclideanSpace ℝ d ↦ H (ε • latticePoint (coordFloor η)) := by
  have hs' : (finrank ℝ (EuclideanSpace ℝ d) : ℝ) < s := by rwa [finrank_euclideanSpace]
  have hmaj : Integrable fun η : EuclideanSpace ℝ d ↦
      A * (1 + ε * Fintype.card d) ^ s * (1 + ‖ε • η‖) ^ (-s) :=
    (Integrable.comp_smul (integrable_one_add_norm (μ := volume) hs') hε.ne').const_mul _
  exact hmaj.mono'
    (stronglyMeasurable_comp_coordFloor fun k ↦ H (ε • latticePoint k)).aestronglyMeasurable
    (.of_forall (norm_comp_smul_latticePoint_coordFloor_le
      ((Nat.cast_nonneg _).trans hs.le) hH hε.le))

/-- **Lattice sums of decaying functions converge.** If `‖H ξ‖ ≤ A (1 + ‖ξ‖) ^ (-s)` with
`s > d`, then the samples of `H` on every dilated lattice `ε ℤᵈ`, `ε > 0`, are absolutely
summable. -/
theorem summable_norm_comp_smul_latticePoint {H : EuclideanSpace ℝ d → E} {A s : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (hH : ∀ ξ, ‖H ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-s)) {ε : ℝ}
    (hε : 0 < ε) : Summable fun k : d → ℤ ↦ ‖H (ε • latticePoint k)‖ :=
  (hasSum_integral_comp_coordFloor
    (integrable_comp_smul_latticePoint_coordFloor hs hH hε).norm).summable

/-- **Riemann sums over the integer lattice.** Let `H : ℝᵈ → E` be continuous almost everywhere
with `‖H ξ‖ ≤ A (1 + ‖ξ‖) ^ (-s)` for some `s > d`. Then
`εᵈ ∑_{k ∈ ℤᵈ} H (ε k) → ∫ H` as `ε → 0⁺`. -/
theorem tendsto_pow_smul_tsum_comp_smul_latticePoint [NormedSpace ℝ E] [CompleteSpace E]
    {H : EuclideanSpace ℝ d → E} (hc : ∀ᵐ ξ, ContinuousAt H ξ) {A s : ℝ}
    (hs : (Fintype.card d : ℝ) < s) (hH : ∀ ξ, ‖H ξ‖ ≤ A * (1 + ‖ξ‖) ^ (-s)) :
    Tendsto (fun ε : ℝ ↦ ε ^ Fintype.card d • ∑' k : d → ℤ, H (ε • latticePoint k))
      (𝓝[>] 0) (𝓝 (∫ ξ, H ξ)) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg _).trans hs.le
  have hs' : (finrank ℝ (EuclideanSpace ℝ d) : ℝ) < s := by rwa [finrank_euclideanSpace]
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hH 0)) (by positivity)
  -- The Riemann sum at mesh `ε` is the integral of the step function `G ε`.
  set G : ℝ → EuclideanSpace ℝ d → E := fun ε ξ ↦ H (ε • latticePoint (coordFloor (ε⁻¹ • ξ)))
  have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ ξ, G ε ξ = ε ^ Fintype.card d • ∑' k : d → ℤ, H (ε • latticePoint k) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Measure.integral_comp_inv_smul_of_nonneg volume
        (fun η ↦ H (ε • latticePoint (coordFloor η))) hε.le, finrank_euclideanSpace,
      (hasSum_integral_comp_coordFloor
        (integrable_comp_smul_latticePoint_coordFloor hs hH hε)).tsum_eq]
  refine Tendsto.congr' hsum (tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ A * (1 + Fintype.card d) ^ s * (1 + ‖ξ‖) ^ (-s)) ?_ ?_ ?_ ?_)
  · exact .of_forall fun ε ↦ ((stronglyMeasurable_comp_coordFloor fun k ↦
      H (ε • latticePoint k)).comp_measurable (measurable_const_smul ε⁻¹)).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    refine .of_forall fun ξ ↦ ?_
    have h := norm_comp_smul_latticePoint_coordFloor_le hs0 hH hε.1.le (ε⁻¹ • ξ)
    rw [smul_inv_smul₀ hε.1.ne'] at h
    have hε0 := hε.1
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA)
      (by positivity))
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [hε.2, (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _)]) hs0
  · exact (integrable_one_add_norm (μ := volume) hs').const_mul _
  · filter_upwards [hc] with ξ hξ
    exact hξ.tendsto.comp ((tendsto_inv_smul_latticePoint_floor tendsto_inv_nhdsGT_zero ξ).congr
      fun _ ↦ by rw [inv_inv]; rfl)

end TauCeti
