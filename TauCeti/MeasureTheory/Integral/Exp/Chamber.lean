/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exponential integrals over simplicial chambers

Let `V` be a finite-dimensional real vector space with a Haar measure `μ`, and let `β₁, …, βᵣ` be a
basis of its dual. For real numbers `tᵢ` the chamber `{v | ∀ i, tᵢ < βᵢ(v)}` is the image of a
product of half-lines, and for `cᵢ > 0` the function `exp(-∑ cᵢ βᵢ(v))` is integrable over it, with
integral

`J * ∏ i, exp(-cᵢ tᵢ) / cᵢ`.

The constant `J > 0` is the volume of the box `{v | ∀ i, 0 ≤ βᵢ(v) ≤ 1}`; it compares `μ` with
Lebesgue measure in the coordinates `βᵢ`. If `V = 0` the chamber is the point, and the integral is
its mass.

In reduction theory `βᵢ` are the simple roots of a maximal split torus, `V` is the Lie algebra of
the torus modulo the centre, and `∑ cᵢ βᵢ = 2ρ` is the sum of the positive roots. The integral then
bounds the volume of a Siegel set.

## Main results

* `MeasureTheory.setIntegral_exp_neg_sum_basis`: the value of the integral.
* `MeasureTheory.integrableOn_exp_neg_sum_basis`: integrability over the chamber.
* `MeasureTheory.measureReal_setOf_forall_basis_mem_Icc_pos`: the constant `J` is positive.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Section 5.
-/

public section

open MeasureTheory Measure Set Module

namespace MeasureTheory

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [MeasurableSpace V] [BorelSpace V]

omit [Fintype ι] [T2Space V] in
/-- The box `{v | ∀ i, 0 ≤ βᵢ(v) ≤ 1}` of a basis `β` of the dual space has positive volume: its
translates by the integral points cover the space. -/
theorem measureReal_setOf_forall_basis_mem_Icc_pos [Finite ι] (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) : 0 < μ.real {v | ∀ i, β i v ∈ Icc 0 1} := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := finite_dual_iff ℝ |>.1 (.of_basis β)
  -- The functionals `β i` are the coordinates of a basis `b` of `V`.
  let b : Basis ι ℝ V := β.dualBasis.map (evalEquiv ℝ V).symm
  have hb (v i) : β i v = b.equivFun v i := by simp [b]
  have h_box : {v | ∀ i, β i v ∈ Icc (0 : ℝ) 1} = parallelepiped ℝ b := by
    simp [parallelepiped_basis_eq, hb]
  have h_cpt : IsCompact (parallelepiped ℝ b) := isCompact_Icc.image (by fun_prop)
  refine ENNReal.toReal_pos (fun h₀ ↦ ?_) (h_box ▸ h_cpt.measure_ne_top)
  -- Otherwise the translates by the vectors with coordinates `n i : ℤ` are null sets too.
  have h (n : ι → ℤ) : μ {v | ∀ i, β i v - n i ∈ Icc 0 1} = 0 := by
    rw [← h₀, ← measure_preimage_add μ (b.equivFun.symm fun i ↦ -(n i : ℝ))
      {v | ∀ i, β i v ∈ Icc 0 1}]
    simp only [hb, preimage_ofPred_eq, map_add, LinearEquiv.apply_symm_apply, Pi.add_apply,
      sub_eq_neg_add]
  refine isOpen_univ.measure_ne_zero μ univ_nonempty <| measure_mono_null (fun v _ ↦ ?_) <|
    measure_iUnion_null h
  exact mem_iUnion.2 ⟨fun i ↦ ⌊β i v⌋, fun i ↦
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

/-- **The exponential integral over a chamber.** The integral of `exp(-∑ cᵢ βᵢ)` over
`{v | ∀ i, tᵢ < βᵢ(v)}` is `J * ∏ i, exp(-cᵢ tᵢ) / cᵢ`, where `J` is the volume of the box
`{v | ∀ i, 0 ≤ βᵢ(v) ≤ 1}`. If some `cᵢ` is zero, both sides are zero: the function is then not
integrable, and the quotient is a division by zero. -/
theorem setIntegral_exp_neg_sum_basis (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (t : ι → ℝ) :
    ∫ v in {v | ∀ i, t i < β i v}, Real.exp (-∑ i, c i * β i v) ∂μ =
      μ.real {v | ∀ i, β i v ∈ Icc 0 1} * ∏ i, Real.exp (-(c i * t i)) / c i := by
  classical
  have : FiniteDimensional ℝ V := finite_dual_iff ℝ |>.1 (.of_basis β)
  -- The functionals `β i` are the coordinates of a basis of `V`.
  let e : V ≃L[ℝ] (ι → ℝ) := (β.dualBasis.map (evalEquiv ℝ V).symm).equivFunL
  have he (v i) : β i v = e v i := by simp [e]
  have h_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  -- In coordinates `μ` is a multiple of Lebesgue measure, and the unit cube gives the factor.
  have h_map := isAddLeftInvariant_eq_smul (μ.map e) volume
  set J := addHaarScalarFactor (μ.map e) volume
  have hJ : μ.real {v | ∀ i, β i v ∈ Icc 0 1} = J := by
    have h_box : {v | ∀ i, β i v ∈ Icc (0 : ℝ) 1} = e ⁻¹' Icc 0 1 := by
      ext v
      simp [he, Pi.le_def, forall_and]
    rw [h_box, ← map_measureReal_apply h_emb.measurable measurableSet_Icc, h_map]
    simp [measureReal_def, Real.volume_Icc_pi]
  calc ∫ v in {v | ∀ i, t i < β i v}, Real.exp (-∑ i, c i * β i v) ∂μ
    _ = ∫ v in e ⁻¹' univ.pi fun i ↦ Ioi (t i), ∏ i, Real.exp (-c i * e v i) ∂μ := by
      simp [he, ← Real.exp_sum, Set.preimage, Set.mem_pi]
    _ = J * ∏ i, ∫ x in Ioi (t i), Real.exp (-c i * x) := by
      rw [← h_emb.setIntegral_map (fun x ↦ ∏ i, Real.exp (-c i * x i)), h_map,
        Measure.restrict_smul, integral_smul_nnreal_measure, volume_pi, restrict_pi_pi,
        integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (-c i * x)), NNReal.smul_def,
        smul_eq_mul]
    _ = _ := by
      rw [hJ]
      congr! 2 with i
      rcases (hc i).eq_or_lt with h | h
      · simp [← h, measureReal_def]
      · rw [integral_exp_mul_Ioi (neg_neg_of_pos h)]
        simp

/-- **Exponential integrability on a chamber.** If `β` is a basis of the dual of `V` and all `cᵢ`
are positive, then `exp(-∑ cᵢ βᵢ)` is integrable over `{v | ∀ i, tᵢ < βᵢ(v)}`. -/
theorem integrableOn_exp_neg_sum_basis (μ : Measure V) [μ.IsAddHaarMeasure]
    (β : Basis ι ℝ (Dual ℝ V)) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (t : ι → ℝ) :
    IntegrableOn (fun v ↦ Real.exp (-∑ i, c i * β i v)) {v | ∀ i, t i < β i v} μ := by
  -- The integral of a function which is not integrable is zero.
  refine .of_integral_ne_zero ?_
  rw [setIntegral_exp_neg_sum_basis μ β fun i ↦ (hc i).le]
  exact (mul_pos (measureReal_setOf_forall_basis_mem_Icc_pos μ β)
    (Finset.prod_pos fun i _ ↦ div_pos (Real.exp_pos _) (hc i))).ne'

end MeasureTheory
