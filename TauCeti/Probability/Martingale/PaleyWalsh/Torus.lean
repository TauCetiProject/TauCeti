/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Paley–Walsh martingales on finite-dimensional tori

The half-period bit `UnitAddCircle.halfBit` of a point of the unit circle `ℝ / ℤ` records whether
its representative in `[0, 1)` lies in the left half `[0, 1/2)`. Under the Haar probability
measure it is a fair bit, and translation by half a period flips it.

On the torus `(ℝ / ℤ)ⁿ` the half-period bits of the `n` coordinates,
`UnitAddTorus.halfBits n`, are therefore independent fair bits, so every Paley–Walsh
path of length `n` is realized on the torus with the same law as on the Boolean cube. Its
increment `j` depends only on the first `j + 1` coordinates, and changes sign under translation
by half a period in coordinate `j`. Its Fourier coefficients vanish unless the frequency has a
nonzero entry at `j` and no nonzero entry after `j`: the increments of a Paley–Walsh path are
coordinate martingale differences on the torus in Fourier form. This lets estimates for such
torus martingale differences, such as the coordinate Hilbert-transform estimates of Fourier
analysis, be read as estimates for Paley–Walsh paths.

## Main results

* `UnitAddCircle.halfBit_add_half`: translation by half a period flips the half-period bit.
* `UnitAddCircle.volume_halfBit_preimage`: the half-period bit is fair.
* `UnitAddTorus.map_bitPrefix_halfBits`: the half-period bits of the coordinates are
  uniformly distributed on the Boolean cube.
* `UnitAddTorus.mFourierCoeff_paleyWalshIncrement_halfBits`: the Fourier coefficients of
  the increments of a Paley–Walsh path on the torus.

## References

* J. Bourgain, *Some remarks on Banach spaces in which martingale difference sequences are
  unconditional*, Ark. Mat. 21 (1983), 163–168 (martingale differences on products of circles).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5 (necessity of the UMD property for the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti _root_.UnitAddTorus
open scoped ENNReal

namespace UnitAddCircle

/-- The half-period bit of a point of the unit circle `ℝ / ℤ`: `true` exactly when its
representative in `[0, 1)` lies in `[0, 1/2)`. -/
def halfBit (t : UnitAddCircle) : Bool :=
  decide ((AddCircle.equivIco 1 0 t).val < 2⁻¹)

/-- The half-period bit of the image of a point of `[0, 1)` records whether it lies below `1/2`. -/
theorem halfBit_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    halfBit x = decide (x < 2⁻¹) := by
  rw [halfBit, AddCircle.equivIco_coe_of_mem (by simpa using hx)]

/-- The half-period bit is measurable. -/
theorem measurable_halfBit : Measurable halfBit := by
  refine measurable_to_countable' fun b ↦ ?_
  have hm : Measurable fun t : UnitAddCircle ↦ (AddCircle.equivIco 1 0 t : ℝ) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable
  cases b
  · simpa [halfBit, Set.preimage, not_lt] using measurableSet_le measurable_const hm
  · simpa [halfBit, Set.preimage] using measurableSet_lt hm measurable_const

/-- Translation by half a period flips the half-period bit. -/
@[simp]
theorem halfBit_add_half (t : UnitAddCircle) :
    halfBit (t + ((2⁻¹ : ℝ) : UnitAddCircle)) = !halfBit t := by
  set x : ℝ := (AddCircle.equivIco 1 0 t).val with hx
  have hmem : x ∈ Ico (0 : ℝ) 1 := by simpa using (AddCircle.equivIco 1 0 t).property
  have ht : t = (x : UnitAddCircle) := by simp [hx]
  rw [ht, halfBit_coe_of_mem_Ico hmem, ← AddCircle.coe_add]
  rcases lt_or_ge x (2⁻¹) with hlt | hge
  · rw [halfBit_coe_of_mem_Ico ⟨by linarith [hmem.1], by linarith⟩]
    simp [hlt, not_lt.mpr (by linarith [hmem.1] : 2⁻¹ ≤ x + 2⁻¹)]
  · have hcoe : ((x + 2⁻¹ : ℝ) : UnitAddCircle) = ((x - 2⁻¹ : ℝ) : UnitAddCircle) := by
      rw [← AddCircle.coe_add_period (1 : ℝ) (x - 2⁻¹)]
      ring_nf
    rw [hcoe, halfBit_coe_of_mem_Ico ⟨by linarith, by linarith [hmem.2]⟩]
    simp [not_lt.mpr hge, (by linarith [hmem.2] : x - 2⁻¹ < 2⁻¹)]

/-- The half-period bit is a fair bit for the Haar probability measure on the unit circle. -/
theorem volume_halfBit_preimage (b : Bool) : volume (halfBit ⁻¹' {b}) = 2⁻¹ := by
  have hflip (b : Bool) : volume (halfBit ⁻¹' {b}) = volume (halfBit ⁻¹' {!b}) := by
    rw [← measure_preimage_add_right volume ((2⁻¹ : ℝ) : UnitAddCircle) (halfBit ⁻¹' {!b})]
    congr 1
    ext t
    simp
  have hsum : volume (halfBit ⁻¹' {true}) + volume (halfBit ⁻¹' {false}) = 1 := by
    rw [← measure_union (by simp [Set.disjoint_left]) (measurable_halfBit (measurableSet_singleton
      false)), ← Set.preimage_union, ← measure_univ (μ := (volume : Measure UnitAddCircle))]
    congr 1
    ext t
    cases halfBit t <;> simp_all
  have htrue : volume (halfBit ⁻¹' {true}) = 2⁻¹ := by
    refine ENNReal.eq_inv_of_mul_eq_one_left ?_
    rw [mul_two]
    nth_rw 2 [hflip true]
    exact hsum
  cases b
  · rw [hflip false]
    exact htrue
  · exact htrue

end UnitAddCircle

namespace UnitAddTorus

/-- The half-period bits of the coordinates of the torus `(ℝ / ℤ)ⁿ`, extended by `false` beyond
the last coordinate. -/
def halfBits (n : ℕ) (i : ℕ) (θ : UnitAddTorus (Fin n)) : Bool :=
  if h : i < n then (θ ⟨i, h⟩).halfBit else false

/-- Within the dimension, `halfBits n i` is the half-period bit of coordinate `i`. -/
@[simp]
theorem halfBits_of_lt {n i : ℕ} (h : i < n) (θ : UnitAddTorus (Fin n)) :
    halfBits n i θ = (θ ⟨i, h⟩).halfBit := by
  simp [halfBits, h]

/-- Beyond the dimension, the bits are `false`. -/
@[simp]
theorem halfBits_of_le {n i : ℕ} (h : n ≤ i) (θ : UnitAddTorus (Fin n)) :
    halfBits n i θ = false := by
  simp [halfBits, not_lt.mpr h]

/-- The half-period bits of the coordinates are measurable. -/
theorem measurable_halfBits (n i : ℕ) : Measurable (halfBits n i) := by
  unfold halfBits
  split_ifs
  · exact UnitAddCircle.measurable_halfBit.comp (measurable_pi_apply _)
  · exact measurable_const

/-- The half-period bits of the `n` coordinates are uniformly distributed on the Boolean cube;
equivalently, they are independent fair bits on the torus. -/
theorem map_bitPrefix_halfBits (n : ℕ) :
    (volume : Measure (UnitAddTorus (Fin n))).map (bitPrefix (halfBits n) n) =
      uniformOn Set.univ := by
  refine map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton (measurable_halfBits n)
    fun e ↦ ?_
  have hpre : bitPrefix (halfBits n) n ⁻¹' {e} =
      Set.univ.pi fun i ↦ UnitAddCircle.halfBit ⁻¹' {e i} := by
    ext θ
    simp [funext_iff]
  rw [hpre, volume_pi_pi]
  simp [UnitAddCircle.volume_halfBit_preimage]

/-- Translating one coordinate leaves the half-period bits of the other coordinates unchanged. -/
theorem halfBits_add_single_of_ne {n k : ℕ} {i : Fin n} (hk : k ≠ (i : ℕ)) (t : UnitAddCircle)
    (θ : UnitAddTorus (Fin n)) : halfBits n k (θ + Pi.single i t) = halfBits n k θ := by
  unfold halfBits
  split_ifs with h
  · rw [Pi.add_apply, Pi.single_eq_of_ne (fun hki ↦ hk (by simp [← hki])), add_zero]
  · rfl

/-- Translating a coordinate by half a period flips its half-period bit. -/
theorem halfBits_add_single_half {n : ℕ} (i : Fin n) (θ : UnitAddTorus (Fin n)) :
    halfBits n i (θ + Pi.single i ((2⁻¹ : ℝ) : UnitAddCircle)) = !halfBits n i θ := by
  simp

variable {E : Type*}

/-- The first `j` bits, and hence increment `j` of a Paley–Walsh path, do not see translations of
the coordinates after `j`. -/
theorem paleyWalshIncrement_halfBits_add_single_of_lt [Neg E] {n j : ℕ} {i : Fin n} (hji : j < i)
    (v : (k : ℕ) → (Fin k → Bool) → E) (t : UnitAddCircle) (θ : UnitAddTorus (Fin n)) :
    paleyWalshIncrement (halfBits n) v j (θ + Pi.single i t) =
      paleyWalshIncrement (halfBits n) v j θ := by
  have hpre : bitPrefix (halfBits n) j (θ + Pi.single i t) = bitPrefix (halfBits n) j θ := by
    ext k
    rw [bitPrefix_apply, bitPrefix_apply]
    refine halfBits_add_single_of_ne ?_ t θ
    have := k.isLt
    omega
  simp only [paleyWalshIncrement_apply, hpre, halfBits_add_single_of_ne hji.ne]

/-- Translating coordinate `j` by half a period changes the sign of increment `j` of a
Paley–Walsh path. -/
theorem paleyWalshIncrement_halfBits_add_single_half [InvolutiveNeg E] {n : ℕ} (j : Fin n)
    (v : (k : ℕ) → (Fin k → Bool) → E) (θ : UnitAddTorus (Fin n)) :
    paleyWalshIncrement (halfBits n) v j (θ + Pi.single j ((2⁻¹ : ℝ) : UnitAddCircle)) =
      -paleyWalshIncrement (halfBits n) v j θ := by
  have hpre : bitPrefix (halfBits n) j (θ + Pi.single j ((2⁻¹ : ℝ) : UnitAddCircle)) =
      bitPrefix (halfBits n) j θ := by
    ext k
    rw [bitPrefix_apply, bitPrefix_apply]
    refine halfBits_add_single_of_ne ?_ _ θ
    have := k.isLt
    omega
  simp only [paleyWalshIncrement_apply, hpre, halfBits_add_single_half]
  cases halfBits n j θ <;> simp

/-- **Paley–Walsh increments are coordinate martingale differences on the torus.** The Fourier
coefficient of increment `j` of a Paley–Walsh path on `(ℝ / ℤ)ⁿ` at a frequency `k` vanishes
unless `k j ≠ 0` and `k i = 0` for every `i > j`. -/
theorem mFourierCoeff_paleyWalshIncrement_halfBits [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (j : Fin n) (v : (k : ℕ) → (Fin k → Bool) → E) {k : Fin n → ℤ}
    (hk : k j = 0 ∨ ∃ i, j < i ∧ k i ≠ 0) :
    mFourierCoeff (paleyWalshIncrement (halfBits n) v j) k = 0 := by
  rcases hk with hk | ⟨i, hji, hki⟩
  · refine mFourierCoeff_eq_zero_of_forall_add_eq_smul (a := -1)
      (fun θ ↦ by rw [paleyWalshIncrement_halfBits_add_single_half, neg_one_smul]) ?_
    rw [mFourier_apply_single, hk, AddCircle.fourier_zero]
    norm_num
  · refine mFourierCoeff_eq_zero_of_forall_add_eq_smul (a := 1)
      (v := Pi.single i ((1 / (2 * k i) : ℝ) : UnitAddCircle))
      (fun θ ↦ by rw [paleyWalshIncrement_halfBits_add_single_of_lt hji, one_smul]) ?_
    rw [mFourier_apply_single, AddCircle.fourier_coe_apply]
    have hk0 : (k i : ℂ) ≠ 0 := by exact_mod_cast hki
    have hexp : 2 * Real.pi * Complex.I * (k i : ℂ) * ((1 / (2 * k i) : ℝ) : ℂ) / (1 : ℝ) =
        Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [hexp, Complex.exp_pi_mul_I]
    norm_num

end UnitAddTorus
