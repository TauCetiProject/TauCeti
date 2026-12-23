/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Probability.Martingale.PaleyWalsh.Symmetry

/-!
# Paley–Walsh martingales on finite-dimensional tori

The half-period bit `UnitAddCircle.halfBit` of a point of the unit circle `ℝ / ℤ` records whether
its representative in `[0, 1)` lies in the left half `[0, 1/2)`. Under the Haar probability
measure it is a fair bit, and translation by half a period flips it
(`TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus`).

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

* `TauCeti.UnitAddTorus.map_bitPrefix_halfBits`: the half-period bits of the coordinates are
  uniformly distributed on the Boolean cube.
* `UnitAddTorus.paleyWalshIncrement_halfBits_add_single_half`: translating coordinate
  `j` by half a period changes the sign of increment `j`.
* `TauCeti.UnitAddTorus.mFourierCoeff_paleyWalshIncrement_halfBits`: the Fourier coefficients of
  the increments of a Paley–Walsh path on the torus.

## References

* J. Bourgain, *Some remarks on Banach spaces in which martingale difference sequences are
  unconditional*, Ark. Mat. 21 (1983), 163–168 (martingale differences on products of circles).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Chapter 5 (necessity of the UMD property for the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace UnitAddTorus

/-- The half-period bits of the coordinates of the torus `(ℝ / ℤ)ⁿ`, extended by `false` beyond
the last coordinate. -/
def halfBits (n i : ℕ) (θ : UnitAddTorus (Fin n)) : Bool :=
  finiteWordBits n i fun j ↦ (θ j).halfBit

/-- Within the dimension, `halfBits n i` is the half-period bit of coordinate `i`. -/
@[simp]
theorem halfBits_of_lt {n i : ℕ} (h : i < n) (θ : UnitAddTorus (Fin n)) :
    halfBits n i θ = (θ ⟨i, h⟩).halfBit :=
  finiteWordBits_apply h _

/-- Beyond the dimension, the bits are `false`. -/
@[simp]
theorem halfBits_of_le {n i : ℕ} (h : n ≤ i) (θ : UnitAddTorus (Fin n)) :
    halfBits n i θ = false :=
  finiteWordBits_of_le h _

/-- Translating one coordinate leaves the half-period bits of the other coordinates unchanged. -/
theorem halfBits_add_single_of_ne {n k : ℕ} {i : Fin n} (hk : k ≠ (i : ℕ)) (t : UnitAddCircle)
    (θ : UnitAddTorus (Fin n)) : halfBits n k (θ + Pi.single i t) = halfBits n k θ := by
  rcases lt_or_ge k n with h | h
  · rw [halfBits_of_lt h, halfBits_of_lt h, Pi.add_apply,
      Pi.single_eq_of_ne (fun hki ↦ hk (by simp [← hki])), add_zero]
  · rw [halfBits_of_le h, halfBits_of_le h]

/-- Translating a coordinate by half a period flips its half-period bit. -/
theorem halfBits_add_single_half {n : ℕ} (i : Fin n) (θ : UnitAddTorus (Fin n)) :
    halfBits n i (θ + Pi.single i ((2⁻¹ : ℝ) : UnitAddCircle)) = !halfBits n i θ := by
  simp

variable {E : Type*}

/-- On the torus, a Paley–Walsh increment of the half-period bits is the Paley–Walsh increment
of the finite word of the coordinates' half-period bits. -/
theorem paleyWalshIncrement_halfBits [Neg E] {n : ℕ} (v : (k : ℕ) → (Fin k → Bool) → E)
    (j : ℕ) (θ : UnitAddTorus (Fin n)) :
    paleyWalshIncrement (halfBits n) v j θ =
      paleyWalshIncrement (finiteWordBits n) v j fun i ↦ (θ i).halfBit := by
  have hpre :
      bitPrefix (halfBits n) j θ = bitPrefix (finiteWordBits n) j fun i ↦ (θ i).halfBit := by
    ext k
    rw [bitPrefix_apply, bitPrefix_apply]
    rfl
  rw [paleyWalshIncrement_apply, paleyWalshIncrement_apply, hpre]
  rfl

/-- The first `j + 1` bits, and hence increment `j` of a Paley–Walsh path, do not see
translations of the coordinates after `j`. -/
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
  have hw : (fun i ↦ ((θ + Pi.single j ((2⁻¹ : ℝ) : UnitAddCircle) :
      UnitAddTorus (Fin n)) i).halfBit) =
      bitFlip j fun i ↦ (θ i).halfBit := by
    ext i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [bitFlip_apply_of_ne hij, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
  rw [paleyWalshIncrement_halfBits, paleyWalshIncrement_halfBits, hw,
    paleyWalshIncrement_finiteWordBits_bitFlip]

end UnitAddTorus

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {E : Type*}

/-- The half-period bits of the coordinates are measurable. -/
theorem measurable_halfBits (n i : ℕ) : Measurable (halfBits n i) :=
  (measurable_of_finite (finiteWordBits n i)).comp <|
    measurable_pi_iff.mpr fun j ↦ UnitAddCircle.measurable_halfBit.comp (measurable_pi_apply j)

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

/-- **Paley–Walsh increments are coordinate martingale differences on the torus.** The Fourier
coefficient of increment `j` of a Paley–Walsh path on `(ℝ / ℤ)ⁿ` at a frequency `k` vanishes
unless `k j ≠ 0` and `k i = 0` for every `i > j`. -/
theorem mFourierCoeff_paleyWalshIncrement_halfBits [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (j : Fin n) (v : (k : ℕ) → (Fin k → Bool) → E) {k : Fin n → ℤ}
    (hk : k j = 0 ∨ ∃ i, j < i ∧ k i ≠ 0) :
    mFourierCoeff (paleyWalshIncrement (halfBits n) v j) k = 0 := by
  rcases hk with hk | ⟨i, hji, hki⟩
  · refine mFourierCoeff_eq_zero_of_ae_add_eq_smul (a := -1)
      (ae_of_all _ fun θ ↦ by rw [paleyWalshIncrement_halfBits_add_single_half, neg_one_smul])
      ?_
    rw [mFourier_apply_single, hk, AddCircle.fourier_zero]
    norm_num
  · refine mFourierCoeff_eq_zero_of_ae_add_eq_smul (a := 1)
      (v := Pi.single i ((1 / 2 / (k i : ℝ) : ℝ) : UnitAddCircle))
      (ae_of_all _ fun θ ↦ by rw [paleyWalshIncrement_halfBits_add_single_of_lt hji, one_smul])
      ?_
    have h := AddCircle.fourier_add_half_inv_index hki one_pos (0 : UnitAddCircle)
    rw [zero_add, AddCircle.fourier_eval_zero] at h
    rw [mFourier_apply_single, h]
    norm_num

end TauCeti.UnitAddTorus
