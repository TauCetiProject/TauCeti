/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Periodic
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Hilbert transforms of separated frequencies

An adapted mean-zero trigonometric polynomial at stage `j` has frequencies supported in
coordinates at most `j`, with nonzero `j`-th coordinate. Substituting
`tᵢ = rᵢ Nⁱ t`, where each `rᵢ` is a sign, makes the sign of each resulting frequency equal
to the sign of `rⱼ kⱼ` for all sufficiently large integers `N`. A single circle Hilbert
transform therefore acts on these restricted polynomials as the signed sum of the
coordinate Hilbert transforms.

The identities here use finite Fourier synthesis in Bochner `Lp`. They require only the
Fourier-coefficient law of the Hilbert transform. The resulting norm estimate retains
any bound on its mean-zero subspace; no loss from the constant projection is incurred.
These are the algebraic identities used to transfer Hilbert estimates to adapted
polynomials on products of circles.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.4 (necessity of the UMD property).
-/

public noncomputable section

open MeasureTheory Filter
open AddCircle (haarAddCircle)
open Int (periodicHilbertSymbol)
open scoped Topology ENNReal

namespace TauCeti

/-- The Hilbert symbol of an integer polynomial frequency eventually equals the symbol of
its highest nonzero coefficient. Coefficients above `j` must vanish. -/
theorem eventually_periodicHilbertSymbol_sum_mul_pow_eq {d : ℕ} (a : Fin d → ℤ) (j : Fin d)
    (ha : a j ≠ 0) (hupper : ∀ i, j < i → a i = 0) :
    ∀ᶠ N : ℕ in atTop,
      periodicHilbertSymbol (∑ i, a i * (N : ℤ) ^ (i : ℕ)) =
        periodicHilbertSymbol (a j) := by
  let P := Polynomial.ofFn d (fun i ↦ (a i : ℝ))
  have hcoeff : P.coeff j = (a j : ℝ) := by simp [P]
  have hdeg : P.natDegree = (j : ℕ) := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      by_cases hmd : m < d
      · simpa [P, hmd] using congrArg (fun z : ℤ ↦ (z : ℝ)) (hupper ⟨m, hmd⟩ hm)
      · simp [P, Nat.le_of_not_gt hmd]
    · simpa [hcoeff] using ha
  have hlc : P.leadingCoeff = (a j : ℝ) := by rw [Polynomial.leadingCoeff, hdeg, hcoeff]
  have heval (N : ℕ) : P.eval (N : ℝ) = ((∑ i, a i * (N : ℤ) ^ (i : ℕ) : ℤ) : ℝ) := by
    simp [P, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial]
  have ht := P.tendsTo_atTop_div_nhds_leadingCoeff.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop)
  rw [hlc] at ht
  rcases ha.lt_or_gt with ha | ha
  · have haR : (a j : ℝ) < 0 := by exact_mod_cast ha
    filter_upwards [ht.eventually (gt_mem_nhds haR), eventually_gt_atTop 0] with N hN hpos
    have hNpos : 0 < (N : ℝ) ^ P.natDegree := pow_pos (by exact_mod_cast hpos) _
    have hneg : P.eval (N : ℝ) < 0 := by simpa using (div_lt_iff₀ hNpos).mp hN
    rw [heval] at hneg
    have hneg' : (∑ i, a i * (N : ℤ) ^ (i : ℕ)) < 0 := by exact_mod_cast hneg
    rw [Int.periodicHilbertSymbol_of_neg hneg', Int.periodicHilbertSymbol_of_neg ha]
  · have haR : (0 : ℝ) < a j := by exact_mod_cast ha
    filter_upwards [ht.eventually (lt_mem_nhds haR), eventually_gt_atTop 0] with N hN hpos
    have hpos' : 0 < P.eval (N : ℝ) :=
      (div_pos_iff_of_pos_right (pow_pos (by exact_mod_cast hpos) _)).mp hN
    rw [heval] at hpos'
    have hpos'' : 0 < ∑ i, a i * (N : ℤ) ^ (i : ℕ) := by exact_mod_cast hpos'
    rw [Int.periodicHilbertSymbol_of_pos hpos'', Int.periodicHilbertSymbol_of_pos ha]

/-- For frequencies supported up to `j` with nonzero last coordinate, the Hilbert symbol
of the separated integer frequency eventually equals its signed coordinate symbol. -/
theorem eventually_periodicHilbertSymbol_sum_mul_pow_eq_mul {d : ℕ}
    (r : Fin d → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (k : Fin d → ℤ) (j : Fin d) (hk : k j ≠ 0)
    (hupper : ∀ i, j < i → k i = 0) :
    ∀ᶠ N : ℕ in atTop,
      periodicHilbertSymbol (∑ i, k i * (r i * (N : ℤ) ^ (i : ℕ))) =
        (r j : ℂ) * periodicHilbertSymbol (k j) := by
  have hr0 (i) : r i ≠ 0 := by rcases hr i with h | h <;> simp [h]
  have h := eventually_periodicHilbertSymbol_sum_mul_pow_eq (fun i ↦ k i * r i) j
    (mul_ne_zero hk (hr0 j)) (fun i hi ↦ by simp [hupper i hi])
  filter_upwards [h] with N hN
  simp only [mul_assoc] at hN
  rw [hN]
  rcases hr j with hsign | hsign <;> rcases hk.lt_or_gt with hk | hk
  · simp [hsign, Int.periodicHilbertSymbol_of_neg hk]
  · simp [hsign, Int.periodicHilbertSymbol_of_pos hk]
  · simp [hsign, Int.periodicHilbertSymbol_of_neg hk,
      Int.periodicHilbertSymbol_of_pos (neg_pos.mpr hk)]
  · simp [hsign, Int.periodicHilbertSymbol_of_pos hk,
      Int.periodicHilbertSymbol_of_neg (neg_neg_of_pos hk)]

section Transfer

variable {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a finite family of adapted mean-zero polynomial frequencies, a circle Hilbert
realization eventually agrees exactly with the signed coordinate Hilbert transforms.
Terms may have coinciding separated frequencies; Fourier synthesis sums them automatically. -/
theorem _root_.LinearMap.eventually_apply_sum_fourierModeLp_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := 1)) →ₗ[ℂ] Lp E p (haarAddCircle (T := 1)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (r : Fin d → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (s : Finset ι) (j : ι → Fin d) (k : ι → Fin d → ℤ) (c : ι → E)
    (hk : ∀ b ∈ s, k b (j b) ≠ 0)
    (hupper : ∀ b ∈ s, ∀ i, j b < i → k b i = 0) :
    ∀ᶠ N : ℕ in atTop,
      H (∑ b ∈ s, fourierModeLp (T := (1 : ℝ)) p (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) (c b)) =
        ∑ b ∈ s, fourierModeLp (T := (1 : ℝ)) p (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ)))
          ((r (j b) : ℂ) • periodicHilbertSymbol (k b (j b)) • c b) := by
  have hsym : ∀ b ∈ s, ∀ᶠ N : ℕ in atTop,
      periodicHilbertSymbol (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) =
        (r (j b) : ℂ) * periodicHilbertSymbol (k b (j b)) :=
    fun b hb ↦ eventually_periodicHilbertSymbol_sum_mul_pow_eq_mul r hr (k b) (j b)
      (hk b hb) (hupper b hb)
  filter_upwards [s.eventually_all.mpr hsym] with N hN
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [H.apply_fourierModeLp_of_fourierCoeff
    (m := fun n ↦ periodicHilbertSymbol n • ContinuousLinearMap.id ℂ E)
    (by simpa using hH), hN b hb]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, mul_smul]

/-- Restricting adapted mean-zero polynomial frequencies along the separated circle curves
produces a mean-zero polynomial for every sufficiently large separation parameter. -/
theorem eventually_fourierCoeff_sum_fourierModeLp_zero
    (r : Fin d → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (s : Finset ι) (j : ι → Fin d) (k : ι → Fin d → ℤ) (c : ι → E)
    (hk : ∀ b ∈ s, k b (j b) ≠ 0)
    (hupper : ∀ b ∈ s, ∀ i, j b < i → k b i = 0) :
    ∀ᶠ N : ℕ in atTop,
      AddCircle.fourierCoeff
        (∑ b ∈ s, fourierModeLp (T := (1 : ℝ)) p (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) (c b) :
          Lp E p (haarAddCircle (T := 1))) 0 = 0 := by
  have hsym : ∀ b ∈ s, ∀ᶠ N : ℕ in atTop,
      periodicHilbertSymbol (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) =
        (r (j b) : ℂ) * periodicHilbertSymbol (k b (j b)) :=
    fun b hb ↦ eventually_periodicHilbertSymbol_sum_mul_pow_eq_mul r hr (k b) (j b)
      (hk b hb) (hupper b hb)
  filter_upwards [s.eventually_all.mpr hsym] with N hN
  rw [← fourierCoeffCLM_apply, map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  rw [fourierCoeffCLM_apply, fourierCoeff_fourierModeLp]
  have hne : (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) ≠ 0 := by
    intro hz
    have he := hN b hb
    rw [hz, Int.periodicHilbertSymbol_zero] at he
    have hr0 : (r (j b) : ℂ) ≠ 0 := by
      rcases hr (j b) with h | h <;> simp [h]
    have hk0 : periodicHilbertSymbol (k b (j b)) ≠ 0 := by
      rcases (hk b hb).lt_or_gt with h | h
      · simp [Int.periodicHilbertSymbol_of_neg h]
      · simp [Int.periodicHilbertSymbol_of_pos h]
    exact (mul_ne_zero hr0 hk0) he.symm
  simp [hne.symm]

/-- Any bound for a periodic Hilbert transform on the mean-zero subspace also bounds the
signed coordinate Hilbert output after sufficiently large integer frequency separation. -/
theorem _root_.LinearMap.eventually_norm_sum_fourierModeLp_le_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := 1)) →ₗ[ℂ] Lp E p (haarAddCircle (T := 1)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (C : ℝ) (hC : ∀ f : Lp E p (haarAddCircle (T := 1)),
      AddCircle.fourierCoeff f 0 = 0 → ‖H f‖ ≤ C * ‖f‖)
    (r : Fin d → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (s : Finset ι) (j : ι → Fin d) (k : ι → Fin d → ℤ) (c : ι → E)
    (hk : ∀ b ∈ s, k b (j b) ≠ 0)
    (hupper : ∀ b ∈ s, ∀ i, j b < i → k b i = 0) :
    ∀ᶠ N : ℕ in atTop,
      ‖∑ b ∈ s, fourierModeLp (T := (1 : ℝ)) p (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ)))
        ((r (j b) : ℂ) • periodicHilbertSymbol (k b (j b)) • c b)‖ ≤
      C * ‖∑ b ∈ s, fourierModeLp (T := (1 : ℝ)) p
        (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) (c b)‖ := by
  filter_upwards [H.eventually_apply_sum_fourierModeLp_of_periodicHilbert
    hH r hr s j k c hk hupper,
    eventually_fourierCoeff_sum_fourierModeLp_zero (p := p) r hr s j k c hk hupper]
    with N he hzero
  rw [← he]
  exact hC _ hzero

end Transfer

end TauCeti
