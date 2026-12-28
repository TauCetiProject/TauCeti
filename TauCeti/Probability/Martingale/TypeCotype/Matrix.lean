/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
public import TauCeti.Probability.Martingale.Difference.Matrix
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Probability.Martingale.TypeCotype.CotypeTop
import TauCeti.Probability.Martingale.TypeCotype.Duality

/-!
# Martingale type and cotype bounds for difference matrices

Let `ν` be a probability measure on a finite discrete space `K` with a filtration `F`.
The conditional-difference matrices are defined in
`TauCeti.Probability.Martingale.Difference.Matrix`, and their relation to martingale increments
is developed in `TauCeti.Probability.Martingale.Difference.Conditional`.

Two operators assembled from these matrices are bounded by martingale type and cotype:

* the synthesis map `(u₀, …, uₙ) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j`, from
  `L^q(ν ⊗ count; X)` to `L^q(ν; X)`, has norm at most twice the type constant of `X`
  (`TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`);
* the difference map `u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)`, from `L^q(ν; X)` to
  `L^q(ν ⊗ count; X)`, has norm at most the cotype constant of `X`
  (`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`).

For any process `f` and positive `q`, the `Lᵠ` norm of its jump norm is the `L^q(ν ⊗ count)`
seminorm of its differences (`TauCeti.eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff`); this identity
requires no martingale or probability-measure assumption. For a martingale `f`, the synthesis
matrix sends its differences to its terminal value and the difference matrix sends the terminal
value back to the differences, so a bound on either matrix gives the corresponding type or cotype
inequality for `f`
(`MeasureTheory.Martingale.eLpNorm_le_mul_eLpNorm_jumpNorm_of_sum_diffCoeff_smul_le`,
`MeasureTheory.Martingale.eLpNorm_jumpNorm_le_mul_eLpNorm_of_sum_diffCoeff_smul_le`). The matrix
bounds allow martingale type and cotype bounds to pass to interpolation spaces of couples whose
endpoints carry them.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section General

variable {K : Type*} {mK : MeasurableSpace K} {ν : Measure K}
  {F : Filtration ℕ mK}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The `Lᵠ` seminorm of the jump norm of `f` up to time `n` is the `Lᵠ` seminorm of the
differences of `f` on `K × {0, …, n}`, with the counting measure in the time variable. -/
theorem eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff [DiscreteMeasurableSpace K] [Finite K]
    (f : ℕ → K → E) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (jumpNorm f n q) (.ofReal q) ν =
      eLpNorm (fun z : K × Fin (n + 1) ↦ jumpDiff f z.2 z.1) (.ofReal q)
        (ν.prod Measure.count) := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete]
  congr 1
  funext x
  rw [eLpNorm_count_fin_eq_sum_range (fun j ↦ jumpDiff f j x) (n + 1) hq, jumpNorm_eq_sum_jumpTerm]
  simp only [jumpTerm_eq_enorm_jumpDiff]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The identity `TauCeti.eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff` at a finite nonzero exponent
`p` of `ℝ≥0∞`. -/
theorem eLpNorm_jumpNorm_toReal_eq_eLpNorm_jumpDiff [DiscreteMeasurableSpace K] [Finite K]
    (f : ℕ → K → E) (n : ℕ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm (jumpNorm f n p.toReal) p ν =
      eLpNorm (fun z : K × Fin (n + 1) ↦ jumpDiff f z.2 z.1) p (ν.prod Measure.count) := by
  simpa only [ENNReal.ofReal_toReal hp] using
    eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff (ν := ν) f n (ENNReal.toReal_pos hp0 hp)

variable [DiscreteMeasurableSpace K] [Fintype K] [IsFiniteMeasure ν] {f : ℕ → K → E}
  {p : ℝ≥0∞} {M : ℝ≥0∞}

/-- **Terminal values from the synthesis matrix.** If the synthesis matrix up to time `n` maps
`Lᵖ(ν ⊗ count; E)` to `Lᵖ(ν; E)` with constant `M`, at a finite nonzero exponent `p`, then the
`Lᵖ` seminorm of the terminal value `f n` of a martingale is at most `M` times that of its jump
norm: the matrix sends the differences of the martingale to its terminal value. -/
theorem _root_.MeasureTheory.Martingale.eLpNorm_le_mul_eLpNorm_jumpNorm_of_sum_diffCoeff_smul_le
    (hf : Martingale f F ν) (hp0 : p ≠ 0) (hp : p ≠ ∞) (n : ℕ)
    (h : ∀ u : K × Fin (n + 1) → E, eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) p ν ≤
      M * eLpNorm u p (ν.prod Measure.count)) :
    eLpNorm (f n) p ν ≤ M * eLpNorm (jumpNorm f n p.toReal) p ν := by
  have hL : (fun x ↦ ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 • jumpDiff f z.2 z.1) =ᵐ[ν]
      f n := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) (jumpDiff f),
      hf.ae_condDiff_jumpDiff_eq] with x h₁ h₂
    rw [Fintype.sum_prod_type_right]
    simp only [h₁, h₂, sum_jumpDiff]
  rw [← eLpNorm_congr_ae hL, eLpNorm_jumpNorm_toReal_eq_eLpNorm_jumpDiff f n hp0 hp]
  exact h _

/-- **Jump norms from the difference matrix.** If the difference matrix up to time `n` maps
`Lᵖ(ν; E)` to `Lᵖ(ν ⊗ count; E)` with constant `M`, at a finite nonzero exponent `p`, then the
`Lᵖ` seminorm of the jump norm of a martingale up to time `n` is at most `M` times that of its
terminal value `f n`: the matrix sends the terminal value of the martingale to its
differences. -/
theorem _root_.MeasureTheory.Martingale.eLpNorm_jumpNorm_le_mul_eLpNorm_of_sum_diffCoeff_smul_le
    (hf : Martingale f F ν) (hp0 : p ≠ 0) (hp : p ≠ ∞) (n : ℕ)
    (h : ∀ u : K → E, eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) p
      (ν.prod Measure.count) ≤ M * eLpNorm u p ν) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ M * eLpNorm (f n) p ν := by
  have hL : (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • f n y) =ᵐ[ν.prod
      Measure.count] fun z ↦ jumpDiff f z.2 z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ f n),
      Measure.quasiMeasurePreserving_fst.ae (hf.ae_condDiff_eq_jumpDiff (n := n))] with z h₁ h₂
    rw [h₁ z.2, h₂ z.2 (Nat.lt_succ_iff.1 z.2.isLt)]
  rw [eLpNorm_jumpNorm_toReal_eq_eLpNorm_jumpDiff f n hp0 hp, ← eLpNorm_congr_ae hL]
  exact h _

end General

/-! The type and cotype bounds quantify over martingales on spaces in `Type`, so the two matrix
bounds below are stated for `K : Type`. -/

variable {K : Type} {mK : MeasurableSpace K} {ν : Measure K} {F : Filtration ℕ mK}

/-- **The synthesis matrix under a type bound.** If `X` has martingale type `q` with outer
exponent `q` and constant `C`, the matrix of `(u₀, …, uₙ) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j`
maps `L^q(ν ⊗ count; X)` to `L^q(ν; X)` with constant `2 C`. -/
theorem MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le [DiscreteMeasurableSpace K] [Fintype K]
    [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (h : MartingaleTypeBound X q q C) (n : ℕ)
    (u : K × Fin (n + 1) → X) :
    eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) (.ofReal q) ν ≤
      ↑(2 * C) * eLpNorm u (.ofReal q) (ν.prod Measure.count) := by
  set v : ℕ → K → X := fun j y ↦ if hj : j < n + 1 then u (y, ⟨j, hj⟩) else 0
  have hv (j : Fin (n + 1)) (y : K) : v j y = u (y, j) := by
    simp only [v, dite_eq_left j.isLt, Fin.eta]
  have hsyn := h.eLpNorm_condExp_add_sum_condExp_sub_le hq le_rfl (ν := ν) (F := F) (v := v)
    (fun _ ↦ .of_discrete) n
  -- The synthesis is the matrix applied to `u`.
  have hL : (fun x ↦ ν[v 0 | F 0] x +
      ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] x - ν[v (s + 1) | F s] x)) =ᵐ[ν]
        fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) v] with x hx
    simp_rw [Fintype.sum_prod_type_right, ← hv, hx,
      Fin.sum_univ_eq_sum_range (fun j ↦ condDiff ν F (v j) j x), Finset.sum_range_succ',
      condDiff_succ, condDiff_zero]
    simp [add_comm]
  -- The `ℓ^q` norm of the sequence `v` is the `L^q(count)` seminorm of `u` in the time variable.
  have hR : eLpNorm (fun x ↦ (∑' j, ‖v j x‖ₑ ^ q) ^ (1 / q)) (.ofReal q) ν =
      eLpNorm u (.ofReal q) (ν.prod Measure.count) := by
    rw [eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete]
    congr 1
    funext x
    have hq0 : 0 < q := by linarith
    -- `v` vanishes after time `n`.
    have hvn (j : ℕ) (hj : j ∉ range (n + 1)) : ‖v j x‖ₑ ^ q = 0 := by
      have hj' : ¬j ≤ n := by simpa [Nat.lt_succ_iff] using hj
      simp [v, hj', hq0]
    simp only [← hv]
    rw [eLpNorm_count_fin_eq_sum_range (fun j ↦ v j x) (n + 1) hq0, tsum_eq_sum hvn]
  rw [eLpNorm_congr_ae hL.symm]
  refine hsyn.trans_eq ?_
  rw [hR, ENNReal.div_self (by simpa using hq.trans_lt' zero_lt_one) ENNReal.ofReal_ne_top,
    ENNReal.one_rpow, mul_one]
  push_cast
  ring

/-- **The difference matrix under a cotype bound.** If `X` has martingale cotype `q` with outer
exponent `q` and constant `C`, the matrix of `u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)` maps
`L^q(ν; X)` to `L^q(ν ⊗ count; X)` with constant `C`. -/
theorem MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le [DiscreteMeasurableSpace K]
    [Fintype K]
    [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (h : MartingaleCotypeBound X q q C) (n : ℕ)
    (u : K → X) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) (.ofReal q)
      (ν.prod Measure.count) ≤ C * eLpNorm u (.ofReal q) ν := by
  have hg : Martingale (fun j ↦ ν[u | F j]) F ν := martingale_condExp u F ν
  -- The matrix applied to `u` gives the differences of the martingale `Eⱼ u`.
  have hL : eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) (.ofReal q)
      (ν.prod Measure.count) = eLpNorm (jumpNorm (fun j ↦ ν[u | F j]) n q) (.ofReal q) ν := by
    rw [eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff _ n (by linarith)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u)] with z hz
    exact (hz z.2).trans (condDiff_eq_jumpDiff _ _ _)
  rw [hL]
  exact (h.eLpNorm_jumpNorm_le hg n).trans
    (by gcongr; exact eLpNorm_condExp_le_eLpNorm u (by simpa using hq))

/-- The synthesis matrix bound of `TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`,
stated at a finite exponent `r ≥ 1` of `ℝ≥0∞`. -/
theorem MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le_of_ne_top [DiscreteMeasurableSpace K]
    [Fintype K] [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) {C : ℝ≥0}
    (h : MartingaleTypeBound X r.toReal r.toReal C) (n : ℕ) (u : K × Fin (n + 1) → X) :
    eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) r ν ≤
      ↑(2 * C) * eLpNorm u r (ν.prod Measure.count) := by
  simpa only [ENNReal.ofReal_toReal hr] using
    h.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy r).resolve_left hr) n u

/-- The difference matrix bound of `TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`,
stated at a finite exponent `r ≥ 1` of `ℝ≥0∞`. -/
theorem MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le_of_ne_top [DiscreteMeasurableSpace K]
    [Fintype K] [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) {C : ℝ≥0}
    (h : MartingaleCotypeBound X r.toReal r.toReal C) (n : ℕ) (u : K → X) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) r
      (ν.prod Measure.count) ≤ C * eLpNorm u r ν := by
  simpa only [ENNReal.ofReal_toReal hr] using
    h.eLpNorm_sum_diffCoeff_smul_le ((ENNReal.dichotomy r).resolve_left hr) n u

end TauCeti
