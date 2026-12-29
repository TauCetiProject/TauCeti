/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.HatExtension
public import TauCeti.Analysis.Fourier.Multiplier.Mihlin.Isotropic
public import TauCeti.Analysis.Fourier.Multiplier.Periodic.DyadicBlock
import TauCeti.Analysis.Fourier.AddCircle.Rescaling
import TauCeti.Analysis.Fourier.Multiplier.HatExtension.Mihlin
import TauCeti.Analysis.Fourier.Torus.TrigonometricSeries
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Periodic Mihlin multiplier theorems

Let `X` and `Y` be complex UMD spaces and `1 < p < ∞`. This file gives quantitative bounds
for operator-valued Fourier multipliers on Bochner `Lᵖ` of the torus and the circle, in terms
of Rademacher bounds of the symbol. All three estimates include the constant Fourier mode.

* **Torus.** A lattice symbol `a : ℤⁿ → 𝓛(X, Y)` whose weighted mixed inward differences
  `|k|^|B| Δᴮa(k)` have Rademacher bounds `C B` acts on `Y`-valued trigonometric polynomials
  with norm at most `81 · 2ⁿ · 2ⁿ(2ⁿ - 1) · min(hₓ, hᵧ)ⁿ · βₓ βᵧ · ∑_B C B`
  (`TauCeti.eLpNorm_sum_mFourier_smul_le_of_radBound_inwardDifference`).
* **Circle.** For `a : ℤ → 𝓛(X, Y)` this reads `324 · min(hₓ, hᵧ) · βₓ βᵧ · (C₀ + C₁)`, where
  `C₀` bounds the values and `C₁` the weighted inward differences `|k| (a k - a (k - sgn k))`,
  on a circle of any positive period
  (`TauCeti.eLpNorm_sum_fourier_smul_le_of_radBound_bwdDiff`).
* **Signed dyadic blocks.** Coefficients `T j` on the signed dyadic blocks
  `2 ^ n ≤ ± k < 2 ^ (n + 1)`, and `T 0` at zero, with Rademacher bound `B` give the bound
  `162 · min(hₓ, hᵧ) · βₓ βᵧ · B` (`TauCeti.eLpNorm_sum_fourier_smul_dyadicBlock_le`).

Here `hₓ` is the norm of the line Hilbert transform on `Lᵖ(ℝ; X)` and `βₓ` the complex UMD
constant of `X` at exponent `p`; the UMD hypotheses use real signs.

The torus bound restricts the isotropic Mihlin theorem
`TauCeti.MihlinBound.fourierMultiplierNorm_le` to the lattice. The tensor hat extension of
the lattice symbol is continuous, so every lattice point is admissible for the restriction
`TauCeti.FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_latticePoint_le`, and its Mihlin
bound is `TauCeti.mihlinBound_interp`. The block symbol jumps at the dyadic endpoints;
there the restriction uses the small outward dilation of
`TauCeti.FourierMultiplierBound.exists_periodicMultiplier_dyadicBlock`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorems 5.7.9, 5.7.10(1) and 5.7.11.
-/

public section

open MeasureTheory Set
open AddCircle (haarAddCircle)
open _root_.UnitAddTorus
open scoped ENNReal NNReal

namespace TauCeti

open SymmetricHyperbolic.LatticeGrid

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {p : ℝ}

/-- **Periodic Mihlin theorem on the torus.** Let `X` and `Y` be complex UMD spaces and
`1 < p < ∞`. If the weighted mixed inward differences `|k|^|B| Δᴮa(k)` of a lattice symbol
`a : ℤⁿ → 𝓛(X, Y)` have Rademacher bounds `C B`, then `a` acts on trigonometric polynomials
on `𝕋ⁿ`, including the constant mode, with norm at most
`2ⁿ(2ⁿ - 1) · 81 · 2ⁿ ∑_B C B · min(hₓ, hᵧ)ⁿ · βₓ βᵧ`. The numerical factor is at most `81 · 8ⁿ`.
Lattice lengths are Euclidean. -/
theorem eLpNorm_sum_mFourier_smul_le_of_radBound_inwardDifference {n : ℕ} [NeZero n]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {a : (Fin n → ℤ) → X →L[ℂ] Y} {C : Finset (Fin n) → ℝ≥0}
    (ha : ∀ B, RadBound p (range fun k ↦ ‖latticePoint k‖ ^ B.card • inwardDifference a B k)
      (C B))
    (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • a k (c k)) (.ofReal p) volume ≤
      ((2 ^ n * (2 ^ n - 1) : ℕ) : ℝ≥0∞) * (81 * (2 ^ n * ∑ B, (C B : ℝ≥0∞)) *
        min (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) ^ n *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p)) *
      eLpNorm (fun t ↦ ∑ k ∈ s, mFourier k t • c k) (.ofReal p) volume := by
  have hlp (k : Fin n → ℤ) : latticePoint k = WithLp.toLp 2 fun i ↦ (k i : ℝ) := by
    ext i
    simp
  have hm := mihlinBound_interp hp.le fun B ↦ by simpa only [hlp] using ha B
  have hfin := hm.fourierMultiplierNorm_ne_top hp hX hY
  -- The hat extension is continuous, so every lattice point is a Lebesgue point.
  have hc (k : Fin n → ℤ) := ((continuous_interp 1 a).clm_apply
    (continuous_const (y := c k))).continuousAt (x := latticePoint k)
  have hb :=
    (fourierMultiplierBound_norm_toNNReal hfin).eLpNorm_sum_mFourier_smul_symbol_latticePoint_le
      (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top s c fun k _ ↦
        (hc k).tendsto_setAverage_ball_norm_sub volume
  have hl (k : Fin n → ℤ) : interp 1 a (latticePoint k) = a k := by
    simpa [hlp] using interp_toLp_mul one_ne_zero a k
  simp only [hl, ENNReal.coe_toNNReal hfin] at hb
  refine hb.trans (mul_le_mul_left ?_ _)
  simpa [Fintype.card_fin] using hm.fourierMultiplierNorm_le hp hX hY

/-- **Periodic Mihlin theorem on the circle.** Let `X` and `Y` be complex UMD spaces and
`1 < p < ∞`. If the values of `a : ℤ → 𝓛(X, Y)` have Rademacher bound `C₀` and its weighted
inward differences `|k| (a k - a (k - sgn k))` have Rademacher bound `C₁`, then `a` acts on
trigonometric polynomials on a circle of any positive period, including the constant mode,
with norm at most `324 · (C₀ + C₁) · min(hₓ, hᵧ) · βₓ βᵧ`. -/
theorem eLpNorm_sum_fourier_smul_le_of_radBound_bwdDiff {T : ℝ} [Fact (0 < T)]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {a : ℤ → X →L[ℂ] Y} {C₀ C₁ : ℝ≥0} (h₀ : RadBound p (range a) C₀)
    (h₁ : RadBound p (range fun k : ℤ ↦ |(k : ℝ)| • bwdDiff (Int.sign k) a k) C₁)
    (s : Finset ℤ) (c : ℤ → X) :
    eLpNorm (fun t : AddCircle T ↦ ∑ k ∈ s, AddCircle.fourier k t • a k (c k)) (.ofReal p)
        haarAddCircle ≤
      324 * (C₀ + C₁ : ℝ≥0∞) *
        min (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p) *
      eLpNorm (fun t : AddCircle T ↦ ∑ k ∈ s, AddCircle.fourier k t • c k) (.ofReal p)
        haarAddCircle := by
  let C : Finset (Fin 1) → ℝ≥0 := fun B ↦ if B = ∅ then C₀ else C₁
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hnorm (k : Fin 1 → ℤ) : ‖latticePoint k‖ = |(k 0 : ℝ)| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have ha : ∀ B, RadBound p (range fun k ↦
      ‖latticePoint k‖ ^ B.card • inwardDifference (fun k : Fin 1 → ℤ ↦ a (k 0)) B k) (C B) := by
    intro B
    have hB : B = ∅ ∨ B = {0} := by simpa [huniv] using Finset.mem_univ B
    rcases hB with rfl | rfl
    · refine h₀.mono ?_ le_rfl
      rintro _ ⟨k, rfl⟩
      exact ⟨k 0, by simp⟩
    · refine h₁.mono ?_ le_rfl
      rintro _ ⟨k, rfl⟩
      refine ⟨k 0, ?_⟩
      simp [inwardDifference_singleton, bwdDiff_apply, hnorm]
  have hb := eLpNorm_sum_mFourier_smul_le_of_radBound_inwardDifference hp hX hY ha
    (s.map (Equiv.funUnique (Fin 1) ℤ).symm.toEmbedding) (fun k ↦ c (k 0))
  rw [UnitAddTorus.eLpNorm_sum_mFourier_smul_unique,
    UnitAddTorus.eLpNorm_sum_mFourier_smul_unique] at hb
  simp only [Finset.map_map, Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding,
    Finset.map_refl, Equiv.funUnique_symm_apply, uniqueElim_const] at hb
  have he := AddCircle.measurePreserving_equivAddCircle (T := T) (T' := 1)
  rw [← eLpNorm_comp_measurePreserving (by fun_prop) he,
    ← eLpNorm_comp_measurePreserving (by fun_prop) he] at hb
  simp only [Function.comp_def, AddCircle.fourier_equivAddCircle] at hb
  refine hb.trans (le_of_eq ?_)
  simp [C, huniv]
  ring

/-- **Signed dyadic block multipliers on the circle.** Let `X` and `Y` be complex UMD spaces
and `1 < p < ∞`. Coefficients `T j` with Rademacher bound `B`, acting by `T 0` on the
constant mode and by `T (± (n + 1))` on the frequencies `2 ^ n ≤ ± k < 2 ^ (n + 1)`, map
trigonometric polynomials on a circle of any positive period with norm at most
`162 · B · min(hₓ, hᵧ) · βₓ βᵧ`. -/
theorem eLpNorm_sum_fourier_smul_dyadicBlock_le {P : ℝ} [Fact (0 < P)]
    (hp : 1 < p) (hX : UMD.beta ℝ X (.ofReal p) ≠ ∞) (hY : UMD.beta ℝ Y (.ofReal p) ≠ ∞)
    {T : ℤ → X →L[ℂ] Y} {B : ℝ≥0} (hT : RadBound p (range T) B)
    (s : Finset ℤ) (c : ℤ → X) :
    eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t •
        T (k.sign * (Nat.log 2 k.natAbs + 1)) (c k)) (.ofReal p) haarAddCircle ≤
      162 * (B : ℝ≥0∞) *
        min (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X))
          (fourierMultiplierNorm (.ofReal p)
            (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y)) *
        UMD.beta ℂ X (.ofReal p) * UMD.beta ℂ Y (.ofReal p) *
      eLpNorm (fun t : AddCircle P ↦ ∑ k ∈ s, AddCircle.fourier k t • c k) (.ofReal p)
        haarAddCircle := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have hm := mihlinBound_dyadicBlockSymbol (zero_lt_one.trans hp) T hT
  have hfin := hm.fourierMultiplierNorm_ne_top hp hX hY
  obtain ⟨A, hA, hcoeff, -⟩ :=
    (fourierMultiplierBound_norm_toNNReal hfin).exists_periodicMultiplier_dyadicBlock
      ENNReal.ofReal_ne_top P
  have hb := (A.norm_le_iff_periodicMultiplier ENNReal.ofReal_ne_top hcoeff _).mp hA s c
  rw [ENNReal.coe_toNNReal hfin] at hb
  refine hb.trans (mul_le_mul_left ((hm.fourierMultiplierNorm_le hp hX hY).trans (le_of_eq ?_)) _)
  simp only [Fintype.card_unique]
  norm_num
  ring

end TauCeti
