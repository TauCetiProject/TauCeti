/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

/-!
# The Calderón–Vaillancourt theorem

Let `a` be a symbol of order `0` on `ℝⁿ` whose estimates
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩^(-|β|)` hold uniformly in the position
(`TauCeti.Symbol.IsUniform`). Its left quantization
`Op(a) u (x) = ∫ exp(2πi ⟪ζ, x⟫) a(x, 2πζ) (𝓕 u ζ) dζ` (`TauCeti.quantizeSchwartzValue`) extends
from Schwartz functions to a bounded operator on `L²(ℝⁿ)`. Unlike the Sobolev mapping theorem for
symbols with compact spatial support (`TauCeti.Symbol.exists_quantizeSobolev`), no support
condition in the position is needed, so this covers symbols such as `a(x, ξ) = b(x)` with `b`
bounded together with all its derivatives, or classical symbols with bounded coefficients.

## Main results

* `TauCeti.Symbol.exists_quantizeUniformOrderZeroLp`: for complex Hilbert spaces `V` and `W`, a
  bounded operator `T : L²(ℝⁿ; V) → L²(ℝⁿ; W)` with `T u = Op(a) u` almost everywhere for every
  Schwartz function `u`.
* `TauCeti.Symbol.exists_quantizeUniformOrderZero`: for finite-dimensional `V` and `W`, the same
  statement on the Bessel-potential space `H⁰ = L²`, in the form of
  `TauCeti.Symbol.exists_quantizeSobolev`.
* `TauCeti.Symbol.exists_forall_eLpNorm_quantizeSchwartzValue_le`,
  `TauCeti.Symbol.exists_forall_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional`: the
  bound is controlled by finitely many seminorms. There is a constant `K` such that
  `‖Op(a) u‖_{L²} ≤ K C ‖u‖_{L²}` whenever the derivatives of `a` of order at most `4n` in the
  position and in the frequency are bounded by `C`, uniformly in the position.

## Proof

The symbol is cut into pieces localized at unit scale both in the position and in the frequency:
for the smooth partition of unity `∑_{j ∈ ℤⁿ} χ(x - j) = 1` by integer translates of
`χ = TauCeti.latticeBump n`, the piece at `ν = (j, k) ∈ ℤⁿ × ℤⁿ` is the integral operator `G_ν` on
`L²` with the bounded, compactly supported kernel `𝐞⟪ζ, x⟫ χ(x - j) χ(ζ - k) a(x, 2πζ)`, and
`G_ν ∘ 𝓕` is the quantization of `χ(x - j) χ(ξ / 2π - k) a(x, ξ)`. The kernel of `G_ν† G_μ` is,
up to the cut-offs in the frequency, the Fourier transform in the position of
`χ(x - j) χ(x - j') a(x, 2πζ')† a(x, 2πζ)`. It vanishes unless the cells of `j` and `j'` are
neighbours, and integrating by parts `4n` times in the position
(`TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset`) shows that it decays like
`(1 + |k - k'|)^(-4n)`. Symmetrically the kernel of `G_ν G_μ†` is a Fourier transform in the
frequency, vanishes unless the frequency cells are neighbours, and decays in `j - j'`. By Schur's
test both operator norms are at most `C ∏ᵢ (1 + |jᵢ - j'ᵢ|)⁻⁴ (1 + |kᵢ - k'ᵢ|)⁻⁴`, whose square root
is summable over `ℤⁿ × ℤⁿ`. The Cotlar–Stein lemma
(`TauCeti.exists_hasSum_apply_of_almost_orthogonal`) then sums the pieces to a bounded operator
on `L²`, and at every point the pieces of the quantization integral sum to `Op(a) u`, which
identifies the two
(`MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum`).

Only the derivatives of order at most `4n` in the position and in the frequency separately
enter, and their decay in the frequency is not used: this is the argument for the class
`S⁰_{0,0}`, which contains the uniform symbols of order `0`. The Schur bounds on the pieces are
quadratic in a common bound `C` on these derivatives, so the constant of the Cotlar–Stein lemma,
and with it the norm of the operator, is `K C` for a constant `K` independent of the symbol.

## References

* A. P. Calderón and R. Vaillancourt, *On the boundedness of pseudo-differential operators*,
  J. Math. Soc. Japan **23** (1971), 374–378.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Chapter VII, §2.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (3.1).
-/

public section

open scoped SchwartzMap FourierTransform RealInnerProductSpace ENNReal NNReal ContDiff
  BesselPotentialSpace
open MeasureTheory Real Finset ContinuousLinearMap Metric

noncomputable section

namespace TauCeti

/-! ### The lattice weights -/

/-- A displacement `d` with `|dᵢ| ≤ 1` for every `i` has `latticeWeight d ^ 2 ≥ 16⁻ⁿ`. -/
private theorem one_le_latticeWeight_sq {n : ℕ} {d : Fin n → ℤ} (hd : ∀ i, |d i| ≤ 1) :
    1 ≤ 16 ^ n * latticeWeight d ^ 2 := by
  have h : ∀ i, (16 : ℝ)⁻¹ ≤ (((1 + |(d i : ℝ)|) ^ 2)⁻¹) ^ 2 := fun i ↦ by
    have : |(d i : ℝ)| ≤ 1 := by exact_mod_cast hd i
    rw [inv_pow, ← pow_mul]
    calc (16 : ℝ)⁻¹ = (2 ^ (2 * 2))⁻¹ := by norm_num
      _ ≤ ((1 + |(d i : ℝ)|) ^ (2 * 2))⁻¹ := by gcongr; linarith
  have : (16 : ℝ)⁻¹ ^ n ≤ latticeWeight d ^ 2 := by
    rw [latticeWeight_def, ← prod_pow, ← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ h i
  rw [inv_pow] at this
  have h16 : (0 : ℝ) < 16 ^ n := by positivity
  calc 1 = 16 ^ n * (16 ^ n)⁻¹ := (mul_inv_cancel₀ h16.ne').symm
    _ ≤ 16 ^ n * latticeWeight d ^ 2 := by gcongr

/-- Decay at distance `‖x - y‖` between points of the unit cells of `j` and `j'` controls the
lattice weight of `j - j'`. -/
private theorem inv_one_add_norm_pow_le {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    {j j' : Fin n → ℤ} (hx : x ∈ closedBall (latticePoint j) √n)
    (hy : y ∈ closedBall (latticePoint j') √n) :
    ((1 + ‖x - y‖) ^ (4 * n))⁻¹ ≤ (1 + 2 * √n) ^ (4 * n) * latticeWeight (j - j') ^ 2 := by
  set d := j - j'
  have hd : 1 + ‖latticePoint d‖ ≤ (1 + 2 * √n) * (1 + ‖x - y‖) := by
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have : latticePoint d = (x - y) - (x - latticePoint j) + (y - latticePoint j') := by
      rw [latticePoint_sub]; abel
    have h := norm_add₃_le (a := x - y) (b := -(x - latticePoint j)) (c := y - latticePoint j')
    rw [norm_neg, ← sub_eq_add_neg, ← this] at h
    nlinarith [norm_nonneg (x - y), Real.sqrt_nonneg n]
  have hcoord : ∀ i, 1 + |(d i : ℝ)| ≤ 1 + ‖latticePoint d‖ := fun i ↦ by
    have := PiLp.norm_apply_le (latticePoint d) i
    simpa using this
  have hprod : ∏ i, (1 + |(d i : ℝ)|) ^ 4 ≤ (1 + ‖latticePoint d‖) ^ (4 * n) := by
    rw [pow_mul, ← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by gcongr; simpa using hcoord i
  have hw : latticeWeight d ^ 2 = (∏ i, (1 + |(d i : ℝ)|) ^ 4)⁻¹ := by
    rw [latticeWeight_def, ← prod_pow, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [inv_pow, ← pow_mul]
  rw [hw]
  calc ((1 + ‖x - y‖) ^ (4 * n))⁻¹
      = (1 + 2 * √n) ^ (4 * n) * (((1 + 2 * √n) * (1 + ‖x - y‖)) ^ (4 * n))⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (1 + 2 * √n) ^ (4 * n) * ((1 + ‖latticePoint d‖) ^ (4 * n))⁻¹ := by
        gcongr
    _ ≤ (1 + 2 * √n) ^ (4 * n) * (∏ i, (1 + |(d i : ℝ)|) ^ 4)⁻¹ := by
        gcongr

/-! ### The unit cells -/

/-- The volume of the closed ball of radius `√n` in `ℝⁿ`, which contains the support of
`latticeBump n`. -/
private def cellVolume (n : ℕ) : ℝ≥0 :=
  (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) √n)).toNNReal

private theorem volume_closedBall_eq_cellVolume {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    volume (closedBall c √n) = cellVolume n := by
  rw [cellVolume, Measure.addHaar_closedBall_center, ENNReal.coe_toNNReal
    measure_closedBall_lt_top.ne]

/-- The row and column integrals of a kernel bounded by `c` and supported in the product of the
cells of `j` and `k`. -/
private theorem ae_lintegral_enorm_le_of_cell {n : ℕ} {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Y →L[ℂ] Z} {c : ℝ≥0}
    {j k : Fin n → ℤ}
    (hsupp : ∀ x y, K x y ≠ 0 →
      x ∈ closedBall (latticePoint j) √n ∧ y ∈ closedBall (latticePoint k) √n)
    (hc : ∀ x y, ‖K x y‖ ≤ c) :
    (∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ ↑(c * cellVolume n)) ∧
      ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ ↑(c * cellVolume n) := by
  have h : ∀ x y, ‖K x y‖ₑ ≤ (closedBall (latticePoint j) √n).indicator
      (fun _ ↦ (closedBall (latticePoint k) √n).indicator (fun _ ↦ (c : ℝ≥0∞)) y) x := by
    intro x y
    by_cases hK : K x y = 0
    · rw [hK, eNorm_eq_nnNorm, nnNorm_zero, ENNReal.coe_zero]
      exact zero_le
    obtain ⟨hx, hy⟩ := hsupp x y hK
    simpa [hx, hy, eNorm_le_coe, ← NNReal.coe_le_coe] using hc x y
  refine ⟨.of_forall fun x ↦ ?_, .of_forall fun y ↦ ?_⟩
  · refine (lintegral_enorm_row_le_of_le_indicator measurableSet_closedBall h x).trans_eq ?_
    rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul]
  · refine (lintegral_enorm_column_le_of_le_indicator measurableSet_closedBall h y).trans_eq ?_
    rw [volume_closedBall_eq_cellVolume, ENNReal.coe_mul]

/-- The weight `∏ᵢ (1 + |jᵢ|)⁻² (1 + |kᵢ|)⁻²` of a pair of lattice displacements. -/
private def pairWeight {n : ℕ} (d : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
  latticeWeight d.1 * latticeWeight d.2

private theorem pairWeight_nonneg {n : ℕ} (d : (Fin n → ℤ) × (Fin n → ℤ)) : 0 ≤ pairWeight d :=
  mul_nonneg (latticeWeight_nonneg _) (latticeWeight_nonneg _)

private theorem summable_pairWeight {n : ℕ} : Summable (pairWeight (n := n)) :=
  summable_latticeWeight.mul_of_nonneg summable_latticeWeight latticeWeight_nonneg
    latticeWeight_nonneg

/-- A bound decaying like `(1 + ‖x - y‖)^(-4n)` for `x, y` in the cells of `k, k'`, for cells
`j, j'` that are neighbours, is a multiple of the square of the weight of `(j - j', k - k')`. -/
private theorem le_mul_latticeWeight_sq {n : ℕ} {K F₀ : ℝ} (hK : 0 ≤ K) {j j' k k' : Fin n → ℤ}
    {x y : EuclideanSpace ℝ (Fin n)} (hj : ∀ i, |(j - j') i| ≤ 1)
    (hx : x ∈ closedBall (latticePoint k) √n) (hy : y ∈ closedBall (latticePoint k') √n)
    (hF : F₀ ≤ K * ((1 + ‖x - y‖) ^ (4 * n))⁻¹) :
    F₀ ≤ K * ((1 + 2 * √n) ^ (4 * n) * 16 ^ n) *
      (latticeWeight (j - j') * latticeWeight (k - k')) ^ 2 := by
  have h1 := one_le_latticeWeight_sq hj
  have h2 := inv_one_add_norm_pow_le hx hy
  calc F₀ ≤ K * ((1 + 2 * √n) ^ (4 * n) * latticeWeight (k - k') ^ 2) :=
        hF.trans (mul_le_mul_of_nonneg_left h2 hK)
    _ ≤ K * ((1 + 2 * √n) ^ (4 * n) * latticeWeight (k - k') ^ 2) *
          (16 ^ n * latticeWeight (j - j') ^ 2) :=
        le_mul_of_one_le_right (by positivity) h1
    _ = _ := by ring

/-- The constant in the almost-orthogonality estimates for the phase-space pieces. -/
private def pieceConst (n : ℕ) (Cχ C : ℝ) : ℝ :=
  2 ^ (4 * n) * (4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) * cellVolume n) *
    ((1 + 2 * √n) ^ (4 * n) * 16 ^ n)

private theorem pieceConst_nonneg (n : ℕ) (Cχ C : ℝ) : 0 ≤ pieceConst n Cχ C := by
  unfold pieceConst
  have := mul_self_nonneg Cχ
  have := mul_self_nonneg C
  positivity

private theorem norm_iteratedFDeriv_latticeBump_mul_le {n : ℕ} {Cχ : ℝ}
    (hχ : ∀ q ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ q (latticeBump n) x‖ ≤ Cχ)
    (j j' : Fin n → ℤ) {p : ℕ} (hp : p ≤ 4 * n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ p
      (fun y ↦ latticeBump n (y - latticePoint j) * latticeBump n (y - latticePoint j')) x‖ ≤
        2 ^ (4 * n) * (Cχ * Cχ) := by
  set N := 4 * n
  have hχ' : ∀ c : EuclideanSpace ℝ (Fin n), ∀ p ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ p (fun y ↦ latticeBump n (y - c)) x‖ ≤ Cχ := fun c p hp x ↦ by
    rw [iteratedFDeriv_comp_sub]; exact hχ p hp _
  have hφ : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p
      (fun y ↦ latticeBump n (y - latticePoint j) * latticeBump n (y - latticePoint j')) x‖ ≤
        2 ^ p * (Cχ * Cχ) := fun p hp x ↦ by
    have := (mul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear (opNorm_mul_le ℝ ℝ)
      (contDiff_latticeBump_sub j) (contDiff_latticeBump_sub j')
      (fun i hi ↦ hχ' (latticePoint j) i hi x) (fun i hi ↦ hχ' (latticePoint j') i hi x) hp
    simpa only [mul_apply', Function.comp_def, id] using this
  exact (hφ p hp x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (mul_self_nonneg Cχ))

/-- **Fourier decay of a cut-off product.** If `f` and `g` have derivatives of order at most
`N = 4n` bounded by `C`, then the Fourier transform of
`x ↦ χ(x - j) χ(x - j') • B (f x) (g x)` decays like `(1 + ‖w‖)^(-N)`, with a constant
depending only on `C`, on `n` and on a bound `Cχ` for the derivatives of `χ = latticeBump n`. -/
private theorem norm_fourier_cutoff_bilinear_le {n : ℕ} {F G U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U]
    [NormedSpace ℂ U] (B : F →L[ℝ] G →L[ℝ] U) (hB : ‖B‖ ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → F} {g : EuclideanSpace ℝ (Fin n) → G}
    (hf : ContDiff ℝ (4 * n) f) (hg : ContDiff ℝ (4 * n) g) {Cχ C : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hfC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C) (j j' : Fin n → ℤ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 (fun x ↦ (latticeBump n (x - latticePoint j) * latticeBump n (x - latticePoint j')) •
      B (f x) (g x)) w‖ ≤
      2 ^ (4 * n) * (4 ^ (4 * n) * (2 ^ (4 * n) * (Cχ * Cχ) * (C * C)) * cellVolume n) *
        ((1 + ‖w‖) ^ (4 * n))⁻¹ := by
  set N := 4 * n
  have hφ' : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p
      (fun y ↦ latticeBump n (y - latticePoint j) * latticeBump n (y - latticePoint j')) x‖ ≤
        2 ^ N * (Cχ * Cχ) := fun p hp x ↦
    norm_iteratedFDeriv_latticeBump_mul_le hχ j j' hp x
  have hcont : ContDiff ℝ N (fun y ↦ latticeBump n (y - latticePoint j) *
      latticeBump n (y - latticePoint j')) :=
    (contDiff_latticeBump_sub j).mul (contDiff_latticeBump_sub j')
  have hsupp : tsupport (fun x ↦ (latticeBump n (x - latticePoint j) *
      latticeBump n (x - latticePoint j')) • B (f x) (g x)) ⊆ closedBall (latticePoint j) √n :=
    closure_minimal (fun x hx ↦ mem_closedBall_of_latticeBump_sub_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_smul hx))) isClosed_closedBall
  -- The derivatives of `B (f x) (g x)`, and then of its product with the cut-off, are bounded.
  have hBfg : ∀ q ≤ N, ∀ y, ‖iteratedFDeriv ℝ q (fun y ↦ B (f y) (g y)) y‖ ≤ 2 ^ N * (C * C) :=
    fun q hq y ↦ (B.norm_iteratedFDeriv_le_two_pow_mul_of_bilinear hB hf hg
      (fun i hi ↦ hfC i hi y) (fun i hi ↦ hgC i hi y) hq).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hq) (mul_self_nonneg C))
  have hsmul : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p (fun y ↦ (latticeBump n (y - latticePoint j) *
      latticeBump n (y - latticePoint j')) • B (f y) (g y)) x‖ ≤
        4 ^ N * (2 ^ N * (Cχ * Cχ) * (C * C)) := fun p hp x ↦ by
    have h := (lsmul ℝ ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear opNorm_lsmul_le hcont
      ((B.contDiff.comp hf).clm_apply hg) (fun i hi ↦ hφ' i hi x) (fun i hi ↦ hBfg i hi x) hp
    simp only [lsmul_apply] at h
    have := mul_self_nonneg Cχ
    have := mul_self_nonneg C
    refine h.trans ?_
    calc 2 ^ p * (2 ^ N * (Cχ * Cχ) * (2 ^ N * (C * C)))
        ≤ 2 ^ N * (2 ^ N * (Cχ * Cχ) * (2 ^ N * (C * C))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hp) (by positivity)
      _ = 4 ^ N * (2 ^ N * (Cχ * Cχ) * (C * C)) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have h := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (hcont.smul ((B.contDiff.comp hf).clm_apply hg))
    measure_closedBall_lt_top.ne hsupp hsmul w
  rw [Measure.real, volume_closedBall_eq_cellVolume, ENNReal.coe_toReal] at h
  have hpos : 0 < (1 + ‖w‖) ^ N := by positivity
  rw [le_mul_inv_iff₀ hpos, mul_comm]
  exact h

/-- **Almost orthogonality of a cut-off product.** The Fourier transform of
`z ↦ χ(z - j) χ(z - j') • B (f z) (g z)` at a point `w` with `‖w‖ = ‖x - y‖`, scaled by
`χ(x - k) χ(y - k')`, is at most `pieceConst n Cχ C` times the squared weight of
`(j - j', k - k')`. It vanishes unless the cells of `j` and `j'` are neighbours. -/
private theorem norm_cutoff_smul_fourier_cutoff_bilinear_le {n : ℕ} {F G U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℂ U] (B : F →L[ℝ] G →L[ℝ] U) (hB : ‖B‖ ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → F} {g : EuclideanSpace ℝ (Fin n) → G}
    (hf : ContDiff ℝ (4 * n) f) (hg : ContDiff ℝ (4 * n) g) {Cχ C : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hfC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C)
    (hgC : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p g x‖ ≤ C) (j j' k k' : Fin n → ℤ)
    {x y w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = ‖x - y‖) :
    ‖((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
      𝓕 (fun z ↦ (latticeBump n (z - latticePoint j) * latticeBump n (z - latticePoint j')) •
        B (f z) (g z)) w‖ ≤
      pieceConst n Cχ C * (latticeWeight (j - j') * latticeWeight (k - k')) ^ 2 := by
  rw [norm_smul, Complex.norm_real]
  have hRHS := mul_nonneg (pieceConst_nonneg n Cχ C)
    (sq_nonneg (latticeWeight (j - j') * latticeWeight (k - k')))
  by_cases hc : latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') = 0
  · simpa [hc] using hRHS
  by_cases hj : ∀ i, |(j - j') i| ≤ 1
  · have hF := norm_fourier_cutoff_bilinear_le B hB hf hg hχ hfC hgC j j' w
    rw [hw] at hF
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_latticeBump_mul_le _ _)).trans ?_
    have := le_mul_latticeWeight_sq (by
      have := mul_self_nonneg Cχ; have := mul_self_nonneg C; positivity) hj
      (mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul hc))
      (mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul hc)) hF
    rwa [pieceConst]
  · obtain ⟨i, hi⟩ := not_forall.1 hj
    have hzero : (fun z ↦ (latticeBump n (z - latticePoint j) *
        latticeBump n (z - latticePoint j')) • B (f z) (g z)) = 0 := funext fun z ↦ by
      rw [latticeBump_mul_eq_zero_of_one_lt_abs (by simpa using not_le.1 hi) z, zero_smul,
        Pi.zero_apply]
    simpa [hzero, Real.fourier_eq, Circle.smul_def] using hRHS

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-! ### The phase-space pieces -/

/-- The kernel `𝐞⟪ζ, x⟫ χ(x - j) χ(ζ - k) a(x, 2πζ)` of the phase-space piece of `a` at
`ν = (j, k)`, for `χ = latticeBump n`. It is supported in the product of the cells of `j` in
position and of `k` in frequency, and integrating it against `𝓕 u` gives the part of `Op(a) u`
localized there. -/
private def pieceKernel (a : Symbol n V W 0) (ν : (Fin n → ℤ) × (Fin n → ℤ))
    (x ζ : CoordinateSpace n) : V →L[ℂ] W :=
  𝐞 ⟪ζ, x⟫ • ((latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) •
    a.coefficient (x, (2 * π) • ζ))

omit [CompleteSpace V] [CompleteSpace W] in
private theorem continuous_pieceKernel (a : Symbol n V W 0) (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Continuous (Function.uncurry (pieceKernel a ν)) :=
  ((Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst)).smul
    ((((contDiff_latticeBump (k := 0)).continuous.comp (continuous_fst.sub continuous_const)).mul
      ((contDiff_latticeBump (k := 0)).continuous.comp (continuous_snd.sub continuous_const))).smul
        (a.contDiff_coefficient.continuous.comp
          (continuous_fst.prodMk (continuous_snd.const_smul (2 * π))))))

omit [CompleteSpace V] [CompleteSpace W] in
private theorem pieceKernel_ne_zero {a : Symbol n V W 0} {ν : (Fin n → ℤ) × (Fin n → ℤ)}
    {x ζ : CoordinateSpace n} (h : pieceKernel a ν x ζ ≠ 0) :
    x ∈ closedBall (latticePoint ν.1) √n ∧ ζ ∈ closedBall (latticePoint ν.2) √n := by
  have h' := right_ne_zero_of_smul h
  have h'' := left_ne_zero_of_smul h'
  exact ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h''),
    mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h'')⟩

omit [CompleteSpace V] [CompleteSpace W] in
private theorem norm_pieceKernel_le {a : Symbol n V W 0} {C : ℝ}
    (hC : ∀ p, ‖a.coefficient p‖ ≤ C) (ν : (Fin n → ℤ) × (Fin n → ℤ))
    (x ζ : CoordinateSpace n) : ‖pieceKernel a ν x ζ‖ ≤ C := by
  rw [pieceKernel, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_latticeBump_mul_le _ _)).trans (hC _)

/-! ### The kernels of the products of two pieces -/

private theorem adjoint_pieceKernel_comp_pieceKernel (a : Symbol n V W 0)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x ζ' ζ : CoordinateSpace n) :
    adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ =
      ((latticeBump n (ζ' - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2) : ℝ) : ℂ) •
        (𝐞 (-⟪x, ζ' - ζ⟫) • ((latticeBump n (x - latticePoint ν.1) *
          latticeBump n (x - latticePoint μ.1)) •
            adjointCompL (a.coefficient (x, (2 * π) • ζ')) (a.coefficient (x, (2 * π) • ζ)))) := by
  simp only [pieceKernel, adjointCompL_apply, Circle.smul_def, ← Complex.coe_smul, map_smulₛₗ,
    smul_smul]
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  congr 1
  have hph : (𝐞 (-⟪x, ζ' - ζ⟫) : ℂ) = (starRingEnd ℂ) (𝐞 ⟪ζ', x⟫ : ℂ) * 𝐞 ⟪ζ, x⟫ := by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm x ζ', real_inner_comm x ζ,
      neg_sub, neg_add_eq_sub]
  rw [hph, map_mul, Complex.conj_ofReal]
  push_cast
  ring

private theorem pieceKernel_comp_adjoint_pieceKernel (a : Symbol n V W 0)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y ζ : CoordinateSpace n) :
    pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ) =
      ((latticeBump n (x - latticePoint ν.1) * latticeBump n (y - latticePoint μ.1) : ℝ) : ℂ) •
        (𝐞 (-⟪ζ, y - x⟫) • ((latticeBump n (ζ - latticePoint ν.2) *
          latticeBump n (ζ - latticePoint μ.2)) •
            compAdjointL (a.coefficient (y, (2 * π) • ζ)) (a.coefficient (x, (2 * π) • ζ)))) := by
  simp only [pieceKernel, compAdjointL_apply, Circle.smul_def, ← Complex.coe_smul, map_smulₛₗ,
    smul_smul]
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
  congr 1
  have hph : (𝐞 (-⟪ζ, y - x⟫) : ℂ) = (𝐞 ⟪ζ, x⟫ : ℂ) * (starRingEnd ℂ) (𝐞 ⟪ζ, y⟫ : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, inner_sub_right, neg_sub, sub_eq_add_neg]
  rw [hph, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The kernel `∫ x, (pieceKernel a ν x ζ')† pieceKernel a μ x ζ` of `G_ν† G_μ` is a Fourier
transform in the position. -/
private theorem integral_adjoint_pieceKernel_comp (a : Symbol n V W 0)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ' ζ : CoordinateSpace n) :
    ∫ x, adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ =
      ((latticeBump n (ζ' - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2) : ℝ) : ℂ) •
        𝓕 (fun x ↦ (latticeBump n (x - latticePoint ν.1) * latticeBump n (x - latticePoint μ.1)) •
          adjointCompL (a.coefficient (x, (2 * π) • ζ')) (a.coefficient (x, (2 * π) • ζ)))
          (ζ' - ζ) := by
  simp_rw [adjoint_pieceKernel_comp_pieceKernel]
  rw [integral_smul, Real.fourier_eq]

/-- The kernel `∫ ζ, pieceKernel a ν x ζ (pieceKernel a μ y ζ)†` of `G_ν G_μ†` is a Fourier
transform in the frequency. -/
private theorem integral_pieceKernel_comp_adjoint (a : Symbol n V W 0)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y : CoordinateSpace n) :
    ∫ ζ, pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ) =
      ((latticeBump n (x - latticePoint ν.1) * latticeBump n (y - latticePoint μ.1) : ℝ) : ℂ) •
        𝓕 (fun ζ ↦ (latticeBump n (ζ - latticePoint ν.2) * latticeBump n (ζ - latticePoint μ.2)) •
          compAdjointL (a.coefficient (y, (2 * π) • ζ)) (a.coefficient (x, (2 * π) • ζ)))
          (y - x) := by
  simp_rw [pieceKernel_comp_adjoint_pieceKernel]
  rw [integral_smul, Real.fourier_eq]

/-! ### Almost orthogonality of the pieces -/

/-- The kernel of `G_ν† G_μ` decays in the frequency displacement and vanishes unless the
position cells of `ν` and `μ` are neighbours. -/
private theorem norm_integral_adjoint_pieceKernel_comp_le (a : Symbol n V W 0) {Cχ C : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hC : ∀ p ≤ 4 * n, ∀ x ξ, ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (ζ' ζ : CoordinateSpace n) :
    ‖∫ x, adjoint (pieceKernel a ν x ζ') ∘L pieceKernel a μ x ζ‖ ≤
      pieceConst n Cχ C * pairWeight (ν - μ) ^ 2 := by
  have hf : ∀ ξ : CoordinateSpace n, ContDiff ℝ (4 * n) fun y ↦ a.coefficient (y, ξ) :=
    fun ξ ↦ contDiff_infty.1 (a.contDiff_coefficient_slice ξ) _
  rw [integral_adjoint_pieceKernel_comp, pairWeight, Prod.fst_sub, Prod.snd_sub]
  exact norm_cutoff_smul_fourier_cutoff_bilinear_le (adjointCompL (𝕜 := ℂ) (V := V) (W := W))
    (opNorm_le_bound₂ _ zero_le_one fun S T ↦ by
      rw [one_mul]; exact norm_adjointCompL_apply_le S T)
    (hf _) (hf _) hχ (fun p hp x ↦ hC p hp x _) (fun p hp x ↦ hC p hp x _) ν.1 μ.1 ν.2 μ.2 rfl

/-- The kernel of `G_ν G_μ†` decays in the position displacement and vanishes unless the
frequency cells of `ν` and `μ` are neighbours. -/
private theorem norm_integral_pieceKernel_comp_adjoint_le (a : Symbol n V W 0) {Cχ C : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hC : ∀ p ≤ 4 * n, ∀ x ξ, ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C)
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) (x y : CoordinateSpace n) :
    ‖∫ ζ, pieceKernel a ν x ζ ∘L adjoint (pieceKernel a μ y ζ)‖ ≤
      pieceConst n Cχ ((2 * π) ^ (4 * n) * C) * pairWeight (ν - μ) ^ 2 := by
  have hf : ∀ z : CoordinateSpace n, ContDiff ℝ (4 * n) fun η ↦ a.coefficient (z, η) :=
    fun z ↦ contDiff_infty.1 (a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)) _
  have h2π : 1 ≤ ‖2 * π‖ := by
    rw [Real.norm_of_nonneg two_pi_pos.le]; linarith [two_le_pi]
  -- Rescaling the frequency by `2π` multiplies the derivative bounds by at most `(2π) ^ 4n`.
  have hfC : ∀ z, ∀ p ≤ 4 * n, ∀ ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun ζ ↦ a.coefficient (z, (2 * π) • ζ)) ζ‖ ≤
        (2 * π) ^ (4 * n) * C := fun z p hp ζ ↦ by
    simpa only [Real.norm_of_nonneg two_pi_pos.le] using
      (hf z).norm_iteratedFDeriv_comp_const_smul_le (hC · · z) h2π hp ζ
  rw [integral_pieceKernel_comp_adjoint, pairWeight, Prod.fst_sub, Prod.snd_sub,
    mul_comm (latticeWeight _)]
  exact norm_cutoff_smul_fourier_cutoff_bilinear_le (compAdjointL (𝕜 := ℂ) (V := V) (W := W))
    (opNorm_le_bound₂ _ zero_le_one fun T S ↦ by
      rw [one_mul]; exact norm_compAdjointL_apply_le T S)
    ((hf y).comp (contDiff_const_smul _)) ((hf x).comp (contDiff_const_smul _)) hχ (hfC y)
    (hfC x) ν.2 μ.2 ν.1 μ.1 (norm_sub_rev y x)

/-! ### The pieces as operators on `L²` -/

/-- The phase-space piece `G_ν` of `a` at `ν`, as the integral operator on `L²` with kernel
`pieceKernel a ν`. Composed with the Fourier transform it is the quantization of the symbol
`χ(x - j) χ(ξ / 2π - k) a(x, ξ)`. -/
private def pieceOp (a : Symbol n V W 0) {C : ℝ≥0} (hC : ∀ p, ‖a.coefficient p‖ ≤ C)
    (ν : (Fin n → ℤ) × (Fin n → ℤ)) :
    Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n)) :=
  integralOperatorLp (pieceKernel a ν) 2 (continuous_pieceKernel a ν).aestronglyMeasurable
    (ae_lintegral_enorm_le_of_cell (fun _ _ h ↦ pieceKernel_ne_zero h)
      (norm_pieceKernel_le hC ν)).1
    (ae_lintegral_enorm_le_of_cell (fun _ _ h ↦ pieceKernel_ne_zero h)
      (norm_pieceKernel_le hC ν)).2

/-- **Schur's test on a pair of cells.** An operator on `L²` equal to the integral operator of a
kernel `K x y = χ(x - k) χ(y - k') • F x y` with `‖K‖ ≤ r` has norm at most
`r * cellVolume n`. -/
private theorem norm_le_of_eq_integralOperatorLp {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K F : CoordinateSpace n → CoordinateSpace n → Y →L[ℂ] Z} {k k' : Fin n → ℤ}
    {hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)}
    (hKF : ∀ x y, K x y =
      ((latticeBump n (x - latticePoint k) * latticeBump n (y - latticePoint k') : ℝ) : ℂ) •
        F x y)
    {r : ℝ} (hr : 0 ≤ r) (hKr : ∀ x y, ‖K x y‖ ≤ r)
    {T : Lp Y 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp Z 2 (volume : Measure (CoordinateSpace n))}
    (hT : ∀ {A B : ℝ≥0} (hA : ∀ᵐ x ∂volume, ∫⁻ y, ‖K x y‖ₑ ≤ A)
      (hB : ∀ᵐ y ∂volume, ∫⁻ x, ‖K x y‖ₑ ≤ B), T = integralOperatorLp K 2 hK hA hB) :
    ‖T‖ ≤ r * cellVolume n := by
  have hsupp : ∀ x y, K x y ≠ 0 →
      x ∈ closedBall (latticePoint k) √n ∧ y ∈ closedBall (latticePoint k') √n := by
    intro x y h
    rw [hKF] at h
    have h' := Complex.ofReal_ne_zero.1 (left_ne_zero_of_smul h)
    exact ⟨mem_closedBall_of_latticeBump_sub_ne_zero (left_ne_zero_of_mul h'),
      mem_closedBall_of_latticeBump_sub_ne_zero (right_ne_zero_of_mul h')⟩
  obtain ⟨hA, hB⟩ := ae_lintegral_enorm_le_of_cell hsupp fun x y ↦
    (hKr x y).trans (Real.le_coe_toNNReal _)
  rw [hT hA hB]
  refine norm_integralOperatorLp_le_max.trans ?_
  rw [max_self, NNReal.coe_mul, Real.coe_toNNReal _ hr]

private theorem norm_adjoint_pieceOp_comp_pieceOp_le (a : Symbol n V W 0) {C : ℝ≥0}
    (hC : ∀ p, ‖a.coefficient p‖ ≤ C) {Cχ C' : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hC' : ∀ p ≤ 4 * n, ∀ x ξ, ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖adjoint (pieceOp a hC ν) ∘L pieceOp a hC μ‖ ≤
      pieceConst n Cχ C' * pairWeight (ν - μ) ^ 2 * cellVolume n :=
  norm_le_of_eq_integralOperatorLp (integral_adjoint_pieceKernel_comp a ν μ)
    (mul_nonneg (pieceConst_nonneg n Cχ C') (sq_nonneg _))
    (norm_integral_adjoint_pieceKernel_comp_le a hχ hC' ν μ) fun hA hB ↦ by
      rw [pieceOp, pieceOp, adjoint_comp_integralOperatorLp (hA := hA) (hB := hB)]

private theorem norm_pieceOp_comp_adjoint_pieceOp_le (a : Symbol n V W 0) {C : ℝ≥0}
    (hC : ∀ p, ‖a.coefficient p‖ ≤ C) {Cχ C' : ℝ}
    (hχ : ∀ p ≤ 4 * n, ∀ x, ‖iteratedFDeriv ℝ p (latticeBump n) x‖ ≤ Cχ)
    (hC' : ∀ p ≤ 4 * n, ∀ x ξ, ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C')
    (ν μ : (Fin n → ℤ) × (Fin n → ℤ)) :
    ‖pieceOp a hC ν ∘L adjoint (pieceOp a hC μ)‖ ≤
      pieceConst n Cχ ((2 * π) ^ (4 * n) * C') * pairWeight (ν - μ) ^ 2 * cellVolume n :=
  norm_le_of_eq_integralOperatorLp (integral_pieceKernel_comp_adjoint a ν μ)
    (mul_nonneg (pieceConst_nonneg n Cχ _) (sq_nonneg _))
    (norm_integral_pieceKernel_comp_adjoint_le a hχ hC' ν μ) fun hA hB ↦ by
      rw [pieceOp, pieceOp, integralOperatorLp_comp_adjoint (hA := hA) (hB := hB)]

/-- A sum over a finite set of translates of the summable weight is at most its total sum. -/
private theorem sum_pairWeight_sub_le (ν : (Fin n → ℤ) × (Fin n → ℤ))
    (s : Finset ((Fin n → ℤ) × (Fin n → ℤ))) :
    ∑ μ ∈ s, pairWeight (ν - μ) ≤ ∑' d, pairWeight (n := n) d := by
  rw [← (Equiv.subLeft ν).tsum_eq]
  exact ((Equiv.subLeft ν).summable_iff.2 summable_pairWeight).sum_le_tsum s
    fun μ _ ↦ pairWeight_nonneg _

/-- Square roots of bounds by `pairWeight (ν - μ) ^ 2` sum to at most a multiple of the total
weight, as the Cotlar–Stein lemma requires. -/
private theorem sum_sqrt_le_mul_tsum_pairWeight {Cχ C : ℝ} {P : (Fin n → ℤ) × (Fin n → ℤ) → ℝ}
    {ν : (Fin n → ℤ) × (Fin n → ℤ)}
    (hP : ∀ μ, P μ ≤ pieceConst n Cχ C * pairWeight (ν - μ) ^ 2 * cellVolume n)
    (s : Finset ((Fin n → ℤ) × (Fin n → ℤ))) :
    ∑ μ ∈ s, √(P μ) ≤ √(pieceConst n Cχ C * cellVolume n) * ∑' d, pairWeight (n := n) d := by
  have hle (μ : (Fin n → ℤ) × (Fin n → ℤ)) :
      √(P μ) ≤ √(pieceConst n Cχ C * cellVolume n) * pairWeight (ν - μ) :=
    calc √(P μ) ≤ √(pieceConst n Cχ C * cellVolume n * pairWeight (ν - μ) ^ 2) :=
          Real.sqrt_le_sqrt ((hP μ).trans_eq (by ring))
      _ = √(pieceConst n Cχ C * cellVolume n) * pairWeight (ν - μ) := by
          rw [Real.sqrt_mul (mul_nonneg (pieceConst_nonneg _ _ _) (NNReal.coe_nonneg _)),
            Real.sqrt_sq (pairWeight_nonneg _)]
  calc ∑ μ ∈ s, √(P μ) ≤ ∑ μ ∈ s, √(pieceConst n Cχ C * cellVolume n) * pairWeight (ν - μ) :=
        sum_le_sum fun μ _ ↦ hle μ
    _ ≤ √(pieceConst n Cχ C * cellVolume n) * ∑' d, pairWeight d := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_pairWeight_sub_le ν s) (Real.sqrt_nonneg _)

/-- The constant of the almost-orthogonality estimates is quadratic in the bound on the symbol. -/
private theorem pieceConst_eq_mul_sq (n : ℕ) (Cχ C : ℝ) :
    pieceConst n Cχ C = pieceConst n Cχ 1 * C ^ 2 := by
  unfold pieceConst
  ring

/-- **Cotlar–Stein for the phase-space pieces.** The pieces of a symbol of order `0` whose
derivatives of order at most `4n` in the position and in the frequency are bounded by `C`,
uniformly in the position, are almost orthogonal, so their sum converges strongly to an operator
on `L²` of norm at most `K * C`, for a constant `K` independent of the symbol. -/
private theorem exists_hasSum_pieceOp :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {Ca : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ Ca ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ Ca) →
      ∃ (C : ℝ≥0) (hC : ∀ p, ‖a.coefficient p‖ ≤ C)
        (S : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
          Lp W 2 (volume : Measure (CoordinateSpace n))),
        ‖S‖ ≤ K * Ca ∧ ∀ f, HasSum (fun ν ↦ pieceOp a hC ν f) (S f) := by
  obtain ⟨Cχ, -, hχ⟩ := hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv
    (contDiff_latticeBump (n := n)) (4 * n)
  set K₀ := √(pieceConst n Cχ 1 * cellVolume n)
  refine ⟨K₀ * (2 * π) ^ (4 * n) * ∑' d, pairWeight (n := n) d,
    mul_nonneg (by positivity) (tsum_nonneg pairWeight_nonneg), fun a Ca hCa ↦ ?_⟩
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0 (Nat.zero_le _) 0 0).1
  have h0 : ∀ p, ‖a.coefficient p‖ ≤ (⟨Ca, hCa0⟩ : ℝ≥0) := fun p ↦ by
    simpa using (hCa 0 (Nat.zero_le _) p.1 p.2).1
  set C' := (2 * π) ^ (4 * n) * Ca
  have hC'0 : 0 ≤ C' := by positivity
  have hCaC' : Ca ≤ C' := le_mul_of_one_le_left hCa0 (one_le_pow₀ (by linarith [two_le_pi]))
  have hx : ∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C' :=
    fun p hp x ξ ↦ (hCa p hp x ξ).1.trans hCaC'
  have hξ : ∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ Ca :=
    fun p hp x ξ ↦ (hCa p hp x ξ).2
  set D := √(pieceConst n Cχ C' * cellVolume n)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hDK : D = K₀ * C' := by
    simp only [D, K₀]
    rw [pieceConst_eq_mul_sq, show pieceConst n Cχ 1 * C' ^ 2 * cellVolume n =
      pieceConst n Cχ 1 * cellVolume n * C' ^ 2 by ring,
      Real.sqrt_mul' _ (sq_nonneg C'), Real.sqrt_sq hC'0]
  have h₁ : ∀ ν (s : Finset ((Fin n → ℤ) × (Fin n → ℤ))),
      ∑ μ ∈ s, √‖adjoint (pieceOp a h0 ν) ∘L pieceOp a h0 μ‖ ≤ D * ∑' d, pairWeight d :=
    fun ν ↦ sum_sqrt_le_mul_tsum_pairWeight (norm_adjoint_pieceOp_comp_pieceOp_le a h0 hχ hx ν)
  have h₂ : ∀ ν (s : Finset ((Fin n → ℤ) × (Fin n → ℤ))),
      ∑ μ ∈ s, √‖pieceOp a h0 ν ∘L adjoint (pieceOp a h0 μ)‖ ≤ D * ∑' d, pairWeight d :=
    fun ν ↦ sum_sqrt_le_mul_tsum_pairWeight (norm_pieceOp_comp_adjoint_pieceOp_le a h0 hχ hξ ν)
  obtain ⟨S, hSn, hS⟩ := exists_hasSum_apply_of_almost_orthogonal (pieceOp a h0)
    (mul_nonneg hD (tsum_nonneg pairWeight_nonneg)) h₁ h₂
  refine ⟨⟨Ca, hCa0⟩, h0, S, hSn.trans_eq ?_, hS⟩
  rw [hDK]
  ring

/-! ### Summing the pieces -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- The products `χ(x - j) χ(ζ - k)` over `(j, k) ∈ ℤⁿ × ℤⁿ` sum to one. -/
private theorem hasSum_latticeBump_mul (x ζ : CoordinateSpace n) :
    HasSum (fun ν : (Fin n → ℤ) × (Fin n → ℤ) ↦
      latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) 1 := by
  simpa using (hasSum_latticeBump_sub x).mul (hasSum_latticeBump_sub ζ)
    ((hasSum_latticeBump_sub x).summable.mul_of_nonneg (hasSum_latticeBump_sub ζ).summable
      (fun _ ↦ latticeBump_nonneg _) fun _ ↦ latticeBump_nonneg _)

omit [CompleteSpace V] [CompleteSpace W] in
/-- At every position the pieces of the quantization integral sum to `Op(a) u (x)`. -/
private theorem hasSum_integral_pieceKernel (a : Symbol n V W 0) {C : ℝ}
    (hC : ∀ p, ‖a.coefficient p‖ ≤ C) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    HasSum (fun ν ↦ ∫ ζ, pieceKernel a ν x ζ (𝓕 u ζ))
      (quantizeSchwartzValue a.coefficient u x) := by
  set g : CoordinateSpace n → W := fun ζ ↦ 𝐞 ⟪ζ, x⟫ • a.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)
  have hg : Integrable g := integrable_quantizeSchwartzValue_integrand (m := 0)
    (a.continuous_coefficient_slice x).aestronglyMeasurable (fun ξ ↦ by simpa using hC (x, ξ))
    (𝓕 u)
  have hF : ∀ ν ζ, pieceKernel a ν x ζ (𝓕 u ζ) =
      (latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2)) • g ζ :=
    fun ν ζ ↦ by simp only [pieceKernel, g, Circle.smul_def, smul_apply, smul_comm (_ : ℝ)]
  rw [quantizeSchwartzValue_def]
  simp_rw [hF]
  refine hasSum_integral_of_dominated_convergence
    (fun ν ζ ↦ latticeBump n (x - latticePoint ν.1) * latticeBump n (ζ - latticePoint ν.2) *
      ‖g ζ‖) (fun ν ↦ ?_) (fun ν ↦ .of_forall fun ζ ↦ ?_)
    (.of_forall fun ζ ↦ ((hasSum_latticeBump_mul x ζ).mul_right _).summable) ?_
    (.of_forall fun ζ ↦ by simpa using (hasSum_latticeBump_mul x ζ).smul_const (g ζ))
  · exact (((contDiff_latticeBump (k := 0)).continuous.comp
      (continuous_const.sub continuous_const)).mul ((contDiff_latticeBump (k := 0)).continuous.comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable.smul hg.1
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (latticeBump_nonneg _) (latticeBump_nonneg _))]
  · simpa [((hasSum_latticeBump_mul x _).mul_right _).tsum_eq] using hg.norm

/-! ### The Calderón–Vaillancourt theorem -/

/-- **The Calderón–Vaillancourt theorem with a finite-seminorm bound**, on `L²`. There is a
constant `K` such that the quantization of every symbol `a` of order `0` whose derivatives of order
at most `4n` in the position and in the frequency are bounded by `C`, uniformly in the position,
extends to a bounded operator on `L²` of norm at most `K * C`. -/
private theorem exists_quantizeOrderZeroLp_norm_le :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
          Lp W 2 (volume : Measure (CoordinateSpace n)),
        ‖T‖ ≤ K * C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
          T (u.toLp 2) =ᵐ[volume] quantizeSchwartzValue a.coefficient u := by
  obtain ⟨K, hK0, hK⟩ := exists_hasSum_pieceOp (n := n) (V := V) (W := W)
  refine ⟨K, hK0, fun a C hC ↦ ?_⟩
  obtain ⟨C₀, hC₀, S, hSn, hS⟩ := hK a hC
  let F := (Lp.fourierTransformₗᵢ (CoordinateSpace n) V).toLinearIsometry.toContinuousLinearMap
  have hF : ‖F‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  refine ⟨S ∘L F, (opNorm_comp_le S F).trans ?_, fun u ↦ ?_⟩
  · calc ‖S‖ * ‖F‖ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left hF (norm_nonneg S)
      _ ≤ K * C := by rwa [mul_one]
  have hu : (Lp.fourierTransformₗᵢ (CoordinateSpace n) V) (u.toLp 2) = (𝓕 u).toLp 2 :=
    SchwartzMap.toLp_fourier_eq u
  have hFu : F (u.toLp 2) = (𝓕 u).toLp 2 := hu
  rw [ContinuousLinearMap.comp_apply, hFu]
  refine Lp.ae_eq_of_hasSum_of_ae_hasSum (hS _) ?_
  have h1 : ∀ᵐ x ∂volume, ∀ ν, (pieceOp a hC₀ ν ((𝓕 u).toLp 2) : CoordinateSpace n → W) x =
      ∫ ζ, pieceKernel a ν x ζ (𝓕 u ζ) := by
    refine ae_all_iff.2 fun ν ↦ ?_
    filter_upwards [coeFn_integralOperatorLp (K := pieceKernel a ν) (p := 2)
      (hK := (continuous_pieceKernel a ν).aestronglyMeasurable) ((𝓕 u).toLp 2)] with x hx
    rw [pieceOp, hx]
    exact integral_congr_ae (by
      filter_upwards [(𝓕 u).coeFn_toLp 2] with ζ hζ
      rw [hζ])
  filter_upwards [h1] with x hx
  simpa only [hx] using hasSum_integral_pieceKernel a hC₀ u x

/-- **The Calderón–Vaillancourt theorem.** The quantization of a symbol of order `0` whose
estimates hold uniformly in the position extends from Schwartz functions to a bounded operator on
`L²(ℝⁿ)`: there is a bounded operator `T` on `L²` with `T u = Op(a) u` almost everywhere for every
Schwartz function `u`. No support condition in the position is needed. -/
theorem exists_quantizeUniformOrderZeroLp (a : Symbol n V W 0) (ha : a.IsUniform) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2) =ᵐ[volume] quantizeSchwartzValue a.coefficient u := by
  obtain ⟨C, hC⟩ := ha.exists_norm_iteratedFDeriv_le le_rfl (4 * n)
  obtain ⟨K, -, hK⟩ := exists_quantizeOrderZeroLp_norm_le (n := n) (V := V) (W := W)
  obtain ⟨T, -, hT⟩ := hK a hC
  exact ⟨T, hT⟩

/-- **The Calderón–Vaillancourt estimate with finitely many seminorms.** There is a constant `K`
such that for every symbol `a` of order `0` between complex Hilbert spaces whose derivatives of
order at most `4n` in the position and in the frequency are bounded by `C`, uniformly in the
position, `‖Op(a) u‖_{L²} ≤ K C ‖u‖_{L²}` for every Schwartz function `u`.

The symbol need not satisfy the estimates of all orders uniformly in the position
(`TauCeti.Symbol.IsUniform`), and the decay of its frequency derivatives is not used. -/
theorem exists_forall_eLpNorm_quantizeSchwartzValue_le :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal (K * C) * eLpNorm u 2 volume := by
  obtain ⟨K, hK0, hK⟩ := exists_quantizeOrderZeroLp_norm_le (n := n) (V := V) (W := W)
  refine ⟨K, hK0, fun a C hC u ↦ ?_⟩
  obtain ⟨T, hTn, hT⟩ := hK a hC
  have hTu : eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume = ‖T (u.toLp 2)‖ₑ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae (hT u).symm
  have hu : ‖u.toLp 2‖ₑ = eLpNorm u 2 volume := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae (u.coeFn_toLp 2 volume)
  rw [hTu, ← hu]
  have hTe : ‖T‖ₑ ≤ ENNReal.ofReal (K * C) := by
    rw [← ofReal_norm T]
    exact ENNReal.ofReal_le_ofReal hTn
  exact (T.le_opENorm _).trans (mul_le_mul_left hTe _)

section FiniteDimensional

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W]

/-- **The Calderón–Vaillancourt theorem** on `H⁰ = L²`, for finite-dimensional coefficient
spaces. The quantization of a symbol of order `0` whose estimates hold uniformly in the position
extends from Schwartz functions to a bounded operator `H⁰(ℝⁿ; V) → H⁰(ℝⁿ; W)`.

The norms of `V` and `W` need not come from inner products: isomorphisms `e₁ : V ≃L[ℂ] ℂ^k` and
`e₂ : W ≃L[ℂ] ℂ^l` reduce the statement
(`TauCeti.Symbol.toDistr_postcomp_comp_comp_postcomp_toBesselPotentialSpaceCLM_apply`) to
`TauCeti.Symbol.exists_quantizeUniformOrderZeroLp` for the conjugated symbol `e₂ a e₁⁻¹`. -/
theorem exists_quantizeUniformOrderZero (a : Symbol n V W 0) (ha : a.IsUniform) :
    ∃ T : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W),
      ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
        (T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr φ =
          ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  -- Transport to the Hilbert spaces `ℂ^k` and `ℂ^l` along isomorphisms `e₁` and `e₂`.
  let e₁ : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e₂ : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  set V' := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  set W' := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  set b := a.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ)
  obtain ⟨T₀, hT₀⟩ := b.exists_quantizeUniformOrderZeroLp (ha.map _)
  -- On `H⁰ = L²` the operator is `T₀`.
  refine ⟨_, toDistr_postcomp_comp_comp_postcomp_toBesselPotentialSpaceCLM_apply a e₁ e₂
    (T := ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) W' 0 2).symm.toContinuousLinearEquiv :
      Lp W' 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] H^{0}(CoordinateSpace n, W')) ∘L
    T₀ ∘L ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V' 0 2).toContinuousLinearEquiv :
      H^{0}(CoordinateSpace n, V') →L[ℂ] Lp V' 2 (volume : Measure (CoordinateSpace n))))
    fun u φ ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
    BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (by filter_upwards [hT₀ u] with x hx; rw [hx])

omit [CompleteSpace V] [CompleteSpace W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- An `L²` estimate `c` for the quantization of the conjugated symbol `e₂ a e₁⁻¹` gives the
estimate `‖e₂⁻¹‖ c ‖e₁‖` for that of `a`, since `Op(a) u = e₂⁻¹ (Op(e₂ a e₁⁻¹) (e₁ u))`. -/
private theorem eLpNorm_quantizeSchwartzValue_le_of_arrowCongr {V' W' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (e₁ : V ≃L[ℂ] V') (e₂ : W ≃L[ℂ] W') (a : Symbol n V W 0) {c : ℝ} (hc : 0 ≤ c)
    (u : 𝓢(CoordinateSpace n, V))
    (h : eLpNorm (quantizeSchwartzValue
        (a.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ)).coefficient
        (u.postcompCLM (e₁ : V →L[ℂ] V'))) 2 volume ≤
      ENNReal.ofReal c * eLpNorm (u.postcompCLM (e₁ : V →L[ℂ] V')) 2 volume) :
    eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
      ENNReal.ofReal (‖(e₂.symm : W' →L[ℂ] W)‖ * c * ‖(e₁ : V →L[ℂ] V')‖) *
        eLpNorm u 2 volume := by
  have hq : (fun x ↦ e₂ (quantizeSchwartzValue a.coefficient u x)) =
      quantizeSchwartzValue
        (a.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ)).coefficient
        (u.postcompCLM (e₁ : V →L[ℂ] V')) :=
    funext fun x ↦ by rw [coefficient_map_arrowCongr, quantizeSchwartzValue_arrowCongr]
  have h₁ : eLpNorm (u.postcompCLM (e₁ : V →L[ℂ] V')) 2 volume ≤
      ENNReal.ofReal ‖(e₁ : V →L[ℂ] V')‖ * eLpNorm u 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (u.postcompCLM (e₁ : V →L[ℂ] V')).continuous.aestronglyMeasurable
      (.of_forall fun x ↦ by simpa using (e₁ : V →L[ℂ] V').le_opNorm (u x)) 2
  calc eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume
      ≤ ENNReal.ofReal ‖(e₂.symm : W' →L[ℂ] W)‖ *
          eLpNorm (fun x ↦ e₂ (quantizeSchwartzValue a.coefficient u x)) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (contDiff_quantizeSchwartzValue a u).continuous.aestronglyMeasurable
          (.of_forall fun x ↦ by
            simpa using (e₂.symm : W' →L[ℂ] W).le_opNorm
              (e₂ (quantizeSchwartzValue a.coefficient u x))) 2
    _ ≤ ENNReal.ofReal ‖(e₂.symm : W' →L[ℂ] W)‖ *
          (ENNReal.ofReal c * (ENNReal.ofReal ‖(e₁ : V →L[ℂ] V')‖ * eLpNorm u 2 volume)) := by
        rw [hq]
        gcongr
        exact h.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hc),
          ENNReal.ofReal_mul (norm_nonneg _)]
        ring

omit [CompleteSpace V] [CompleteSpace W] in
/-- **The Calderón–Vaillancourt estimate with finitely many seminorms**, for finite-dimensional
coefficient spaces. There is a constant `K` such that for every symbol `a` of order `0` whose
derivatives of order at most `4n` in the position and in the frequency are bounded by `C`,
uniformly in the position, `‖Op(a) u‖_{L²} ≤ K C ‖u‖_{L²}` for every Schwartz function `u`.

The norms of `V` and `W` need not come from inner products: for isomorphisms `e₁ : V ≃L[ℂ] ℂ^k`
and `e₂ : W ≃L[ℂ] ℂ^l`, `Op(a) u = e₂⁻¹ (Op(e₂ a e₁⁻¹) (e₁ u))`
(`TauCeti.quantizeSchwartzValue_arrowCongr`), and the conjugated symbol satisfies the same bounds
up to the factor `‖T ↦ e₂ T e₁⁻¹‖`, which reduces the statement to
`TauCeti.Symbol.exists_forall_eLpNorm_quantizeSchwartzValue_le`. -/
theorem exists_forall_eLpNorm_quantizeSchwartzValue_le_of_finiteDimensional :
    ∃ K, 0 ≤ K ∧ ∀ (a : Symbol n V W 0) {C : ℝ}, (∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C) →
      ∀ u : 𝓢(CoordinateSpace n, V), eLpNorm (quantizeSchwartzValue a.coefficient u) 2 volume ≤
        ENNReal.ofReal (K * C) * eLpNorm u 2 volume := by
  -- Transport to the Hilbert spaces `ℂ^k` and `ℂ^l` along isomorphisms `e₁` and `e₂`.
  set V' := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  set W' := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  let e₁ : V ≃L[ℂ] V' := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e₂ : W ≃L[ℂ] W' := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  set L := (e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ
  obtain ⟨K, hK0, hK⟩ := exists_forall_eLpNorm_quantizeSchwartzValue_le (n := n) (V := V') (W := W')
  refine ⟨‖(e₂.symm : W' →L[ℂ] W)‖ * (K * ‖L‖) * ‖(e₁ : V →L[ℂ] V')‖,
    mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg L))) (norm_nonneg _),
    fun a C hC u ↦ ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _) 0 0).1
  -- The conjugated symbol `e₂ a e₁⁻¹` has derivatives bounded by `‖L‖ C`.
  have hb : ∀ p ≤ 4 * n, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ (a.map L).coefficient (y, ξ)) x‖ ≤ ‖L‖ * C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ (a.map L).coefficient (x, η)) ξ‖ ≤ ‖L‖ * C := by
    intro p hp x ξ
    simp only [coefficient_map]
    exact ⟨(L.norm_iteratedFDeriv_comp_left (f := fun y ↦ a.coefficient (y, ξ))
        (a.contDiff_coefficient_slice ξ).contDiffAt (mod_cast le_top)).trans
          (mul_le_mul_of_nonneg_left (hC p hp x ξ).1 (norm_nonneg L)),
      (L.norm_iteratedFDeriv_comp_left (f := fun η ↦ a.coefficient (x, η))
        (a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
          (mod_cast le_top)).trans
          (mul_le_mul_of_nonneg_left (hC p hp x ξ).2 (norm_nonneg L))⟩
  refine (eLpNorm_quantizeSchwartzValue_le_of_arrowCongr e₁ e₂ a
    (mul_nonneg hK0 (mul_nonneg (norm_nonneg L) hC0)) u (hK (a.map L) hb _)).trans_eq ?_
  congr 2
  ring

end FiniteDimensional

end Symbol

end TauCeti
