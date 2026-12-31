/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
public import TauCeti.LinearAlgebra.Complex.IntVec
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The Riemann theta function with characteristics

For a finite index type `ι` (of cardinality the genus `g`), real characteristics
`a, b : ι → ℝ`, `z : ι → ℂ` and `Ω : Matrix ι ι ℂ`, the **theta function with characteristic**
`(a, b)` is

  `θ[a, b](z|Ω) = ∑_{n∈ℤ^g} exp(πi (n + a)·Ω(n + a) + 2πi (n + a)·(z + b))`

(`TauCeti.riemannThetaChar`), and the **Riemann theta function** is `θ(z|Ω) = θ[0, 0](z|Ω)`
(`TauCeti.riemannTheta`). Both are totalized sums (`tsum`).

The series converges absolutely if and only if the quadratic form `x ↦ x·(Im Ω)x` is positive on
nonzero real vectors (`TauCeti.summable_riemannThetaCharTerm_iff`); neither `Ω` nor `Im Ω` need be
symmetric. For all other `Ω` the functions have the value `0`. The condition holds in particular on
the Siegel upper half space `TauCeti.SiegelUpperHalfSpace g`, whose members have positive definite
imaginary part by `TauCeti.SiegelUpperHalfSpace.posDef_im`; `Matrix.PosDef.dotProduct_mulVec_pos`
converts. The proof of convergence uses the uniform positivity
`Matrix.exists_pos_mul_sum_sq_le_dotProduct_mulVec`. When the condition holds, the series converges
uniformly on every slab `|Im zᵢ| ≤ S`
(`TauCeti.hasSumUniformlyOn_riemannThetaChar`); its holomorphy, in `z` and in `(z, Ω)` jointly, is
proved in `TauCeti.Analysis.SpecialFunctions.RiemannTheta.Analytic`.

The theta functions are quasi-periodic under translation by `m + Ωm′`, for `m, m′ ∈ ℤ^g`, whenever
`Ωᵀm′ = Ωm′` (`TauCeti.riemannThetaChar_add_lattice`, `TauCeti.riemannTheta_add_lattice`). This
covers the integer translations, `m′ = 0`, for every `Ω`, and for symmetric `Ω` all translations by
the subgroup `ℤ^g + Ωℤ^g`. For `Ω` in the Siegel upper half space, which is symmetric by
`TauCeti.SiegelUpperHalfSpace.transpose_eq`, this subgroup is a lattice. Under translation by
`q + Ωp` with real `p`, `q` the characteristic `(a, b)` becomes `(a + p, b + q)`, up to an
exponential factor (`TauCeti.riemannThetaChar_add_ofReal_add_mulVec_ofReal`).

In genus one (an index type with exactly one element, such as `Unit` or `Fin 1`) the Riemann
theta function is `jacobiTheta₂ z τ = θ₃(πz|τ)`, and the four half-integer characteristics give
`θ₃`, `θ₄`, `θ₂` and `−θ₁` at `πz`.

## Main definitions

* `TauCeti.riemannThetaCharTerm a b z Ω n`: the `n`-th term of the theta series.
* `TauCeti.riemannThetaChar a b z Ω`: the theta function `θ[a, b](z|Ω)`.
* `TauCeti.riemannTheta z Ω`: the Riemann theta function `θ(z|Ω)`.

## Main results

* `TauCeti.norm_riemannThetaCharTerm`: the modulus of a term,
  `exp(−π x·(Im Ω)x − 2π x·Im z)` with `x = n + a`.
* `TauCeti.dotProduct_smul_map_im_mulVec_pos`: positivity of the quadratic form of `Im Ω` passes to
  `cΩ` for real `c > 0`.
* `TauCeti.summable_norm_riemannThetaCharTerm`, `TauCeti.hasSum_riemannThetaChar`: absolute
  convergence when the quadratic form of `Im Ω` is positive.
* `TauCeti.summable_riemannThetaCharTerm_iff`: the series converges only for these `Ω`.
* `TauCeti.hasSumUniformlyOn_riemannThetaChar`: uniform convergence on the slabs `|Im zᵢ| ≤ S`.
* `TauCeti.exists_summable_bound_riemannThetaCharTerm`: a summable majorant of the terms, uniform in
  `b`, `z` and `Ω`.
* `TauCeti.riemannThetaChar_add_lattice`, `TauCeti.riemannTheta_add_lattice`: quasi-periodicity.
* `TauCeti.riemannThetaChar_add_ofReal_add_mulVec_ofReal`: real translations change the
  characteristic.
* `TauCeti.riemannThetaChar_unique_eq`, `TauCeti.riemannTheta_unique_eq`,
  `TauCeti.riemannThetaChar_unique_zero_half_eq`, `TauCeti.riemannThetaChar_unique_half_zero_eq`,
  `TauCeti.riemannThetaChar_unique_half_half_eq`: genus one.

The convergence argument is adapted from `DLMF/RiemannTheta/Basic/Convergence.lean` of
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §1, pp. 118–123.
* J.-I. Igusa, *Theta Functions*, Springer, 1972, Ch. I §10, pp. 49–50.
* NIST *Digital Library of Mathematical Functions*, 21.2.1 and 21.3.3,
  <https://dlmf.nist.gov/21.2>.
-/

public section

open Complex Matrix Filter Set
open scoped Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The term `exp(πi (n + a)·Ω(n + a) + 2πi (n + a)·(z + b))` of the theta series with real
characteristic `(a, b)`. -/
noncomputable def riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ)
    (n : ι → ℤ) : ℂ :=
  cexp (π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (Ω *ᵥ fun i ↦ (n i : ℂ) + a i)) +
    2 * π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (fun i ↦ z i + b i)))

/-- The defining formula of the terms of the theta series. -/
theorem riemannThetaCharTerm_def (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    riemannThetaCharTerm a b z Ω n =
      cexp (π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (Ω *ᵥ fun i ↦ (n i : ℂ) + a i)) +
        2 * π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (fun i ↦ z i + b i))) := (rfl)

/-- The theta function with characteristic `(a, b)`,
`θ[a, b](z|Ω) = ∑_{n∈ℤ^g} exp(πi (n + a)·Ω(n + a) + 2πi (n + a)·(z + b))`. -/
noncomputable def riemannThetaChar (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ :=
  ∑' n : ι → ℤ, riemannThetaCharTerm a b z Ω n

/-- The theta function with characteristic is the sum of its terms over `ℤ^g`. -/
theorem riemannThetaChar_def (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar a b z Ω = ∑' n : ι → ℤ, riemannThetaCharTerm a b z Ω n := (rfl)

/-- The Riemann theta function `θ(z|Ω) = θ[0, 0](z|Ω)`. -/
noncomputable def riemannTheta (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ := riemannThetaChar 0 0 z Ω

/-- The Riemann theta function is the theta function with characteristic `(0, 0)`. -/
theorem riemannTheta_def (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta z Ω = riemannThetaChar 0 0 z Ω := (rfl)

/-! ### The modulus of a term -/

/-- The modulus of a term of the theta series: with `x = n + a`,
`‖exp(πi x·Ωx + 2πi x·(z + b))‖ = exp(−π x·(Im Ω)x − 2π x·Im z)`. -/
theorem norm_riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    ‖riemannThetaCharTerm a b z Ω n‖ =
      Real.exp (-π * ((fun i ↦ (n i : ℝ) + a i) ⬝ᵥ
        (Ω.map Complex.im *ᵥ fun i ↦ (n i : ℝ) + a i)) -
          2 * π * ((fun i ↦ (n i : ℝ) + a i) ⬝ᵥ fun i ↦ (z i).im)) := by
  have hx : (fun i ↦ (n i : ℂ) + a i) = fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ) := by
    funext i
    simp only [Complex.ofReal_add, Complex.ofReal_intCast]
  have hq : ((fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ)) ⬝ᵥ
      (Ω *ᵥ fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ))).im =
        (fun i ↦ (n i : ℝ) + a i) ⬝ᵥ (Ω.map Complex.im *ᵥ fun i ↦ (n i : ℝ) + a i) := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have hd : ((fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ)) ⬝ᵥ fun i ↦ z i + b i).im =
      (fun i ↦ (n i : ℝ) + a i) ⬝ᵥ fun i ↦ (z i).im := by
    simp [dotProduct, Complex.im_sum]
  rw [riemannThetaCharTerm_def, Complex.norm_exp, hx, ← hq, ← hd]
  congr 1
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

/-! ### Convergence -/

/-- If the quadratic form of `Im Ω` is positive at `w`, so is that of `Im (cΩ)` for real `c > 0`.
Thus the positivity hypothesis of the convergence theorems passes from `Ω` to `cΩ`. -/
theorem dotProduct_smul_map_im_mulVec_pos {Ω : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) {w : ι → ℝ}
    (hw : 0 < w ⬝ᵥ (Ω.map Complex.im *ᵥ w)) :
    0 < w ⬝ᵥ (((c : ℂ) • Ω).map Complex.im *ᵥ w) := by
  have hmap : ((c : ℂ) • Ω).map Complex.im = c • Ω.map Complex.im := by
    ext i j
    simp
  rw [hmap, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc hw

/-- The Gaussian product majorant `∏ᵢ exp(−π(c (nᵢ + aᵢ)² − 2S|nᵢ + aᵢ|))`. -/
private noncomputable def majorant (c S : ℝ) (a : ι → ℝ) (n : ι → ℤ) : ℝ :=
  ∏ i, Real.exp (-π * (c * ((n i : ℝ) + a i) ^ 2 - 2 * S * |(n i : ℝ) + a i|))

private theorem norm_riemannThetaCharTerm_le_majorant {a b : ι → ℝ} {z : ι → ℂ}
    {Ω : Matrix ι ι ℂ} {c S : ℝ}
    (hY : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Ω.map Complex.im *ᵥ x))
    (hS : ∀ i, |(z i).im| ≤ S) (n : ι → ℤ) :
    ‖riemannThetaCharTerm a b z Ω n‖ ≤ majorant c S a n := by
  rw [norm_riemannThetaCharTerm, majorant, ← Real.exp_sum, Real.exp_le_exp]
  set x : ι → ℝ := fun i ↦ (n i : ℝ) + a i
  have h1 := hY x
  have h2 : -(x ⬝ᵥ fun i ↦ (z i).im) ≤ S * ∑ i, |x i| := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -(x i * (z i).im) ≤ |x i| * |(z i).im| := by
          rw [← abs_mul]
          exact neg_le_abs _
      _ ≤ |x i| * S := mul_le_mul_of_nonneg_left (hS i) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h3 : ∑ i, -π * (c * x i ^ 2 - 2 * S * |x i|) =
      -π * (c * ∑ i, x i ^ 2) + 2 * π * (S * ∑ i, |x i|) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

private theorem summable_majorant {c : ℝ} (hc : 0 < c) (S : ℝ) (a : ι → ℝ) :
    Summable (majorant c S a) :=
  (summable_norm_prod_of_summable_norm (R := ℝ) (β := ℤ) (f := fun i k ↦
    Real.exp (-π * (c * ((k : ℝ) + a i) ^ 2 - 2 * S * |(k : ℝ) + a i|)))
    fun i ↦ (Real.summable_exp_neg_mul_sq_sub_mul_abs hc S (a i)).abs).of_norm

/-- For fixed `a`, one summable majorant bounds the theta terms uniformly in `b`, `z` and `Ω`
when `|Im zᵢ| ≤ S` and the quadratic form of `Im Ω` dominates `c` times the squared Euclidean
norm for a fixed `c > 0`. -/
theorem exists_summable_bound_riemannThetaCharTerm (a : ι → ℝ) {c : ℝ} (hc : 0 < c) (S : ℝ) :
    ∃ M : (ι → ℤ) → ℝ, Summable M ∧ ∀ (b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ),
      (∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) →
      (∀ i, |(z i).im| ≤ S) → ∀ n, ‖riemannThetaCharTerm a b z Ω n‖ ≤ M n :=
  ⟨majorant c S a, summable_majorant hc S a,
    fun _ _ _ hY hS ↦ norm_riemannThetaCharTerm_le_majorant hY hS⟩

/-- **Absolute convergence** of the theta series with characteristic when the quadratic form of
`Im Ω` is positive, in particular on the Siegel upper half space (Mumford, Ch. II, Prop. 1.1). -/
theorem summable_norm_riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Summable (fun n ↦ ‖riemannThetaCharTerm a b z Ω n‖) := by
  obtain ⟨c, hc, hY⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hΩ
  exact (summable_majorant hc ‖z‖ a).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_riemannThetaCharTerm_le_majorant hY fun i ↦
      (abs_im_le_norm (z i)).trans (norm_le_pi_norm z i))

/-- The theta series sums to `θ[a, b](z|Ω)` when the quadratic form of `Im Ω` is positive. -/
theorem hasSum_riemannThetaChar (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    HasSum (riemannThetaCharTerm a b z Ω) (riemannThetaChar a b z Ω) :=
  (summable_norm_riemannThetaCharTerm a b z hΩ).of_norm.hasSum

/-- **Uniform convergence on slabs**: when the quadratic form of `Im Ω` is positive, the theta
series converges to `θ[a, b](·|Ω)` uniformly on the slab `{z | ∀ i, |Im zᵢ| ≤ S}`, for every
real `S`. -/
theorem hasSumUniformlyOn_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (S : ℝ) :
    HasSumUniformlyOn (fun n z ↦ riemannThetaCharTerm a b z Ω n)
      (fun z ↦ riemannThetaChar a b z Ω) {z | ∀ i, |(z i).im| ≤ S} := by
  obtain ⟨c, hc, hY⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hΩ
  simp only [riemannThetaChar_def]
  exact .of_norm_le_summable (summable_majorant hc S a)
    fun n z hz ↦ norm_riemannThetaCharTerm_le_majorant hY hz n

/-- The quadratic form of `Y` along a line. -/
private theorem dotProduct_mulVec_smul_add (Y : Matrix ι ι ℝ) (x s : ι → ℝ) (t : ℝ) :
    (t • x + s) ⬝ᵥ (Y *ᵥ (t • x + s)) =
      t ^ 2 * (x ⬝ᵥ (Y *ᵥ x)) + t * (x ⬝ᵥ (Y *ᵥ s) + s ⬝ᵥ (Y *ᵥ x)) + s ⬝ᵥ (Y *ᵥ s) := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- If the quadratic form of `Y` is not positive on nonzero vectors, then along the integer vectors
`⌊k x⌋`, `k → ∞`, for some real `x ≠ 0`, the polynomial `w·Yw + 2 w·y` at `w = ⌊k x⌋ + a` is bounded
above. -/
private theorem exists_eventually_dotProduct_mulVec_add_le {Y : Matrix ι ι ℝ}
    (hY : ¬∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)) (a y : ι → ℝ) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      (fun i ↦ (⌊k * x i⌋ : ℝ) + a i) ⬝ᵥ (Y *ᵥ fun i ↦ (⌊k * x i⌋ : ℝ) + a i) +
        2 * ((fun i ↦ (⌊k * x i⌋ : ℝ) + a i) ⬝ᵥ y) ≤ C := by
  -- `⌊k x⌋ + a = k x + r` with `r` in a fixed compact box `B`
  let B : Set (ι → ℝ) := Set.univ.pi fun i ↦ Icc (a i - 1) (a i)
  have hB : IsCompact B := isCompact_univ_pi fun i ↦ isCompact_Icc
  let r (x : ι → ℝ) (k : ℕ) : ι → ℝ := fun i ↦ a i - Int.fract (k * x i)
  have hr (x : ι → ℝ) (k : ℕ) : r x k ∈ B := fun i _ ↦
    ⟨by linarith [(Int.fract_lt_one (k * x i)).le], by linarith [Int.fract_nonneg (k * x i)]⟩
  have hw (x : ι → ℝ) (k : ℕ) : (fun i ↦ (⌊k * x i⌋ : ℝ) + a i) = (k : ℝ) • x + r x k := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
    linarith [Int.floor_add_fract (k * x i)]
  obtain ⟨C₀, hC₀⟩ := (hB.image (f := fun s ↦ s ⬝ᵥ (Y *ᵥ s) + 2 * (s ⬝ᵥ y)) (by fun_prop)).bddAbove
  have h₀ (x k) : r x k ⬝ᵥ (Y *ᵥ r x k) + 2 * (r x k ⬝ᵥ y) ≤ C₀ :=
    hC₀ (mem_image_of_mem _ (hr x k))
  by_cases hneg : ∃ x : ι → ℝ, x ⬝ᵥ (Y *ᵥ x) < 0
  · -- the quadratic term dominates
    obtain ⟨x, hx⟩ := hneg
    obtain ⟨C₁, hC₁⟩ := (hB.image
      (f := fun s ↦ x ⬝ᵥ (Y *ᵥ s) + s ⬝ᵥ (Y *ᵥ x) + 2 * (x ⬝ᵥ y)) (by fun_prop)).bddAbove
    refine ⟨x, fun h ↦ by simp [h] at hx, C₀, ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C₁ / -(x ⬝ᵥ (Y *ᵥ x)))]
      with k hk
    rw [div_le_iff₀ (neg_pos.mpr hx)] at hk
    have h₁ := hC₁ (mem_image_of_mem _ (hr x k))
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr (h₁.trans hk))
    rw [hw, dotProduct_mulVec_smul_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
    nlinarith [h₀ x k]
  · -- the form is semidefinite, so a null vector `x` is orthogonal to all vectors
    push Not at hneg hY
    obtain ⟨x, hx, hx0⟩ : ∃ x : ι → ℝ, x ≠ 0 ∧ x ⬝ᵥ (Y *ᵥ x) = 0 :=
      hY.imp fun x h ↦ ⟨h.1, h.2.antisymm (hneg x)⟩
    have horth (s : ι → ℝ) : x ⬝ᵥ (Y *ᵥ s) + s ⬝ᵥ (Y *ᵥ x) = 0 := by
      by_contra h
      have := hneg ((-(s ⬝ᵥ (Y *ᵥ s) + 1) / (x ⬝ᵥ (Y *ᵥ s) + s ⬝ᵥ (Y *ᵥ x))) • x + s)
      rw [dotProduct_mulVec_smul_add, hx0, div_mul_cancel₀ _ h] at this
      linarith
    wlog hxy : x ⬝ᵥ y ≤ 0 generalizing x
    · refine this (-x) (neg_ne_zero.mpr hx) (by simpa [mulVec_neg] using hx0) (fun s ↦ ?_) ?_
      · rw [mulVec_neg, neg_dotProduct, dotProduct_neg, ← neg_add, horth, neg_zero]
      · rw [neg_dotProduct]
        linarith
    refine ⟨x, hx, C₀, .of_forall fun k ↦ ?_⟩
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (neg_nonneg.mpr hxy)
    rw [hw, dotProduct_mulVec_smul_add, add_dotProduct, smul_dotProduct, smul_eq_mul, hx0, horth]
    linarith [h₀ x k]

/-- **Domain of convergence.** The theta series with real characteristic converges absolutely at
`(z, Ω)` exactly when the quadratic form of `Im Ω` is positive on nonzero real vectors. -/
theorem summable_riemannThetaCharTerm_iff {a b : ι → ℝ} {z : ι → ℂ} {Ω : Matrix ι ι ℂ} :
    Summable (riemannThetaCharTerm a b z Ω) ↔
      ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (summable_norm_riemannThetaCharTerm a b z h).of_norm⟩
  by_contra hY
  obtain ⟨x, hx, C, hC⟩ := exists_eventually_dotProduct_mulVec_add_le hY a fun i ↦ (z i).im
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hn : Tendsto (fun (k : ℕ) j ↦ ⌊k * x j⌋) atTop cofinite := by
    refine le_cofinite_iff_eventually_ne.mpr fun n ↦ eventually_map.mpr ?_
    rcases lt_or_gt_of_ne hi with hi | hi
    · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hi).eventually_lt_atBot
        (n i : ℝ)] with k hk h
      exact ((Int.floor_le _).trans_lt hk).ne (congrArg Int.cast (congrFun h i))
    · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hi).eventually_gt_atTop
        (n i + 1 : ℝ)] with k hk h
      have := Int.lt_floor_add_one (k * x i)
      rw [show ⌊k * x i⌋ = n i from congrFun h i] at this
      exact this.not_gt hk
  have h0 := (h.tendsto_cofinite_zero.comp hn).norm
  rw [norm_zero] at h0
  obtain ⟨k, hk1, hk2⟩ := ((h0.eventually_lt_const (Real.exp_pos (-π * C))).and hC).exists
  rw [Function.comp_apply, norm_riemannThetaCharTerm, Real.exp_lt_exp] at hk1
  nlinarith [Real.pi_pos]

/-! ### Quasi-periodicity -/

/-- **Quasi-periodicity** of the theta function with characteristic: for `m, m′ ∈ ℤ^g` with
`Ωᵀm′ = Ωm′` (for instance `m′ = 0`, or any `m′` when `Ω` is symmetric),
`θ[a, b](z + m + Ωm′|Ω) = e^{2πi a·m} e^{−πi m′·Ωm′ − 2πi m′·(z + b)} θ[a, b](z|Ω)`
(Mumford, Ch. II §1, p. 123). -/
theorem riemannThetaChar_add_lattice (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (m m' : ι → ℤ) (hshift : Ωᵀ *ᵥ intVec m' = Ω *ᵥ intVec m') :
    riemannThetaChar a b (z + intVec m + Ω *ᵥ intVec m') Ω =
      cexp (2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ intVec m) -
        π * I * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m')) -
          2 * π * I * (intVec m' ⬝ᵥ (z + fun i ↦ (b i : ℂ)))) * riemannThetaChar a b z Ω := by
  rw [riemannThetaChar_def, riemannThetaChar_def, ← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight m').tsum_eq]
  refine tsum_congr fun n ↦ ?_
  set A : ι → ℂ := fun i ↦ (a i : ℂ)
  set B : ι → ℂ := fun i ↦ (b i : ℂ)
  have hX (k : ι → ℤ) : (fun i ↦ (k i : ℂ) + a i) = intVec k + A := by
    funext i
    simp [A]
  have hZ (w : ι → ℂ) : (fun i ↦ w i + b i) = w + B := by
    funext i
    simp [B]
  have hcomm (v : ι → ℂ) : intVec m' ⬝ᵥ (Ω *ᵥ v) = v ⬝ᵥ (Ω *ᵥ intVec m') := by
    rw [← hshift, dotProduct_transpose_mulVec]
  simp only [Equiv.coe_addRight, riemannThetaCharTerm_def, hX, hZ, intVec_add, ← exp_add]
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨n ⬝ᵥ m, ?_⟩
  simp only [dotProduct_add, add_dotProduct, mulVec_add, intVec_dotProduct_intVec]
  rw [hcomm (intVec n), hcomm A]
  ring

/-- **Quasi-periodicity** of the Riemann theta function: for `m, m′ ∈ ℤ^g` with `Ωᵀm′ = Ωm′`
(for instance `m′ = 0`, or any `m′` when `Ω` is symmetric),
`θ(z + m + Ωm′|Ω) = exp(−πi m′·Ωm′ − 2πi m′·z) θ(z|Ω)` (Mumford, Ch. II §1, p. 120;
DLMF 21.3.3). -/
theorem riemannTheta_add_lattice (z : ι → ℂ) {Ω : Matrix ι ι ℂ} (m m' : ι → ℤ)
    (hshift : Ωᵀ *ᵥ intVec m' = Ω *ᵥ intVec m') :
    riemannTheta (z + intVec m + Ω *ᵥ intVec m') Ω =
      cexp (-(π * I * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m'))) - 2 * π * I * (intVec m' ⬝ᵥ z)) *
        riemannTheta z Ω := by
  rw [riemannTheta_def, riemannThetaChar_add_lattice 0 0 z m m' hshift, riemannTheta_def]
  congr 2
  simp only [Pi.zero_apply, ofReal_zero, ← Pi.zero_def, zero_dotProduct, add_zero]
  ring

/-- **Real translations change the characteristic.** For real vectors `p`, `q` with `Ωᵀp = Ωp` (for
instance `p = 0`, or any `p` when `Ω` is symmetric),
`θ[a, b](z + q + Ωp|Ω) = e^{−πi p·Ωp − 2πi p·(z + b + q)} θ[a + p, b + q](z|Ω)`. -/
theorem riemannThetaChar_add_ofReal_add_mulVec_ofReal (a b p q : ι → ℝ) (z : ι → ℂ)
    {Ω : Matrix ι ι ℂ} (hp : (Ωᵀ *ᵥ fun i ↦ (p i : ℂ)) = Ω *ᵥ fun i ↦ (p i : ℂ)) :
    riemannThetaChar a b (z + (fun i ↦ (q i : ℂ)) + Ω *ᵥ fun i ↦ (p i : ℂ)) Ω =
      cexp (-(π * I * ((fun i ↦ (p i : ℂ)) ⬝ᵥ (Ω *ᵥ fun i ↦ (p i : ℂ)))) -
          2 * π * I * ((fun i ↦ (p i : ℂ)) ⬝ᵥ fun i ↦ z i + b i + q i)) *
        riemannThetaChar (a + p) (b + q) z Ω := by
  rw [riemannThetaChar_def, riemannThetaChar_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  set v : ι → ℂ := fun i ↦ (p i : ℂ)
  set w : ι → ℂ := fun i ↦ (n i : ℂ) + a i
  set y : ι → ℂ := fun i ↦ z i + b i + q i
  have hw : (fun i ↦ (n i : ℂ) + (a + p) i) = w + v := by
    funext i
    simp [w, v, add_assoc]
  have hy : (fun i ↦ z i + (b + q) i) = y := by
    funext i
    simp [y, add_assoc]
  have hy' : (fun i ↦ (z + (fun i ↦ (q i : ℂ)) + Ω *ᵥ v) i + b i) = y + Ω *ᵥ v := by
    funext i
    simp only [Pi.add_apply, y]
    ring
  have hcomm : v ⬝ᵥ (Ω *ᵥ w) = w ⬝ᵥ (Ω *ᵥ v) := by
    rw [← hp, dotProduct_transpose_mulVec]
  rw [riemannThetaCharTerm_def, riemannThetaCharTerm_def, hw, hy, hy', ← exp_add]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [hcomm]
  congr 1
  ring

/-! ### Genus one

The index type is any type with exactly one element, such as `Unit` or `Fin 1`. -/

section Unique

variable [Unique ι]

/-- In genus one, `θ[a, b](z|τ) = e^{πiτa² + 2πia(z + b)} ϑ(z + b + aτ|τ)` with Mathlib's
`ϑ = jacobiTheta₂`. -/
theorem riemannThetaChar_unique_eq (a b : ℝ) (z τ : ℂ) :
    riemannThetaChar (ι := ι) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      cexp (π * I * τ * a ^ 2 + 2 * π * I * a * (z + b)) * jacobiTheta₂ (z + b + a * τ) τ := by
  rw [riemannThetaChar_def, jacobiTheta₂, ← tsum_mul_left,
    ← (Equiv.funUnique ι ℤ).symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [riemannThetaCharTerm_def, jacobiTheta₂_term, dotProduct, mulVec, Finset.univ_unique,
    Finset.sum_singleton, Matrix.of_apply, Equiv.funUnique_symm_apply, uniqueElim_const,
    ← exp_add]
  congr 1
  ring

/-- In genus one, `θ(z|τ) = jacobiTheta₂ z τ = θ₃(πz|τ)`. -/
theorem riemannTheta_unique_eq (z τ : ℂ) :
    riemannTheta (ι := ι) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) = jacobiThetaThree (π * z) τ := by
  have h := riemannThetaChar_unique_eq (ι := ι) 0 0 z τ
  rw [riemannTheta_def, Pi.zero_def, h, jacobiThetaThree_def,
    mul_div_cancel_left₀ z (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp

/-- In genus one, `θ[0, ½](z|τ) = θ₄(πz|τ)`. -/
theorem riemannThetaChar_unique_zero_half_eq (z τ : ℂ) :
    riemannThetaChar (ι := ι) 0 (fun _ ↦ 1 / 2) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      jacobiThetaFour (π * z) τ := by
  rw [Pi.zero_def, riemannThetaChar_unique_eq, jacobiThetaFour_def,
    mul_div_cancel_left₀ z (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp

/-- In genus one, `θ[½, 0](z|τ) = θ₂(πz|τ)`. -/
theorem riemannThetaChar_unique_half_zero_eq (z τ : ℂ) :
    riemannThetaChar (ι := ι) (fun _ ↦ 1 / 2) 0 (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      jacobiThetaTwo (π * z) τ := by
  rw [Pi.zero_def, riemannThetaChar_unique_eq, jacobiThetaTwo_def,
    thetaMultiplier_def, mul_div_cancel_left₀ z (ofReal_ne_zero.2 Real.pi_ne_zero)]
  congr 1 <;> (congr 1; push_cast; ring)

/-- In genus one, `θ[½, ½](z|τ) = −θ₁(πz|τ)`. -/
theorem riemannThetaChar_unique_half_half_eq (z τ : ℂ) :
    riemannThetaChar (ι := ι) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ z)
      (Matrix.of fun _ _ ↦ τ) = -jacobiThetaOne (π * z) τ := by
  have harg : (π : ℂ) * z + π / 2 = π * (z + 1 / 2) := by ring
  rw [← jacobiThetaTwo_add_pi_div_two, harg, ← riemannThetaChar_unique_half_zero_eq (ι := ι)]
  simp [Pi.zero_def, riemannThetaChar_unique_eq]

end Unique

end TauCeti
