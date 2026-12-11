/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The Riemann theta function with characteristics

For a finite index type `ι` (of cardinality the genus `g`), real characteristics
`a, b : ι → ℝ`, `z : ι → ℂ` and `Ω : Matrix ι ι ℂ`, the **theta function with characteristic**
`(a, b)` is

  `θ[a, b](z|Ω) = ∑_{n∈ℤ^g} exp(πi (n + a)·Ω(n + a) + 2πi (n + a)·(z + b))`

(`TauCeti.riemannThetaChar`), and the **Riemann theta function** is `θ(z|Ω) = θ[0, 0](z|Ω)`
(`TauCeti.riemannTheta`). Both are totalized sums (`tsum`).

The series converges absolutely as soon as the imaginary part `Im Ω` is positive definite
(`TauCeti.summable_norm_riemannThetaCharTerm`); in particular on the Siegel upper half space
`TauCeti.SiegelUpperHalfSpace g`, whose members satisfy this by
`TauCeti.SiegelUpperHalfSpace.posDef_im`. Symmetry of `Re Ω` is not needed for convergence; the
hypothesis `(Ω.map Complex.im).PosDef`, which includes symmetry of `Im Ω`, is all that is used,
via the uniform positivity `Matrix.PosDef.exists_pos_mul_sum_sq_le`. For such `Ω` the theta
function is entire in `z` (`TauCeti.differentiable_riemannThetaChar`), by Osgood's lemma: the series
converges uniformly on every slab `|Im zᵢ| < S`.

For symmetric `Ω` (for instance `Ω` in the Siegel upper half space, by
`TauCeti.SiegelUpperHalfSpace.transpose_eq`) the theta functions are quasi-periodic for the
lattice `ℤ^g + Ωℤ^g` (`TauCeti.riemannThetaChar_add_lattice`, `TauCeti.riemannTheta_add_lattice`).
In genus one the Riemann theta function is `jacobiTheta₂ z τ = θ₃(πz|τ)`, and the four
half-integer characteristics give `θ₃`, `θ₄`, `θ₂` and `−θ₁` at `πz`.

## Main definitions

* `TauCeti.intVec m`: an integer vector `m : ι → ℤ` as a complex vector.
* `TauCeti.riemannThetaCharTerm a b z Ω n`: the `n`-th term of the theta series.
* `TauCeti.riemannThetaChar a b z Ω`: the theta function `θ[a, b](z|Ω)`.
* `TauCeti.riemannTheta z Ω`: the Riemann theta function `θ(z|Ω)`.

## Main results

* `TauCeti.norm_riemannThetaCharTerm`: the modulus of a term,
  `exp(−π x·(Im Ω)x − 2π x·Im z)` with `x = n + a`.
* `TauCeti.summable_norm_riemannThetaCharTerm`, `TauCeti.hasSum_riemannThetaChar`: absolute
  convergence for `Im Ω` positive definite.
* `TauCeti.continuous_riemannThetaChar`, `TauCeti.differentiable_riemannThetaChar`: the theta
  function is continuous and entire in `z`.
* `TauCeti.riemannThetaChar_add_lattice`, `TauCeti.riemannTheta_add_lattice`: quasi-periodicity.
* `TauCeti.riemannThetaChar_unique_eq`, `TauCeti.riemannTheta_unique_eq`,
  `TauCeti.riemannThetaChar_unique_zero_half_eq`, `TauCeti.riemannThetaChar_unique_half_zero_eq`,
  `TauCeti.riemannThetaChar_unique_half_half_eq`: genus one.

The convergence argument is adapted from `DLMF/RiemannTheta/Basic/Convergence.lean` and
`DLMF/RiemannTheta/Basic/Analytic.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0).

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

/-- The integer vector `m` as a complex vector. -/
noncomputable def intVec (m : ι → ℤ) : ι → ℂ := fun i ↦ (m i : ℂ)

omit [Fintype ι] in
/-- The `i`-th entry of `intVec m` is `m i`. -/
@[simp]
theorem intVec_apply (m : ι → ℤ) (i : ι) : intVec m i = (m i : ℂ) := (rfl)

omit [Fintype ι] in
/-- `intVec` of the zero vector is zero. -/
@[simp]
theorem intVec_zero : intVec (0 : ι → ℤ) = 0 := by
  funext i
  simp

omit [Fintype ι] in
/-- `intVec` is additive. -/
@[simp]
theorem intVec_add (n m : ι → ℤ) : intVec (n + m) = intVec n + intVec m := by
  funext i
  simp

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
    push_cast
    rfl
  have hq : ((fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ)) ⬝ᵥ
      (Ω *ᵥ fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ))).im =
        (fun i ↦ (n i : ℝ) + a i) ⬝ᵥ (Ω.map Complex.im *ᵥ fun i ↦ (n i : ℝ) + a i) := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have hd : ((fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ)) ⬝ᵥ fun i ↦ z i + b i).im =
      (fun i ↦ (n i : ℝ) + a i) ⬝ᵥ fun i ↦ (z i).im := by
    simp [dotProduct, Complex.im_sum]
  rw [riemannThetaCharTerm_def, Complex.norm_exp, hx, ← hq, ← hd]
  simp [mul_re, mul_im]
  ring

/-! ### Convergence -/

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

/-- The shifted Gaussian `k ↦ exp(−π(c (k + a)² − 2S|k + a|))` is summable over `ℤ`. -/
private theorem summable_exp_shift {c S : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (a : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-π * (c * ((k : ℝ) + a) ^ 2 - 2 * S * |(k : ℝ) + a|)) := by
  have hsum := (summable_pow_mul_jacobiTheta₂_term_bound S (half_pos hc) 0).mul_left
    (Real.exp (π * c * a ^ 2 + 2 * π * S * |a|))
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_) hsum
  simp only [pow_zero, one_mul, Int.cast_abs, ← Real.exp_add, Real.exp_le_exp]
  have h1 : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) + a) ^ 2 + 2 * a ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) + 2 * a)]
  have h2 : |(k : ℝ) + a| ≤ |(k : ℝ)| + |a| := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos Real.pi_pos hc).le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg Real.pi_pos.le hS), abs_nonneg a]

private theorem summable_majorant {c S : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (a : ι → ℝ) :
    Summable (majorant c S a) := by
  classical
  set f : ι → ℤ → ℝ := fun i k ↦
    Real.exp (-π * (c * ((k : ℝ) + a i) ^ 2 - 2 * S * |(k : ℝ) + a i|))
  have hf0 (i : ι) (k : ℤ) : 0 ≤ f i k := (Real.exp_pos _).le
  refine summable_of_sum_le (c := ∏ i, ∑' k, f i k)
    (fun n ↦ Finset.prod_nonneg fun i _ ↦ hf0 _ _) fun s ↦ ?_
  calc ∑ n ∈ s, majorant c S a n
      ≤ ∑ n ∈ Fintype.piFinset (fun i ↦ s.image (fun n : ι → ℤ ↦ n i)), ∏ i, f i (n i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun n hn ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_image_of_mem _ hn)
          (fun n _ _ ↦ Finset.prod_nonneg fun i _ ↦ hf0 _ _)
    _ = ∏ i, ∑ k ∈ s.image (fun n : ι → ℤ ↦ n i), f i k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' k, f i k :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hf0 i k)
          (fun i _ ↦ (summable_exp_shift hc hS (a i)).sum_le_tsum _ (fun k _ ↦ hf0 i k))

/-- **Absolute convergence** of the theta series with characteristic for `Im Ω` positive
definite, in particular on the Siegel upper half space (Mumford, Ch. II, Prop. 1.1). -/
theorem summable_norm_riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) :
    Summable (fun n ↦ ‖riemannThetaCharTerm a b z Ω n‖) := by
  obtain ⟨c, hc, hY⟩ := PosDef.exists_pos_mul_sum_sq_le hΩ
  refine (summable_majorant hc
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (z i).im) a).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_riemannThetaCharTerm_le_majorant hY (fun i ↦ ?_))
  exact Finset.single_le_sum (f := fun i ↦ |(z i).im|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

/-- The theta series sums to `θ[a, b](z|Ω)` for `Im Ω` positive definite. -/
theorem hasSum_riemannThetaChar (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) :
    HasSum (riemannThetaCharTerm a b z Ω) (riemannThetaChar a b z Ω) :=
  (summable_norm_riemannThetaCharTerm a b z hΩ).of_norm.hasSum

/-! ### Holomorphy in `z` -/

private theorem differentiable_riemannThetaCharTerm (a b : ι → ℝ) (Ω : Matrix ι ι ℂ)
    (n : ι → ℤ) : Differentiable ℂ fun z : ι → ℂ ↦ riemannThetaCharTerm a b z Ω n := by
  simp only [riemannThetaCharTerm_def, dotProduct]
  fun_prop

/-- Every coordinate of `z` lies in the slab `|Im w| < 1 + ∑ᵢ |Im zᵢ|`. -/
private theorem abs_im_lt_one_add_sum (z : ι → ℂ) (i : ι) :
    |(z i).im| < 1 + ∑ j, |(z j).im| := by
  have := Finset.single_le_sum (f := fun j ↦ |(z j).im|) (fun j _ ↦ abs_nonneg _)
    (Finset.mem_univ i)
  linarith

private theorem one_add_sum_nonneg (z : ι → ℂ) : 0 ≤ 1 + ∑ j, |(z j).im| := by
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (z j).im
  linarith

/-- The theta function with characteristic is continuous in `z` for `Im Ω` positive definite. -/
theorem continuous_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) :
    Continuous fun z ↦ riemannThetaChar a b z Ω := by
  obtain ⟨c, hc, hY⟩ := PosDef.exists_pos_mul_sum_sq_le hΩ
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  set S := 1 + ∑ i, |(z₀ i).im|
  have hU : IsOpen {z : ι → ℂ | ∀ i, |(z i).im| < S} := by
    rw [show {z : ι → ℂ | ∀ i, |(z i).im| < S} = ⋂ i, {z | |(z i).im| < S} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  exact (continuousOn_tsum (fun n ↦ (differentiable_riemannThetaCharTerm a b Ω n).continuous
    |>.continuousOn) (summable_majorant hc (one_add_sum_nonneg z₀) a) (fun n z hz ↦
      norm_riemannThetaCharTerm_le_majorant hY (fun i ↦ (hz i).le) n)).continuousAt
    (hU.mem_nhds (abs_im_lt_one_add_sum z₀))

/-- The theta function with characteristic is **entire** in `z` for `Im Ω` positive definite
(Mumford, Ch. II, Prop. 1.1). -/
theorem differentiable_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) :
    Differentiable ℂ fun z ↦ riemannThetaChar a b z Ω := by
  classical
  obtain ⟨c, hc, hY⟩ := PosDef.exists_pos_mul_sum_sq_le hΩ
  refine fun z ↦ ((continuous_riemannThetaChar a b hΩ).continuousOn
    |>.analyticAt_of_differentiableAt_update univ_mem fun y _ i ↦ ?_).differentiableAt
  set S := 1 + ∑ j, |(y j).im|
  have hS (j : ι) : |(y j).im| < S := abs_im_lt_one_add_sum y j
  have hU : IsOpen {w : ℂ | |w.im| < S} := isOpen_lt (by fun_prop) continuous_const
  have hD : DifferentiableOn ℂ (fun w ↦ riemannThetaChar a b (Function.update y i w) Ω)
      {w : ℂ | |w.im| < S} := by
    refine differentiableOn_tsum_of_summable_norm (summable_majorant hc (one_add_sum_nonneg y) a)
      (fun n ↦ ((differentiable_riemannThetaCharTerm a b Ω n).comp
        fun w ↦ (hasFDerivAt_update y w).differentiableAt).differentiableOn) hU
      (fun n w hw ↦ norm_riemannThetaCharTerm_le_majorant hY (fun j ↦ ?_) n)
    rcases eq_or_ne j i with rfl | hj
    · rw [Set.mem_ofPred_eq] at hw
      simpa using hw.le
    · simpa [hj] using (hS j).le
  exact hD.differentiableAt (hU.mem_nhds (hS i))

/-! ### Quasi-periodicity -/

private theorem intVec_dotProduct_intVec (n m : ι → ℤ) :
    intVec n ⬝ᵥ intVec m = ((n ⬝ᵥ m : ℤ) : ℂ) := by
  simp [dotProduct]

/-- **Quasi-periodicity** of the theta function with characteristic: for symmetric `Ω` (for
instance `Ω` in the Siegel upper half space) and `m, m′ ∈ ℤ^g`,
`θ[a, b](z + m + Ωm′|Ω) = e^{2πi a·m} e^{−πi m′·Ωm′ − 2πi m′·(z + b)} θ[a, b](z|Ω)`
(Mumford, Ch. II §1, p. 123). -/
theorem riemannThetaChar_add_lattice (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : Ωᵀ = Ω) (m m' : ι → ℤ) :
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
  -- `Matrix.IsSymm Ω` is by definition `Ωᵀ = Ω`
  have hS : Ω.IsSymm := hΩ
  rw [Equiv.coe_addRight, riemannThetaCharTerm_def, riemannThetaCharTerm_def, hX, hX, hZ, hZ,
    intVec_add, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨n ⬝ᵥ m, ?_⟩
  simp only [dotProduct_add, add_dotProduct, mulVec_add, intVec_dotProduct_intVec]
  rw [hS.dotProduct_mulVec_comm (x := intVec m') (y := intVec n),
    hS.dotProduct_mulVec_comm (x := intVec m') (y := A)]
  ring

/-- **Quasi-periodicity** of the Riemann theta function: for symmetric `Ω` (for instance `Ω` in
the Siegel upper half space) and `m, m′ ∈ ℤ^g`,
`θ(z + m + Ωm′|Ω) = exp(−πi m′·Ωm′ − 2πi m′·z) θ(z|Ω)` (Mumford, Ch. II §1, p. 120;
DLMF 21.3.3). -/
theorem riemannTheta_add_lattice (z : ι → ℂ) {Ω : Matrix ι ι ℂ} (hΩ : Ωᵀ = Ω)
    (m m' : ι → ℤ) :
    riemannTheta (z + intVec m + Ω *ᵥ intVec m') Ω =
      cexp (-(π * I * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m'))) - 2 * π * I * (intVec m' ⬝ᵥ z)) *
        riemannTheta z Ω := by
  rw [riemannTheta_def, riemannThetaChar_add_lattice 0 0 z hΩ m m', riemannTheta_def]
  congr 2
  simp only [Pi.zero_apply, ofReal_zero, ← Pi.zero_def, zero_dotProduct, add_zero]
  ring

/-! ### Genus one -/

/-- In genus one, `θ[a, b](z|τ) = e^{πiτa² + 2πia(z + b)} ϑ(z + b + aτ|τ)` with Mathlib's
`ϑ = jacobiTheta₂`. -/
theorem riemannThetaChar_unique_eq (a b : ℝ) (z τ : ℂ) :
    riemannThetaChar (ι := Unit) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      cexp (π * I * τ * a ^ 2 + 2 * π * I * a * (z + b)) * jacobiTheta₂ (z + b + a * τ) τ := by
  rw [riemannThetaChar_def, jacobiTheta₂, ← tsum_mul_left,
    ← (Equiv.funUnique Unit ℤ).symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [riemannThetaCharTerm_def, jacobiTheta₂_term, dotProduct, mulVec, Finset.univ_unique,
    Finset.sum_singleton, Matrix.of_apply, Equiv.funUnique_symm_apply, uniqueElim_const,
    ← exp_add]
  congr 1
  ring

/-- In genus one, `θ(z|τ) = jacobiTheta₂ z τ = θ₃(πz|τ)`. -/
theorem riemannTheta_unique_eq (z τ : ℂ) :
    riemannTheta (ι := Unit) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) = jacobiThetaThree (π * z) τ := by
  have h := riemannThetaChar_unique_eq 0 0 z τ
  rw [riemannTheta_def, Pi.zero_def, h, jacobiThetaThree_def,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp

/-- In genus one, `θ[0, ½](z|τ) = θ₄(πz|τ)`. -/
theorem riemannThetaChar_unique_zero_half_eq (z τ : ℂ) :
    riemannThetaChar (ι := Unit) 0 (fun _ ↦ 1 / 2) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      jacobiThetaFour (π * z) τ := by
  rw [Pi.zero_def, riemannThetaChar_unique_eq, jacobiThetaFour_def,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp

/-- In genus one, `θ[½, 0](z|τ) = θ₂(πz|τ)`. -/
theorem riemannThetaChar_unique_half_zero_eq (z τ : ℂ) :
    riemannThetaChar (ι := Unit) (fun _ ↦ 1 / 2) 0 (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      jacobiThetaTwo (π * z) τ := by
  rw [Pi.zero_def, riemannThetaChar_unique_eq, jacobiThetaTwo_def,
    thetaMultiplier_def, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- In genus one, `θ[½, ½](z|τ) = −θ₁(πz|τ)`. -/
theorem riemannThetaChar_unique_half_half_eq (z τ : ℂ) :
    riemannThetaChar (ι := Unit) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ z)
      (Matrix.of fun _ _ ↦ τ) = -jacobiThetaOne (π * z) τ := by
  rw [riemannThetaChar_unique_eq, jacobiThetaOne_def, thetaMultiplier_def,
    mul_div_cancel_left₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
  have he : cexp (π * I * τ * ((1 / 2 : ℝ) : ℂ) ^ 2 + 2 * π * I * ((1 / 2 : ℝ) : ℂ) *
      (z + ((1 / 2 : ℝ) : ℂ))) = I * cexp (I * (π * z) + π * I * τ / 4) := by
    calc _ = cexp (π / 2 * I + (I * (π * z) + π * I * τ / 4)) := by
          congr 1
          push_cast
          ring
      _ = _ := by rw [exp_add, exp_pi_div_two_mul_I]
  rw [he, show z + ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * τ = z + 1 / 2 + τ / 2 by
    push_cast; ring]
  ring

end TauCeti
