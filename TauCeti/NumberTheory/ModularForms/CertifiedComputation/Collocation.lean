/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.QuasiPeriodic.Sampling
public import TauCeti.NumberTheory.ModularForms.CertifiedComputation.HorocycleBound
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

/-!
# The Fourier collocation equation and its residual

Let `F : ℂ → (ι → ℂ)` have components with shifted expansions
`F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the upper half-plane, with coefficients vanishing below
`n₀ i`. Fourier collocation (Hejhal's method) imposes the transformation law
`F τ = τ⁻ᵏ ρ(S)⁻¹ F(-1/τ)` at the finitely many points `τⱼ = xⱼ + iy`, `xⱼ = -1/2 + j/J`, of a
horocycle, keeping only the coefficients with `n₀ i ≤ n < N i`. In terms of the rescaled
coefficients `u (i, n) = a i n exp(-2π(n + r i)y)` this gives a square linear system
`(1 - V) u = 0`, which the coefficients of an actual modular function satisfy only up to an error.

This file defines the collocation matrix `V` and computes and bounds that error. Assume that every
component retains at most `J` indices, `N i - n₀ i ≤ J`, so that sampling at the `J` points does not
alias retained coefficients. The two truncated series, at `τⱼ` and at `-1/τⱼ`, each contribute a
discarded tail, and `(1 - V) u` is exactly the sampled difference of those tails.

For the bound, assume moreover that `N i + r i ≥ 0` for every `i`, and let `y₀` be a height with
`0 < y₀ < min y (y / (1/4 + y²))`. If `M₀` is the supremum of `‖F‖` on the lower horocycle segment
`x + iy₀`, `|x| ≤ 1/2`, then
`‖(1 - V) u‖ ≤ (δ(y) + y⁻ᵏ s δ(y / (1/4 + y²))) M₀`,
where `‖ρ(S)⁻¹ v‖ ≤ s ‖v‖` in the sup norm and `δ(h)` bounds the geometric tail factors
`exp(-2π(N i + r i)(h - y₀)) / (1 - exp(-2π(h - y₀)))` of all components at the height `h`.
Apart from `M₀`, the right-hand side does not depend on `F`. The bound can therefore be combined
with a bound for the inverse of a finite submatrix of `1 - V` to control the coefficients of all
functions with the given expansions and transformation law.

## Main definitions

* `TauCeti.CollocationIndex n₀ N`: the retained indices `(i, n)`, `n₀ i ≤ n < N i`.
* `TauCeti.rescaledCoeff n₀ N a r y`: the retained coefficients rescaled to the height `y`.
* `TauCeti.retainedPart r y u`: the finite shifted exponential sum with rescaled coefficients `u`.
* `TauCeti.collocationMatrix n₀ N J k Sinv r y`: the matrix `V`.

## Main results

* `TauCeti.collocationMatrix_mulVec_apply`: `V u` samples `τ⁻ᵏ ρ(S)⁻¹ Fᴵ(-1/τ)`, where `Fᴵ` is the
  retained part with rescaled coefficients `u`.
* `TauCeti.shiftedSampleCoeff_retainedPart`: if `N i - n₀ i ≤ J` for every `i`, sampling the
  retained part at the height `y` recovers `u`.
* `TauCeti.one_sub_collocationMatrix_mulVec_rescaledCoeff_apply`: the exact residual, if
  `N i - n₀ i ≤ J` for every `i` and the transformation law holds at the points `τⱼ`.
* `TauCeti.norm_one_sub_collocationMatrix_mulVec_rescaledCoeff_apply_le`: a bound for each row of
  the residual, from a bound for the discarded coefficients.
* `TauCeti.norm_one_sub_collocationMatrix_mulVec_rescaledCoeff_le`: the uniform bound above, in
  terms of the horocycle supremum `M₀`.

## References

* D. Berghaus, H. Monien and D. Radchenko, *On the computation of modular forms on noncongruence
  subgroups*, arXiv:2207.13365, §3.1 (Hejhal's method and its numerical formulation; the bounds
  proved here are not taken from that paper).
-/

public section

open Complex Finset
open scoped Real Matrix

namespace TauCeti

variable {ι : Type*} {n₀ N : ι → ℤ} {r : ι → ℝ} {y : ℝ}

/-- The retained indices `(i, n)` with `n₀ i ≤ n < N i`. -/
abbrev CollocationIndex (n₀ N : ι → ℤ) : Type _ := (i : ι) × Finset.Ico (n₀ i) (N i)

/-- The retained coefficients rescaled to the height `y`: `a i n exp(-2π(n + r i)y)` at the
index `(i, n)`. -/
noncomputable def rescaledCoeff (n₀ N : ι → ℤ) (a : ι → ℤ → ℂ) (r : ι → ℝ) (y : ℝ) :
    CollocationIndex n₀ N → ℂ :=
  fun p ↦ a p.1 p.2 * Real.exp (-(2 * π * ((p.2 : ℤ) + r p.1) * y))

/-- The defining formula of `TauCeti.rescaledCoeff`. -/
@[simp]
theorem rescaledCoeff_apply (a : ι → ℤ → ℂ) (p : CollocationIndex n₀ N) :
    rescaledCoeff n₀ N a r y p =
      a p.1 p.2 * Real.exp (-(2 * π * ((p.2 : ℤ) + r p.1) * y)) := (rfl)

/-- The modulus of a rescaled coefficient, in the form in which the retained coefficients enter
`TauCeti.iSup_norm_apply_add_mul_I_le_of_eq_smul_mulVec`. -/
theorem norm_rescaledCoeff_apply (a : ι → ℤ → ℂ) (p : CollocationIndex n₀ N) :
    ‖rescaledCoeff n₀ N a r y p‖ =
      ‖a p.1 p.2‖ * Real.exp (-(2 * π * ((p.2 : ℤ) + r p.1) * y)) := by
  rw [rescaledCoeff_apply, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The **retained part** with coefficients `u` rescaled to the height `y`, the finite sum
`∑ₙ u (i, n) exp(2πi(n + r i)(z - iy))` over `n₀ i ≤ n < N i`. Its term of index `n` has modulus
`‖u (i, n)‖ exp(-2π(n + r i)(Im z - y))`. -/
noncomputable def retainedPart (r : ι → ℝ) (y : ℝ) (u : CollocationIndex n₀ N → ℂ) (z : ℂ) :
    ι → ℂ :=
  fun i ↦ ∑ n : Finset.Ico (n₀ i) (N i),
    u ⟨i, n⟩ * cexp (2 * π * I * ((n : ℤ) + r i) * (z - y * I))

/-- The defining formula of `TauCeti.retainedPart`. -/
theorem retainedPart_apply (u : CollocationIndex n₀ N → ℂ) (z : ℂ) (i : ι) :
    retainedPart r y u z i = ∑ n : Finset.Ico (n₀ i) (N i),
      u ⟨i, n⟩ * cexp (2 * π * I * ((n : ℤ) + r i) * (z - y * I)) := (rfl)

/-- With the rescaled coefficients of a shifted expansion, the retained part is the truncation of
that expansion: the reference height cancels. -/
@[simp]
theorem retainedPart_rescaledCoeff (a : ι → ℤ → ℂ) (z : ℂ) (i : ι) :
    retainedPart r y (rescaledCoeff n₀ N a r y) z i =
      ∑ n ∈ Ico (n₀ i) (N i), a i n * cexp (2 * π * I * (n + r i) * z) := by
  rw [retainedPart_apply]
  refine (sum_congr rfl fun n _ ↦ ?_).trans (sum_coe_sort (Ico (n₀ i) (N i))
    fun n ↦ a i n * cexp (2 * π * I * (n + r i) * z))
  rw [rescaledCoeff_apply, mul_assoc, ofReal_exp, ← exp_add]
  congr 2
  push_cast
  linear_combination (-(2 * π * ((n : ℤ) + r i) * y)) * I_sq

variable {J : ℕ} [NeZero J]

/-- **Exact extraction.** If every component retains at most `J` indices, then sampling the
retained part at the height `y` at the `J` centered nodes recovers its rescaled coefficients. -/
theorem shiftedSampleCoeff_retainedPart (hJ : ∀ i, N i - n₀ i ≤ J)
    (u : CollocationIndex n₀ N → ℂ) (p : CollocationIndex n₀ N) :
    shiftedSampleCoeff J (r p.1) p.2 (fun x ↦ retainedPart r y u (x + y * I) p.1) = u p := by
  obtain ⟨i, n, hn⟩ := p
  -- extend `u ⟨i, ·⟩` by zero to all integers
  let b : ℤ → ℂ := fun m ↦ if hm : m ∈ Ico (n₀ i) (N i) then u ⟨i, m, hm⟩ else 0
  have hfun (x : ℝ) : retainedPart r y u (x + y * I) i =
      ∑ m ∈ Ico (n₀ i) (N i), b m * cexp (2 * π * I * (m + r i) * (x + (0 : ℝ) * I)) := by
    rw [retainedPart_apply]
    refine (sum_congr rfl fun m _ ↦ ?_).trans (sum_coe_sort (Ico (n₀ i) (N i))
      fun m ↦ b m * cexp (2 * π * I * (m + r i) * (x + (0 : ℝ) * I)))
    simp only [b, dite_eq_left m.property]
    simp
  simp only [hfun]
  rw [shiftedSampleCoeff_sum_mul_cexp hn fun m hm hdvd ↦ ?_]
  · simp only [b, dite_eq_left hn]
    simp
  · have := hJ i
    rw [mem_Ico] at hm hn
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))

/-- The **collocation matrix** `V` of the transformation law `F τ = τ⁻ᵏ Sinv F(-1/τ)`, sampled at
the points `τⱼ = xⱼ + iy` over the `J` centered nodes `xⱼ = -1/2 + j/J`. Its entry at
`((i, n), (l, m))` is
`J⁻¹ ∑ⱼ exp(-2πi(n + r i)xⱼ) τⱼ⁻ᵏ Sinv i l exp(2πi(m + r l)(-1/τⱼ - iy))`. -/
noncomputable def collocationMatrix (n₀ N : ι → ℤ) (J : ℕ) [NeZero J] (k : ℕ) (Sinv : Matrix ι ι ℂ)
    (r : ι → ℝ) (y : ℝ) : Matrix (CollocationIndex n₀ N) (CollocationIndex n₀ N) ℂ :=
  Matrix.of fun p q ↦ shiftedSampleCoeff J (r p.1) p.2 fun x ↦
    ((x + y * I) ^ k)⁻¹ * (Sinv p.1 q.1 *
      cexp (2 * π * I * ((q.2 : ℤ) + r q.1) * (-(x + y * I)⁻¹ - y * I)))

/-- The entries of the collocation matrix as finite averages over the nodes. -/
theorem collocationMatrix_apply (k : ℕ) (Sinv : Matrix ι ι ℂ) (p q : CollocationIndex n₀ N) :
    collocationMatrix n₀ N J k Sinv r y p q = (J : ℂ)⁻¹ * ∑ j : ZMod J,
      cexp (-(2 * π * I * ((p.2 : ℤ) + r p.1) * j.centeredNode)) *
        (((j.centeredNode + y * I) ^ k)⁻¹ * (Sinv p.1 q.1 *
          cexp (2 * π * I * ((q.2 : ℤ) + r q.1) * (-(j.centeredNode + y * I)⁻¹ - y * I)))) :=
  shiftedSampleCoeff_apply _ _ _

variable [Fintype ι]

/-- The collocation matrix acts on `u` by sampling `x ↦ τ⁻ᵏ Sinv Fᴵ(-1/τ)`, `τ = x + iy`, where
`Fᴵ` is the retained part with rescaled coefficients `u`. -/
theorem collocationMatrix_mulVec_apply (k : ℕ) (Sinv : Matrix ι ι ℂ)
    (u : CollocationIndex n₀ N → ℂ) (p : CollocationIndex n₀ N) :
    (collocationMatrix n₀ N J k Sinv r y *ᵥ u) p =
      shiftedSampleCoeff J (r p.1) p.2 fun x ↦
        (((x + y * I) ^ k)⁻¹ • (Sinv *ᵥ retainedPart r y u (-(x + y * I)⁻¹))) p.1 := by
  have hfun : (fun x : ℝ ↦
      (((x + y * I) ^ k)⁻¹ • (Sinv *ᵥ retainedPart r y u (-(x + y * I)⁻¹))) p.1) =
      ∑ q : CollocationIndex n₀ N, u q • fun x : ℝ ↦ ((x + y * I) ^ k)⁻¹ * (Sinv p.1 q.1 *
        cexp (2 * π * I * ((q.2 : ℤ) + r q.1) * (-(x + y * I)⁻¹ - y * I))) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, retainedPart_apply,
      Finset.sum_apply, Fintype.sum_sigma, mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun n _ ↦ by ring
  rw [hfun, map_sum, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, collocationMatrix, Matrix.of_apply]

/-- A sup-norm bound `‖A *ᵥ v‖ ≤ s ‖v‖` for a matrix with a nonempty index type forces `s ≥ 0`. -/
private lemma nonneg_of_norm_mulVec_le [Nonempty ι] {A : Matrix ι ι ℂ} {s : ℝ}
    (hs : ∀ v : ι → ℂ, ‖A *ᵥ v‖ ≤ s * ‖v‖) : 0 ≤ s :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hs 1)) (norm_pos_iff.2 one_ne_zero)

variable [DecidableEq ι] {F : ℂ → ι → ℂ} {a : ι → ℤ → ℂ} {k : ℕ} {Sinv : Matrix ι ι ℂ}

/-- **The exact collocation residual.** Suppose that `F τ = τ⁻ᵏ Sinv F(-1/τ)` at the points
`τⱼ = xⱼ + iy` over the `J` centered nodes, and that every component retains at most `J` indices.
For any coefficients `a`, with rescaled retained coefficients `u` and retained part `Fᴵ`, the
entry of `(1 - V) u` at `(i, n)` is the sampled coefficient of index `n` of the `i`-th component of
`τ⁻ᵏ Sinv (F - Fᴵ)(-1/τ) - (F - Fᴵ)(τ)`. -/
theorem one_sub_collocationMatrix_mulVec_rescaledCoeff_apply (hJ : ∀ i, N i - n₀ i ≤ J)
    (hS : ∀ j : ZMod J, F (j.centeredNode + y * I) =
      ((j.centeredNode + y * I) ^ k)⁻¹ • (Sinv *ᵥ F (-(j.centeredNode + y * I)⁻¹)))
    (p : CollocationIndex n₀ N) :
    ((1 - collocationMatrix n₀ N J k Sinv r y) *ᵥ rescaledCoeff n₀ N a r y) p =
      shiftedSampleCoeff J (r p.1) p.2 fun x ↦
        (((x + y * I) ^ k)⁻¹ • (Sinv *ᵥ (F (-(x + y * I)⁻¹) -
            retainedPart r y (rescaledCoeff n₀ N a r y) (-(x + y * I)⁻¹)))) p.1 -
          (F (x + y * I) - retainedPart r y (rescaledCoeff n₀ N a r y) (x + y * I)) p.1 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, collocationMatrix_mulVec_apply]
  nth_rw 1 [← shiftedSampleCoeff_retainedPart (r := r) (y := y) hJ (rescaledCoeff n₀ N a r y) p]
  rw [← map_sub]
  refine shiftedSampleCoeff_congr fun j ↦ ?_
  rw [Matrix.mulVec_sub, smul_sub, ← hS j]
  simp only [Pi.sub_apply]
  ring

/-- **Rowwise collocation residual bound.** Let `F : ℂ → (ι → ℂ)` have the shifted expansions
`F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the upper half-plane, with coefficients vanishing below
`n₀ i`, cutoffs with `N i + r i ≥ 0`, and at most `J` retained indices in every component. Suppose
that `F τ = τ⁻ᵏ Sinv F(-1/τ)` at the points `τⱼ = xⱼ + iy`, `y > 0`, over the `J` centered nodes,
for a matrix with `‖Sinv *ᵥ v‖ ≤ s ‖v‖`, and that the discarded coefficients satisfy
`‖a i n‖ ≤ M exp(2π(n + r i)y₀)`, `n ≥ N i`, for a height `y₀` below both `y` and `y / (1/4 + y²)`.
If `δ₁` bounds the tail factor `exp(-2π(N i + r i)(h - y₀)) / (1 - exp(-2π(h - y₀)))` of the
component `i` at `h = y`, and `δ₂` that of every component at `h = y / (1/4 + y²)`, then the
entries of the residual `(1 - V) u` in the component `i` have modulus at most
`(δ₁ + y⁻ᵏ s δ₂) M`. -/
theorem norm_one_sub_collocationMatrix_mulVec_rescaledCoeff_apply_le {y₀ s M δ₁ δ₂ : ℝ}
    (hy : 0 < y) (hy₀ : y₀ < y) (hy₀' : y₀ < y / (1 / 4 + y ^ 2)) (hJ : ∀ i, N i - n₀ i ≤ J)
    (hF : ∀ i τ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * τ)) (F τ i))
    (ha : ∀ i, ∀ n < n₀ i, a i n = 0) (hN : ∀ i, 0 ≤ N i + r i)
    (hS : ∀ j : ZMod J, F (j.centeredNode + y * I) =
      ((j.centeredNode + y * I) ^ k)⁻¹ • (Sinv *ᵥ F (-(j.centeredNode + y * I)⁻¹)))
    (hs : ∀ v : ι → ℂ, ‖Sinv *ᵥ v‖ ≤ s * ‖v‖)
    (hM : ∀ i n, N i ≤ n → ‖a i n‖ ≤ M * Real.exp (2 * π * (n + r i) * y₀))
    (p : CollocationIndex n₀ N)
    (hδ₁ : Real.exp (-(2 * π * (N p.1 + r p.1) * (y - y₀))) /
      (1 - Real.exp (-(2 * π * (y - y₀)))) ≤ δ₁)
    (hδ₂ : ∀ i, Real.exp (-(2 * π * (N i + r i) * (y / (1 / 4 + y ^ 2) - y₀))) /
      (1 - Real.exp (-(2 * π * (y / (1 / 4 + y ^ 2) - y₀)))) ≤ δ₂) :
    ‖((1 - collocationMatrix n₀ N J k Sinv r y) *ᵥ rescaledCoeff n₀ N a r y) p‖ ≤
      (δ₁ + (y ^ k)⁻¹ * s * δ₂) * M := by
  have hM₀ : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hM p.1 _ le_rfl)) (Real.exp_pos _)
  have : Nonempty ι := ⟨p.1⟩
  have hs₀ : 0 ≤ s := nonneg_of_norm_mulVec_le hs
  -- the discarded tail of one component at a point of height at least `h > y₀`
  have htail {h δ : ℝ} (hh : y₀ < h) {z : ℂ} (hz₀ : 0 < z.im) (hz : h ≤ z.im) (i : ι)
      (hδ : Real.exp (-(2 * π * (N i + r i) * (h - y₀))) /
        (1 - Real.exp (-(2 * π * (h - y₀)))) ≤ δ) :
      ‖(F z - retainedPart r y (rescaledCoeff n₀ N a r y) z) i‖ ≤ M * δ := by
    rw [Pi.sub_apply, retainedPart_rescaledCoeff]
    exact (norm_sub_sum_Ico_mul_cexp_le (ha i) (hN i) hh (hM i) hz (hF i z hz₀)).trans
      (mul_le_mul_of_nonneg_left hδ hM₀)
  rw [one_sub_collocationMatrix_mulVec_rescaledCoeff_apply hJ hS p]
  refine norm_shiftedSampleCoeff_le fun j ↦ ?_
  set τ : ℂ := j.centeredNode + y * I with hτ
  have him : τ.im = y := by simp [hτ]
  have hz : y / (1 / 4 + y ^ 2) ≤ (-τ⁻¹).im := by
    have h := div_sq_add_sq_le_im_neg_inv (w := τ) (c := 1 / 2)
      (by simpa [hτ] using j.abs_centeredNode_le) (him.symm ▸ hy.le)
    rwa [him, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h
  have hpow : ‖(τ ^ k)⁻¹‖ ≤ (y ^ k)⁻¹ := by
    rw [norm_inv, norm_pow]
    gcongr
    simpa [him, abs_of_pos hy] using Complex.abs_im_le_norm τ
  have hδ₂M : 0 ≤ M * δ₂ := (norm_nonneg _).trans
    (htail hy₀' ((by positivity : 0 < y / (1 / 4 + y ^ 2)).trans_le hz) hz p.1 (hδ₂ p.1))
  -- the tail at `-1/τ`, pulled back by the transformation law
  have hpull : ‖((τ ^ k)⁻¹ • (Sinv *ᵥ (F (-τ⁻¹) -
      retainedPart r y (rescaledCoeff n₀ N a r y) (-τ⁻¹)))) p.1‖ ≤ (y ^ k)⁻¹ * (s * (M * δ₂)) := by
    rw [Pi.smul_apply, norm_smul]
    refine mul_le_mul hpow (((norm_le_pi_norm _ _).trans (hs _)).trans ?_) (norm_nonneg _)
      (by positivity)
    gcongr
    exact (pi_norm_le_iff_of_nonneg hδ₂M).2 fun i ↦
      htail hy₀' ((by positivity : 0 < y / (1 / 4 + y ^ 2)).trans_le hz) hz i (hδ₂ i)
  calc _ ≤ (y ^ k)⁻¹ * (s * (M * δ₂)) + M * δ₁ :=
        norm_sub_le_of_le hpull (htail hy₀ (him.symm ▸ hy) him.ge p.1 hδ₁)
    _ = (δ₁ + (y ^ k)⁻¹ * s * δ₂) * M := by ring

/-- **Uniform collocation residual bound.** Let `F : ℂ → (ι → ℂ)` have the shifted expansions
`F τ i = ∑ₙ a i n exp(2πi(n + r i)τ)` on the upper half-plane, with coefficients vanishing below
`n₀ i`, cutoffs with `N i + r i ≥ 0`, and at most `J` retained indices in every component. Suppose
that `F τ = τ⁻ᵏ Sinv F(-1/τ)` at the points `τⱼ = xⱼ + iy` over the `J` centered nodes, for a
matrix with `‖Sinv *ᵥ v‖ ≤ s ‖v‖`. Let `0 < y₀` be a height below both `y` and `y / (1/4 + y²)`,
and let `M₀` be the supremum of `‖F‖` on the segment `x + iy₀`, `|x| ≤ 1/2`. If `δ₁` and `δ₂` bound
the tail factors `exp(-2π(N i + r i)(h - y₀)) / (1 - exp(-2π(h - y₀)))` of all components at
`h = y` and at `h = y / (1/4 + y²)`, then the rescaled retained coefficients `u` satisfy
`‖(1 - V) u‖ ≤ (δ₁ + y⁻ᵏ s δ₂) M₀` in the sup norm. -/
theorem norm_one_sub_collocationMatrix_mulVec_rescaledCoeff_le {y₀ s δ₁ δ₂ : ℝ}
    (hy₀ : 0 < y₀) (hy : y₀ < y) (hy' : y₀ < y / (1 / 4 + y ^ 2)) (hJ : ∀ i, N i - n₀ i ≤ J)
    (hF : ∀ i τ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ a i n * cexp (2 * π * I * (n + r i) * τ)) (F τ i))
    (ha : ∀ i, ∀ n < n₀ i, a i n = 0) (hN : ∀ i, 0 ≤ N i + r i)
    (hS : ∀ j : ZMod J, F (j.centeredNode + y * I) =
      ((j.centeredNode + y * I) ^ k)⁻¹ • (Sinv *ᵥ F (-(j.centeredNode + y * I)⁻¹)))
    (hs : ∀ v : ι → ℂ, ‖Sinv *ᵥ v‖ ≤ s * ‖v‖)
    (hδ₁ : ∀ i, Real.exp (-(2 * π * (N i + r i) * (y - y₀))) /
      (1 - Real.exp (-(2 * π * (y - y₀)))) ≤ δ₁)
    (hδ₂ : ∀ i, Real.exp (-(2 * π * (N i + r i) * (y / (1 / 4 + y ^ 2) - y₀))) /
      (1 - Real.exp (-(2 * π * (y / (1 / 4 + y ^ 2) - y₀)))) ≤ δ₂) :
    ‖(1 - collocationMatrix n₀ N J k Sinv r y) *ᵥ rescaledCoeff n₀ N a r y‖ ≤
      (δ₁ + (y ^ k)⁻¹ * s * δ₂) * ⨆ t : Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖F (t + y₀ * I)‖ := by
  set M₀ := ⨆ t : Set.Icc (-(1 / 2) : ℝ) (1 / 2), ‖F (t + y₀ * I)‖ with hM₀_def
  have hy₁ : 0 < y := hy₀.trans hy
  have hbound : 0 ≤ (δ₁ + (y ^ k)⁻¹ * s * δ₂) * M₀ := by
    cases isEmpty_or_nonempty ι with
    | inl _ => simp [hM₀_def, Subsingleton.elim (F _) 0]
    | inr _ =>
      let i := Classical.arbitrary ι
      -- the tail factors are nonnegative
      have hδ {h c : ℝ} (hh : y₀ < h) :
          0 ≤ Real.exp c / (1 - Real.exp (-(2 * π * (h - y₀)))) := by
        have hpos : 0 < 2 * π * (h - y₀) := mul_pos Real.two_pi_pos (sub_pos.2 hh)
        exact div_nonneg (Real.exp_pos _).le
          (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hpos.le)))
      have hδ₁₀ : 0 ≤ δ₁ := (hδ hy).trans (hδ₁ i)
      have hδ₂₀ : 0 ≤ δ₂ := (hδ hy').trans (hδ₂ i)
      have hs₀ : 0 ≤ s := nonneg_of_norm_mulVec_le hs
      have hM₀ : 0 ≤ M₀ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
      positivity
  exact (pi_norm_le_iff_of_nonneg hbound).2 fun p ↦
    norm_one_sub_collocationMatrix_mulVec_rescaledCoeff_apply_le hy₁ hy hy' hJ hF ha hN hS hs
      (fun i n _ ↦ norm_le_iSup_norm_mul_exp (fun i x ↦ hF i _ (by simpa using hy₀)) i n)
      p (hδ₁ p.1) hδ₂

end TauCeti
