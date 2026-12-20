/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Derivatives of powers of the Japanese bracket

On a real inner product space `E`, write `⟨x⟩ = (1 + ‖x‖ ^ 2) ^ (1 / 2)` for the Japanese bracket.
For every real `r` and every `k`, the `k`-th derivative of `⟨x⟩ ^ (2r) = (1 + ‖x‖ ^ 2) ^ r` decays
like the bracket power of order `2r - k`:

`‖D^k (1 + ‖x‖ ^ 2) ^ r‖ ≤ C (1 + ‖x‖ ^ 2) ^ (r - k / 2)`.

Each derivative gains one power of `⟨x⟩⁻¹`; this is the statement that `⟨x⟩ ^ (2r)` is a symbol of
order `2r` in Hörmander's sense. The same holds for `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ r`, of order `2r + 1`.
For `r ≤ 0`, and for `r ≤ -1 / 2` in the case of `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ r`, these symbols have
nonpositive order. Those are the estimates that make the symbols of the Bessel potentials of
nonpositive order, and of first derivatives composed with the Bessel potential of order `-1`,
multipliers of Mihlin type, and so bounded on `Lᵖ` for `1 < p < ∞`.

The derivative of `(1 + ‖x‖ ^ 2) ^ r` is `(1 + ‖x‖ ^ 2) ^ (r - 1)` times the linear map
`2r ⟪x, ·⟫`, and a `C^k` function times a continuous linear map gains half a power of
`1 + ‖x‖ ^ 2` in its derivative bounds
(`ContinuousLinearMap.norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow`). The bounds follow
by induction on `k`. Rescaling the argument by `c ≠ 0` changes `1 + ‖x‖ ^ 2` by at most a constant
factor, so `(1 + ‖c x‖ ^ 2) ^ r` satisfies the same bounds.

## Main declarations

* `TauCeti.exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le`: the derivative bounds for
  `(1 + ‖x‖ ^ 2) ^ r`.
* `TauCeti.contDiff_one_add_norm_sq_rpow`, `TauCeti.contDiff_ofReal_one_add_norm_sq_rpow`: the
  bracket power `(1 + ‖x‖ ^ 2) ^ r` and its complex version are smooth.
* `TauCeti.norm_fderiv_one_add_norm_sq_rpow_le`: the first derivative of the bracket power
  `(1 + ‖x‖ ^ 2) ^ (s / 2)` has norm at most `|s| (1 + ‖x‖ ^ 2) ^ ((s - 1) / 2)`.
* `TauCeti.iteratedFDeriv_two_one_add_norm_sq_rpow_apply`: the second derivative of
  `(1 + ‖x‖ ^ 2) ^ r`, explicitly.
* `TauCeti.iteratedFDeriv_two_one_add_norm_sq_rpow_zero_ne_zero`: for `r ≠ 0`, that second
  derivative does not vanish at the origin.
* `TauCeti.norm_sq_add_sq_rpow_eq_rpow_mul_one_add_norm_smul_sq_rpow`,
  `TauCeti.iteratedFDeriv_norm_sq_add_sq_rpow_half`: for `ε > 0`, the power
  `(‖x‖ ^ 2 + ε ^ 2) ^ (r / 2)` is `ε ^ r` times a dilate of the bracket power, and its `k`-th
  derivative is `ε ^ (r - k)` times the corresponding dilate.
* `TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le`: the bounds for the
  complex Bessel weight `(1 + ‖x‖ ^ 2) ^ (s / 2)`, in the form of symbol estimates of order `s`.
* `TauCeti.exists_norm_pow_mul_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le`: for
  `k + s ≤ 0`, the derivatives of `(1 + ‖x‖ ^ 2) ^ (s / 2)` stay bounded after multiplication by
  `‖x‖ ^ k`.
* `TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le`: the derivative bounds
  for `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ r`.
* `TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le_of_le_neg_half`: for
  `r ≤ -1 / 2`, `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ r` has bounded derivatives of every order; at `r = -1 / 2`
  these are the derivatives of the Japanese bracket.
* `TauCeti.exists_norm_iteratedFDeriv_one_add_norm_add_sq_rpow_le`: the derivative bounds for the
  translated bracket power `(1 + ‖x + y‖ ^ 2) ^ (s / 2)`, uniformly in the translation `y` up to
  the factor `⟨y⟩ ^ (|s| + k)` from Peetre's inequality.
* `TauCeti.exists_norm_iteratedFDeriv_cutoff_smul_le`: the derivative bounds for a `C^N` symbol
  of order `m`, such as a bracket power, times a `C^N` cutoff `χ` localized where
  `1 + ‖x‖ ^ 2 ≍ R ^ 2` and adapted to the scale `R`: for `k ≤ N`, the product is
  `O(R ^ m / R ^ k)` in its `k`-th derivative, with a constant proportional to the constant in
  the symbol estimates.
* `TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow`: finitely many symbol
  estimates hold with a common constant.
* `TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow`: the constant of a symbol estimate
  is nonnegative.
* `TauCeti.exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le`: the derivative bounds for the
  bracket power `(1 + ‖c x‖ ^ 2) ^ r` of a rescaled argument.
* `TauCeti.exists_forall_norm_iteratedFDeriv_sqrt_add_norm_sub_sq_le`: for `b > 0`, the
  regularized distance `√(b + ‖x - a‖ ^ 2)` has bounded derivatives of every positive order,
  uniformly in the center `a`.
* `TauCeti.exists_norm_iteratedFDeriv_mul_le_one_add_norm_sq_rpow`,
  `TauCeti.exists_norm_iteratedFDeriv_pow_le_one_add_norm_sq_rpow`: symbol estimates of orders
  `a` and `b` give estimates of order `a + b` for products and `N a` for `N`-th powers, uniformly
  in a parameter.
* `TauCeti.hasFDerivAt_norm_smul_sq_rpow`: the derivative of `(‖c ξ‖ ^ 2) ^ μ` away from `0`.
* `TauCeti.hasFDerivAt_one_add_norm_smul_sq_rpow`: the derivative of `(1 + ‖c ξ‖ ^ 2) ^ r`.
* `TauCeti.contDiff_norm_smul_sq_rpow_smul`: `(‖c ξ‖ ^ 2) ^ μ` times a smooth function vanishing
  near `0` is smooth.

## References

* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Section 1.3 (Bessel potentials).
* M. Taylor, *Partial Differential Equations I*, Chapter 4, §1.
-/

public section

variable {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace ContinuousLinearMap

variable [NormedSpace ℝ E]

/-- A continuous linear map grows like `(1 + ‖x‖ ^ 2) ^ (1 / 2)`, its derivative is constant, and
its higher derivatives vanish: `‖D^j L x‖ ≤ ‖L‖ (1 + ‖x‖ ^ 2) ^ ((1 - j) / 2)` for every `j`. -/
theorem norm_iteratedFDeriv_le_one_add_norm_sq_rpow (L : E →L[ℝ] G) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ * (1 + ‖x‖ ^ 2) ^ ((1 - j : ℝ) / 2) := by
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero]
    refine (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    rw [Nat.cast_zero, sub_zero, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    simp
  · rw [L.iteratedFDeriv_add_two, norm_zero]
    positivity

/-- If the derivatives of order `i ≤ k` of a `C^k` scalar function `g` satisfy the bracket bounds
`‖D^i g x‖ ≤ C i (1 + ‖x‖ ^ 2) ^ (ρ - i / 2)`, then the `k`-th derivative of `g x • L x`, for a
continuous linear map `L`, satisfies the bracket bound of order `ρ + 1 / 2`, with the explicit
constant `∑ i ≤ k, (k choose i) C i ‖L‖` from the Leibniz rule. -/
theorem norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] (L : E →L[ℝ] G) {g : E → 𝕜}
    {k : ℕ} (hg : ContDiff ℝ k g) {ρ : ℝ} {C : ℕ → ℝ}
    (hgk : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C i * (1 + ‖x‖ ^ 2) ^ (ρ - i / 2)) (x : E) :
    ‖iteratedFDeriv ℝ k (fun x ↦ g x • L x) x‖ ≤
      (∑ i ∈ Finset.range (k + 1), k.choose i * C i * ‖L‖) *
        (1 + ‖x‖ ^ 2) ^ (ρ + 1 / 2 - k / 2) := by
  refine (norm_iteratedFDeriv_smul_le hg L.contDiff x le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  -- In the Leibniz expansion, the `i`-th term carries `D^i g` and `D^(k - i) L`, whose bracket
  -- exponents add up to `ρ + 1 / 2 - k / 2`.
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hw : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h₁ := hgk i hik x
  have h₀ : 0 ≤ C i * (1 + ‖x‖ ^ 2) ^ (ρ - i / 2) := (norm_nonneg _).trans h₁
  have h₂ := L.norm_iteratedFDeriv_le_one_add_norm_sq_rpow (k - i) x
  have hexp : (1 + ‖x‖ ^ 2) ^ (ρ - i / 2) * (1 + ‖x‖ ^ 2) ^ ((1 - (k - i : ℕ) : ℝ) / 2) =
      (1 + ‖x‖ ^ 2) ^ (ρ + 1 / 2 - k / 2) := by
    rw [← Real.rpow_add hw, Nat.cast_sub hik]
    ring_nf
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g x‖ * ‖iteratedFDeriv ℝ (k - i) L x‖
      ≤ k.choose i * (C i * (1 + ‖x‖ ^ 2) ^ (ρ - i / 2)) *
          (‖L‖ * (1 + ‖x‖ ^ 2) ^ ((1 - (k - i : ℕ) : ℝ) / 2)) := by
        gcongr
    _ = k.choose i * C i * ‖L‖ * (1 + ‖x‖ ^ 2) ^ (ρ + 1 / 2 - k / 2) := by
        rw [← hexp]
        ring

/-- If the derivatives of order `i ≤ k` of a `C^k` scalar function `g` satisfy the bracket bounds
`‖D^i g x‖ ≤ C_i (1 + ‖x‖ ^ 2) ^ (ρ - i / 2)`, then the `k`-th derivative of `g x • L x`, for a
continuous linear map `L`, satisfies the bracket bound of order `ρ + 1 / 2`. -/
theorem exists_norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] (L : E →L[ℝ] G) {g : E → 𝕜}
    {k : ℕ} (hg : ContDiff ℝ k g) {ρ : ℝ}
    (hgk : ∀ i ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (ρ - i / 2)) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ g x • L x) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ (ρ + 1 / 2 - k / 2) := by
  choose! C hC using hgk
  exact ⟨_, L.norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow hg hC⟩

end ContinuousLinearMap

namespace TauCeti

/-- The constant `W` of a bound `‖f ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ r`, such as a symbol estimate, is
nonnegative. -/
theorem nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow {F : Type*} [SeminormedAddGroup F]
    {f : E → F} {W r : ℝ}
    (h : ∀ ξ, ‖f ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ r) : 0 ≤ W :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (by positivity)

section NormedSpace

variable [NormedSpace ℝ E]

/-- **Dyadic cutoffs of a symbol of order `m` are symbols at scale `R`.** Let `a > 0`, `b` and
`B : ℕ → ℝ`. There is a constant `K ≥ 0` with the following property. Let `w` be a `C^N` function
with the symbol estimates `‖D^i w ξ‖ ≤ W (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m` for `i ≤ N`,
let `R > 0` and let `χ` be a `C^N` real function such that `a R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ≤ b R ^ 2` on the
support of `χ` and `‖D^k χ‖ ≤ B k / R ^ k` for `k ≤ N`. Then
`‖D^k (χ • w)‖ ≤ K W R ^ m / R ^ k` for `k ≤ N`: on the support of `χ` the symbol `w` behaves like
the constant `R ^ m`. The constant `K` depends neither on `w` nor on `W`. -/
theorem exists_norm_iteratedFDeriv_cutoff_smul_le (N : ℕ) (m : ℝ) {a b : ℝ} (ha : 0 < a)
    (B : ℕ → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (w : E → G) (W : ℝ), ContDiff ℝ N w →
      (∀ i ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ i w ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ (R : ℝ) (χ : E → ℝ), 0 < R → ContDiff ℝ N χ →
      (∀ ξ ∈ tsupport χ, a * R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * R ^ 2) →
      (∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k χ ξ‖ ≤ B k / R ^ k) → ∀ k ≤ N, ∀ ξ,
        ‖iteratedFDeriv ℝ k (fun ξ ↦ χ ξ • w ξ) ξ‖ ≤ K * W * R ^ m / R ^ k := by
  set P : ℕ → ℝ := fun i ↦ max (a ^ ((m - i) / 2)) (b ^ ((m - i) / 2))
  have hP0 (i : ℕ) : 0 ≤ P i := le_max_of_le_left (by positivity)
  -- The Leibniz constant of order `k`, and their sum over `k ≤ N`.
  set S : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * max (B i) 0 * P (k - i)
  have hS0 (k : ℕ) : 0 ≤ S k := Finset.sum_nonneg fun i _ ↦ by have := hP0 (k - i); positivity
  refine ⟨∑ k ∈ Finset.range (N + 1), S k, Finset.sum_nonneg fun k _ ↦ hS0 k,
    fun w W hw hW R χ hR hχ hsupp hB k hk ξ ↦ ?_⟩
  have hW0 : 0 ≤ W := nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hW 0 (Nat.zero_le _))
  -- By the Leibniz rule, each term `D^i χ D^(k-i) w` is `O(R ^ (-i) R ^ (m - (k - i)))`, which is
  -- `O(R ^ m / R ^ k)`; it vanishes off the support of `χ`.
  have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ ξ‖ * ‖iteratedFDeriv ℝ (k - i) w ξ‖ ≤
        (k.choose i : ℝ) * max (B i) 0 * P (k - i) * (W * R ^ m / R ^ k) := by
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hkiN : k - i ≤ N := (k.sub_le i).trans hk
    have := hP0 (k - i)
    by_cases hξ : ξ ∈ tsupport χ
    · have hwi : ‖iteratedFDeriv ℝ (k - i) w ξ‖ ≤ W * (P (k - i) * R ^ (m - (k - i : ℕ))) :=
        (hW (k - i) hkiN ξ).trans (mul_le_mul_of_nonneg_left
          (one_add_norm_sq_rpow_le_max_mul_rpow ha hR (hsupp ξ hξ) _) hW0)
      have hχi : ‖iteratedFDeriv ℝ i χ ξ‖ ≤ max (B i) 0 / R ^ i :=
        (hB i (hik.trans hk) ξ).trans (by gcongr; exact le_max_left _ _)
      have hpow : 1 / R ^ i * R ^ (m - (k - i : ℕ)) = R ^ m / R ^ k := by
        rw [Real.rpow_sub hR, Real.rpow_natCast, ← pow_sub_mul_pow R hik]
        field_simp
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ ξ‖ * ‖iteratedFDeriv ℝ (k - i) w ξ‖
          ≤ (k.choose i : ℝ) * (max (B i) 0 / R ^ i) *
              (W * (P (k - i) * R ^ (m - (k - i : ℕ)))) := by
            gcongr
        _ = (k.choose i : ℝ) * max (B i) 0 * P (k - i) *
              (W * (1 / R ^ i * R ^ (m - (k - i : ℕ)))) := by
            ring
        _ = _ := by rw [hpow, mul_div_assoc]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hξ (tsupport_iteratedFDeriv_subset _ h)),
        norm_zero, mul_zero, zero_mul]
      positivity
  refine (norm_iteratedFDeriv_smul_le hχ hw ξ (by exact_mod_cast hk)).trans
    ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul, mul_div_assoc, mul_div_assoc, ← mul_assoc]
  gcongr
  exact Finset.single_le_sum (fun k _ ↦ hS0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- **A common constant in symbol estimates.** If the derivatives of `w` of order at most `N` have
the symbol estimates `‖D^i w ξ‖ ≤ C_i (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)` of order `m`, then they have
them with one constant `W` for all `i ≤ N`. -/
theorem exists_forall_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow {w : E → G} {m : ℝ}
    {N : ℕ}
    (hwm : ∀ i ≤ N, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ i w ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) :
    ∃ W, ∀ i ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ i w ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2) := by
  choose! C hC using hwm
  refine ⟨∑ i ∈ Finset.range (N + 1), max (C i) 0, fun i hi ξ ↦ (hC i hi ξ).trans ?_⟩
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun i ↦ max (C i) 0)
    (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

/-- **Symbol estimates for products, uniformly in a parameter.** If the first `k` derivatives of
two families of `C^k` functions with values in a normed algebra satisfy the symbol estimates
`‖D^i f t x‖ ≤ C (1 + ‖x‖ ^ 2) ^ ((a - i) / 2)` and `‖D^i g t x‖ ≤ C (1 + ‖x‖ ^ 2) ^ ((b - i) / 2)`
of orders `a` and `b`, with constants independent of the parameter `t`, then by the Leibniz rule
the `k`-th derivative of the product `f t * g t` satisfies the estimate of order `a + b`, again
uniformly in `t`. -/
theorem exists_norm_iteratedFDeriv_mul_le_one_add_norm_sq_rpow {ι 𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {f g : ι → E → 𝔸} {k : ℕ} (hf : ∀ t, ContDiff ℝ k (f t))
    (hg : ∀ t, ContDiff ℝ k (g t)) {a b : ℝ}
    (hfk : ∀ i ≤ k, ∃ C, ∀ t x, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ ((a - i) / 2))
    (hgk : ∀ i ≤ k, ∃ C, ∀ t x, ‖iteratedFDeriv ℝ i (g t) x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ ((b - i) / 2)) :
    ∃ C, ∀ t x, ‖iteratedFDeriv ℝ k (fun x ↦ f t x * g t x) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ ((a + b - k) / 2) := by
  choose! A hA using hfk
  choose! B hB using hgk
  refine ⟨∑ i ∈ Finset.range (k + 1), k.choose i * |A i| * |B (k - i)|, fun t x ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le (hf t) (hg t) x le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  -- The `i`-th Leibniz term carries `D^i f` and `D^(k - i) g`, whose orders add up to
  -- `a + b - k`.
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hw : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hexp : (1 + ‖x‖ ^ 2) ^ ((a - i) / 2) * (1 + ‖x‖ ^ 2) ^ ((b - (k - i : ℕ)) / 2) =
      (1 + ‖x‖ ^ 2) ^ ((a + b - k) / 2) := by
    rw [← Real.rpow_add hw, Nat.cast_sub hik]
    ring_nf
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (k - i) (g t) x‖
      ≤ k.choose i * (|A i| * (1 + ‖x‖ ^ 2) ^ ((a - i) / 2)) *
          (|B (k - i)| * (1 + ‖x‖ ^ 2) ^ ((b - (k - i : ℕ)) / 2)) := by
        gcongr
        · exact (hA i hik t x).trans (by gcongr; exact le_abs_self _)
        · exact (hB (k - i) (Nat.sub_le k i) t x).trans (by gcongr; exact le_abs_self _)
    _ = k.choose i * |A i| * |B (k - i)| * (1 + ‖x‖ ^ 2) ^ ((a + b - k) / 2) := by
        rw [← hexp]
        ring

/-- **Symbol estimates for powers, uniformly in a parameter.** If the first `k` derivatives of a
family of `C^k` functions with values in a normed algebra satisfy the symbol estimates of order
`a`, with constants independent of the parameter `t`, then the `k`-th derivative of their `N`-th
powers satisfies the estimate of order `N a`. -/
theorem exists_norm_iteratedFDeriv_pow_le_one_add_norm_sq_rpow {ι 𝔸 : Type*} [NormedRing 𝔸]
    [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] {f : ι → E → 𝔸} {k : ℕ} (hf : ∀ t, ContDiff ℝ k (f t))
    {a : ℝ}
    (hfk : ∀ i ≤ k, ∃ C, ∀ t x, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ ((a - i) / 2))
    (N : ℕ) :
    ∃ C, ∀ t x, ‖iteratedFDeriv ℝ k (fun x ↦ f t x ^ N) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ ((N * a - k) / 2) := by
  induction N generalizing k with
  | zero =>
    refine ⟨1, fun t x ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp only [pow_zero, iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero, one_mul]
      positivity
  | succ N ih =>
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_mul_le_one_add_norm_sq_rpow
      (fun t ↦ (hf t).pow N) hf
      (fun i hi ↦ ih (fun t ↦ (hf t).of_le (mod_cast hi)) fun i' hi' ↦ hfk i' (hi'.trans hi))
      hfk
    refine ⟨C, fun t x ↦ ?_⟩
    simp only [pow_succ]
    refine (hC t x).trans_eq ?_
    congr 2
    push_cast
    ring

/-- Rescaling the shifted power: for `ε > 0`,
`(‖x‖ ^ 2 + ε ^ 2) ^ s = ε ^ (2 s) (1 + ‖ε⁻¹ x‖ ^ 2) ^ s`. -/
theorem norm_sq_add_sq_rpow_eq_rpow_mul_one_add_norm_smul_sq_rpow {ε : ℝ} (hε : 0 < ε) (x : E)
    (s : ℝ) : (‖x‖ ^ 2 + ε ^ 2) ^ s = ε ^ (2 * s) * (1 + ‖ε⁻¹ • x‖ ^ 2) ^ s := by
  have h : ‖x‖ ^ 2 + ε ^ 2 = ε ^ 2 * (1 + ‖ε⁻¹ • x‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
    field_simp
    ring
  rw [h, Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hε.le, Real.rpow_two]

end NormedSpace

variable [InnerProductSpace ℝ E]

/-- The bracket power `(1 + ‖x‖ ^ 2) ^ r` is smooth. -/
theorem contDiff_one_add_norm_sq_rpow (r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity

/-- The complex-valued bracket power `(1 + ‖x‖ ^ 2) ^ r` is smooth. -/
theorem contDiff_ofReal_one_add_norm_sq_rpow (r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_one_add_norm_sq_rpow r)

/-- The derivative of `(1 + ‖x‖ ^ 2) ^ r` is `(1 + ‖x‖ ^ 2) ^ (r - 1)` times `2r ⟪x, ·⟫`, in the
strict sense. -/
theorem hasStrictFDerivAt_one_add_norm_sq_rpow (r : ℝ) (x : E) :
    HasStrictFDerivAt (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r)
      ((1 + ‖x‖ ^ 2) ^ (r - 1) • ((2 * r) • innerSL ℝ x)) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).const_add 1).rpow_const (p := r)
    (Or.inl (by positivity))
  convert h using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  ring

/-- The derivative of the bracket power `⟨x⟩ ^ s = (1 + ‖x‖ ^ 2) ^ (s / 2)` has norm at most
`|s| ⟨x⟩ ^ (s - 1)`. -/
theorem norm_fderiv_one_add_norm_sq_rpow_le (s : ℝ) (x : E) :
    ‖fderiv ℝ (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) x‖ ≤ |s| * (1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) := by
  rw [(hasStrictFDerivAt_one_add_norm_sq_rpow (s / 2) x).hasFDerivAt.fderiv, norm_smul, norm_smul,
    innerSL_apply_norm, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs (2 * (s / 2)),
    show 2 * (s / 2) = s by ring]
  -- `‖x‖ ≤ ⟨x⟩`, and `⟨x⟩ ^ (s - 2) ⟨x⟩ = ⟨x⟩ ^ (s - 1)`.
  have hx : ‖x‖ ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  calc (1 + ‖x‖ ^ 2) ^ (s / 2 - 1) * (|s| * ‖x‖)
      ≤ (1 + ‖x‖ ^ 2) ^ (s / 2 - 1) * (|s| * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ = |s| * ((1 + ‖x‖ ^ 2) ^ (s / 2 - 1) * (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
    _ = |s| * (1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) := by
        rw [← Real.rpow_add (by positivity)]
        ring_nf

open scoped InnerProductSpace in
/-- The second derivative of `(1 + ‖x‖ ^ 2) ^ r`:
`D²(1 + ‖x‖ ^ 2) ^ r (h, k) = 2r (1 + ‖x‖ ^ 2) ^ (r - 1) ⟪h, k⟫ +
4r (r - 1) (1 + ‖x‖ ^ 2) ^ (r - 2) ⟪x, h⟫ ⟪x, k⟫`. -/
theorem iteratedFDeriv_two_one_add_norm_sq_rpow_apply (r : ℝ) (x : E) (m : Fin 2 → E) :
    iteratedFDeriv ℝ 2 (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r) x m =
      2 * r * (1 + ‖x‖ ^ 2) ^ (r - 1) * ⟪m 0, m 1⟫_ℝ +
        4 * r * (r - 1) * (1 + ‖x‖ ^ 2) ^ (r - 2) * (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ) := by
  have hderiv : fderiv ℝ (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r) =
      fun x ↦ (1 + ‖x‖ ^ 2) ^ (r - 1) • ((2 * r) • innerSL ℝ) x :=
    funext fun x ↦ (hasStrictFDerivAt_one_add_norm_sq_rpow r x).hasFDerivAt.fderiv
  have h : HasFDerivAt (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (r - 1) • ((2 * r) • innerSL ℝ) x) _ x :=
    (hasStrictFDerivAt_one_add_norm_sq_rpow (r - 1) x).hasFDerivAt.smul
      ((2 * r) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  rw [iteratedFDeriv_two_apply, hderiv, h.fderiv, show r - 1 - 1 = r - 2 by ring]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [innerSL_apply_apply]
  ring

/-- For `r ≠ 0` the second derivative of `(1 + ‖x‖ ^ 2) ^ r` does not vanish at the origin, where
it is `2r ⟪h, k⟫`. -/
theorem iteratedFDeriv_two_one_add_norm_sq_rpow_zero_ne_zero [Nontrivial E] {r : ℝ} (hr : r ≠ 0) :
    iteratedFDeriv ℝ 2 (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r) 0 ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvv := congrArg (fun T ↦ T ![v, v]) h
  simp only [iteratedFDeriv_two_one_add_norm_sq_rpow_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, inner_zero_left, mul_zero, add_zero, norm_zero,
    real_inner_self_eq_norm_sq, zero_apply] at hvv
  rw [zero_pow two_ne_zero, add_zero, Real.one_rpow, mul_one] at hvv
  exact mul_ne_zero (mul_ne_zero two_ne_zero hr) (pow_ne_zero 2 (norm_ne_zero_iff.2 hv)) hvv

/-- The derivatives of `(‖x‖ ^ 2 + ε ^ 2) ^ (r / 2)` are dilates of those of the bracket power
`(1 + ‖x‖ ^ 2) ^ (r / 2)`: for `ε > 0`,
`D^k (‖·‖ ^ 2 + ε ^ 2) ^ (r / 2) (x) = ε ^ (r - k) D^k (1 + ‖·‖ ^ 2) ^ (r / 2) (ε⁻¹ x)`, since
`(‖x‖ ^ 2 + ε ^ 2) ^ (r / 2) = ε ^ r (1 + ‖ε⁻¹ x‖ ^ 2) ^ (r / 2)`. -/
theorem iteratedFDeriv_norm_sq_add_sq_rpow_half {ε : ℝ} (hε : 0 < ε) (r : ℝ) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y : E ↦ (‖y‖ ^ 2 + ε ^ 2) ^ (r / 2)) =
      ε ^ (r - k) • fun x ↦ iteratedFDeriv ℝ k (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (r / 2)) (ε⁻¹ • x) := by
  set u : E → ℝ := fun y ↦ (1 + ‖y‖ ^ 2) ^ (r / 2)
  have hu : ContDiff ℝ k u := contDiff_one_add_norm_sq_rpow _
  have hfun : (fun y : E ↦ (‖y‖ ^ 2 + ε ^ 2) ^ (r / 2)) = fun y ↦ ε ^ r • u (ε⁻¹ • y) := by
    funext y
    rw [norm_sq_add_sq_rpow_eq_rpow_mul_one_add_norm_smul_sq_rpow hε, smul_eq_mul,
      mul_div_cancel₀ _ two_ne_zero]
  funext x
  have hc : ContDiffAt ℝ k (fun y ↦ u (ε⁻¹ • y)) x :=
    (hu.comp (contDiff_const_smul ε⁻¹)).contDiffAt
  rw [hfun, iteratedFDeriv_const_smul_apply' hc, iteratedFDeriv_comp_const_smul ε⁻¹ hu,
    Pi.smul_apply, smul_smul]
  congr 1
  rw [inv_pow, Real.rpow_sub hε, Real.rpow_natCast, div_eq_mul_inv]

/-- The derivative of the power `(‖c ξ‖ ^ 2) ^ μ` of the rescaled norm, away from `c ξ = 0`, is
`μ (‖c ξ‖ ^ 2) ^ (μ - 1)` times `2 c² ⟪ξ, ·⟫`. -/
theorem hasFDerivAt_norm_smul_sq_rpow {c : ℝ} {ξ : E} (hcξ : c • ξ ≠ 0) (μ : ℝ) :
    HasFDerivAt (fun ξ : E ↦ (‖c • ξ‖ ^ 2) ^ μ)
      ((μ * (‖c • ξ‖ ^ 2) ^ (μ - 1)) • ((2 * c ^ 2) • innerSL ℝ ξ)) ξ := by
  have h := ((hasStrictFDerivAt_norm_sq (c • ξ)).hasFDerivAt.comp ξ
    ((hasFDerivAt_id ξ).const_smul c)).rpow_const (p := μ)
      (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.2 hcξ)))
  refine h.congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, inner_smul_left, inner_smul_right,
    smul_eq_mul, nsmul_eq_mul, RCLike.conj_to_real]
  ring

/-- The derivative of the bracket power `(1 + ‖c ξ‖ ^ 2) ^ r` of a rescaled argument is
`(1 + ‖c ξ‖ ^ 2) ^ (r - 1)` times `2 r c² ⟪ξ, ·⟫`. -/
theorem hasFDerivAt_one_add_norm_smul_sq_rpow {c : ℝ} (r : ℝ) (ξ : E) :
    HasFDerivAt (fun ξ : E ↦ (1 + ‖c • ξ‖ ^ 2) ^ r)
      ((1 + ‖c • ξ‖ ^ 2) ^ (r - 1) • ((2 * r * c ^ 2) • innerSL ℝ ξ)) ξ := by
  have h := (hasStrictFDerivAt_one_add_norm_sq_rpow r (c • ξ)).hasFDerivAt.comp ξ
    ((hasFDerivAt_id ξ).const_smul c)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

open Topology in
/-- A power `(‖c ξ‖ ^ 2) ^ μ` of the rescaled norm, homogeneous of degree `2μ`, times a smooth
function vanishing near `0` is smooth, for `c ≠ 0` and every real `μ`. -/
theorem contDiff_norm_smul_sq_rpow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : c ≠ 0) {n : WithTop ℕ∞} {g : E → F} (hg : ContDiff ℝ n g)
    (hg0 : g =ᶠ[𝓝 0] 0) (μ : ℝ) :
    ContDiff ℝ n fun ξ ↦ (‖c • ξ‖ ^ 2) ^ μ • g ξ := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
    filter_upwards [hg0] with η hη
    simp [hη]
  · have hne : ‖c • ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (smul_ne_zero hc hξ))
    exact ((((contDiff_norm_sq ℝ).comp (contDiff_const_smul c)).contDiffAt.rpow_const_of_ne
      hne).smul hg.contDiffAt)

/-- **Derivative bounds for powers of the Japanese bracket.** For every real `r` and every `k`,
`‖D^k (1 + ‖x‖ ^ 2) ^ r‖ ≤ C (1 + ‖x‖ ^ 2) ^ (r - k / 2)`: each derivative of
`(1 + ‖x‖ ^ 2) ^ r` gains a factor `(1 + ‖x‖ ^ 2) ^ (-1 / 2)`. -/
theorem exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (r : ℝ) (k : ℕ) :
    ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ (r - k / 2) := by
  induction k using Nat.strong_induction_on generalizing r with
  | _ k ih =>
  rcases k with _ | k
  · refine ⟨1, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (by positivity)]
    simp
  · -- The derivative is a lower bracket power times a continuous linear map.
    have hderiv : fderiv ℝ (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ r) =
        fun x ↦ (1 + ‖x‖ ^ 2) ^ (r - 1) • ((2 * r) • innerSL ℝ) x :=
      funext fun x ↦ (hasStrictFDerivAt_one_add_norm_sq_rpow r x).hasFDerivAt.fderiv
    obtain ⟨C, hC⟩ := ((2 * r) • innerSL ℝ).exists_norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow
        (contDiff_one_add_norm_sq_rpow (r - 1))
        (ρ := r - 1) fun i hi ↦ ih i (Nat.lt_succ_of_le hi) (r - 1)
    refine ⟨C, fun x ↦ ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, hderiv]
    convert hC x using 3
    push_cast
    ring

/-- **Derivative bounds for a translated bracket power.** For every real `s` and every `k`,
`‖D^k (1 + ‖x + y‖ ^ 2) ^ (s / 2)‖ ≤ A ⟨x⟩ ^ (s - k) ⟨y⟩ ^ (|s| + k)`, where
`⟨x⟩ = (1 + ‖x‖ ^ 2) ^ (1 / 2)`, with `A` independent of `x` and of the translation `y`: the
derivative bounds at `x + y`, moved to `x` by Peetre's inequality. -/
theorem exists_norm_iteratedFDeriv_one_add_norm_add_sq_rpow_le (s : ℝ) (k : ℕ) :
    ∃ A, 0 ≤ A ∧ ∀ x y : E,
      ‖iteratedFDeriv ℝ k (fun x ↦ (1 + ‖x + y‖ ^ 2) ^ (s / 2)) x‖ ≤
        A * (1 + ‖x‖ ^ 2) ^ ((s - k) / 2) * (1 + ‖y‖ ^ 2) ^ ((|s| + k) / 2) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) k
  refine ⟨max C 0 * 2 ^ ((|s| + k) / 2), by positivity, fun x y ↦ ?_⟩
  rw [iteratedFDeriv_comp_add_right' (f := fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2))]
  have hP := one_add_norm_add_sq_rpow_le_mul (s - k) x y
  have habs : |s - k| ≤ |s| + k := by
    calc |s - k| ≤ |s| + |(k : ℝ)| := abs_sub _ _
      _ = |s| + k := by rw [Nat.abs_cast]
  have h2 : (2 : ℝ) ^ (|s - k| / 2) ≤ 2 ^ ((|s| + k) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hy : (1 + ‖y‖ ^ 2) ^ (|s - k| / 2) ≤ (1 + ‖y‖ ^ 2) ^ ((|s| + k) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖y‖]) (by linarith)
  calc _ ≤ C * (1 + ‖x + y‖ ^ 2) ^ (s / 2 - k / 2) := hC _
    _ ≤ max C 0 * (1 + ‖x + y‖ ^ 2) ^ ((s - k) / 2) := by
        rw [show s / 2 - (k : ℝ) / 2 = (s - k) / 2 by ring]
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * (2 ^ (|s - k| / 2) * (1 + ‖x‖ ^ 2) ^ ((s - k) / 2) *
          (1 + ‖y‖ ^ 2) ^ (|s - k| / 2)) := by gcongr
    _ ≤ max C 0 * (2 ^ ((|s| + k) / 2) * (1 + ‖x‖ ^ 2) ^ ((s - k) / 2) *
          (1 + ‖y‖ ^ 2) ^ ((|s| + k) / 2)) := by gcongr
    _ = _ := by ring

/-- **The complex Bessel weight is a symbol.** The complex-valued bracket power
`(1 + ‖x‖ ^ 2) ^ (s / 2)` satisfies the symbol estimates of order `s`:
`‖D^k (1 + ‖x‖ ^ 2) ^ (s / 2)‖ ≤ C (1 + ‖x‖ ^ 2) ^ ((s - k) / 2)`. It is the symbol of the Bessel
potential of order `s`. -/
theorem exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le (s : ℝ) (k : ℕ) :
    ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ k (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ ((s - k) / 2) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) (s / 2) k
  refine ⟨C, fun x ↦ ?_⟩
  calc _ = ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)) x‖ :=
        Complex.ofRealLI.norm_iteratedFDeriv_comp_left
          (contDiff_one_add_norm_sq_rpow (s / 2)).contDiffAt le_rfl
    _ ≤ _ := (hC x).trans_eq (by rw [sub_div])

/-- **Bracket powers of negative order absorb polynomial weights.** If `k + s ≤ 0`, every
derivative of the complex Bessel weight `(1 + ‖x‖ ^ 2) ^ (s / 2)` stays bounded after
multiplication by `‖x‖ ^ k`: `‖x‖ ^ k ‖D^i (1 + ‖x‖ ^ 2) ^ (s / 2)‖ ≤ C` for all `x`. -/
theorem exists_norm_pow_mul_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le {k : ℕ}
    {s : ℝ} (hks : k + s ≤ 0) (i : ℕ) :
    ∃ C, ∀ x : E, ‖x‖ ^ k *
      ‖iteratedFDeriv ℝ i (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le (E := E) s i
  refine ⟨|C|, fun x ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  have hx : ‖x‖ ^ k ≤ (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) := by
    simpa only [abs_norm, Real.rpow_natCast] using
      Real.abs_rpow_le_one_add_sq_rpow ‖x‖ k.cast_nonneg
  have hexp : (k : ℝ) / 2 + (s - i) / 2 ≤ 0 := by
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    linarith
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ i (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) x‖
      ≤ (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) * (|C| * (1 + ‖x‖ ^ 2) ^ ((s - i) / 2)) :=
        mul_le_mul hx ((hC x).trans (by gcongr; exact le_abs_self _)) (norm_nonneg _)
          (by positivity)
    _ = |C| * (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2 + (s - i) / 2) := by
        rw [Real.rpow_add (by positivity)]
        ring
    _ ≤ |C| * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos h1 hexp) (abs_nonneg _)
    _ = |C| := mul_one _

/-- **Derivative bounds for a linear function times a bracket power.** For every `v`, every real
`r` and every `k`, `‖D^k (⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ r)‖ ≤ C (1 + ‖x‖ ^ 2) ^ (r + 1 / 2 - k / 2)`. -/
theorem exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le (v : E) (r : ℝ) (k : ℕ) :
    ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ k (fun x : E ↦ inner ℝ x v * (1 + ‖x‖ ^ 2) ^ r) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ (r + 1 / 2 - k / 2) := by
  have hfun : (fun x : E ↦ inner ℝ x v * (1 + ‖x‖ ^ 2) ^ r) =
      fun x ↦ (1 + ‖x‖ ^ 2) ^ r • innerSL ℝ v x := by
    ext x
    rw [innerSL_apply_apply, real_inner_comm, smul_eq_mul, mul_comm]
  rw [hfun]
  exact (innerSL ℝ v).exists_norm_iteratedFDeriv_smul_le_one_add_norm_sq_rpow
    (contDiff_one_add_norm_sq_rpow r)
    fun i _ ↦ exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le r i

/-- **Bounded derivatives of a linear function times a bracket power.** For `r ≤ -1 / 2`, the
function `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ r` has bounded derivatives of every order. At `r = -1 / 2` it is
the directional derivative of the Japanese bracket `(1 + ‖x‖ ^ 2) ^ (1 / 2)`. -/
theorem exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le_of_le_neg_half (v : E)
    {r : ℝ} (hr : r ≤ -(1 / 2)) (k : ℕ) :
    ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ k (fun x : E ↦ inner ℝ x v * (1 + ‖x‖ ^ 2) ^ r) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le v r k
  refine ⟨max C 0, fun x ↦ (hC x).trans ?_⟩
  have h0 : 0 ≤ (1 + ‖x‖ ^ 2) ^ (r + 1 / 2 - k / 2 : ℝ) := by positivity
  have h1 : (1 + ‖x‖ ^ 2) ^ (r + 1 / 2 - k / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg x])
      (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) h0).trans
    (mul_le_of_le_one_right (le_max_right C 0) h1)

/-- **Derivative bounds for a rescaled bracket power.** For `c ≠ 0`, every real `r` and every
`k`, `‖D^k (1 + ‖c x‖ ^ 2) ^ r‖ ≤ C (1 + ‖x‖ ^ 2) ^ (r - k / 2)`. -/
theorem exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le {c : ℝ} (hc : c ≠ 0) (r : ℝ)
    (k : ℕ) :
    ∃ C, ∀ x : E, ‖iteratedFDeriv ℝ k (fun x : E ↦ (1 + ‖c • x‖ ^ 2) ^ r) x‖ ≤
      C * (1 + ‖x‖ ^ 2) ^ (r - k / 2) := by
  set f : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ r
  have hf : ContDiff ℝ k f := contDiff_one_add_norm_sq_rpow r
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_rpow_le (E := E) r k
  obtain ⟨K, hK⟩ := exists_one_add_norm_smul_sq_rpow_le (E := E) hc (r - k / 2)
  refine ⟨|c| ^ k * max C 0 * K, fun x ↦ ?_⟩
  -- The `k`-th derivative of `x ↦ f (c • x)` is `c ^ k` times that of `f` at `c • x`.
  rw [iteratedFDeriv_comp_const_smul c hf, norm_smul, norm_pow, Real.norm_eq_abs]
  calc |c| ^ k * ‖iteratedFDeriv ℝ k f (c • x)‖
      ≤ |c| ^ k * (max C 0 * (1 + ‖c • x‖ ^ 2) ^ (r - k / 2)) := by
        gcongr
        exact (hC (c • x)).trans (by gcongr; exact le_max_left _ _)
    _ ≤ |c| ^ k * (max C 0 * (K * (1 + ‖x‖ ^ 2) ^ (r - k / 2))) := by
        gcongr
        exact hK x
    _ = |c| ^ k * max C 0 * K * (1 + ‖x‖ ^ 2) ^ (r - k / 2) := by ring

/-- **The regularized distance has bounded derivatives.** For `b > 0` and every order `n`, the
derivatives of `t ↦ √(b + ‖t - a‖²)` of orders `1` through `n` are bounded by one constant,
uniformly in the center `a`. -/
theorem exists_forall_norm_iteratedFDeriv_sqrt_add_norm_sub_sq_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ M, ∀ (a z : E) (j : ℕ), 1 ≤ j → j ≤ n →
      ‖iteratedFDeriv ℝ j (fun t ↦ √(b + ‖t - a‖ ^ 2)) z‖ ≤ M := by
  -- `√(b + ‖t‖²) = √b (1 + ‖(√b)⁻¹ t‖²) ^ (1 / 2)`, whose `j`-th derivative is
  -- `O((1 + ‖t‖²) ^ ((1 - j) / 2))`, bounded for `j ≥ 1`.
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have heq : (fun t : E ↦ √(b + ‖t‖ ^ 2)) =
      fun t ↦ √b • (1 + ‖(√b)⁻¹ • t‖ ^ 2) ^ (1 / 2 : ℝ) := by
    funext t
    rw [smul_eq_mul, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hb.le, norm_smul]
    congr 1
    simp [mul_pow, Real.sq_sqrt hb.le, abs_of_pos hsb]
    field_simp
  choose C hC using fun j : Fin (n + 1) ↦
    exists_norm_iteratedFDeriv_one_add_norm_smul_sq_rpow_le (E := E) (inv_ne_zero hsb.ne')
      (1 / 2) j
  refine ⟨√b * ∑ j, |C j|, fun a z j hj hjn ↦ ?_⟩
  have hg : ContDiff ℝ j fun t : E ↦ (1 + ‖(√b)⁻¹ • t‖ ^ 2) ^ (1 / 2 : ℝ) :=
    (contDiff_one_add_norm_sq_rpow (1 / 2)).comp (contDiff_const_smul _)
  rw [iteratedFDeriv_comp_sub (f := fun t : E ↦ √(b + ‖t‖ ^ 2)), heq,
    iteratedFDeriv_const_smul_apply' hg.contDiffAt, norm_smul, Real.norm_of_nonneg hsb.le]
  gcongr
  -- The bracket power of order `1 - j ≤ 0` is at most one.
  have hw : (1 + ‖z - a‖ ^ 2) ^ (1 / 2 - (j : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
      (by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith)
  calc ‖iteratedFDeriv ℝ j (fun t : E ↦ (1 + ‖(√b)⁻¹ • t‖ ^ 2) ^ (1 / 2 : ℝ)) (z - a)‖
      ≤ C ⟨j, by omega⟩ * (1 + ‖z - a‖ ^ 2) ^ (1 / 2 - (j : ℝ) / 2) := hC ⟨j, by omega⟩ (z - a)
    _ ≤ |C ⟨j, by omega⟩| * 1 := by
        gcongr
        · exact le_abs_self _
    _ ≤ ∑ j, |C j| := by
        rw [mul_one]
        exact Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ _)

end TauCeti
