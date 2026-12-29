/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.NumericalAnalysis.InformationComplexity.MinimalError
public import TauCeti.NumericalAnalysis.InformationComplexity.Tractability
import Mathlib.Analysis.PSeries
import Mathlib.Order.Interval.Set.Nat

/-!
# Tractability of linear problems: the tail-constant criterion

Let `S d : E d →L[ℝ] G d` be a family of bounded linear operators, one for each dimension `d`, and
let `n(d, ε)` (`TauCeti.linearComplexity`) be the absolute-error information complexity of `S d`
on the unit ball with all continuous linear functionals as information. In the one-based
eigenvalues `λ_{d,j} = a_{j-1}(S d)²`, where `aₙ` is the zero-based approximation number
`ContinuousLinearMap.singularValue`, the tail constant (`TauCeti.tailConstant`) is

`C₂ = sup_{d ≥ 1} (∑_{j ≥ ⌈C₁ d^{q₁}⌉} λ_{d,j}^τ)^{1/τ} d^{-q₂}`.

The problem is polynomially tractable exactly when `C₂ < ∞` for some `C₁ > 0`, `q₁, q₂ ≥ 0` and
`τ > 0`, and strongly polynomially tractable exactly when this holds with `q₁ = q₂ = 0`; then
`n(d, ε) ≤ (C₁ + C₂^τ) d^{max q₁ (q₂ τ)} ε^{-2τ}` for `ε ∈ (0, 1]` and `d ≥ 1`.

The upper bound is a Chebyshev-type count
(`ContinuousLinearMap.informationComplexity_closedBall_mul_rpow_le`): since `aₘ(S) < ε` already
gives `n(ε) ≤ m`, the complexity is at most the number `k` of indices below the tail plus the
number of tail indices with `aⱼ(S) ≥ ε`, and the latter is at most `ε^{-r} ∑_{j ≥ k} aⱼ(S)^r`.
For the converse, a bound `n(d, ε) ≤ C d^q ε^{-p}` forces `aₙ(S d)^p (n + 1) ≤ C d^q` as soon as
`C d^q < n + 1`, because `n(d, ε) ≤ n` implies `aₙ(S d) ≤ ε`; with `τ = p` the tail terms are then
at most `(C d^q)² (j + 1)^{-2}`, a convergent series.

Neither compactness nor nonvanishing of the operators `S d` is assumed, and the domains need not
be complete: `aₙ(S) < ε` gives `n(ε) ≤ n` for every bounded operator, so the upper bound holds
between seminormed spaces, and the converse only uses `aₙ(S) ≤ ε` whenever `n(ε) ≤ n`, which holds
on inner product spaces.

## Main definitions

* `TauCeti.linearComplexity S d ε`: the information complexity `n(d, ε)` of `S d` on the unit ball
  with all continuous linear functionals.
* `TauCeti.tailConstant S C₁ q₁ q₂ τ`: the tail constant `C₂`, in `ℝ≥0∞`.

## Main results

* `ContinuousLinearMap.informationComplexity_closedBall_mul_rpow_le`: for `r ≥ 0`,
  `n(ε) ε^r ≤ k ε^r + ∑_{j ≥ k} aⱼ(S)^r`.
* `TauCeti.linearComplexity_le_of_tailConstant`: the bound
  `n(d, ε) ≤ (C₁ + C₂^τ) d^{max q₁ (q₂ τ)} ε^{-2τ}`.
* `TauCeti.isPolynomiallyTractable_iff_tailConstant`: polynomial tractability holds exactly when
  `tailConstant S C₁ q₁ q₂ τ < ⊤` for some `C₁ > 0`, `q₁, q₂ ≥ 0` and `τ > 0`.
* `TauCeti.isStronglyPolynomiallyTractable_iff_tailConstant`: strong polynomial tractability holds
  exactly when `tailConstant S C₁ 0 0 τ < ⊤` for some `C₁ > 0` and `τ > 0`.

## References

* E. Novak and H. Wozniakowski, *Tractability of Multivariate Problems, Volume I: Linear
  Information*, EMS Tracts in Mathematics 6, European Mathematical Society, 2008, Theorem 5.1,
  p. 157.
-/

public section

noncomputable section

open Metric Set
open scoped ENNReal NNReal

namespace ContinuousLinearMap

variable {E G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup G]
  [NormedSpace ℝ G]

open TauCeti in
/-- **Chebyshev bound for the information complexity.** For `r ≥ 0` and every `k`, the
information complexity of `S` on the unit ball satisfies
`n(ε) ε^r ≤ k ε^r + ∑_{j ≥ k} aⱼ(S)^r`. For `0 < ε < ⊤` this reads
`n(ε) ≤ k + ε^{-r} ∑_{j ≥ k} aⱼ(S)^r`. -/
theorem informationComplexity_closedBall_mul_rpow_le (S : E →L[ℝ] G) (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (ε : ℝ≥0∞) :
    (informationComplexity S (closedBall 0 1) univ ε : ℝ≥0∞) * ε ^ r ≤
      k * ε ^ r + ∑' j, if k ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0 := by
  set T := ∑' j, if k ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0
  -- The tail indices with `ε ≤ aⱼ(S)` number at most `ε^{-r} T`.
  set B := {j : ℕ | k ≤ j ∧ ε ≤ S.singularValue j}
  have hB : B.encard * ε ^ r ≤ T := by
    calc B.encard * ε ^ r = ∑' _ : B, ε ^ r := (ENNReal.tsum_set_const B _).symm
      _ ≤ ∑' j : B, if k ≤ j.val then (S.singularValue j.val : ℝ≥0∞) ^ r else 0 :=
          tsum_le_tsum fun j ↦ by
            simpa only [j.property.1, ↓reduceIte] using ENNReal.rpow_le_rpow j.property.2 hr
      _ ≤ T := tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun j : ℕ ↦ if k ≤ j then (S.singularValue j : ℝ≥0∞) ^ r else 0
  rcases B.finite_or_infinite with hfin | hinf
  · -- By antitonicity, `a_{k + #B}(S) < ε`, so `k + #B` functionals suffice.
    have hlt : (S.singularValue (k + B.ncard) : ℝ≥0∞) < ε := by
      by_contra! hle
      have hsub : Icc k (k + B.ncard) ⊆ B := fun j hj ↦
        ⟨hj.1, hle.trans (ENNReal.coe_le_coe.2 (S.antitone_singularValue hj.2))⟩
      have := ncard_le_ncard hsub hfin
      rw [ncard_Icc_nat] at this
      omega
    have hn := ENat.toENNReal_le.2 (S.informationComplexity_closedBall_le_of_singularValue_lt hlt)
    rw [ENat.toENNReal_coe, Nat.cast_add] at hn
    calc (informationComplexity S (closedBall 0 1) univ ε : ℝ≥0∞) * ε ^ r
        ≤ (k + B.ncard) * ε ^ r := mul_le_mul_left hn _
      _ = k * ε ^ r + B.encard * ε ^ r := by
          rw [add_mul, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
      _ ≤ k * ε ^ r + T := add_le_add_right hB _
  · -- Infinitely many tail indices with `ε ≤ aⱼ(S)` force `T = ⊤` unless `ε ^ r = 0`.
    rcases eq_or_ne (ε ^ r) 0 with h0 | h0
    · simp [h0]
    · have hT : T = ⊤ := top_unique (by simpa [hinf.encard_eq, ENNReal.top_mul h0] using hB)
      simp [hT]

end ContinuousLinearMap

namespace TauCeti

/-- For `d ≥ 1`, the power `(d : ℝ≥0∞) ^ q` is the real power `d ^ q`, cast to `ℝ≥0∞`. -/
private theorem natCast_rpow_eq_ofReal {d : ℕ} (hd : 1 ≤ d) (q : ℝ) :
    (d : ℝ≥0∞) ^ q = ENNReal.ofReal ((d : ℝ) ^ q) := by
  rw [← ENNReal.ofReal_natCast d, ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hd)]

section Definitions

variable {E G : ℕ → Type*} [∀ d, SeminormedAddCommGroup (E d)] [∀ d, NormedSpace ℝ (E d)]
  [∀ d, SeminormedAddCommGroup (G d)] [∀ d, NormedSpace ℝ (G d)]

/-- The absolute-error information complexity `n(d, ε)` of a family of bounded linear operators
`S d`, each on the unit ball of its domain, with all continuous linear functionals as
information. -/
def linearComplexity (S : ∀ d, E d →L[ℝ] G d) (d : ℕ) (ε : ℝ) : ℕ∞ :=
  informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε)

/-- The tail constant `C₂ = sup_{d ≥ 1} (∑_{j ≥ ⌈C₁ d^{q₁}⌉} λ_{d,j}^τ)^{1/τ} d^{-q₂}` of a family
of bounded linear operators `S d`, in `ℝ≥0∞`, with the one-based eigenvalues
`λ_{d,j} = a_{j-1}(S d)²` of the zero-based approximation numbers `aₙ`. -/
def tailConstant (S : ∀ d, E d →L[ℝ] G d) (C₁ q₁ q₂ τ : ℝ) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (_ : 1 ≤ d),
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂)

variable {S : ∀ d, E d →L[ℝ] G d}

/-- The defining formula of `TauCeti.linearComplexity`. -/
theorem linearComplexity_def (S : ∀ d, E d →L[ℝ] G d) (d : ℕ) (ε : ℝ) :
    linearComplexity S d ε =
      informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε) := by
  rw [linearComplexity]

/-- The defining formula of `TauCeti.tailConstant`. -/
theorem tailConstant_def (S : ∀ d, E d →L[ℝ] G d) (C₁ q₁ q₂ τ : ℝ) :
    tailConstant S C₁ q₁ q₂ τ = ⨆ (d : ℕ) (_ : 1 ≤ d),
      (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) := by
  rw [tailConstant]

/-- The tail constant is at most `c` exactly when every term `d ≥ 1` of its supremum is. -/
theorem tailConstant_le_iff {C₁ q₁ q₂ τ : ℝ} {c : ℝ≥0∞} :
    tailConstant S C₁ q₁ q₂ τ ≤ c ↔ ∀ d : ℕ, 1 ≤ d →
      (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) ≤ c := by
  rw [tailConstant_def, iSup₂_le_iff]

/-- Every term `d ≥ 1` of the supremum is at most the tail constant. -/
theorem le_tailConstant {C₁ q₁ q₂ τ : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
      ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) ≤
      tailConstant S C₁ q₁ q₂ τ :=
  tailConstant_le_iff.1 le_rfl d hd

/-- For `τ > 0` and `d ≥ 1`, the tail sum `∑_{j ≥ ⌈C₁ d^{q₁}⌉} λ_{d,j}^τ` is at most
`C₂^τ d^{q₂ τ}`, where `C₂` is the tail constant. -/
theorem tsum_le_tailConstant_rpow_mul {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ) {d : ℕ} (hd : 1 ≤ d) :
    (∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
      ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0) ≤
      tailConstant S C₁ q₁ q₂ τ ^ τ * (d : ℝ≥0∞) ^ (q₂ * τ) := by
  set T := ∑' j : ℕ, if ⌈C₁ * (d : ℝ) ^ q₁⌉₊ ≤ j + 1 then
    ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by simp; omega
  have h1 : T ^ (1 / τ) ≤ tailConstant S C₁ q₁ q₂ τ * (d : ℝ≥0∞) ^ q₂ := by
    calc T ^ (1 / τ) = T ^ (1 / τ) * (d : ℝ≥0∞) ^ (-q₂) * (d : ℝ≥0∞) ^ q₂ := by
          rw [mul_assoc, ← ENNReal.rpow_add _ _ hd0 (ENNReal.natCast_ne_top d), neg_add_cancel,
            ENNReal.rpow_zero, mul_one]
      _ ≤ tailConstant S C₁ q₁ q₂ τ * (d : ℝ≥0∞) ^ q₂ := mul_le_mul_left (le_tailConstant hd) _
  calc T = (T ^ (1 / τ)) ^ τ := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hτ.ne', ENNReal.rpow_one]
    _ ≤ (tailConstant S C₁ q₁ q₂ τ * (d : ℝ≥0∞) ^ q₂) ^ τ := ENNReal.rpow_le_rpow h1 hτ.le
    _ = tailConstant S C₁ q₁ q₂ τ ^ τ * (d : ℝ≥0∞) ^ (q₂ * τ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hτ.le, ← ENNReal.rpow_mul]

/-- **The tail-constant bound** (Novak–Wozniakowski, Theorem 5.1). For `τ > 0`, `d ≥ 1` and
`ε ∈ (0, 1]`, `n(d, ε) ≤ (C₁ + C₂^τ) d^{max q₁ (q₂ τ)} ε^{-2τ}`, where `C₂` is the tail constant;
the bound is informative when `C₂ < ∞`. -/
theorem linearComplexity_le_of_tailConstant {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ) {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    (linearComplexity S d ε : ℝ≥0∞) ≤
      (ENNReal.ofReal C₁ + tailConstant S C₁ q₁ q₂ τ ^ τ) *
        (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) := by
  set K := ⌈C₁ * (d : ℝ) ^ q₁⌉₊
  set C₂ := tailConstant S C₁ q₁ q₂ τ
  set T := ∑' j : ℕ, if K - 1 ≤ j then ((S d).singularValue j : ℝ≥0∞) ^ (2 * τ) else 0
  set e := ENNReal.ofReal ε ^ (2 * τ)
  have hd1 : (1 : ℝ≥0∞) ≤ d := by exact_mod_cast hd
  -- The indices below the tail number at most `C₁ d^{q₁}`.
  have hK : ((K - 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ q₁ := by
    rw [natCast_rpow_eq_ofReal hd, ← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_natCast]
    rcases le_or_gt (C₁ * (d : ℝ) ^ q₁) 0 with hle | hpos
    · simp [K, Nat.ceil_eq_zero.2 hle]
    · have := Nat.ceil_le_floor_add_one (C₁ * (d : ℝ) ^ q₁)
      exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.2 (by omega)).trans (Nat.floor_le hpos.le))
  -- The tail sum is at most `C₂^τ d^{q₂ τ}`.
  have hT : T ≤ C₂ ^ τ * (d : ℝ≥0∞) ^ (q₂ * τ) := by
    simpa only [T, Nat.sub_le_iff_le_add] using tsum_le_tailConstant_rpow_mul (S := S) (C₁ := C₁)
      (q₁ := q₁) (q₂ := q₂) hτ hd
  -- The Chebyshev count, divided by `e = ε^{2τ}`.
  have he0 : e ≠ 0 := by simp [e, ENNReal.rpow_eq_zero_iff, hε.1]
  have he : e ≠ ⊤ := by simp [e, ENNReal.rpow_eq_top_iff, hτ.le]
  have hinv : ENNReal.ofReal (ε ^ (-2 * τ)) = e⁻¹ := by
    rw [neg_mul, ← ENNReal.ofReal_rpow_of_pos hε.1, ENNReal.rpow_neg]
  have hn : (linearComplexity S d ε : ℝ≥0∞) ≤ (K - 1 : ℕ) + T * ENNReal.ofReal (ε ^ (-2 * τ)) := by
    have h := (S d).informationComplexity_closedBall_mul_rpow_le (K - 1) (by positivity : 0 ≤ 2 * τ)
      (ENNReal.ofReal ε)
    rw [hinv, linearComplexity_def]
    calc (informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε) : ℝ≥0∞)
        = informationComplexity (S d) (closedBall 0 1) univ (ENNReal.ofReal ε) * e * e⁻¹ := by
          rw [ENNReal.mul_inv_cancel_right he0 he]
      _ ≤ ((K - 1 : ℕ) * e + T) * e⁻¹ := mul_le_mul_left h _
      _ = (K - 1 : ℕ) + T * e⁻¹ := by rw [add_mul, ENNReal.mul_inv_cancel_right he0 he]
  have hε1 : 1 ≤ ENNReal.ofReal (ε ^ (-2 * τ)) := ENNReal.one_le_ofReal.2
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 (by linarith))
  have hM₁ : (d : ℝ≥0∞) ^ q₁ ≤ (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) :=
    ENNReal.rpow_le_rpow_of_exponent_le hd1 (le_max_left _ _)
  have hM₂ : (d : ℝ≥0∞) ^ (q₂ * τ) ≤ (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) :=
    ENNReal.rpow_le_rpow_of_exponent_le hd1 (le_max_right _ _)
  calc (linearComplexity S d ε : ℝ≥0∞)
      ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ q₁ +
          C₂ ^ τ * (d : ℝ≥0∞) ^ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) := by
        refine hn.trans ?_
        gcongr
    _ ≤ ENNReal.ofReal C₁ * (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) +
          C₂ ^ τ * (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) := by
        refine add_le_add ?_ (mul_le_mul_left (mul_le_mul_right hM₂ _) _)
        exact (mul_le_mul_right hM₁ _).trans (le_mul_of_one_le_right' hε1)
    _ = (ENNReal.ofReal C₁ + C₂ ^ τ) *
          (d : ℝ≥0∞) ^ max q₁ (q₂ * τ) * ENNReal.ofReal (ε ^ (-2 * τ)) := by ring

/-- With a finite tail constant `C₂`, the tail-constant bound in the real-valued form of the
tractability definitions: `n(d, ε) ≤ (C₁ + C₂^τ) d^{max q₁ (q₂ τ)} ε^{-2τ}` in `ℝ`. -/
private theorem linearComplexity_le_ofReal_of_tailConstant_ne_top {C₁ q₁ q₂ τ : ℝ} (hτ : 0 < τ)
    (hC₂ : tailConstant S C₁ q₁ q₂ τ ≠ ⊤) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    (linearComplexity S d ε : ℝ≥0∞) ≤ ENNReal.ofReal
      ((ENNReal.ofReal C₁ + tailConstant S C₁ q₁ q₂ τ ^ τ).toReal * (d : ℝ) ^ max q₁ (q₂ * τ) *
        ε ^ (-(2 * τ))) := by
  have hc : ENNReal.ofReal C₁ + tailConstant S C₁ q₁ q₂ τ ^ τ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.rpow_ne_top_of_nonneg hτ.le hC₂⟩
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hc, ← natCast_rpow_eq_ofReal hd, ← neg_mul]
  exact linearComplexity_le_of_tailConstant hτ hd hε

end Definitions

section Criteria

/-- A complexity bound `n(ε) ≤ B ε^{-p}` on `(0, 1)` forces `aₙ(S)^p (n + 1) ≤ B` once
`B < n + 1`, since `aₙ(S) > ε` gives `n(ε) ≥ n + 1`; squared, `aₙ(S)^{2p} ≤ B² (n + 1)^{-2}`. -/
private theorem rpow_singularValue_le {H F : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (S : H →L[ℝ] F)
    {B p : ℝ} (hB : 0 ≤ B) (hp : 0 < p)
    (h : ∀ ε ∈ Ioo (0 : ℝ) 1, (informationComplexity S (closedBall 0 1) univ
      (ENNReal.ofReal ε) : ℝ≥0∞) ≤ ENNReal.ofReal (B * ε ^ (-p)))
    {n : ℕ} (hn : B < n + 1) :
    (S.singularValue n : ℝ≥0∞) ^ (2 * p) ≤
      ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  set a : ℝ := (S.singularValue n : ℝ)
  have ha : 0 ≤ a := NNReal.coe_nonneg _
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set t := B / (n + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one hn1).2 hn
  suffices hap : a ^ p ≤ t by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg ha (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm 2 p, Real.rpow_mul ha, Real.rpow_two]
    calc (a ^ p) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hap 2
      _ = B ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by rw [div_pow, div_eq_mul_one_div]
  by_contra! hlt
  -- Test the bound at a point `ε` with `t^{1/p} < ε < min a 1`.
  set u := t ^ p⁻¹
  have hu0 : 0 ≤ u := by positivity
  have hua : u < a := by
    have := Real.rpow_lt_rpow ht0 hlt (inv_pos.2 hp)
    rwa [Real.rpow_rpow_inv ha hp.ne'] at this
  have hu1 : u < 1 := Real.rpow_lt_one ht0 ht1 (inv_pos.2 hp)
  obtain ⟨ε, huε, hεm⟩ := exists_between (lt_min hua hu1)
  obtain ⟨hεa, hε1⟩ := lt_min_iff.1 hεm
  have hε0 : 0 < ε := hu0.trans_lt huε
  have htε : t < ε ^ p := by
    simpa only [u, Real.rpow_inv_rpow ht0 hp.ne'] using Real.rpow_lt_rpow hu0 huε hp
  -- So `B ε^{-p} < n + 1`, hence `n(ε) ≤ n` and `a ≤ ε`, a contradiction.
  have hBε : B * ε ^ (-p) < n + 1 := by
    rw [Real.rpow_neg hε0.le, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hn1).1 htε
    linarith
  have hc : informationComplexity S (closedBall 0 1) univ (ENNReal.ofReal ε) ≤ n := by
    have hlt' : informationComplexity S (closedBall 0 1) univ (ENNReal.ofReal ε) < n + 1 := by
      exact_mod_cast (h ε ⟨hε0, hε1⟩).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hBε)
    exact (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).1 hlt'
  have haε := S.singularValue_le_of_informationComplexity_closedBall_le hc
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hε0.le] at haε
  linarith

variable {E G : ℕ → Type*} [∀ d, NormedAddCommGroup (E d)] [∀ d, InnerProductSpace ℝ (E d)]
  [∀ d, SeminormedAddCommGroup (G d)] [∀ d, NormedSpace ℝ (G d)]

/-- A bound `n(d, ε) ≤ C d^q ε^{-p}` with `p > 0` makes the tail constant with `C₁ = C + 1`,
`q₁ = q`, `q₂ = 2q / p` and `τ = p` finite: on the tail, `λ_{d,j}^p ≤ (C d^q)² j^{-2}`. -/
private theorem tailConstant_ne_top_of_forall_le {S : ∀ d, E d →L[ℝ] G d} {C p q : ℝ}
    (hC : 0 ≤ C) (hp : 0 < p)
    (h : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Ioo (0 : ℝ) 1,
      (linearComplexity S d ε : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ q * ε ^ (-p))) :
    tailConstant S (C + 1) q (2 * q / p) p ≠ ⊤ := by
  set Z : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2)
  have hZ : Z ≠ ⊤ := by
    have hsum : Summable fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2 := by
      simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    have hZ' : Z = ENNReal.ofReal (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
    rw [hZ']
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((C ^ 2) ^ (1 / p)) * Z ^ (1 / p))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hZ))
    (tailConstant_le_iff.2 fun d hd ↦ ?_)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set B := C * (d : ℝ) ^ q
  have hB : 0 ≤ B := by positivity
  -- Each tail term is at most `B² (j + 1)^{-2}`.
  have hterm : ∀ j : ℕ, (if ⌈(C + 1) * (d : ℝ) ^ q⌉₊ ≤ j + 1 then
      ((S d).singularValue j : ℝ≥0∞) ^ (2 * p) else 0) ≤
        ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    split_ifs with hj
    · have hBj : B < j + 1 := by
        have h1 : (C + 1) * (d : ℝ) ^ q ≤ j + 1 := by exact_mod_cast Nat.ceil_le.1 hj
        have : B < (C + 1) * (d : ℝ) ^ q := by
          simp only [B]
          nlinarith [Real.rpow_pos_of_pos hd0 q]
        linarith
      exact rpow_singularValue_le (S d) hB hp (h d hd) hBj
    · exact zero_le
  have key : (B ^ 2) ^ (1 / p) * (d : ℝ) ^ (-(2 * q / p)) = (C ^ 2) ^ (1 / p) := by
    have hdq : ((d : ℝ) ^ q) ^ 2 = (d : ℝ) ^ (2 * q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, Nat.cast_ofNat, mul_comm]
    have hexp : 2 * q * (1 / p) + -(2 * q / p) = 0 := by ring
    rw [mul_pow, hdq, Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_mul hd0.le,
      mul_assoc, ← Real.rpow_add hd0, hexp, Real.rpow_zero, mul_one]
  calc (∑' j : ℕ, if ⌈(C + 1) * (d : ℝ) ^ q⌉₊ ≤ j + 1 then
        ((S d).singularValue j : ℝ≥0∞) ^ (2 * p) else 0) ^ (1 / p) *
          (d : ℝ≥0∞) ^ (-(2 * q / p))
      ≤ (ENNReal.ofReal (B ^ 2) * Z) ^ (1 / p) * (d : ℝ≥0∞) ^ (-(2 * q / p)) := by
        gcongr
        rw [← ENNReal.tsum_mul_left]
        exact tsum_le_tsum hterm
    _ = ENNReal.ofReal ((C ^ 2) ^ (1 / p)) * Z ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), natCast_rpow_eq_ofReal hd,
          mul_right_comm, ← ENNReal.ofReal_mul (by positivity), key]

/-- **Polynomial tractability criterion** (Novak–Wozniakowski, Theorem 5.1). The family `S d` is
polynomially tractable, for the absolute error on unit balls with all continuous linear
functionals, exactly when the tail constant `C₂` is finite for some `C₁ > 0`, `q₁, q₂ ≥ 0` and
`τ > 0`. -/
theorem isPolynomiallyTractable_iff_tailConstant (S : ∀ d, E d →L[ℝ] G d) :
    IsPolynomiallyTractable (linearComplexity S) ↔
      ∃ C₁ q₁ q₂ τ : ℝ, 0 < C₁ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 < τ ∧
        tailConstant S C₁ q₁ q₂ τ ≠ ⊤ := by
  rw [isPolynomiallyTractable_iff]
  constructor
  · rintro ⟨C, p, q, hC, hp, hq, hb⟩
    refine ⟨C + 1, q, 2 * q / (p + 1), p + 1, by linarith, hq, by positivity, by positivity,
      tailConstant_ne_top_of_forall_le hC (by positivity) fun d hd ε hε ↦
        (hb d hd ε hε).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by linarith)) (by positivity)
  · rintro ⟨C₁, q₁, q₂, τ, -, hq₁, -, hτ, hC₂⟩
    exact ⟨_, 2 * τ, max q₁ (q₂ * τ), ENNReal.toReal_nonneg, by positivity, le_max_of_le_left hq₁,
      fun d hd ε hε ↦
        linearComplexity_le_ofReal_of_tailConstant_ne_top hτ hC₂ hd ⟨hε.1, hε.2.le⟩⟩

/-- **Strong polynomial tractability criterion** (Novak–Wozniakowski, Theorem 5.1). The family
`S d` is strongly polynomially tractable, for the absolute error on unit balls with all
continuous linear functionals, exactly when the tail constant `C₂` with `q₁ = q₂ = 0` is finite
for some `C₁ > 0` and `τ > 0`. -/
theorem isStronglyPolynomiallyTractable_iff_tailConstant (S : ∀ d, E d →L[ℝ] G d) :
    IsStronglyPolynomiallyTractable (linearComplexity S) ↔
      ∃ C₁ τ : ℝ, 0 < C₁ ∧ 0 < τ ∧ tailConstant S C₁ 0 0 τ ≠ ⊤ := by
  rw [isStronglyPolynomiallyTractable_iff]
  constructor
  · rintro ⟨C, p, hC, hp, hb⟩
    have h := tailConstant_ne_top_of_forall_le (S := S) (q := 0) hC (by positivity : 0 < p + 1)
      fun d hd ε hε ↦ (hb d hd ε hε).trans (ENNReal.ofReal_le_ofReal (by
        rw [Real.rpow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by linarith)) hC))
    exact ⟨C + 1, p + 1, by linarith, by positivity, by simpa using h⟩
  · rintro ⟨C₁, τ, -, hτ, hC₂⟩
    refine ⟨(ENNReal.ofReal C₁ + tailConstant S C₁ 0 0 τ ^ τ).toReal, 2 * τ,
      ENNReal.toReal_nonneg, by positivity, fun d hd ε hε ↦ ?_⟩
    have h := linearComplexity_le_ofReal_of_tailConstant_ne_top hτ hC₂ hd ⟨hε.1, hε.2.le⟩
    rwa [zero_mul, max_self, Real.rpow_zero, mul_one] at h

end Criteria

end TauCeti
