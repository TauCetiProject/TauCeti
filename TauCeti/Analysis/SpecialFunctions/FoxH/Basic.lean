/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Parameters and kernel of the Fox `H`-function

A parameter set of a Fox `H`-function consists of four lists of pairs `(value, weight)` with
positive weights: `(a_j, α_j)` for `j ≤ n` (`aTop`) and for `j > n` (`aBot`), and `(b_j, β_j)` for
`j ≤ m` (`bTop`) and for `j > m` (`bBot`). Its Mellin–Barnes kernel is

`K(s) = ∏_{j ≤ m} Γ(b_j + β_j s) ∏_{j ≤ n} Γ(1 - a_j - α_j s) /
  (∏_{j > m} Γ(1 - b_j - β_j s) ∏_{j > n} Γ(a_j + α_j s))`,

where the denominator is written with reciprocal Gamma functions, which are entire. The integrand
of the `H`-function is `K(s) e^{-s w}` in the logarithmic variable `w`, with `z = e^w`, so that
no branch of the logarithm enters. At a pole of a numerator factor, `K(s)` has the value `0`, the
value that Mathlib's `Complex.Gamma` takes there.

## Main definitions

* `TauCeti.FoxHParams`: the parameter sets.
* `TauCeti.FoxHParams.foxHKernel`, `TauCeti.FoxHParams.foxHIntegrand`: the kernel `K(s)` and the
  integrand `K(s) e^{-s w}`.
* `TauCeti.FoxHParams.delta`, `TauCeti.FoxHParams.kappa`, `TauCeti.FoxHParams.radius`: the constants
  `Δ` (weights of the numerator factors minus weights of the denominator factors),
  `κ = ∑ β_j - ∑ α_j` and `ρ = ∏ β_j ^ β_j / ∏ α_j ^ α_j`.
* `TauCeti.FoxHParams.verticalExponent`: the exponent
  `γ(σ) = Re (∑ b_j - ∑ a_j) + σ κ + (p - q) / 2` of `|Im s|` in the size of the kernel on the line
  `Re s = σ`, where `p` and `q` are the numbers of pairs `(a_j, α_j)` and `(b_j, β_j)`.
* `TauCeti.FoxHParams.leftPoles`, `TauCeti.FoxHParams.rightPoles`: the poles of the factors
  `Γ(b_j + β_j s)`, `j ≤ m`, and `Γ(1 - a_j - α_j s)`, `j ≤ n`. These are the poles of the
  numerator factors; the kernel can be regular there when a denominator factor has a pole too.
* `TauCeti.FoxHParams.Separated`, `TauCeti.FoxHParams.LineAvoidsPoles`: the two families of poles
  are disjoint, and a vertical line meets neither of them.

## Main results

* `TauCeti.FoxHParams.norm_foxHIntegrand`: `|K(s) e^{-s w}| = |K(s)| exp (Im s Im w - Re s Re w)`.
* `TauCeti.FoxHParams.mem_leftPoles_iff`, `TauCeti.FoxHParams.mem_rightPoles_iff`: the poles are the
  points where the argument of a numerator factor is a nonpositive integer.
* `TauCeti.FoxHParams.foxHKernel_eq_zero_of_mem`,
  `TauCeti.FoxHParams.foxHIntegrand_eq_zero_of_mem`: both functions have the value `0` at the poles.
* `TauCeti.FoxHParams.radius_pos`: the constant `ρ` is positive.
* `TauCeti.FoxHParams.verticalExponent_eq_sum_sub_sum`: `γ(σ)` is the sum of the exponents of the
  single Gamma factors.
* `TauCeti.FoxHParams.verticalExponent_le_max`: `γ` is at most `max (γ u) (γ v)` on `[u, v]`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §2.4, (2.4.1)–(2.4.3), p. 63.
* A. P. Prudnikov, Yu. A. Brychkov and O. I. Marichev, *Integrals and Series*, Vol. 3, Gordon and
  Breach, 1990, 8.3.1.1, pp. 626–627.
* S. B. Yakubovich and Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, Kluwer, 1994, (1.50)–(1.53), p. 7.
-/

public section

noncomputable section

open Complex Set

namespace TauCeti

/-- Parameters of a Fox `H`-function: four lists of pairs `(value, weight)` with positive
weights. -/
@[ext]
structure FoxHParams where
  /-- The pairs `(a_j, α_j)` with `j ≤ n`, of the numerator factors `Γ(1 - a_j - α_j s)`. -/
  aTop : List (ℂ × ℝ)
  /-- The pairs `(a_j, α_j)` with `j > n`, of the denominator factors `Γ(a_j + α_j s)`. -/
  aBot : List (ℂ × ℝ)
  /-- The pairs `(b_j, β_j)` with `j ≤ m`, of the numerator factors `Γ(b_j + β_j s)`. -/
  bTop : List (ℂ × ℝ)
  /-- The pairs `(b_j, β_j)` with `j > m`, of the denominator factors `Γ(1 - b_j - β_j s)`. -/
  bBot : List (ℂ × ℝ)
  /-- All weights are positive. -/
  pos : ∀ x ∈ aTop ++ aBot ++ bTop ++ bBot, 0 < x.2

namespace FoxHParams

variable (P : FoxHParams)

/-! ### The kernel and the integrand -/

/-- The Mellin–Barnes kernel `K(s)` of a parameter set, with reciprocal Gamma functions for the
denominator factors. -/
def foxHKernel (s : ℂ) : ℂ :=
  (P.bTop.map fun x => Gamma (x.1 + x.2 * s)).prod *
    (P.aTop.map fun x => Gamma (1 - x.1 - x.2 * s)).prod *
    (P.bBot.map fun x => (Gamma (1 - x.1 - x.2 * s))⁻¹).prod *
    (P.aBot.map fun x => (Gamma (x.1 + x.2 * s))⁻¹).prod

/-- The defining formula of `TauCeti.FoxHParams.foxHKernel`. -/
theorem foxHKernel_def (s : ℂ) :
    P.foxHKernel s = (P.bTop.map fun x => Gamma (x.1 + x.2 * s)).prod *
      (P.aTop.map fun x => Gamma (1 - x.1 - x.2 * s)).prod *
      (P.bBot.map fun x => (Gamma (1 - x.1 - x.2 * s))⁻¹).prod *
      (P.aBot.map fun x => (Gamma (x.1 + x.2 * s))⁻¹).prod := (rfl)

/-- The Mellin–Barnes integrand `K(s) e^{-s w}` in the logarithmic variable `w`. -/
def foxHIntegrand (w s : ℂ) : ℂ := P.foxHKernel s * cexp (-(s * w))

/-- The defining formula of `TauCeti.FoxHParams.foxHIntegrand`. -/
theorem foxHIntegrand_def (w s : ℂ) :
    P.foxHIntegrand w s = P.foxHKernel s * cexp (-(s * w)) := (rfl)

/-- At `w = 0`, that is `z = 1`, the integrand is the kernel. -/
@[simp]
theorem foxHIntegrand_zero (s : ℂ) : P.foxHIntegrand 0 s = P.foxHKernel s := by
  simp [foxHIntegrand_def]

/-- The modulus of the integrand: `|K(s) e^{-s w}| = |K(s)| exp (-Re s Re w + Im s Im w)`. -/
theorem norm_foxHIntegrand (w s : ℂ) : ‖P.foxHIntegrand w s‖ =
    ‖P.foxHKernel s‖ * Real.exp (-s.re * w.re + s.im * w.im) := by
  rw [foxHIntegrand_def, norm_mul, norm_exp, neg_re, mul_re, neg_sub, neg_mul, neg_add_eq_sub]

/-! ### The constants -/

/-- The constant `Δ`: the weights of the numerator factors minus the weights of the denominator
factors. -/
def delta : ℝ :=
  (P.aTop.map Prod.snd).sum - (P.aBot.map Prod.snd).sum + (P.bTop.map Prod.snd).sum -
    (P.bBot.map Prod.snd).sum

/-- The defining formula of `TauCeti.FoxHParams.delta`. -/
theorem delta_def : P.delta = (P.aTop.map Prod.snd).sum - (P.aBot.map Prod.snd).sum +
    (P.bTop.map Prod.snd).sum - (P.bBot.map Prod.snd).sum := (rfl)

/-- The constant `κ = ∑ β_j - ∑ α_j`. -/
def kappa : ℝ := ((P.bTop ++ P.bBot).map Prod.snd).sum - ((P.aTop ++ P.aBot).map Prod.snd).sum

/-- The defining formula of `TauCeti.FoxHParams.kappa`. -/
theorem kappa_def : P.kappa =
    ((P.bTop ++ P.bBot).map Prod.snd).sum - ((P.aTop ++ P.aBot).map Prod.snd).sum := (rfl)

/-- The constant `ρ = ∏ β_j ^ β_j / ∏ α_j ^ α_j`. -/
def radius : ℝ :=
  ((P.bTop ++ P.bBot).map fun x => x.2 ^ x.2).prod /
    ((P.aTop ++ P.aBot).map fun x => x.2 ^ x.2).prod

/-- The defining formula of `TauCeti.FoxHParams.radius`. -/
theorem radius_def : P.radius = ((P.bTop ++ P.bBot).map fun x => x.2 ^ x.2).prod /
    ((P.aTop ++ P.aBot).map fun x => x.2 ^ x.2).prod := (rfl)

/-- The constant `ρ` is positive. -/
theorem radius_pos : 0 < P.radius := by
  have h (L : List (ℂ × ℝ)) (hL : ∀ x ∈ L, 0 < x.2) : 0 < (L.map fun x => x.2 ^ x.2).prod :=
    List.prod_pos (by simpa using fun a b hab ↦ Real.rpow_pos_of_pos (hL (a, b) hab) b)
  have hP := P.pos
  simp only [List.mem_append] at hP
  exact div_pos (h _ fun x hx ↦ hP x (by rw [List.mem_append] at hx; tauto))
    (h _ fun x hx ↦ hP x (by rw [List.mem_append] at hx; tauto))

/-- The exponent `γ(σ) = Re (∑ b_j - ∑ a_j) + σ κ + (p - q) / 2` of `|Im s|` in the size of the
kernel on the line `Re s = σ`. -/
def verticalExponent (σ : ℝ) : ℝ :=
  (((P.bTop ++ P.bBot).map Prod.fst).sum - ((P.aTop ++ P.aBot).map Prod.fst).sum).re +
    σ * P.kappa + (((P.aTop ++ P.aBot).length : ℝ) - (P.bTop ++ P.bBot).length) / 2

/-- The defining formula of `TauCeti.FoxHParams.verticalExponent`. -/
theorem verticalExponent_def (σ : ℝ) : P.verticalExponent σ =
    (((P.bTop ++ P.bBot).map Prod.fst).sum - ((P.aTop ++ P.aBot).map Prod.fst).sum).re +
      σ * P.kappa + (((P.aTop ++ P.aBot).length : ℝ) - (P.bTop ++ P.bBot).length) / 2 := (rfl)

/-- The exponent `γ` is an affine function of `σ` with slope `κ`. -/
theorem verticalExponent_sub_verticalExponent (σ τ : ℝ) :
    P.verticalExponent σ - P.verticalExponent τ = (σ - τ) * P.kappa := by
  rw [verticalExponent_def, verticalExponent_def]
  ring

/-- On an interval `[u, v]` the exponent `γ` is at most the larger of its values at the
endpoints. -/
theorem verticalExponent_le_max {u v σ : ℝ} (hσ : σ ∈ Icc u v) :
    P.verticalExponent σ ≤ max (P.verticalExponent u) (P.verticalExponent v) := by
  rcases le_total 0 P.kappa with h | h
  · refine le_max_of_le_right (sub_nonneg.1 ?_)
    rw [verticalExponent_sub_verticalExponent]
    exact mul_nonneg (sub_nonneg.2 hσ.2) h
  · refine le_max_of_le_left (sub_nonpos.1 ?_)
    rw [verticalExponent_sub_verticalExponent]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hσ.1) h

/-- The exponent `γ(σ)` is the sum of the Stirling exponents `Re b_j + β_j σ - 1/2` minus the sum of
the exponents `Re a_j + α_j σ - 1/2`. -/
theorem verticalExponent_eq_sum_sub_sum (σ : ℝ) : P.verticalExponent σ =
    ((P.bTop ++ P.bBot).map fun x => x.1.re + x.2 * σ - 1 / 2).sum -
      ((P.aTop ++ P.aBot).map fun x => x.1.re + x.2 * σ - 1 / 2).sum := by
  have h (L : List (ℂ × ℝ)) : (L.map fun x => x.1.re + x.2 * σ - 1 / 2).sum =
      (L.map Prod.fst).sum.re + (L.map Prod.snd).sum * σ - L.length / 2 := by
    have hre : (L.map Prod.fst).sum.re = (L.map fun x => x.1.re).sum := by
      simpa only [List.map_map, coe_reAddGroupHom, Function.comp_def] using
        map_list_sum reAddGroupHom (L.map Prod.fst)
    simp only [sub_eq_add_neg, List.sum_map_add, List.sum_map_mul_right, hre, List.map_const',
      List.sum_replicate, nsmul_eq_mul]
    ring
  rw [h, h, verticalExponent_def, kappa_def, sub_re]
  ring

/-! ### The poles -/

/-- The left poles `-(b_j + k) / β_j`, with `j ≤ m` and `k ∈ ℕ`. -/
def leftPoles : Set ℂ := {s | ∃ x ∈ P.bTop, ∃ k : ℕ, s = -(x.1 + k) / x.2}

/-- The right poles `(1 - a_j + k) / α_j`, with `j ≤ n` and `k ∈ ℕ`. -/
def rightPoles : Set ℂ := {s | ∃ x ∈ P.aTop, ∃ k : ℕ, s = (1 - x.1 + k) / x.2}

variable {P} {s : ℂ}

/-- Membership in the left poles, by the explicit formula `-(b_j + k) / β_j`. -/
@[simp] theorem mem_leftPoles :
    s ∈ P.leftPoles ↔ ∃ x ∈ P.bTop, ∃ k : ℕ, s = -(x.1 + k) / x.2 := Iff.rfl

/-- Membership in the right poles, by the explicit formula `(1 - a_j + k) / α_j`. -/
@[simp] theorem mem_rightPoles :
    s ∈ P.rightPoles ↔ ∃ x ∈ P.aTop, ∃ k : ℕ, s = (1 - x.1 + k) / x.2 :=
  Iff.rfl

/-- The weights of the numerator factors `Γ(1 - a_j - α_j s)` are positive. -/
@[grind →] theorem pos_of_mem_aTop {x : ℂ × ℝ} (hx : x ∈ P.aTop) : 0 < x.2 := P.pos x (by simp [hx])

/-- The weights of the denominator factors `Γ(a_j + α_j s)` are positive. -/
@[grind →] theorem pos_of_mem_aBot {x : ℂ × ℝ} (hx : x ∈ P.aBot) : 0 < x.2 := P.pos x (by simp [hx])

/-- The weights of the numerator factors `Γ(b_j + β_j s)` are positive. -/
@[grind →] theorem pos_of_mem_bTop {x : ℂ × ℝ} (hx : x ∈ P.bTop) : 0 < x.2 := P.pos x (by simp [hx])

/-- The weights of the denominator factors `Γ(1 - b_j - β_j s)` are positive. -/
@[grind →] theorem pos_of_mem_bBot {x : ℂ × ℝ} (hx : x ∈ P.bBot) : 0 < x.2 := P.pos x (by simp [hx])

/-- The left poles are the points at which the argument of a factor `Γ(b_j + β_j s)`, `j ≤ m`, is a
nonpositive integer. -/
theorem mem_leftPoles_iff : s ∈ P.leftPoles ↔ ∃ x ∈ P.bTop, ∃ k : ℕ, x.1 + x.2 * s = -k := by
  rw [mem_leftPoles]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ exists_congr fun k ↦ ?_
  rw [eq_div_iff (ofReal_ne_zero.2 (pos_of_mem_bTop hx).ne')]
  constructor <;> intro h <;> linear_combination h

/-- The right poles are the points at which the argument of a factor `Γ(1 - a_j - α_j s)`, `j ≤ n`,
is a nonpositive integer. -/
theorem mem_rightPoles_iff :
    s ∈ P.rightPoles ↔ ∃ x ∈ P.aTop, ∃ k : ℕ, 1 - x.1 - x.2 * s = -k := by
  rw [mem_rightPoles]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ exists_congr fun k ↦ ?_
  rw [eq_div_iff (ofReal_ne_zero.2 (pos_of_mem_aTop hx).ne')]
  constructor <;> intro h <;> linear_combination -h

/-- The kernel takes the value `0` at every pole of a numerator factor, as Mathlib's Gamma function
does at its poles. -/
theorem foxHKernel_eq_zero_of_mem (hs : s ∈ P.leftPoles ∪ P.rightPoles) : P.foxHKernel s = 0 := by
  rw [foxHKernel_def]
  rcases hs with hs | hs
  · obtain ⟨x, hx, k, hk⟩ := mem_leftPoles_iff.1 hs
    rw [List.prod_eq_zero (List.mem_map.2 ⟨x, hx, by rw [hk, Gamma_neg_nat_eq_zero]⟩)]
    simp only [zero_mul]
  · obtain ⟨x, hx, k, hk⟩ := mem_rightPoles_iff.1 hs
    rw [List.prod_eq_zero (l := P.aTop.map _)
      (List.mem_map.2 ⟨x, hx, by rw [hk, Gamma_neg_nat_eq_zero]⟩)]
    simp only [mul_zero, zero_mul]

/-- The integrand takes the value `0` at every pole of a numerator factor. -/
theorem foxHIntegrand_eq_zero_of_mem (hs : s ∈ P.leftPoles ∪ P.rightPoles) (w : ℂ) :
    P.foxHIntegrand w s = 0 := by
  rw [foxHIntegrand_def, foxHKernel_eq_zero_of_mem hs, zero_mul]

variable (P) in
/-- The left and the right poles are disjoint. -/
def Separated : Prop := Disjoint P.leftPoles P.rightPoles

/-- Separation of the poles means that no left pole is a right pole. -/
theorem separated_iff : P.Separated ↔ ∀ s ∈ P.leftPoles, s ∉ P.rightPoles := disjoint_left

-- The poles of Γ(s)Γ(1 - s) are -k on the left and 1 + k on the right.
example : (⟨[(0, 1)], [], [(0, 1)], [], by simp⟩ : FoxHParams).Separated := by
  rw [separated_iff]
  intro z hl hr
  simp only [mem_leftPoles, mem_rightPoles, List.mem_singleton, exists_eq_left,
    zero_add, sub_zero, ofReal_one, div_one] at hl hr
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨m, hm⟩ := hr
  have h := congrArg re hm
  simp only [neg_re, natCast_re, add_re, one_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m]

variable (P) in
/-- The vertical line `Re s = c` meets no left and no right pole. -/
def LineAvoidsPoles (c : ℝ) : Prop := ∀ s ∈ P.leftPoles ∪ P.rightPoles, s.re ≠ c

/-- The defining condition of `TauCeti.FoxHParams.LineAvoidsPoles`, for the two families of poles
separately. -/
theorem lineAvoidsPoles_iff {c : ℝ} : P.LineAvoidsPoles c ↔
    (∀ s ∈ P.leftPoles, s.re ≠ c) ∧ ∀ s ∈ P.rightPoles, s.re ≠ c := by
  simp only [LineAvoidsPoles, mem_union, or_imp, forall_and]

end FoxHParams

end TauCeti
