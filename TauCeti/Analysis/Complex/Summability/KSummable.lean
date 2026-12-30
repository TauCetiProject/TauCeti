/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Gevrey.Algebra
import TauCeti.Analysis.Asymptotics.Gevrey.Poincare
import TauCeti.Analysis.Asymptotics.Gevrey.Watson

/-!
# `k`-summability

Let `k > 0`. A closed arc `[α, β]` of directions at `x = 0` is `k`-wide when `β - α ≥ π / k`. A
function `f` is a `k`-sum of the series `∑ aₙ xⁿ` on such an arc (`TauCeti.IsKSumOn k α β a f`)
when it is Gevrey asymptotic of order `1 / k` to the series on an open sector containing the arc,
that is on `logSector α' β' ρ` for some `α' < α`, `β < β'` and `ρ > 0`, in the coordinate
`x = exp ζ` of `TauCeti.logSector`. The series is `k`-summable on the arc
(`TauCeti.IsKSummableOn`) when it has a `k`-sum there, and `k`-summable in the direction `θ`
(`TauCeti.IsKSummable`) when it is `k`-summable on the arc of length `π / k` bisected by `θ`.

This is Ramis's definition of `k`-summability. Its point is uniqueness: the sector containing a
`k`-wide arc has opening larger than `π / k`, so by Watson's lemma
(`TauCeti.isGevreyAsymp_unique`) two `k`-sums of the same series on the same arc agree near the
arc (`TauCeti.IsKSumOn.exists_eqOn`). The width condition is what makes this work: on a narrower
sector every Gevrey series of order `1 / k` has a Gevrey asymptotic function, by the Gevrey
Borel–Ritt theorem, and it is not unique.

The `k`-sums on an arc are compatible with the operations of formal power series: sums, constant
multiples, Cauchy products (in a normed algebra over `ℂ`) and the derivative `d/dx`, which is
`exp(−ζ) d/dζ` in the coordinate `ζ` (in a complete space). So the `k`-summable series on an arc
form a differential algebra, the map to the `k`-sums is injective (`TauCeti.IsKSumOn.eq_coeff`),
and a `k`-summable series is Gevrey of order `1 / k` (`TauCeti.IsKSumOn.isGevrey`). Convergent
series are `k`-summable on every `k`-wide arc, with their sum as `k`-sum
(`TauCeti.IsGevrey.isKSumOn_tsum`).

## Main definitions

* `TauCeti.IsKSumOn k α β a f`: `f` is a `k`-sum of `∑ aₙ xⁿ` on the closed arc `[α, β]`.
* `TauCeti.IsKSummableOn k α β a`: `∑ aₙ xⁿ` is `k`-summable on the closed arc `[α, β]`.
* `TauCeti.IsKSummable k θ a`: `∑ aₙ xⁿ` is `k`-summable in the direction `θ`.

## Main results

* `TauCeti.IsKSumOn.exists_eqOn`: two `k`-sums of a series on an arc agree on a sector containing
  the arc.
* `TauCeti.IsKSumOn.congr`: a function that agrees with a `k`-sum on a sector containing the arc
  is a `k`-sum.
* `TauCeti.IsKSumOn.eq_coeff`: a function is a `k`-sum of at most one series.
* `TauCeti.IsKSumOn.isGevrey`: a `k`-summable series is Gevrey of order `1 / k`.
* `TauCeti.IsKSumOn.add`, `TauCeti.IsKSumOn.const_smul`, `TauCeti.IsKSumOn.mul`,
  `TauCeti.IsKSumOn.exp_neg_smul_deriv`: the `k`-sum of a sum, of a constant multiple, of a
  Cauchy product and of the derivative; `TauCeti.IsKSummableOn.add`, `TauCeti.IsKSummable.add`
  and their siblings state the same for `k`-summability on an arc and in a direction.
* `TauCeti.IsGevrey.isKSumOn_tsum`: a convergent series is `k`-summable on every `k`-wide arc,
  with its sum as `k`-sum.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, Corollary 5.1.4, Definitions
  5.1.2 and 5.1.6 and Proposition 5.1.10, pp. 135–138.
-/

public section

open Set Complex
open scoped Real

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- `f` is a `k`-sum of `∑ aₙ xⁿ` on the closed arc `[α, β]` of directions: the arc is `k`-wide,
`π / k ≤ β - α`, and `f` is Gevrey asymptotic of order `1 / k` to the series on an open sector
`logSector α' β' ρ` containing the arc, `α' < α`, `β < β'`, `0 < ρ` (Loday-Richaud,
Definitions 5.1.2 and 5.1.6). -/
def IsKSumOn (k α β : ℝ) (a : ℕ → E) (f : ℂ → E) : Prop :=
  π / k ≤ β - α ∧ ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ IsGevreyAsymp (1 / k) a f α' β' ρ

/-- `∑ aₙ xⁿ` is `k`-summable on the closed arc `[α, β]`: it has a `k`-sum there. -/
def IsKSummableOn (k α β : ℝ) (a : ℕ → E) : Prop :=
  ∃ f : ℂ → E, IsKSumOn k α β a f

/-- `∑ aₙ xⁿ` is `k`-summable in the direction `θ`: it is `k`-summable on the closed arc of
length `π / k` bisected by `θ` (Loday-Richaud, Definition 5.1.6). -/
def IsKSummable (k θ : ℝ) (a : ℕ → E) : Prop :=
  IsKSummableOn k (θ - π / (2 * k)) (θ + π / (2 * k)) a

section Basic

variable {k α β θ : ℝ} {a b : ℕ → E} {f g : ℂ → E}

/-- Unfolding lemma for `IsKSumOn`. -/
theorem isKSumOn_iff : IsKSumOn k α β a f ↔ π / k ≤ β - α ∧
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ IsGevreyAsymp (1 / k) a f α' β' ρ :=
  Iff.rfl

/-- Unfolding lemma for `IsKSummableOn`. -/
theorem isKSummableOn_iff : IsKSummableOn k α β a ↔ ∃ f : ℂ → E, IsKSumOn k α β a f :=
  Iff.rfl

/-- Unfolding lemma for `IsKSummable`. -/
theorem isKSummable_iff :
    IsKSummable k θ a ↔ IsKSummableOn k (θ - π / (2 * k)) (θ + π / (2 * k)) a :=
  Iff.rfl

/-- A function Gevrey asymptotic of order `1 / k` to `a` on a sector containing a `k`-wide closed
arc is a `k`-sum of `a` on the arc. -/
theorem IsGevreyAsymp.isKSumOn {α' β' ρ : ℝ} (h : IsGevreyAsymp (1 / k) a f α' β' ρ)
    (hw : π / k ≤ β - α) (hα : α' < α) (hβ : β < β') (hρ : 0 < ρ) : IsKSumOn k α β a f :=
  ⟨hw, α', β', ρ, hα, hβ, hρ, h⟩

/-- The arc of a `k`-sum is `k`-wide. -/
theorem IsKSumOn.pi_div_le (h : IsKSumOn k α β a f) : π / k ≤ β - α :=
  h.1

/-- A `k`-sum is Gevrey asymptotic of order `1 / k` on a sector containing its arc. -/
theorem IsKSumOn.exists_isGevreyAsymp (h : IsKSumOn k α β a f) :
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ IsGevreyAsymp (1 / k) a f α' β' ρ :=
  h.2

/-- A `k`-sum is a summability witness. -/
theorem IsKSumOn.isKSummableOn (h : IsKSumOn k α β a f) : IsKSummableOn k α β a :=
  ⟨f, h⟩

/-- A `k`-sum on an arc is a `k`-sum on every `k`-wide closed subarc. -/
theorem IsKSumOn.mono {α₁ β₁ : ℝ} (h : IsKSumOn k α β a f) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (hw : π / k ≤ β₁ - α₁) : IsKSumOn k α₁ β₁ a f :=
  let ⟨_, _, _, hα', hβ', hρ, hf⟩ := h.exists_isGevreyAsymp
  hf.isKSumOn hw (hα'.trans_le hα) (hβ.trans_lt hβ') hρ

/-- A series `k`-summable on an arc is `k`-summable on every `k`-wide closed subarc. -/
theorem IsKSummableOn.mono {α₁ β₁ : ℝ} (h : IsKSummableOn k α β a) (hα : α ≤ α₁) (hβ : β₁ ≤ β)
    (hw : π / k ≤ β₁ - α₁) : IsKSummableOn k α₁ β₁ a :=
  let ⟨_, hf⟩ := h
  (hf.mono hα hβ hw).isKSummableOn

/-- Two `k`-sums on the same arc are Gevrey asymptotic on a common sector containing the arc. -/
private theorem IsKSumOn.exists_common {b : ℕ → F} {g : ℂ → F} (hf : IsKSumOn k α β a f)
    (hg : IsKSumOn k α β b g) :
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧
      IsGevreyAsymp (1 / k) a f α' β' ρ ∧ IsGevreyAsymp (1 / k) b g α' β' ρ := by
  obtain ⟨α₁, β₁, ρ₁, hα₁, hβ₁, hρ₁, hf⟩ := hf.exists_isGevreyAsymp
  obtain ⟨α₂, β₂, ρ₂, hα₂, hβ₂, hρ₂, hg⟩ := hg.exists_isGevreyAsymp
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  exact ⟨max α₁ α₂, min β₁ β₂, min ρ₁ ρ₂, max_lt hα₁ hα₂, lt_min hβ₁ hβ₂, hρ,
    hf.mono_logSector (le_max_left _ _) (min_le_left _ _) hρ (min_le_left _ _),
    hg.mono_logSector (le_max_right _ _) (min_le_right _ _) hρ (min_le_right _ _)⟩

/-- **Uniqueness of `k`-sums.** Two `k`-sums of the same series on the same arc agree on a sector
containing the arc: that sector has opening larger than `π / k`, so Watson's lemma applies
(Loday-Richaud, Definition 5.1.6 and Corollary 5.1.4). -/
theorem IsKSumOn.exists_eqOn (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β a g) :
    ∃ α' β' ρ : ℝ, α' < α ∧ β < β' ∧ 0 < ρ ∧ EqOn f g (logSector α' β' ρ) := by
  obtain ⟨α', β', ρ, hα, hβ, hρ, hf', hg'⟩ := hf.exists_common hg
  exact ⟨α', β', ρ, hα, hβ, hρ,
    isGevreyAsymp_unique (by linarith [hf.pi_div_le]) hρ hf' hg'⟩

/-- A function that agrees with a `k`-sum on some sector containing the arc is a `k`-sum of the same
series. Conversely, two `k`-sums agree on such a sector (`IsKSumOn.exists_eqOn`). -/
theorem IsKSumOn.congr {α' β' ρ : ℝ} (hf : IsKSumOn k α β a f)
    (h : EqOn f g (logSector α' β' ρ)) (hα : α' < α) (hβ : β < β') (hρ : 0 < ρ) :
    IsKSumOn k α β a g := by
  obtain ⟨α₁, β₁, ρ₁, hα₁, hβ₁, hρ₁, hf'⟩ := hf.exists_isGevreyAsymp
  have hρ₂ : 0 < min ρ₁ ρ := lt_min hρ₁ hρ
  exact ((hf'.mono_logSector (le_max_left _ _) (min_le_left _ _) hρ₂ (min_le_left _ _)).congr
    (h.mono (logSector_subset_logSector (le_max_right _ _) (min_le_right _ _) hρ₂
      (min_le_right _ _)))).isKSumOn hf.pi_div_le (max_lt hα₁ hα) (lt_min hβ₁ hβ) hρ₂

/-- A function is a `k`-sum of at most one series on a given arc, for `k ≥ 0`. -/
theorem IsKSumOn.eq_coeff (hk : 0 ≤ k) (ha : IsKSumOn k α β a f) (hb : IsKSumOn k α β b f) :
    a = b := by
  obtain ⟨α', β', ρ, hα, hβ, hρ, ha', hb'⟩ := ha.exists_common hb
  have hαβ : α ≤ β := by linarith [ha.pi_div_le, div_nonneg Real.pi_pos.le hk]
  exact ha'.eq_coeff hb' (by linarith) hρ

/-- A series `k`-summable on an arc, for `k ≥ 0`, is Gevrey of order `1 / k`. -/
theorem IsKSumOn.isGevrey (hk : 0 ≤ k) (h : IsKSumOn k α β a f) : IsGevrey (1 / k) a := by
  obtain ⟨α', β', ρ, hα, hβ, hρ, hf⟩ := h.exists_isGevreyAsymp
  have hαβ : α ≤ β := by linarith [h.pi_div_le, div_nonneg Real.pi_pos.le hk]
  exact hf.isGevrey (by linarith) hρ

/-- A series `k`-summable on an arc, for `k ≥ 0`, is Gevrey of order `1 / k`. -/
theorem IsKSummableOn.isGevrey (hk : 0 ≤ k) (h : IsKSummableOn k α β a) : IsGevrey (1 / k) a :=
  let ⟨_, hf⟩ := h
  hf.isGevrey hk

/-- A series `k`-summable in some direction, for `k ≥ 0`, is Gevrey of order `1 / k`. -/
theorem IsKSummable.isGevrey (hk : 0 ≤ k) (h : IsKSummable k θ a) : IsGevrey (1 / k) a :=
  IsKSummableOn.isGevrey hk h

end Basic

section Algebra

variable {k α β θ : ℝ} {a b : ℕ → E} {f g : ℂ → E}

/-- The zero function is a `k`-sum of the zero series on every `k`-wide arc. -/
theorem isKSumOn_zero (hw : π / k ≤ β - α) : IsKSumOn k α β (0 : ℕ → E) 0 :=
  isGevreyAsymp_zero.isKSumOn hw (sub_one_lt α) (lt_add_one β) one_pos

/-- The `k`-sum of a sum of series is the sum of the `k`-sums. -/
theorem IsKSumOn.add (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    IsKSumOn k α β (a + b) (f + g) :=
  let ⟨_, _, _, hα, hβ, hρ, hf', hg'⟩ := hf.exists_common hg
  (hf'.add hg').isKSumOn hf.pi_div_le hα hβ hρ

/-- The `k`-sum of a constant multiple of a series is the same multiple of its `k`-sum. -/
theorem IsKSumOn.const_smul (hf : IsKSumOn k α β a f) (c : ℂ) :
    IsKSumOn k α β (c • a) (c • f) :=
  let ⟨_, _, _, hα, hβ, hρ, hf'⟩ := hf.exists_isGevreyAsymp
  (hf'.const_smul c).isKSumOn hf.pi_div_le hα hβ hρ

/-- The `k`-sum of the negative of a series is the negative of its `k`-sum. -/
theorem IsKSumOn.neg (hf : IsKSumOn k α β a f) : IsKSumOn k α β (-a) (-f) :=
  let ⟨_, _, _, hα, hβ, hρ, hf'⟩ := hf.exists_isGevreyAsymp
  hf'.neg.isKSumOn hf.pi_div_le hα hβ hρ

/-- The `k`-sum of a difference of series is the difference of the `k`-sums. -/
theorem IsKSumOn.sub (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    IsKSumOn k α β (a - b) (f - g) :=
  let ⟨_, _, _, hα, hβ, hρ, hf', hg'⟩ := hf.exists_common hg
  (hf'.sub hg').isKSumOn hf.pi_div_le hα hβ hρ

/-- The `k`-sum of the derivative of a series is the derivative of its `k`-sum: `exp(−ζ) f′(ζ)`
is `df/dx` in the coordinate `x = exp ζ`. -/
theorem IsKSumOn.exp_neg_smul_deriv [CompleteSpace E] (hf : IsKSumOn k α β a f) :
    IsKSumOn k α β (fun n ↦ ((n : ℂ) + 1) • a (n + 1)) (fun ζ ↦ cexp (-ζ) • deriv f ζ) :=
  let ⟨_, _, _, hα, hβ, hρ, hf'⟩ := hf.exists_isGevreyAsymp
  hf'.exp_neg_smul_deriv.isKSumOn hf.pi_div_le hα hβ hρ

/-- **Convergent series are `k`-summable.** A series with a positive radius of convergence (Gevrey
of order `0`) is `k`-summable on every `k`-wide arc, for `k ≥ 0`, and its sum
`∑' n, exp (n ζ) • aₙ` in the coordinate `x = exp ζ` is a `k`-sum. -/
theorem IsGevrey.isKSumOn_tsum [CompleteSpace E] (ha : IsGevrey 0 a) (hk : 0 ≤ k)
    (hw : π / k ≤ β - α) : IsKSumOn k α β a (fun ζ ↦ ∑' n : ℕ, cexp (n * ζ) • a n) :=
  let ⟨_, hρ, h⟩ := ha.isGevreyAsymp_tsum
  ((h (α - 1) (β + 1)).mono_order (one_div_nonneg.2 hk)).isKSumOn hw (sub_one_lt α)
    (lt_add_one β) hρ

section NormedAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {a b : ℕ → 𝔸} {f g : ℂ → 𝔸}

/-- The `k`-sum of a Cauchy product of series is the product of the `k`-sums. -/
theorem IsKSumOn.mul (hf : IsKSumOn k α β a f) (hg : IsKSumOn k α β b g) :
    IsKSumOn k α β (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) (f * g) :=
  let ⟨_, _, _, hα, hβ, hρ, hf', hg'⟩ := hf.exists_common hg
  (hf'.mul hg').isKSumOn hf.pi_div_le hα hβ hρ

/-- The Cauchy product of two series `k`-summable on an arc is `k`-summable there. -/
theorem IsKSummableOn.mul (ha : IsKSummableOn k α β a) (hb : IsKSummableOn k α β b) :
    IsKSummableOn k α β (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) :=
  let ⟨_, hf⟩ := ha
  let ⟨_, hg⟩ := hb
  (hf.mul hg).isKSummableOn

/-- The Cauchy product of two series `k`-summable in the direction `θ` is `k`-summable there. -/
theorem IsKSummable.mul (ha : IsKSummable k θ a) (hb : IsKSummable k θ b) :
    IsKSummable k θ (fun n ↦ ∑ i ∈ Finset.range (n + 1), a i * b (n - i)) :=
  IsKSummableOn.mul ha hb

end NormedAlgebra

/-- The zero series is `k`-summable on every `k`-wide arc. -/
theorem isKSummableOn_zero (hw : π / k ≤ β - α) : IsKSummableOn k α β (0 : ℕ → E) :=
  (isKSumOn_zero hw).isKSummableOn

/-- The sum of two series `k`-summable on an arc is `k`-summable there. -/
theorem IsKSummableOn.add (ha : IsKSummableOn k α β a) (hb : IsKSummableOn k α β b) :
    IsKSummableOn k α β (a + b) :=
  let ⟨_, hf⟩ := ha
  let ⟨_, hg⟩ := hb
  (hf.add hg).isKSummableOn

/-- A constant multiple of a series `k`-summable on an arc is `k`-summable there. -/
theorem IsKSummableOn.const_smul (ha : IsKSummableOn k α β a) (c : ℂ) :
    IsKSummableOn k α β (c • a) :=
  let ⟨_, hf⟩ := ha
  (hf.const_smul c).isKSummableOn

/-- The negative of a series `k`-summable on an arc is `k`-summable there. -/
theorem IsKSummableOn.neg (ha : IsKSummableOn k α β a) : IsKSummableOn k α β (-a) :=
  let ⟨_, hf⟩ := ha
  hf.neg.isKSummableOn

/-- The difference of two series `k`-summable on an arc is `k`-summable there. -/
theorem IsKSummableOn.sub (ha : IsKSummableOn k α β a) (hb : IsKSummableOn k α β b) :
    IsKSummableOn k α β (a - b) :=
  let ⟨_, hf⟩ := ha
  let ⟨_, hg⟩ := hb
  (hf.sub hg).isKSummableOn

/-- The derivative `∑ (n + 1) aₙ₊₁ xⁿ` of a series `k`-summable on an arc is `k`-summable there. -/
theorem IsKSummableOn.deriv [CompleteSpace E] (ha : IsKSummableOn k α β a) :
    IsKSummableOn k α β (fun n ↦ ((n : ℂ) + 1) • a (n + 1)) :=
  let ⟨_, hf⟩ := ha
  hf.exp_neg_smul_deriv.isKSummableOn

/-- The zero series is `k`-summable in every direction. -/
@[simp]
theorem isKSummable_zero : IsKSummable k θ (0 : ℕ → E) :=
  isKSummableOn_zero (le_of_eq (by ring))

/-- The sum of two series `k`-summable in the direction `θ` is `k`-summable there. -/
theorem IsKSummable.add (ha : IsKSummable k θ a) (hb : IsKSummable k θ b) :
    IsKSummable k θ (a + b) :=
  IsKSummableOn.add ha hb

/-- A constant multiple of a series `k`-summable in the direction `θ` is `k`-summable there. -/
theorem IsKSummable.const_smul (ha : IsKSummable k θ a) (c : ℂ) : IsKSummable k θ (c • a) :=
  IsKSummableOn.const_smul ha c

/-- The negative of a series `k`-summable in the direction `θ` is `k`-summable there. -/
theorem IsKSummable.neg (ha : IsKSummable k θ a) : IsKSummable k θ (-a) :=
  IsKSummableOn.neg ha

/-- The difference of two series `k`-summable in the direction `θ` is `k`-summable there. -/
theorem IsKSummable.sub (ha : IsKSummable k θ a) (hb : IsKSummable k θ b) :
    IsKSummable k θ (a - b) :=
  IsKSummableOn.sub ha hb

/-- The derivative `∑ (n + 1) aₙ₊₁ xⁿ` of a series `k`-summable in the direction `θ` is
`k`-summable there. -/
theorem IsKSummable.deriv [CompleteSpace E] (ha : IsKSummable k θ a) :
    IsKSummable k θ (fun n ↦ ((n : ℂ) + 1) • a (n + 1)) :=
  IsKSummableOn.deriv ha

/-- A convergent series is `k`-summable on every `k`-wide arc, for `k ≥ 0`. -/
theorem IsGevrey.isKSummableOn [CompleteSpace E] (ha : IsGevrey 0 a) (hk : 0 ≤ k)
    (hw : π / k ≤ β - α) : IsKSummableOn k α β a :=
  (ha.isKSumOn_tsum hk hw).isKSummableOn

/-- A convergent series is `k`-summable in every direction, for `k ≥ 0`. -/
theorem IsGevrey.isKSummable [CompleteSpace E] (ha : IsGevrey 0 a) (hk : 0 ≤ k) (θ : ℝ) :
    IsKSummable k θ a :=
  ha.isKSummableOn hk (le_of_eq (by ring))

end Algebra

end TauCeti
