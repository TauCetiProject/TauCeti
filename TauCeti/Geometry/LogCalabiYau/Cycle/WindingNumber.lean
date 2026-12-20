/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Geometry.LogCalabiYau.Cycle.Monodromy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Basic

/-!
# Winding number and interior blow-up monodromy obstruction for cycles

Let `D = D₁ + ⋯ + Dₙ` be a cycle of rational curves with self-intersection numbers `dᵢ = Dᵢ² ∈ ℤ`.
The developing matrices `devMatrix d r` act linearly on `R²` and therefore on its rays. Lifting
the action of `stepMatrix k = [[0, -1], [1, -k]]` to an order automorphism `stepLift k` of the
universal cover `RayCover R = ℤ ×ₗ WithBot R` of the circle of rays yields a lifted developing
automorphism `devLift d r : RayCover R ≃o RayCover R`.

When `monodromy d = 1`, `devLift d n` shifts every point of `RayCover R` by `2 * windingNumber hd`
half-turns, for a positive integer `windingNumber hd ≥ 1` (`one_le_windingNumber`) that is
invariant under rotation (`windingNumber_rotate`) and corner blow-ups
(`windingNumber_cornerBlowup`, `CornerBlowupChain.windingNumber_eq`). Because `stepLift k` is
strictly monotone in `k` off the axis `±(1, 0)`, strictly lowering any self-intersection number
below a cycle with trivial monodromy and winding number `1` destroys trivial monodromy
(`monodromy_ne_one_of_le_of_ne`), even after arbitrary corner blow-ups
(`CornerBlowupChain.monodromy_ne_one_of_le_of_ne`).

## Main declarations

* `TauCeti.LogCalabiYau.RayCover`, `rayShift`, `rayVec`, `stepLift`: the universal cover of rays
  in `R²` and the lifted developing step automorphism, with the corner blow-up identity
  `stepLift_cornerBlowup`.
* `TauCeti.LogCalabiYau.devLift`: the lifted developing automorphism after `r` steps, with
  monotonicity `devLift_le_of_le`, strictness `exists_devLift_lt_of_le_of_ne`, and corner blow-up
  invariance `devLift_cornerBlowup_of_lt`.
* `TauCeti.LogCalabiYau.windingNumber`: the winding number of a cycle with `monodromy d = 1`,
  together with `three_le_of_monodromy_eq_one`, `one_le_windingNumber`,
  `devLift_eq_rayShift_two_mul_windingNumber`, `windingNumber_rotate`, `windingNumber_cornerBlowup`,
  and `CornerBlowupChain.windingNumber_eq`.
* `TauCeti.LogCalabiYau.monodromy_ne_one_of_le_of_ne`, `monodromy_eq_one_iff_eq_of_le`,
  `CornerBlowupChain.monodromy_ne_one_of_le_of_ne`, and
  `CornerBlowupChain.monodromy_ne_one_of_le_two`: the monodromy obstructions.
* Concrete checks for `ℙ²`, `F_N`, the double `ℙ²` cycle of length `6` (trivial monodromy,
  winding number `2`), cycles below `ℙ²`, and `(ℙ², nodal cubic)`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, Example 1.7, and Lemma 1.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

/-! ### Universal cover of rays and lifted developing steps -/

section RayCover

/-- The universal cover of rays in `R²`: half-turns `m : ℤ` and a coordinate in `WithBot R`,
with `⊥` denoting `±(1, 0)` and `t : R` denoting `±(-t, 1)`. -/
abbrev RayCover (R : Type*) := ℤ ×ₗ WithBot R

/-- Shift along `RayCover R` by `m` half-turns as an order automorphism. -/
def rayShift {R : Type*} [LE R] (m : ℤ) : RayCover R ≃o RayCover R where
  toFun x := toLex ((ofLex x).1 + m, (ofLex x).2)
  invFun x := toLex ((ofLex x).1 - m, (ofLex x).2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' {x y} := by simp [Prod.Lex.le_iff]

@[simp] theorem rayShift_apply {R : Type*} [LE R] (m a : ℤ) (y : WithBot R) :
    rayShift m (toLex (a, y)) = toLex (a + m, y) := (rfl)

@[simp] theorem rayShift_zero {R : Type*} [LE R] (x : RayCover R) : rayShift 0 x = x := by
  simp [rayShift]

@[simp] theorem rayShift_add {R : Type*} [LE R] (m₁ m₂ : ℤ) (x : RayCover R) :
    rayShift m₁ (rayShift m₂ x) = rayShift (m₁ + m₂) x := by
  simp [rayShift, add_assoc, add_comm m₁ m₂]

@[simp] theorem rayShift_symm {R : Type*} [LE R] (m : ℤ) :
    (rayShift (R := R) m).symm = rayShift (-m) := by
  ext x; simp [rayShift, sub_eq_add_neg]

private theorem rayShift_lt_iff {R : Type*} [LinearOrder R] {m₁ m₂ : ℤ} {x : RayCover R} :
    rayShift m₁ x < rayShift m₂ x ↔ m₁ < m₂ := by
  simp [Prod.Lex.lt_iff, rayShift]

/-- A representative nonzero vector in `R²` on the ray indexed by `x : RayCover R`. -/
def rayVec {R : Type*} [Field R] (x : RayCover R) : Fin 2 → R :=
  match (ofLex x).2 with
  | ⊥ => ((-1 : R) ^ (ofLex x).1) • ![1, 0]
  | (t : R) => ((-1 : R) ^ (ofLex x).1) • ![-t, 1]

@[simp] theorem rayVec_bot {R : Type*} [Field R] (m : ℤ) :
    rayVec (toLex (m, (⊥ : WithBot R))) = ((-1 : R) ^ m) • ![1, 0] := (rfl)

@[simp] theorem rayVec_coe {R : Type*} [Field R] (m : ℤ) (t : R) :
    rayVec (toLex (m, (t : WithBot R))) = ((-1 : R) ^ m) • ![-t, 1] := (rfl)

/-- Every point of `RayCover R` determines a nonzero vector. -/
theorem rayVec_ne_zero {R : Type*} [Field R] (x : RayCover R) : rayVec x ≠ 0 := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  have hpow : (-1 : R) ^ m ≠ 0 := zpow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  cases y with
  | bot => intro h; have := congrFun h 0; simp [hpow] at this
  | coe t => intro h; have := congrFun h 1; simp [hpow] at this

/-- Shifting by one half-turn negates `rayVec`. -/
theorem rayVec_rayShift_one {R : Type*} [Field R] [LE R] (x : RayCover R) :
    rayVec (rayShift 1 x) = -rayVec x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  have hpow : (-1 : R) ^ (m + 1) = -((-1 : R) ^ m) := by
    rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), mul_neg, mul_one]
  cases y <;> simp [hpow]

/-- Shifting by an even number of half-turns fixes `rayVec`. -/
@[simp] theorem rayVec_rayShift_two_mul {R : Type*} [Field R] [LE R] (k : ℤ) (x : RayCover R) :
    rayVec (rayShift (2 * k) x) = rayVec x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  have hpow : (-1 : R) ^ (m + 2 * k) = (-1 : R) ^ m := by
    rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), _root_.zpow_mul]; simp
  cases y <;> simp [hpow]

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem neg_one_zpow_pos_eq_one {a b : ℤ} {r : R} (hr : 0 < r)
    (heq : (-1 : R) ^ a = r * (-1 : R) ^ b) : r = 1 ∧ ∃ k : ℤ, a = b + 2 * k := by
  have hp : 0 < (-1 : R) ^ (a + b) := by
    rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), heq, mul_assoc,
      ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show (-1 : R) ^ (b + b) = 1 by rw [← two_mul, _root_.zpow_mul]; simp, mul_one]
    exact hr
  have heven : Even (a + b) := by
    by_contra ho; rw [Int.not_even_iff_odd] at ho; rw [ho.neg_one_zpow] at hp; norm_num at hp
  obtain ⟨t, ht⟩ := heven
  have hsame : (-1 : R) ^ a = (-1 : R) ^ b := by
    rw [show a = b + 2 * (t - b) by omega, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      _root_.zpow_mul]; simp
  exact ⟨mul_right_cancel₀ (zpow_ne_zero b (neg_ne_zero.mpr one_ne_zero))
    (by simpa [hsame] using heq.symm), t - b, by omega⟩

/-- Every nonzero vector of `R²` lies on the ray of some point in `[(0, ⊥), (2, ⊥))`. -/
theorem exists_rayVec_eq_smul_of_ne_zero {v : Fin 2 → R} (hv : v ≠ 0) :
    ∃ x ∈ Set.Ico (toLex (0, (⊥ : WithBot R))) (toLex (2, ⊥)),
      ∃ c : R, 0 < c ∧ v = c • rayVec x := by
  rcases lt_trichotomy (v 1) 0 with h1 | h1 | h1
  · refine ⟨toLex (1, ((-(v 0 / v 1) : R) : WithBot R)), by simp [Prod.Lex.le_iff, Prod.Lex.lt_iff],
      -v 1, neg_pos.mpr h1, ?_⟩
    ext t; fin_cases t
    · simp only [Fin.zero_eta, Fin.isValue, rayVec_coe, zpow_one, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, neg_mul, mul_neg, neg_neg, one_mul]
      exact (mul_div_cancel₀ _ h1.ne).symm
    · simp
  · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext t; fin_cases t <;> assumption)
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · exact ⟨toLex (1, ⊥), by simp [Prod.Lex.le_iff, Prod.Lex.lt_iff], -v 0, neg_pos.mpr hneg,
        by ext t; fin_cases t <;> simp [h1]⟩
    · exact ⟨toLex (0, ⊥), by simp [Prod.Lex.lt_iff], v 0, hpos,
        by ext t; fin_cases t <;> simp [h1]⟩
  · refine ⟨toLex (0, ((-(v 0 / v 1) : R) : WithBot R)),
      by simp [Prod.Lex.le_iff, Prod.Lex.lt_iff], v 1, h1, ?_⟩
    ext t; fin_cases t
    · simp only [Fin.zero_eta, Fin.isValue, rayVec_coe, zpow_zero, one_smul, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, neg_neg]
      exact (mul_div_cancel₀ _ h1.ne').symm
    · simp

/-- Two points of `RayCover R` determine the same positive ray if and only if they differ by an
even number of half-turns. -/
theorem rayVec_eq_smul_iff {x₁ x₂ : RayCover R} {c : R} (hc : 0 < c) :
    rayVec x₁ = c • rayVec x₂ ↔ c = 1 ∧ ∃ k : ℤ, x₁ = rayShift (2 * k) x₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, k, rfl⟩; simp⟩
  have h1ne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨⟨m₁, y₁⟩, rfl⟩ := toLex.surjective x₁
  obtain ⟨⟨m₂, y₂⟩, rfl⟩ := toLex.surjective x₂
  have h0 := congrFun h 0; have h1 := congrFun h 1
  cases y₁ <;> cases y₂
  · simp only [rayVec_bot, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    obtain ⟨rfl, k, hk⟩ := neg_one_zpow_pos_eq_one hc h0
    exact ⟨rfl, k, by simp [hk]⟩
  · simp only [rayVec_bot, rayVec_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, mul_one, zero_eq_mul] at h1
    exact False.elim (h1.elim hc.ne' (zpow_ne_zero m₂ h1ne))
  · simp only [rayVec_coe, rayVec_bot, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one, mul_zero] at h1
    exact absurd h1 (zpow_ne_zero m₁ h1ne)
  · rename_i t₁ t₂
    simp only [rayVec_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_one] at h1
    obtain ⟨rfl, k, hk⟩ := neg_one_zpow_pos_eq_one hc h1
    have hsame : (-1 : R) ^ m₁ = (-1 : R) ^ m₂ := by
      rw [hk, zpow_add₀ h1ne, _root_.zpow_mul]; simp
    simp only [rayVec_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, one_mul,
      hsame] at h0
    have ht : t₁ = t₂ := by linarith [mul_left_cancel₀ (zpow_ne_zero m₂ h1ne) h0]
    exact ⟨rfl, k, by simp [hk, ht]⟩

private def stepSlope (s : R) : RayCover R :=
  if s < 0 then toLex (0, ((-s⁻¹ : R) : WithBot R))
  else if s = 0 then toLex (1, ⊥)
  else toLex (1, ((-s⁻¹ : R) : WithBot R))

private theorem stepSlope_strictMono : StrictMono (stepSlope (R := R)) := by
  intro s₁ s₂ hs
  rcases lt_trichotomy s₁ 0 with h1 | rfl | h1 <;> rcases lt_trichotomy s₂ 0 with h2 | rfl | h2
  · simp only [stepSlope, h1, h2, ↓reduceIte, Prod.Lex.lt_iff, ofLex_toLex, lt_irrefl,
      true_and, false_or, WithBot.coe_lt_coe, neg_lt_neg_iff]
    exact (inv_lt_inv_of_neg h2 h1).mpr hs
  · simp [stepSlope, h1, Prod.Lex.lt_iff]
  · simp [stepSlope, h1, h2.not_gt, h2.ne', Prod.Lex.lt_iff]
  · linarith
  · linarith
  · simp [stepSlope, h2.not_gt, h2.ne', Prod.Lex.lt_iff]
  · linarith
  · linarith
  · simp only [stepSlope, h1.not_gt, h1.ne', h2.not_gt, h2.ne', ↓reduceIte, Prod.Lex.lt_iff,
      ofLex_toLex, lt_irrefl, true_and, false_or, WithBot.coe_lt_coe, neg_lt_neg_iff]
    exact inv_strictAntiOn h1 h2 hs

private theorem stepSlope_bounds (s : R) :
    toLex (0, ((0 : R) : WithBot R)) < stepSlope s ∧
      stepSlope s < toLex (1, ((0 : R) : WithBot R)) := by
  dsimp only [stepSlope]
  split_ifs with h1 he
  · exact ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, WithBot.coe_lt_coe.mpr
        (neg_pos.mpr (inv_lt_zero.mpr h1))⟩),
      Prod.Lex.lt_iff.mpr (Or.inl zero_lt_one)⟩
  · exact ⟨Prod.Lex.lt_iff.mpr (Or.inl zero_lt_one),
      Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, WithBot.bot_lt_coe _⟩)⟩
  · exact ⟨Prod.Lex.lt_iff.mpr (Or.inl zero_lt_one),
      Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, WithBot.coe_lt_coe.mpr
        (neg_lt_zero.mpr (inv_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm he))))⟩)⟩

private def stepLiftFun (k : ℤ) (x : RayCover R) : RayCover R :=
  match (ofLex x).2 with
  | ⊥ => toLex ((ofLex x).1, ((0 : R) : WithBot R))
  | (t : R) => rayShift (ofLex x).1 (stepSlope (t + (k : R)))

private def transitionLiftFun (k : ℤ) (x : RayCover R) : RayCover R :=
  match (ofLex x).2 with
  | ⊥ => toLex ((ofLex x).1 - 1, ((-(k : R) : R) : WithBot R))
  | (u : R) =>
    if 0 < u then toLex ((ofLex x).1, ((-u⁻¹ - (k : R) : R) : WithBot R))
    else if u = 0 then toLex ((ofLex x).1, ⊥)
    else toLex ((ofLex x).1 - 1, ((-u⁻¹ - (k : R) : R) : WithBot R))

private theorem transitionLiftFun_stepLiftFun (k : ℤ) (x : RayCover R) :
    transitionLiftFun k (stepLiftFun k x) = x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  cases y with
  | bot => simp [stepLiftFun, transitionLiftFun]
  | coe t =>
    dsimp only [stepLiftFun, stepSlope, ofLex_toLex]
    split_ifs with hlt heq
    · have hu : 0 < -(t + (k : R))⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hlt)
      simp [transitionLiftFun, hu]
    · simp [transitionLiftFun, show t = -(k : R) by linarith]
    · have hu : -(t + (k : R))⁻¹ < 0 :=
        neg_lt_zero.mpr (inv_pos.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)))
      simp [transitionLiftFun, hu.not_gt, hu.ne]

private theorem stepLiftFun_transitionLiftFun (k : ℤ) (x : RayCover R) :
    stepLiftFun k (transitionLiftFun k x) = x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  cases y with
  | bot => simp [stepLiftFun, stepSlope, transitionLiftFun]
  | coe u =>
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · simp [transitionLiftFun, hlt.not_gt, hlt.ne, stepLiftFun, stepSlope]
    · simp [stepLiftFun, transitionLiftFun]
    · simp [transitionLiftFun, hgt, stepLiftFun, stepSlope]

private theorem stepLiftFun_strictMono (k : ℤ) : StrictMono (stepLiftFun (R := R) k) := by
  intro a b hab
  obtain ⟨⟨m₁, y₁⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨m₂, y₂⟩, rfl⟩ := toLex.surjective b
  have hb (m : ℤ) (y : WithBot R) :
      toLex (m, ((0 : R) : WithBot R)) ≤ stepLiftFun k (toLex (m, y)) ∧
      stepLiftFun k (toLex (m, y)) < toLex (m + 1, ((0 : R) : WithBot R)) := by
    cases y with
    | bot => exact ⟨le_rfl, Prod.Lex.lt_iff.mpr (Or.inl (lt_add_one m))⟩
    | coe t =>
      have ⟨h1, h2⟩ := stepSlope_bounds (t + (k : R))
      exact ⟨by simpa [stepLiftFun] using ((rayShift m).strictMono h1).le,
        by simpa [stepLiftFun, add_comm] using (rayShift m).strictMono h2⟩
  rcases Prod.Lex.lt_iff.mp hab with hm | ⟨heqm, hy⟩
  · dsimp only [ofLex_toLex] at hm
    refine (hb m₁ y₁).2.trans_le (le_trans ?_ (hb m₂ y₂).1)
    exact Prod.Lex.le_iff.mpr (by
      rcases (show m₁ + 1 ≤ m₂ by omega).eq_or_lt with h | h
      · exact Or.inr ⟨h, le_rfl⟩
      · exact Or.inl h)
  · dsimp only [ofLex_toLex] at heqm hy
    subst heqm
    cases y₁ with
    | bot =>
      cases y₂ with
      | bot => exact absurd hy (lt_irrefl _)
      | coe t =>
        simpa [stepLiftFun] using (rayShift (R := R) m₁).strictMono (stepSlope_bounds (t + k)).1
    | coe t₁ =>
      cases y₂ with
      | bot => simp at hy
      | coe t₂ =>
        exact (rayShift (R := R) m₁).strictMono (stepSlope_strictMono
          (by have := WithBot.coe_lt_coe.mp hy; linarith))

/-- The lifted action of `stepMatrix k` as an order automorphism of `RayCover R`. -/
def stepLift (k : ℤ) : RayCover R ≃o RayCover R where
  toFun := stepLiftFun k
  invFun := transitionLiftFun k
  left_inv := transitionLiftFun_stepLiftFun k
  right_inv := stepLiftFun_transitionLiftFun k
  map_rel_iff' := (stepLiftFun_strictMono k).le_iff_le

@[simp] theorem stepLift_bot (k m : ℤ) :
    stepLift (R := R) k (toLex (m, ⊥)) = toLex (m, ((0 : R) : WithBot R)) := (rfl)

@[simp] theorem stepLift_rayShift (k m : ℤ) (x : RayCover R) :
    stepLift k (rayShift m x) = rayShift m (stepLift k x) := by
  obtain ⟨⟨a, y⟩, rfl⟩ := toLex.surjective x
  cases y with
  | bot => simp [stepLift, stepLiftFun]
  | coe t => simp [stepLift, stepLiftFun, add_comm]

/-- `stepMatrix k` sends `rayVec x` to a positive multiple of `rayVec (stepLift k x)`. -/
theorem exists_pos_smul_rayVec_stepLift (k : ℤ) (x : RayCover R) :
    ∃ c : R, 0 < c ∧
      ((stepMatrix k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec x =
        c • rayVec (stepLift k x) := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  have hpow1 : (-1 : R) ^ (m + 1) = -((-1 : R) ^ m) := by
    rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), mul_neg, mul_one]
  have hmv (a b : R) :
      ((stepMatrix k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![-b, a - (k : R) * b] := by
    ext s; fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  cases y with
  | bot =>
    refine ⟨1, zero_lt_one, ?_⟩
    ext t; fin_cases t <;> simp [stepLift_bot, rayVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | coe t =>
    have hvec : ((stepMatrix k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec (toLex (m, (t : WithBot R))) =
        ((-1 : R) ^ m) • ![-1, -(t + (k : R))] := by
      rw [rayVec_coe, Matrix.mulVec_smul, hmv]; congr 1; ext s; fin_cases s <;> simp [sub_eq_add_neg, add_comm]
    rw [hvec]
    dsimp only [stepLift, RelIso.coe_fn_mk, Equiv.coe_fn_mk, stepLiftFun, stepSlope, ofLex_toLex]
    split_ifs with hlt heq
    · refine ⟨-(t + (k : R)), neg_pos.mpr hlt, ?_⟩
      ext s; fin_cases s
      · simp only [Fin.zero_eta, Fin.isValue, rayShift_apply, zero_add, rayVec_coe,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, neg_neg, mul_neg, mul_one]
        calc -((-1 : R) ^ m) = -((-1 : R) ^ m * ((t + (k : R)) * (t + (k : R))⁻¹)) := by
              rw [mul_inv_cancel₀ hlt.ne, mul_one]
          _ = -(t + (k : R)) * ((-1 : R) ^ m * (t + (k : R))⁻¹) := by ring
      · simp; ring
    · refine ⟨1, zero_lt_one, ?_⟩
      ext s; fin_cases s
      · simp [rayShift_apply, rayVec_bot, add_comm 1 m, hpow1]
      · simp [rayShift_apply, rayVec_bot, heq]
    · have hgt : 0 < t + (k : R) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      refine ⟨t + (k : R), hgt, ?_⟩
      ext s; fin_cases s
      · simp only [Fin.zero_eta, Fin.isValue, rayShift_apply, rayVec_coe,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, add_comm 1 m, hpow1,
          neg_neg, mul_neg, mul_one]
        calc -((-1 : R) ^ m) = -((-1 : R) ^ m * ((t + (k : R)) * (t + (k : R))⁻¹)) := by
              rw [mul_inv_cancel₀ hgt.ne', mul_one]
          _ = (t + (k : R)) * (-((-1 : R) ^ m) * (t + (k : R))⁻¹) := by ring
      · simp [add_comm 1 m, hpow1]; ring

/-- `stepLift k` is monotone in the integer parameter `k`. -/
theorem stepLift_mono_param {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (x : RayCover R) :
    stepLift k₁ x ≤ stepLift k₂ x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  cases y with
  | bot => simp
  | coe t =>
    have hle : (k₁ : R) ≤ (k₂ : R) := by exact_mod_cast hk
    exact (rayShift (R := R) m).monotone
      (stepSlope_strictMono.monotone (by linarith))

/-- `stepLift k` is strictly monotone in `k` at every point `(m, t)` with `t : R`. -/
theorem stepLift_strictMono_param {k₁ k₂ : ℤ} (hk : k₁ < k₂) (m : ℤ) (t : R) :
    stepLift k₁ (toLex (m, (t : WithBot R))) < stepLift k₂ (toLex (m, (t : WithBot R))) := by
  have hlt : (k₁ : R) < (k₂ : R) := by exact_mod_cast hk
  exact (rayShift (R := R) m).strictMono (stepSlope_strictMono (by linarith))

omit [Field R] [IsStrictOrderedRing R] in
private theorem exists_forall_eq_rayShift_two_mul {f : RayCover R → RayCover R}
    (hmono : StrictMono f) (hshift : ∀ m x, f (rayShift m x) = rayShift m (f x))
    (hray : ∀ x, ∃ k : ℤ, f x = rayShift (2 * k) x) :
    ∃ k : ℤ, ∀ x, f x = rayShift (2 * k) x := by
  obtain ⟨k₀, hk₀⟩ := hray (toLex (0, ⊥))
  refine ⟨k₀, fun x ↦ ?_⟩
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  let z : RayCover R := toLex (0, y)
  have hx : toLex (m, y) = rayShift m z := by simp [z]
  rw [hx, hshift, rayShift_add, add_comm _ m, ← rayShift_add]; congr 1
  obtain ⟨k, hk⟩ := hray z
  have h1 := hmono.monotone (show toLex (0, (⊥ : WithBot R)) ≤ z from
    Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, bot_le⟩))
  have h2 := hmono (show z < toLex (2, (⊥ : WithBot R)) from
    Prod.Lex.lt_iff.mpr (Or.inl (by simp [z])))
  have hf2 : f (toLex (2, ⊥)) = rayShift (2 * k₀) (toLex (2, ⊥)) := by
    simpa [add_comm] using
      (hshift 2 (toLex (0, ⊥))).trans (by rw [hk₀]; simp [add_comm])
  rw [hk₀, hk] at h1; rw [hk, hf2] at h2
  have hk1 : k₀ ≤ k := by
    rcases Prod.Lex.le_iff.mp h1 with h | ⟨h, _⟩ <;> simp [rayShift, z] at h <;> omega
  have hk2 : k ≤ k₀ := by
    rcases Prod.Lex.lt_iff.mp h2 with h | ⟨_, hbot⟩
    · simp [rayShift, z] at h; omega
    · exact absurd hbot (by simp [rayShift, z])
  rw [hk, le_antisymm hk2 hk1]

/-- Corner blow-up identity on `RayCover R`:
`stepLift (a - 1) ∘ stepLift (-1) ∘ stepLift (b - 1) = stepLift a ∘ stepLift b`. -/
theorem stepLift_cornerBlowup (a b : ℤ) (x : RayCover R) :
    stepLift (a - 1) (stepLift (-1) (stepLift (b - 1) x)) = stepLift a (stepLift b x) := by
  let e : RayCover R ≃o RayCover R :=
    ((((stepLift (b - 1)).trans (stepLift (-1))).trans (stepLift (a - 1))).trans
      (stepLift a).symm).trans (stepLift b).symm
  have hray (y : RayCover R) : ∃ k : ℤ, e y = rayShift (2 * k) y := by
    obtain ⟨c₁, hc₁, hv₁⟩ := exists_pos_smul_rayVec_stepLift (b - 1) y
    obtain ⟨c₂, hc₂, hv₂⟩ := exists_pos_smul_rayVec_stepLift (-1) (stepLift (b - 1) y)
    obtain ⟨c₃, hc₃, hv₃⟩ :=
      exists_pos_smul_rayVec_stepLift (a - 1) (stepLift (-1) (stepLift (b - 1) y))
    obtain ⟨c₄, hc₄, hv₄⟩ := exists_pos_smul_rayVec_stepLift b y
    obtain ⟨c₅, hc₅, hv₅⟩ := exists_pos_smul_rayVec_stepLift a (stepLift b y)
    have hmat := congrArg (fun M : SL(2, ℤ) ↦ ((M : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec y)
      (stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one a b)
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
      hv₁, hv₂, hv₃, hv₄, hv₅, Matrix.mulVec_smul, smul_smul] at hmat
    have hpos : 0 < c₃ * c₂ * c₁ := mul_pos (mul_pos hc₃ hc₂) hc₁
    have hpos' : 0 < c₅ * c₄ := mul_pos hc₅ hc₄
    have hdiv : rayVec (stepLift (a - 1) (stepLift (-1) (stepLift (b - 1) y))) =
        ((c₅ * c₄) / (c₃ * c₂ * c₁)) • rayVec (stepLift a (stepLift b y)) := by
      have hmul : (c₁ * (c₂ * c₃)) • rayVec (stepLift (a - 1) (stepLift (-1) (stepLift (b - 1) y))) =
          (c₄ * c₅) • rayVec (stepLift a (stepLift b y)) := hmat
      have hne : c₁ * (c₂ * c₃) ≠ 0 := (mul_pos hc₁ (mul_pos hc₂ hc₃)).ne'
      have hdiv' : ((c₅ * c₄) / (c₃ * c₂ * c₁)) = (c₄ * c₅) / (c₁ * (c₂ * c₃)) := by ring
      rw [hdiv']
      calc rayVec _ = (c₁ * (c₂ * c₃))⁻¹ • ((c₁ * (c₂ * c₃)) • rayVec _) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = (c₁ * (c₂ * c₃))⁻¹ • ((c₄ * c₅) • rayVec _) := by rw [hmul]
        _ = ((c₄ * c₅) / (c₁ * (c₂ * c₃))) • rayVec _ := by rw [smul_smul, div_eq_inv_mul]
    obtain ⟨_, k, hk⟩ := (rayVec_eq_smul_iff (div_pos hpos' hpos)).mp hdiv
    exact ⟨k, (stepLift b).injective ((stepLift a).injective (by simpa [e] using hk))⟩
  obtain ⟨k, hk⟩ := exists_forall_eq_rayShift_two_mul e.strictMono
    (fun m y ↦ (stepLift b).injective ((stepLift a).injective (by simp [e]))) hray
  have h0 : e (toLex (0, ⊥)) = toLex (0, ⊥) := by
    apply (stepLift b).injective; apply (stepLift a).injective
    simp only [e, OrderIso.trans_apply, OrderIso.apply_symm_apply, stepLift_bot]
    have h1 : stepLift (R := R) (-1) (toLex (0, ((0 : R) : WithBot R))) =
        toLex (0, ((1 : R) : WithBot R)) := by
      simp [stepLift, stepLiftFun, stepSlope, rayShift]
    rw [h1]
    simp [stepLift, stepLiftFun]
  have hk0 : k = 0 := by
    have := (hk (toLex (0, ⊥))).symm.trans h0; simp at this; omega
  have hx := congrArg (fun y ↦ stepLift a (stepLift b y)) (by simpa [hk0] using hk x)
  simpa [e] using hx

private def mapRayCover (f : ℚ →+* R) (x : RayCover ℚ) : RayCover R :=
  toLex ((ofLex x).1, WithBot.map f (ofLex x).2)

private theorem mapRayCover_stepLift (k : ℤ) (x : RayCover ℚ) :
    mapRayCover (Rat.castHom R) (stepLift k x) = stepLift k (mapRayCover (Rat.castHom R) x) := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  cases y with
  | bot => simp [mapRayCover, stepLift, stepLiftFun]
  | coe t =>
    dsimp only [mapRayCover, stepLift, RelIso.coe_fn_mk, Equiv.coe_fn_mk, stepLiftFun, stepSlope,
      ofLex_toLex, WithBot.map_coe]
    have hcast : (Rat.castHom R) (t + (k : ℚ)) = (Rat.castHom R t) + (k : R) := by simp
    have hlt : (Rat.castHom R t) + (k : R) < 0 ↔ t + (k : ℚ) < 0 := by
      rw [← hcast]; exact Rat.cast_lt_zero
    have heq : (Rat.castHom R t) + (k : R) = 0 ↔ t + (k : ℚ) = 0 := by
      rw [← hcast]; exact Rat.cast_eq_zero
    simp only [hlt, heq]
    split_ifs <;> simp [rayShift]

end OrderedField

end RayCover

/-! ### Lifted developing map -/

section DevLift

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The lifted developing automorphism of `RayCover R` after `r` steps around the cycle `d`,
matching `devMatrix d r` on rays (`exists_pos_smul_rayVec_devLift`). -/
def devLift {n : ℕ} (d : ZMod n → ℤ) : ℕ → (RayCover R ≃o RayCover R)
  | 0 => OrderIso.refl _
  | r + 1 => (stepLift (affineWeight d r)).trans (devLift d r)

@[simp] theorem devLift_zero {n : ℕ} (d : ZMod n → ℤ) :
    devLift (R := R) d 0 = OrderIso.refl _ := (rfl)

@[simp] theorem devLift_succ {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (x : RayCover R) :
    devLift d (r + 1) x = devLift d r (stepLift (affineWeight d r) x) := (rfl)

@[simp] theorem devLift_rayShift {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (m : ℤ) (x : RayCover R) :
    devLift d r (rayShift m x) = rayShift m (devLift d r x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih => simp [ih]

/-- Multiplicativity of `devLift` under addition of step counts. -/
theorem devLift_add {n : ℕ} (d : ZMod n → ℤ) (a b : ℕ) (x : RayCover R) :
    devLift d (a + b) x = devLift d a (devLift (fun i ↦ d (i + (a : ZMod n))) b x) := by
  induction b generalizing x with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, devLift_succ, ih, devLift_succ, affineWeight_shift, Nat.cast_add]

/-- Congruence of `devLift` on initial segments where `affineWeight` agrees. -/
theorem devLift_congr {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (r : ℕ)
    (h : ∀ m < r, affineWeight d₁ m = affineWeight d₂ m) :
    devLift (R := R) d₁ r = devLift (R := R) d₂ r := by
  induction r with
  | zero => rfl
  | succ r ih => ext x; simp [ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h r (Nat.lt_succ_self r)]

/-- `devMatrix d r` sends `rayVec x` to a positive multiple of `rayVec (devLift d r x)`. -/
theorem exists_pos_smul_rayVec_devLift {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (x : RayCover R) :
    ∃ c : R, 0 < c ∧
      ((devMatrix d r : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec x =
        c • rayVec (devLift d r x) := by
  induction r generalizing x with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ r ih =>
    obtain ⟨c₁, hc₁, hv₁⟩ := exists_pos_smul_rayVec_stepLift (affineWeight d r) x
    obtain ⟨c₂, hc₂, hv₂⟩ := ih (stepLift (affineWeight d r) x)
    exact ⟨c₁ * c₂, mul_pos hc₁ hc₂, by
      rw [devMatrix_succ, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
        hv₁, Matrix.mulVec_smul, hv₂, smul_smul, devLift_succ]⟩

private theorem mapRayCover_devLift {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (x : RayCover ℚ) :
    mapRayCover (Rat.castHom R) (devLift d r x) =
      devLift d r (mapRayCover (Rat.castHom R) x) := by
  induction r generalizing x with
  | zero => simp [mapRayCover]
  | succ r ih => simp [ih, mapRayCover_stepLift]

/-- After at least one step, `devLift` moves `(0, ⊥)` strictly forward. -/
theorem toLex_zero_bot_lt_devLift {n : ℕ} (d : ZMod n → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    toLex (0, (⊥ : WithBot R)) < devLift d r (toLex (0, ⊥)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r.eq_zero_or_pos with rfl | hpos
    · simp [Prod.Lex.lt_iff]
    · exact (ih hpos).trans_le ((devLift d r).monotone (by
        rcases (show affineWeight d r = affineWeight d r from rfl) with _
        change toLex (0, (⊥ : WithBot R)) ≤ stepLift (affineWeight d r) (toLex (0, ⊥))
        simp [Prod.Lex.le_iff]))

/-- Monotonicity of `devLift` in the self-intersection sequence `d`. -/
theorem devLift_le_of_le {n : ℕ} (hn : 2 ≤ n) {d₁ d₂ : ZMod n → ℤ} (h : ∀ i, d₁ i ≤ d₂ i)
    (r : ℕ) (x : RayCover R) : devLift d₁ r x ≤ devLift d₂ r x := by
  induction r generalizing x with
  | zero => exact le_rfl
  | succ r ih =>
    rw [devLift_succ, devLift_succ]
    refine (ih _).trans ((devLift (R := R) d₂ r).monotone ?_)
    simp only [affineWeight_of_ne_one (by omega : n ≠ 1)]
    exact stepLift_mono_param (h r) x

/-- Strictly lowering some self-intersection number strictly lowers `devLift d n` at some point. -/
theorem exists_devLift_lt_of_le_of_ne {n : ℕ} (hn : 2 ≤ n) {d₁ d₂ : ZMod n → ℤ}
    (h : ∀ i, d₁ i ≤ d₂ i) (hne : d₁ ≠ d₂) :
    ∃ x : RayCover R, devLift d₁ n x < devLift d₂ n x := by
  have : NeZero n := ⟨by omega⟩
  have hex : ∃ i : ZMod n, d₁ i < d₂ i := by
    by_contra hall; push Not at hall
    exact hne (funext fun i ↦ le_antisymm (h i) (hall i))
  obtain ⟨i, hi⟩ := hex
  set j := i.val
  have hj : j < n := ZMod.val_lt i
  let x : RayCover R :=
    (devLift (fun t ↦ d₁ (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1))).symm
      (toLex (0, ((0 : R) : WithBot R)))
  refine ⟨x, ?_⟩
  have hsplit (f : ZMod n → ℤ) : devLift f n x =
      devLift f j (stepLift (affineWeight f j)
        (devLift (fun t ↦ f (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x)) := by
    have hsum : j + 1 + (n - (j + 1)) = n := by omega
    exact (congrArg (fun r ↦ devLift f r x) hsum.symm).trans
      ((devLift_add f (j + 1) (n - (j + 1)) x).trans (by rw [devLift_succ]))
  rw [hsplit d₁, hsplit d₂]
  have htail : toLex (0, ((0 : R) : WithBot R)) ≤
      devLift (fun t ↦ d₂ (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x := by
    have hle := devLift_le_of_le hn (fun t ↦ h (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x
    simpa only [x, OrderIso.apply_symm_apply] using hle
  have hstep1 : stepLift (affineWeight d₁ j) (toLex (0, ((0 : R) : WithBot R))) <
      stepLift (affineWeight d₂ j) (toLex (0, ((0 : R) : WithBot R))) := by
    have hij : d₁ (j : ZMod n) < d₂ (j : ZMod n) := by rwa [show (j : ZMod n) = i from ZMod.natCast_zmod_val i]
    simp only [affineWeight_of_ne_one (by omega : n ≠ 1)]
    exact stepLift_strictMono_param hij 0 0
  have hmid : devLift d₁ j (stepLift (affineWeight d₁ j) (toLex (0, ((0 : R) : WithBot R)))) <
      devLift d₁ j (stepLift (affineWeight d₂ j)
        (devLift (fun t ↦ d₂ (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x)) :=
    (devLift d₁ j).strictMono (hstep1.trans_le ((stepLift (affineWeight d₂ j)).monotone htail))
  have hx : devLift (fun t ↦ d₁ (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x =
      toLex (0, ((0 : R) : WithBot R)) := OrderIso.apply_symm_apply _ _
  rw [hx]
  exact hmid.trans_le (devLift_le_of_le hn h j _)

/-- Corner blow-up at a non-final index `k` preserves `devLift d n` literally. -/
theorem devLift_cornerBlowup_of_lt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n}
    (hk : k.val + 1 < n) (x : RayCover R) :
    devLift (cornerBlowup d k) (n + 1) x = devLift d n x := by
  have hn : 2 ≤ n := by omega
  have hwt (f : ZMod n → ℤ) (i : ZMod n) : affineWeight f i = f i :=
    affineWeight_of_ne_one (by omega) f i
  have hwt' (j : ZMod (n + 1)) : affineWeight (cornerBlowup d k) j = cornerBlowup d k j :=
    affineWeight_of_ne_one (by omega) _ j
  have hleft : devLift (R := R) (cornerBlowup d k) k.val = devLift d k.val :=
    devLift_congr k.val fun m hm ↦ by rw [hwt', hwt]; exact cornerBlowup_natCast_of_lt d hk hm
  have htail :
      devLift (R := R) (fun j ↦ cornerBlowup d k (j + ((k.val + 3 : ℕ) : ZMod (n + 1))))
          (n - (k.val + 2)) =
        devLift (R := R) (fun i ↦ d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) :=
    devLift_congr (n - (k.val + 2)) fun m hm ↦ by
      rw [affineWeight_shift, affineWeight_shift, hwt', hwt]
      simpa [Nat.cast_add, show k.val + 3 + m - 1 = k.val + 2 + m by omega] using
        cornerBlowup_natCast_of_gt d (m := k.val + 3 + m) (by omega) (by omega)
  have hk1 : ((k.val + 1 : ℕ) : ZMod n) = (k.val : ZMod n) + 1 := by norm_cast
  have hk2 : ((k.val + 2 : ℕ) : ZMod (n + 1)) = (k.val : ZMod (n + 1)) + 2 := by norm_cast
  calc devLift (cornerBlowup d k) (n + 1) x
      = devLift (cornerBlowup d k) (k.val + 3 + (n - (k.val + 2))) x :=
        congrArg (fun r ↦ devLift (cornerBlowup d k) r x) (by omega)
    _ = devLift d k.val (stepLift (d k.val - 1) (stepLift (-1)
          (stepLift (d ((k.val : ZMod n) + 1) - 1)
            (devLift (fun i ↦ d (i + ((k.val + 2 : ℕ) : ZMod n))) (n - (k.val + 2)) x)))) := by
        rw [devLift_add, htail, show k.val + 3 = (k.val + 2) + 1 by omega, devLift_succ,
          show k.val + 2 = (k.val + 1) + 1 by omega, devLift_succ, devLift_succ, hleft]
        simp only [hwt', Nat.cast_add, Nat.cast_one, cornerBlowup_apply_self hn,
          cornerBlowup_apply_add_one hn, hk2, cornerBlowup_apply_add_two hn]
    _ = devLift d n x := by
        rw [stepLift_cornerBlowup]
        have hrhs := (congrArg (fun r ↦ devLift d r x)
          (show n = k.val + 2 + (n - (k.val + 2)) by omega)).trans
          (devLift_add d (k.val + 2) (n - (k.val + 2)) x)
        rw [hrhs, show k.val + 2 = (k.val + 1) + 1 by omega, devLift_succ, devLift_succ]
        simp only [hwt, hk1]

/-- Rotating a cycle conjugates `devLift d n` by `stepLift (affineWeight d 0)`. -/
theorem devLift_rotate {n : ℕ} (hn : 1 ≤ n) (d : ZMod n → ℤ) (x : RayCover R) :
    devLift (fun i ↦ d (i + 1)) n x =
      (stepLift (affineWeight d 0)).symm (devLift d n (stepLift (affineWeight d 0) x)) := by
  have : NeZero n := ⟨by omega⟩
  have h1 (y : RayCover R) : devLift d n y =
      stepLift (affineWeight d 0) (devLift (fun i ↦ d (i + 1)) (n - 1) y) := by
    have heq := congrArg (fun r ↦ devLift d r y) (show n = 1 + (n - 1) by omega)
    rw [heq, devLift_add, devLift_succ, devLift_zero]; simp
  have h2 : devLift (fun i ↦ d (i + 1)) n x =
      devLift (fun i ↦ d (i + 1)) (n - 1) (stepLift (affineWeight d 0) x) := by
    have heq := congrArg (fun r ↦ devLift (fun i ↦ d (i + 1)) r x) (Nat.sub_add_cancel hn).symm
    rw [heq, devLift_succ]; congr 2
    by_cases hn1 : n = 1
    · subst hn1; simp [Subsingleton.elim (1 : ZMod 1) 0]
    · simp [affineWeight_of_ne_one hn1, ZMod.natCast_sub_one_add_one hn]
  rw [h2, h1]; simp

end DevLift

/-! ### Winding number and monodromy obstructions -/

section WindingNumber

/-- A nonempty cycle with trivial monodromy has at least three components. -/
theorem three_le_of_monodromy_eq_one {n : ℕ} (hn : 1 ≤ n) {d : ZMod n → ℤ}
    (hd : monodromy d = 1) : 3 ≤ n := by
  by_contra hlt
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · have h := congrArg (fun M : SL(2, ℤ) ↦ M 0 0) hd
    simp [monodromy_def, devMatrix_succ, devMatrix_zero] at h
  · have h := congrArg (fun M : SL(2, ℤ) ↦ M 0 0) hd
    simp [monodromy_def, devMatrix_succ, devMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two] at h

/-- When `monodromy d = 1`, `devLift d n` shifts `RayCover ℚ` by a constant even number of
half-turns. -/
theorem exists_devLift_eq_rayShift_two_mul {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1) :
    ∃ w : ℤ, ∀ x : RayCover ℚ, devLift d n x = rayShift (2 * w) x := by
  refine exists_forall_eq_rayShift_two_mul (devLift (R := ℚ) d n).strictMono
    (devLift_rayShift d n) fun x ↦ ?_
  obtain ⟨c, hc, hv⟩ := exists_pos_smul_rayVec_devLift (R := ℚ) d n x
  rw [← monodromy_def, hd, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hv
  have hv' : rayVec (devLift d n x) = c⁻¹ • rayVec x := by
    calc rayVec _ = c⁻¹ • (c • rayVec _) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      _ = c⁻¹ • rayVec x := by rw [← hv]
  exact ((rayVec_eq_smul_iff (inv_pos.mpr hc)).mp hv').2

/-- The winding number of a cycle `d` with trivial monodromy: `devLift d n` advances every point
of `RayCover R` by `2 * windingNumber hd` half-turns. -/
noncomputable def windingNumber {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1) : ℤ :=
  Classical.choose (exists_devLift_eq_rayShift_two_mul hd)

/-- Over any linearly ordered field `R`, `devLift d n` shifts every point by
`2 * windingNumber hd` half-turns. -/
theorem devLift_eq_rayShift_two_mul_windingNumber
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1) (x : RayCover R) :
    devLift (R := R) d n x = rayShift (2 * windingNumber hd) x := by
  have hQ := Classical.choose_spec (exists_devLift_eq_rayShift_two_mul hd)
  obtain ⟨k, hk⟩ := exists_forall_eq_rayShift_two_mul (devLift (R := R) d n).strictMono
    (devLift_rayShift d n) fun y ↦ by
      obtain ⟨c, hc, hv⟩ := exists_pos_smul_rayVec_devLift (R := R) d n y
      rw [← monodromy_def, hd, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hv
      have hv' : rayVec (devLift d n y) = c⁻¹ • rayVec y := by
        calc rayVec _ = c⁻¹ • (c • rayVec _) := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
          _ = c⁻¹ • rayVec y := by rw [← hv]
      exact ((rayVec_eq_smul_iff (inv_pos.mpr hc)).mp hv').2
  have hbot : devLift (R := R) d n (toLex (0, ⊥)) =
      rayShift (2 * windingNumber hd) (toLex (0, ⊥)) := by
    have h := congrArg (mapRayCover (Rat.castHom R)) (hQ (toLex (0, ⊥)))
    rw [mapRayCover_devLift] at h
    simpa only [mapRayCover, rayShift_apply, zero_add, ofLex_toLex, WithBot.map_bot,
      windingNumber] using h
  have hkeq : k = windingNumber hd := by
    have := (hk (toLex (0, ⊥))).symm.trans hbot; simp at this; omega
  rw [hk x, hkeq]

/-- Every nonempty cycle with trivial monodromy has winding number at least `1`. -/
theorem one_le_windingNumber {n : ℕ} (hn : 1 ≤ n) {d : ZMod n → ℤ} (hd : monodromy d = 1) :
    1 ≤ windingNumber hd := by
  have h := toLex_zero_bot_lt_devLift (R := ℚ) d hn
  rw [devLift_eq_rayShift_two_mul_windingNumber hd] at h
  have := rayShift_lt_iff.mp (show rayShift 0 (toLex (0, (⊥ : WithBot ℚ))) <
    rayShift (2 * windingNumber hd) (toLex (0, ⊥)) by simpa using h)
  omega

private theorem windingNumber_congr {n : ℕ} {d₁ d₂ : ZMod n → ℤ} (h : d₁ = d₂)
    (hd₁ : monodromy d₁ = 1) (hd₂ : monodromy d₂ = 1) :
    windingNumber hd₁ = windingNumber hd₂ := by
  subst h; rfl

/-- Rotating a cycle preserves `windingNumber`. -/
theorem windingNumber_rotate {n : ℕ} (hn : 1 ≤ n) {d : ZMod n → ℤ} (hd : monodromy d = 1)
    (hd' : monodromy (fun i ↦ d (i + 1)) = 1) : windingNumber hd' = windingNumber hd := by
  have h := devLift_rotate (R := ℚ) hn d (toLex (0, ⊥))
  rw [devLift_eq_rayShift_two_mul_windingNumber hd',
    devLift_eq_rayShift_two_mul_windingNumber hd,
    ← stepLift_rayShift, OrderIso.symm_apply_apply] at h
  have : 2 * windingNumber hd' = 2 * windingNumber hd := by
    simpa using congrArg (fun p : RayCover ℚ ↦ (ofLex p).1) h
  omega

/-- Corner blow-up preserves `windingNumber`. -/
theorem windingNumber_cornerBlowup {n : ℕ} (hn : 2 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (hd : monodromy d = 1) (hd' : monodromy (cornerBlowup d k) = 1) :
    windingNumber hd' = windingNumber hd := by
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
  · have h := devLift_cornerBlowup_of_lt (R := ℚ) d (by omega : k.val + 1 < n) (toLex (0, ⊥))
    rw [devLift_eq_rayShift_two_mul_windingNumber hd',
      devLift_eq_rayShift_two_mul_windingNumber hd] at h
    have : 2 * windingNumber hd' = 2 * windingNumber hd := by
      simpa using congrArg (fun p : RayCover ℚ ↦ (ofLex p).1) h
    omega
  · let dRot : ZMod n → ℤ := fun i ↦ d (i + 1)
    let k' : Fin n := ⟨n - 2, by omega⟩
    have hrot : (fun j ↦ cornerBlowup d k (j + 1)) = cornerBlowup dRot k' :=
      funext (cornerBlowup_rotate_of_last hn d k hk)
    have hmdRot : monodromy dRot = 1 := by rw [monodromy_rotate, hd]; simp
    have hmdCB : monodromy (cornerBlowup dRot k') = 1 := by rw [← hrot, monodromy_rotate, hd']; simp
    have h1 := windingNumber_rotate (by omega) hd' (by rwa [hrot])
    have h2 : windingNumber hmdCB = windingNumber hmdRot := by
      have h := devLift_cornerBlowup_of_lt (R := ℚ) dRot (k := k') (by dsimp [k']; omega)
        (toLex (0, ⊥))
      rw [devLift_eq_rayShift_two_mul_windingNumber hmdCB,
        devLift_eq_rayShift_two_mul_windingNumber hmdRot] at h
      have : 2 * windingNumber hmdCB = 2 * windingNumber hmdRot := by
        simpa using congrArg (fun p : RayCover ℚ ↦ (ofLex p).1) h
      omega
    exact h1.symm.trans ((windingNumber_congr hrot _ hmdCB).trans
      (h2.trans (windingNumber_rotate (by omega) hd hmdRot)))

/-- A chain of corner blow-ups preserves `windingNumber`. -/
theorem CornerBlowupChain.windingNumber_eq {n n' : ℕ} (hn : 2 ≤ n)
    {d : ZMod n → ℤ} {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d')
    (hd : monodromy d = 1) (hd' : monodromy d' = 1) :
    windingNumber hd' = windingNumber hd := by
  induction c with
  | refl => rfl
  | @step m d₁ c' k ih =>
    have hd₁ : monodromy d₁ = 1 := isConj_one_right.mp (hd' ▸ isConj_monodromy_cornerBlowup d₁ k)
    have hm : 2 ≤ m := hn.trans c'.le_length
    exact (windingNumber_cornerBlowup hm d₁ k hd₁ hd').trans (ih hd₁)

/-- Strictly lowering any self-intersection number below a cycle with trivial monodromy and
winding number `1` destroys trivial monodromy (Gross–Hacking–Keel, Lemma 1.8). -/
theorem monodromy_ne_one_of_le_of_ne {n : ℕ} (hn : 3 ≤ n) {d d₀ : ZMod n → ℤ}
    (hd₀ : monodromy d₀ = 1) (hw₀ : windingNumber hd₀ = 1)
    (hle : ∀ i, d i ≤ d₀ i) (hne : d ≠ d₀) : monodromy d ≠ 1 := by
  intro hd
  have hw := one_le_windingNumber (by omega) hd
  obtain ⟨x, hx⟩ := exists_devLift_lt_of_le_of_ne (R := ℚ) (by omega) hle hne
  rw [devLift_eq_rayShift_two_mul_windingNumber hd,
    devLift_eq_rayShift_two_mul_windingNumber hd₀, hw₀] at hx
  have := rayShift_lt_iff.mp hx; omega

/-- Below a cycle with trivial monodromy and winding number `1`, trivial monodromy holds only at
`d = d₀`. -/
theorem monodromy_eq_one_iff_eq_of_le {n : ℕ} (hn : 3 ≤ n) {d d₀ : ZMod n → ℤ}
    (hd₀ : monodromy d₀ = 1) (hw₀ : windingNumber hd₀ = 1) (hle : ∀ i, d i ≤ d₀ i) :
    monodromy d = 1 ↔ d = d₀ :=
  ⟨fun hd ↦ by_contra fun hne ↦ monodromy_ne_one_of_le_of_ne hn hd₀ hw₀ hle hne hd,
   fun h ↦ h ▸ hd₀⟩

/-- No chain of corner blow-ups of a cycle obtained by strictly lowering entries below a cycle
with trivial monodromy and winding number `1` has trivial monodromy. -/
theorem CornerBlowupChain.monodromy_ne_one_of_le_of_ne {n n' : ℕ} (hn : 3 ≤ n)
    {d d₀ : ZMod n → ℤ} {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d')
    (hd₀ : monodromy d₀ = 1) (hw₀ : windingNumber hd₀ = 1)
    (hle : ∀ i, d i ≤ d₀ i) (hne : d ≠ d₀) : monodromy d' ≠ 1 := fun hd' ↦
  TauCeti.LogCalabiYau.monodromy_ne_one_of_le_of_ne hn hd₀ hw₀ hle hne
    (isConj_one_right.mp (hd' ▸ c.isConj_monodromy))

/-- No chain of corner blow-ups of a cycle of length `1` or `2` has trivial monodromy. -/
theorem CornerBlowupChain.monodromy_ne_one_of_le_two {n n' : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2)
    {d : ZMod n → ℤ} {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d') : monodromy d' ≠ 1 :=
  fun hd' ↦ by
    have hd : monodromy d = 1 := isConj_one_right.mp (hd' ▸ c.isConj_monodromy)
    have := three_le_of_monodromy_eq_one hn1 hd; omega

end WindingNumber

/-! ### Concrete checks -/

section Checks

/-- The triangle of lines in `ℙ²` has winding number `1`. -/
theorem windingNumber_projectivePlane : windingNumber monodromy_projectivePlane = 1 := by
  have h := devLift_eq_rayShift_two_mul_windingNumber (R := ℚ) monodromy_projectivePlane
    (toLex (0, ⊥))
  have hev : devLift (R := ℚ) (fun _ : ZMod 3 ↦ (1 : ℤ)) 3 (toLex (0, ⊥)) = toLex (2, ⊥) := by
    simp [devLift, stepLift, stepLiftFun, stepSlope, rayShift]; norm_num
  rw [hev] at h
  have : (2 : ℤ) = 2 * windingNumber monodromy_projectivePlane := by
    simpa [rayShift] using congrArg (fun p : RayCover ℚ ↦ (ofLex p).1) h
  omega

/-- Every Hirzebruch surface `F_N` has winding number `1`. -/
theorem windingNumber_hirzebruch (N : ℤ) : windingNumber (monodromy_hirzebruch N) = 1 := by
  have h := devLift_eq_rayShift_two_mul_windingNumber (R := ℚ) (monodromy_hirzebruch N)
    (toLex (0, ⊥))
  let d : ZMod 4 → ℤ := ![-N, 0, N, 0] ∘ (ZMod.finEquiv 4).symm
  have hd (i : Fin 4) : d (i.val : ZMod 4) = ![-N, 0, N, 0] i := by
    have hi : (i.val : ZMod 4) = ZMod.finEquiv 4 i := by fin_cases i <;> rfl
    rw [hi]; simp [d]
  have hev : devLift (R := ℚ) d 4 (toLex (0, ⊥)) = toLex (2, ⊥) := by
    change devLift (R := ℚ) d (3 + 1) (toLex (0, ⊥)) = toLex (2, ⊥)
    rw [devLift_succ, devLift_succ, devLift_succ, devLift_succ, devLift_zero, OrderIso.refl_apply]
    simp only [affineWeight_of_ne_one (by decide : (4 : ℕ) ≠ 1),
      show (0 : ℕ) = (0 : Fin 4).val by rfl, show (1 : ℕ) = (1 : Fin 4).val by rfl,
      show (2 : ℕ) = (2 : Fin 4).val by rfl, show (3 : ℕ) = (3 : Fin 4).val by rfl, hd]
    have h0 : stepLift (R := ℚ) 0 (toLex (0, ⊥)) = toLex (0, ((0 : ℚ) : WithBot ℚ)) :=
      stepLift_bot 0 0
    have hfinal : stepLift (R := ℚ) (-N) (stepLift 0 (stepLift N (toLex (0, ((0 : ℚ) : WithBot ℚ))))) =
        toLex (2, ⊥) := by
      rcases lt_trichotomy (N : ℚ) 0 with hN | hN | hN
      · have s1 : stepLift (R := ℚ) N (toLex (0, ((0 : ℚ) : WithBot ℚ))) =
            toLex (0, ((-(N : ℚ)⁻¹ : ℚ) : WithBot ℚ)) := by
          simp [stepLift, stepLiftFun, stepSlope, hN, rayShift]
        have hpos : (0 : ℚ) < -(N : ℚ)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hN)
        have s2 : stepLift (R := ℚ) 0 (toLex (0, ((-(N : ℚ)⁻¹ : ℚ) : WithBot ℚ))) =
            toLex (1, ((N : ℚ) : WithBot ℚ)) := by
          simp [stepLift, stepLiftFun, stepSlope, hpos.not_gt, hpos.ne', rayShift]
        have s3 : stepLift (R := ℚ) (-N) (toLex (1, ((N : ℚ) : WithBot ℚ))) = toLex (2, ⊥) := by
          simp [stepLift, stepLiftFun, stepSlope, rayShift]
        rw [s1, s2, s3]
      · have hN0 : N = 0 := by exact_mod_cast hN
        subst hN0; simp [stepLift, stepLiftFun, stepSlope, rayShift]
      · have s1 : stepLift (R := ℚ) N (toLex (0, ((0 : ℚ) : WithBot ℚ))) =
            toLex (1, ((-(N : ℚ)⁻¹ : ℚ) : WithBot ℚ)) := by
          simp [stepLift, stepLiftFun, stepSlope, hN.not_gt, hN.ne', rayShift]
        have hneg : (-(N : ℚ)⁻¹ : ℚ) < 0 := neg_lt_zero.mpr (inv_pos.mpr hN)
        have s2 : stepLift (R := ℚ) 0 (toLex (1, ((-(N : ℚ)⁻¹ : ℚ) : WithBot ℚ))) =
            toLex (1, ((N : ℚ) : WithBot ℚ)) := by
          simp [stepLift, stepLiftFun, stepSlope, hneg, rayShift]
        have s3 : stepLift (R := ℚ) (-N) (toLex (1, ((N : ℚ) : WithBot ℚ))) = toLex (2, ⊥) := by
          simp [stepLift, stepLiftFun, stepSlope, rayShift]
        rw [s1, s2, s3]
    exact h0.symm ▸ hfinal
  rw [hev] at h
  have : (2 : ℤ) = 2 * windingNumber (monodromy_hirzebruch N) := by
    simpa [rayShift] using congrArg (fun p : RayCover ℚ ↦ (ofLex p).1) h
  omega

/-- The double cycle `(1, 1, 1, 1, 1, 1)` has trivial monodromy. -/
theorem monodromy_doubleProjectivePlane : monodromy (fun _ : ZMod 6 ↦ (1 : ℤ)) = 1 := by
  have h3 : devMatrix (fun _ : ZMod 6 ↦ (1 : ℤ)) 3 = 1 :=
    (devMatrix_congr (d₂ := fun _ : ZMod 3 ↦ (1 : ℤ)) 3 fun _ _ ↦ by simp).trans
      ((monodromy_def (fun _ : ZMod 3 ↦ (1 : ℤ))).symm.trans monodromy_projectivePlane)
  rw [monodromy_def, show (6 : ℕ) = 3 + 3 by rfl, devMatrix_add, h3, one_mul]

/-- The double cycle `(1, 1, 1, 1, 1, 1)` has winding number `2`, showing that trivial monodromy
alone does not force winding number `1`. -/
theorem windingNumber_doubleProjectivePlane :
    windingNumber monodromy_doubleProjectivePlane = 2 := by
  have h3 (x : RayCover ℚ) :
      devLift (R := ℚ) (fun _ : ZMod 6 ↦ (1 : ℤ)) 3 x = rayShift 2 x := by
    rw [devLift_congr (d₂ := fun _ : ZMod 3 ↦ (1 : ℤ)) 3 fun _ _ ↦ by simp,
      devLift_eq_rayShift_two_mul_windingNumber monodromy_projectivePlane,
      windingNumber_projectivePlane]; simp
  have h := devLift_eq_rayShift_two_mul_windingNumber (R := ℚ) monodromy_doubleProjectivePlane
    (toLex (0, ⊥))
  have h6 : devLift (R := ℚ) (fun _ : ZMod 6 ↦ (1 : ℤ)) 6 (toLex (0, ⊥)) = toLex (4, ⊥) := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, devLift_add, h3, h3]; simp
  rw [h6] at h
  have : (4 : ℤ) = 2 * windingNumber monodromy_doubleProjectivePlane := by
    simpa [rayShift] using congrArg (fun p : RayCover ℚ ↦ (ofLex p).1) h
  omega

/-- Strictly lowering any self-intersection number of the `ℙ²` triangle `(1, 1, 1)` yields
nontrivial monodromy, even after arbitrary corner blow-ups. -/
theorem monodromy_ne_one_of_le_projectivePlane {n' : ℕ} {d : ZMod 3 → ℤ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') (hle : ∀ i, d i ≤ 1) (hne : d ≠ fun _ ↦ 1) :
    monodromy d' ≠ 1 :=
  c.monodromy_ne_one_of_le_of_ne (by decide) monodromy_projectivePlane
    windingNumber_projectivePlane hle hne

/-- No chain of corner blow-ups of `(ℙ², nodal cubic)` has trivial monodromy. -/
theorem monodromy_ne_one_of_cornerBlowupChain_nodalCubic {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain (fun _ : ZMod 1 ↦ (9 : ℤ)) d') : monodromy d' ≠ 1 :=
  c.monodromy_ne_one_of_le_two le_rfl (by decide)

end Checks

end TauCeti.LogCalabiYau
