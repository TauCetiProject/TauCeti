/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Order.Hom.Lex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Geometry.LogCalabiYau.Cycle.Monodromy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.Order.Field.Power

/-!
# Winding number and interior blow-up monodromy obstruction for cycles

Let `D = D₁ + ⋯ + Dₙ` be a cycle of rational curves with self-intersection numbers `dᵢ = Dᵢ² ∈ ℤ`.
The developing matrices `devMatrix d r` act linearly on `R²` and therefore on its rays. Lifting
the action of `stepMatrix k = [[0, -1], [1, -k]]` to an order automorphism `stepLift k` of the
ordered model `RayCover R = ℤ ×ₗ WithBot R` of lifted rays yields a developing automorphism
`devLift d r : RayCover R ≃o RayCover R`. Over `ℝ` this model represents the universal cover
of the circle of rays.

When `monodromy d = 1`, `devLift d n` shifts every point of `RayCover R` by `2 * windingNumber hd`
half-turns. For nonempty cycles this number of turns is positive (`one_le_windingNumber`). It is
invariant under rotation (`windingNumber_rotate`) and corner blow-ups
(`windingNumber_cornerBlowup`, `CornerBlowupChain.windingNumber_eq`). Because `stepLift k` is
strictly monotone in `k` off the axis `±(1, 0)`, strictly lowering any self-intersection number
below a cycle with trivial monodromy and winding number `1` destroys trivial monodromy
(`monodromy_ne_one_of_le_of_ne`), even after arbitrary corner blow-ups
(`CornerBlowupChain.monodromy_ne_one_of_le_of_ne`).

## Main declarations

* `TauCeti.LogCalabiYau.RayCover`, `rayShift`, `rayVec`, `stepLift`: lifted rays in `R²` and the
  lifted developing step automorphism, with the corner blow-up identity
  `stepLift_sub_one_mul_stepLift_neg_one_mul_stepLift_sub_one`.
* `TauCeti.LogCalabiYau.devLift`: the lifted developing automorphism after `r` steps, with
  monotonicity `devLift_le_of_le` and strictness `exists_devLift_lt_of_le_of_ne`. A blow-up at a
  non-final corner preserves the full product (`devLift_cornerBlowup_of_lt`).
* `TauCeti.LogCalabiYau.windingNumber`: the winding number of a cycle with `monodromy d = 1`,
  together with `one_le_windingNumber`, `devLift_eq_rayShift_two_mul_windingNumber`,
  `windingNumber_rotate`, `windingNumber_cornerBlowup`, and `CornerBlowupChain.windingNumber_eq`.
* `TauCeti.LogCalabiYau.monodromy_ne_one_of_le_of_ne`, `monodromy_eq_one_iff_eq_of_le`,
  and `CornerBlowupChain.monodromy_ne_one_of_le_of_ne`: the monodromy obstructions.
* Winding numbers for `ℙ²`, `F_N` and the double `ℙ²` cycle of length `6`, and the obstruction
  `monodromy_ne_one_of_le_projectivePlane` for cycles below `ℙ²`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, Example 1.7, and Lemma 1.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

/-! ### Lifted rays and developing steps -/

section RayCover

/-- The ordered model of lifted rays in `R²` has a half-turn index `m : ℤ` and a coordinate in
`WithBot R`, where `⊥` denotes `±(1, 0)` and `t : R` denotes `±(-t, 1)`. For `R = ℝ` it models
the universal cover of the circle of rays. -/
abbrev RayCover (R : Type*) := ℤ ×ₗ WithBot R

/-- Shift along `RayCover R` by `m` half-turns as an order automorphism. -/
def rayShift {R : Type*} [Preorder R] (m : ℤ) : RayCover R ≃o RayCover R :=
  Prod.Lex.prodLexCongr (OrderIso.addRight m) (OrderIso.refl (WithBot R))

@[simp] theorem rayShift_apply {R : Type*} [Preorder R] (m a : ℤ) (y : WithBot R) :
    rayShift m (toLex (a, y)) = toLex (a + m, y) := (rfl)

@[simp] theorem rayShift_zero {R : Type*} [Preorder R] (x : RayCover R) : rayShift 0 x = x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := toLex.surjective x
  simp

@[simp] theorem rayShift_add {R : Type*} [Preorder R] (m₁ m₂ : ℤ) (x : RayCover R) :
    rayShift m₁ (rayShift m₂ x) = rayShift (m₁ + m₂) x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := toLex.surjective x
  simp [add_assoc, add_comm m₁ m₂]

@[simp] theorem rayShift_symm {R : Type*} [Preorder R] (m : ℤ) :
    (rayShift (R := R) m).symm = rayShift (-m) := by
  ext x
  rw [OrderIso.symm_apply_eq, rayShift_add, add_neg_cancel, rayShift_zero]

@[simp] theorem rayShift_lt_rayShift_iff_left {R : Type*} [Preorder R]
    {m₁ m₂ : ℤ} {x : RayCover R} :
    rayShift m₁ x < rayShift m₂ x ↔ m₁ < m₂ := by
  obtain ⟨⟨a, y⟩, rfl⟩ := toLex.surjective x
  simp [Prod.Lex.lt_iff, rayShift_apply]

@[simp] theorem rayShift_le_rayShift_iff_left {R : Type*} [Preorder R]
    {m₁ m₂ : ℤ} {x : RayCover R} :
    rayShift m₁ x ≤ rayShift m₂ x ↔ m₁ ≤ m₂ := by
  obtain ⟨⟨a, y⟩, rfl⟩ := toLex.surjective x
  simp [rayShift_apply, Prod.Lex.toLex_le_toLex']

@[simp] theorem rayShift_left_inj {R : Type*} [Preorder R] {m₁ m₂ : ℤ} {x : RayCover R} :
    rayShift m₁ x = rayShift m₂ x ↔ m₁ = m₂ := by
  obtain ⟨⟨a, y⟩, rfl⟩ := toLex.surjective x
  constructor
  · intro h
    exact add_left_cancel (congrArg (fun z : RayCover R ↦ (ofLex z).1) h)
  · rintro rfl
    rfl

/-- A representative nonzero vector in `R²` on the ray indexed by `x : RayCover R`. -/
def rayVec {R : Type*} [Field R] (x : RayCover R) : Fin 2 → R :=
  match (ofLex x).2 with
  | ⊥ => ((-1 : R) ^ (ofLex x).1) • ![1, 0]
  | (t : R) => ((-1 : R) ^ (ofLex x).1) • ![-t, 1]

@[simp] theorem rayVec_bot {R : Type*} [Field R] (m : ℤ) :
    rayVec (toLex (m, (⊥ : WithBot R))) = ((-1 : R) ^ m) • ![1, 0] := (rfl)

@[simp] theorem rayVec_coe {R : Type*} [Field R] (m : ℤ) (t : R) :
    rayVec (toLex (m, (t : WithBot R))) = ((-1 : R) ^ m) • ![-t, 1] := (rfl)

@[simp] theorem rayVec_coe_zero {R : Type*} [Field R] (m : ℤ) :
    rayVec (toLex (m, (0 : WithBot R))) = ((-1 : R) ^ m) • ![0, 1] := by
  simpa only [WithBot.coe_zero, neg_zero] using rayVec_coe m (0 : R)

/-- Every point of `RayCover R` determines a nonzero vector. -/
@[simp] theorem rayVec_ne_zero {R : Type*} [Field R] (x : RayCover R) : rayVec x ≠ 0 := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  have hpow : (-1 : R) ^ m ≠ 0 := zpow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  cases y with
  | bot => intro h; have := congrFun h 0; simp [hpow] at this
  | coe t => intro h; have := congrFun h 1; simp [hpow] at this

/-- Each half-turn changes the sign of the ray representative. -/
@[simp] theorem rayVec_rayShift {R : Type*} [Field R] [Preorder R] (k : ℤ) (x : RayCover R) :
    rayVec (rayShift k x) = (-1 : R) ^ k • rayVec x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  cases y <;> simp only [rayShift_apply, rayVec_bot, rayVec_coe,
    zpow_add₀ (neg_ne_zero.mpr one_ne_zero : (-1 : R) ≠ 0), smul_smul, mul_comm]

/-- Shifting by an even number of half-turns fixes `rayVec`. -/
@[simp high] theorem rayVec_rayShift_two_mul {R : Type*} [Field R] [Preorder R] (k : ℤ)
    (x : RayCover R) :
    rayVec (rayShift (2 * k) x) = rayVec x := by
  rw [rayVec_rayShift, (even_two_mul k).neg_one_zpow, one_smul]

/-- A strictly monotone map of lifted rays that commutes with half-turn shifts and preserves
each oriented ray is the same shift `rayShift (2 * k)` by `k` full turns at every point. -/
theorem exists_forall_eq_rayShift_two_mul {R : Type*} [PartialOrder R]
    {f : RayCover R → RayCover R}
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
    rcases Prod.Lex.le_iff.mp h1 with h | ⟨h, _⟩ <;> simp [rayShift_apply, z] at h <;> omega
  have hk2 : k ≤ k₀ := by
    rcases Prod.Lex.lt_iff.mp h2 with h | ⟨_, hbot⟩
    · simp [rayShift_apply, z] at h; omega
    · exact absurd hbot (by simp [rayShift_apply, z])
  rw [hk, le_antisymm hk2 hk1]

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Every nonzero vector of `R²` lies on the ray of some point in `[(0, ⊥), (2, ⊥))`. -/
theorem exists_eq_smul_rayVec_of_ne_zero {v : Fin 2 → R} (hv : v ≠ 0) :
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
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, k, rfl⟩; simp only [rayVec_rayShift_two_mul, one_smul]⟩
  have h1ne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨⟨m₁, y₁⟩, rfl⟩ := toLex.surjective x₁
  obtain ⟨⟨m₂, y₂⟩, rfl⟩ := toLex.surjective x₂
  have h0 := congrFun h 0; have h1 := congrFun h 1
  cases y₁ <;> cases y₂
  · simp only [rayVec_bot, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one] at h0
    obtain ⟨rfl, k, hk⟩ := eq_one_and_eq_add_two_mul_of_neg_one_zpow_eq_mul hc h0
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
    obtain ⟨rfl, k, hk⟩ := eq_one_and_eq_add_two_mul_of_neg_one_zpow_eq_mul hc h1
    have hsame : (-1 : R) ^ m₁ = (-1 : R) ^ m₂ := by
      rw [hk, zpow_add₀ h1ne, (even_two_mul k).neg_one_zpow, mul_one]
    simp only [rayVec_coe, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, one_mul,
      hsame] at h0
    have ht : t₁ = t₂ := by linarith [mul_left_cancel₀ (zpow_ne_zero m₂ h1ne) h0]
    exact ⟨rfl, k, by simp [hk, ht]⟩

/-- For the ray represented by `(-s, 1)`, lift the negative reciprocal of its affine coordinate
`s`. For `s ≠ 0` the image has coordinate `-s⁻¹`, and for `s = 0` it is the horizontal ray
at `toLex (1, ⊥)`. -/
def stepSlope (s : R) : RayCover R :=
  if s < 0 then toLex (0, ((-s⁻¹ : R) : WithBot R))
  else if s = 0 then toLex (1, ⊥)
  else toLex (1, ((-s⁻¹ : R) : WithBot R))

omit [IsStrictOrderedRing R] in
@[simp] theorem stepSlope_of_neg {t : R} (ht : t < 0) :
    stepSlope t = toLex (0, ((-t⁻¹ : R) : WithBot R)) := by simp [stepSlope, ht]

omit [IsStrictOrderedRing R] in
@[simp] theorem stepSlope_zero : stepSlope (0 : R) = toLex (1, ⊥) := by simp [stepSlope]

omit [IsStrictOrderedRing R] in
@[simp] theorem stepSlope_of_pos {t : R} (ht : 0 < t) :
    stepSlope t = toLex (1, ((-t⁻¹ : R) : WithBot R)) := by
  simp [stepSlope, ht.not_gt, ht.ne']

/-- The lifted negative reciprocal is strictly increasing in the affine coordinate. -/
theorem stepSlope_strictMono : StrictMono (stepSlope (R := R)) := by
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

/-- The lifted image of each finite affine coordinate lies strictly between `toLex (0, 0)`
and `toLex (1, 0)`, successive lifts of the ray represented by `(0, 1)` up to sign. -/
theorem stepSlope_mem_Ioo (s : R) :
    stepSlope s ∈ Set.Ioo (toLex (0, ((0 : R) : WithBot R)))
      (toLex (1, ((0 : R) : WithBot R))) := by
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
      have ⟨h1, h2⟩ := stepSlope_mem_Ioo (t + (k : R))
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
        simpa [stepLiftFun] using (rayShift (R := R) m₁).strictMono (stepSlope_mem_Ioo (t + k)).1
    | coe t₁ =>
      cases y₂ with
      | bot => simp at hy
      | coe t₂ =>
        exact (rayShift (R := R) m₁).strictMono (stepSlope_strictMono
          (by have := WithBot.coe_lt_coe.mp hy; linarith))

/-- The lifted action of `stepMatrix k` as an order automorphism of `RayCover R`. -/
def stepLift (k : ℤ) : RayCover R ≃o RayCover R :=
  StrictMono.orderIsoOfRightInverse (stepLiftFun k) (stepLiftFun_strictMono k)
    (transitionLiftFun k) (stepLiftFun_transitionLiftFun k)

@[simp] theorem stepLift_bot (k m : ℤ) :
    stepLift (R := R) k (toLex (m, ⊥)) = toLex (m, (0 : WithBot R)) := (rfl)

@[simp] theorem stepLift_coe (k m : ℤ) (t : R) :
    stepLift k (toLex (m, (t : WithBot R))) = rayShift m (stepSlope (t + k)) := (rfl)

@[simp] theorem stepLift_coe_zero (k m : ℤ) :
    stepLift k (toLex (m, (0 : WithBot R))) = rayShift m (stepSlope (k : R)) := by
  simpa only [WithBot.coe_zero, zero_add] using stepLift_coe k m (0 : R)

@[simp] theorem stepLift_coe_one (k m : ℤ) :
    stepLift k (toLex (m, (1 : WithBot R))) = rayShift m (stepSlope (1 + (k : R))) := by
  simpa only [WithBot.coe_one] using stepLift_coe k m (1 : R)

@[simp] theorem stepLift_symm_bot (k m : ℤ) :
    (stepLift (R := R) k).symm (toLex (m, ⊥)) = toLex (m - 1, ((-(k : R) : R) : WithBot R)) :=
  (rfl)

@[simp] theorem stepLift_symm_coe_zero (k m : ℤ) :
    (stepLift k).symm (toLex (m, (0 : WithBot R))) = toLex (m, ⊥) := by
  exact ((stepLift k).symm_apply_eq).mpr (stepLift_bot k m).symm

-- `orderIsoOfRightInverse` uses the supplied `transitionLiftFun` as its inverse function.
private theorem stepLift_symm_apply (k : ℤ) (x : RayCover R) :
    (stepLift k).symm x = transitionLiftFun k x := (rfl)

@[simp] theorem stepLift_symm_coe_of_pos (k m : ℤ) {t : R} (ht : 0 < t) :
    (stepLift k).symm (toLex (m, (t : WithBot R))) =
      toLex (m, ((-t⁻¹ - k : R) : WithBot R)) := by
  rw [stepLift_symm_apply]
  simp [transitionLiftFun, ht]

@[simp] theorem stepLift_symm_coe_of_neg (k m : ℤ) {t : R} (ht : t < 0) :
    (stepLift k).symm (toLex (m, (t : WithBot R))) =
      toLex (m - 1, ((-t⁻¹ - k : R) : WithBot R)) := by
  rw [stepLift_symm_apply]
  simp [transitionLiftFun, ht.not_gt, ht.ne]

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
      ((stepMatrix k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] =
        ![-b, a - (k : R) * b] := by
    ext s; fin_cases s <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  cases y with
  | bot =>
    refine ⟨1, zero_lt_one, ?_⟩
    simp only [stepLift_bot, rayVec_coe_zero, rayVec_bot, one_smul, Matrix.mulVec_smul, hmv]
    simp
  | coe t =>
    have hvec : ((stepMatrix k : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
        rayVec (toLex (m, (t : WithBot R))) =
        ((-1 : R) ^ m) • ![-1, -(t + (k : R))] := by
      rw [rayVec_coe, Matrix.mulVec_smul, hmv]
      congr 1
      ext s
      fin_cases s <;> simp [sub_eq_add_neg, add_comm]
    rw [hvec]
    rw [stepLift_coe]
    rcases lt_trichotomy (t + (k : R)) 0 with hlt | heq | hgt
    · refine ⟨-(t + (k : R)), neg_pos.mpr hlt, ?_⟩
      rw [stepSlope_of_neg hlt, rayShift_apply, zero_add, rayVec_coe]
      ext i
      fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul]
        field_simp [hlt.ne]
        ring
      · simp [Pi.smul_apply, smul_eq_mul]
        ring
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [heq, stepSlope_zero, rayShift_apply, rayVec_bot, add_comm 1 m, hpow1]
      ext i
      fin_cases i <;> simp
    · refine ⟨t + (k : R), hgt, ?_⟩
      rw [stepSlope_of_pos hgt, rayShift_apply, rayVec_coe, add_comm 1 m, hpow1]
      ext i
      fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul]
        field_simp [hgt.ne']
      · simp [Pi.smul_apply, smul_eq_mul]
        ring

/-- `stepLift k` is monotone in the integer parameter `k`. -/
theorem stepLift_le_stepLift_left {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) (x : RayCover R) :
    stepLift k₁ x ≤ stepLift k₂ x := by
  obtain ⟨⟨m, y⟩, rfl⟩ := toLex.surjective x
  cases y with
  | bot => simp
  | coe t =>
    have hle : (k₁ : R) ≤ (k₂ : R) := by exact_mod_cast hk
    exact (rayShift (R := R) m).monotone
      (stepSlope_strictMono.monotone (by linarith))

/-- `stepLift k` is strictly monotone in `k` at every point `(m, t)` with `t : R`. -/
theorem stepLift_lt_stepLift_left {k₁ k₂ : ℤ} (hk : k₁ < k₂) (m : ℤ) (t : R) :
    stepLift k₁ (toLex (m, (t : WithBot R))) < stepLift k₂ (toLex (m, (t : WithBot R))) := by
  have hlt : (k₁ : R) < (k₂ : R) := by exact_mod_cast hk
  exact (rayShift (R := R) m).strictMono (stepSlope_strictMono (by linarith))

private theorem exists_pos_smul_rayVec_mul {A B : SL(2, ℤ)} {x y z : RayCover R}
    (hB : ∃ c : R, 0 < c ∧ ((B : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec x = c • rayVec y)
    (hA : ∃ c : R, 0 < c ∧ ((A : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec y = c • rayVec z) :
    ∃ c : R, 0 < c ∧ ((↑(A * B) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec x =
      c • rayVec z := by
  obtain ⟨b, hb, hvB⟩ := hB
  obtain ⟨a, ha, hvA⟩ := hA
  exact ⟨b * a, mul_pos hb ha, by
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hvB,
      Matrix.mulVec_smul, hvA, smul_smul]⟩

private theorem exists_forall_eq_rayShift_two_mul_of_pos_smul {f g : RayCover R ≃o RayCover R}
    (hf : ∀ m x, f (rayShift m x) = rayShift m (f x))
    (hg : ∀ m x, g (rayShift m x) = rayShift m (g x))
    (hray : ∀ x, ∃ c : R, 0 < c ∧ rayVec (g (f x)) = c • rayVec (g x)) :
    ∃ k : ℤ, ∀ x, f x = rayShift (2 * k) x := by
  refine exists_forall_eq_rayShift_two_mul f.strictMono hf fun x ↦ ?_
  obtain ⟨c, hc, h⟩ := hray x
  obtain ⟨_, k, hk⟩ := (rayVec_eq_smul_iff hc).mp h
  exact ⟨k, g.injective (hk.trans (hg _ _).symm)⟩

/-- The three lifted developing steps of a corner blow-up multiply to the original two. -/
theorem stepLift_sub_one_mul_stepLift_neg_one_mul_stepLift_sub_one (a b : ℤ) :
    stepLift (R := R) (a - 1) * stepLift (-1) * stepLift (b - 1) = stepLift a * stepLift b := by
  apply OrderIso.ext
  funext x
  simp only [RelIso.mul_apply]
  let e : RayCover R ≃o RayCover R :=
    ((((stepLift (b - 1)).trans (stepLift (-1))).trans (stepLift (a - 1))).trans
      (stepLift a).symm).trans (stepLift b).symm
  let g := (stepLift (R := R) b).trans (stepLift a)
  have hray (y : RayCover R) : ∃ c : R, 0 < c ∧ rayVec (g (e y)) = c • rayVec (g y) := by
    obtain ⟨c, hc, hleft⟩ := exists_pos_smul_rayVec_mul
      (exists_pos_smul_rayVec_stepLift (b - 1) y)
      (exists_pos_smul_rayVec_mul
        (exists_pos_smul_rayVec_stepLift (-1) (stepLift (b - 1) y))
        (exists_pos_smul_rayVec_stepLift (a - 1) (stepLift (-1) (stepLift (b - 1) y))))
    obtain ⟨c', hc', hright⟩ := exists_pos_smul_rayVec_mul
      (exists_pos_smul_rayVec_stepLift b y) (exists_pos_smul_rayVec_stepLift a (stepLift b y))
    rw [stepMatrix_sub_one_mul_stepMatrix_neg_one_mul_stepMatrix_sub_one] at hleft
    refine ⟨c' / c, div_pos hc' hc, ?_⟩
    have hdiv := (eq_inv_smul_iff₀ hc.ne').mpr (hleft.symm.trans hright)
    simpa [e, g, smul_smul, div_eq_inv_mul] using hdiv
  obtain ⟨k, hk⟩ := exists_forall_eq_rayShift_two_mul_of_pos_smul
    (fun m y ↦ (stepLift b).injective ((stepLift a).injective (by simp [e])))
    (fun m y ↦ by simp [g]) hray
  have h0 : e (toLex (0, ⊥)) = toLex (0, ⊥) := by
    apply (stepLift b).injective; apply (stepLift a).injective
    simp only [e, OrderIso.trans_apply, OrderIso.apply_symm_apply, stepLift_bot]
    have h1 : stepLift (R := R) (-1) (toLex (0, (0 : WithBot R))) =
        toLex (0, ((1 : R) : WithBot R)) := by
      simp [rayShift_apply]
    rw [h1]
    simp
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
  | bot =>
    have hz : WithBot.map (Rat.castHom R) (0 : WithBot ℚ) = (0 : WithBot R) := by
      simpa only [WithBot.coe_zero, map_zero] using WithBot.map_coe (Rat.castHom R) 0
    simp only [stepLift_bot, mapRayCover, ofLex_toLex, WithBot.map_bot, hz]
  | coe t =>
    rw [stepLift_coe]
    simp only [mapRayCover, ofLex_toLex, WithBot.map_coe, stepLift_coe]
    have hcast : (Rat.castHom R) (t + (k : ℚ)) = (Rat.castHom R t) + (k : R) := by simp
    rw [← hcast]
    rcases lt_trichotomy (t + (k : ℚ)) 0 with hlt | heq | hgt
    · have hlt' : (Rat.castHom R) (t + (k : ℚ)) < 0 := Rat.cast_lt_zero.mpr hlt
      rw [stepSlope_of_neg hlt, stepSlope_of_neg hlt']
      simp [rayShift_apply]
    · simp [heq, rayShift_apply]
    · have hgt' : 0 < (Rat.castHom R) (t + (k : ℚ)) := Rat.cast_pos.mpr hgt
      rw [stepSlope_of_pos hgt, stepSlope_of_pos hgt']
      simp [rayShift_apply]

end OrderedField

end RayCover

/-! ### Lifted developing map -/

section DevLift

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The lifted developing automorphism of `RayCover R` after `r` steps around the cycle `d`,
matching `devMatrix d r` on rays (`exists_pos_smul_rayVec_devLift`). -/
def devLift {n : ℕ} (d : ZMod n → ℤ) : ℕ → (RayCover R ≃o RayCover R) :=
  devProduct stepLift d

/-- The lifted developing map is the step product for `stepLift`. -/
theorem devLift_eq_devProduct {n : ℕ} (d : ZMod n → ℤ) :
    devLift (R := R) d = devProduct stepLift d := (rfl)

@[simp] theorem devLift_zero {n : ℕ} (d : ZMod n → ℤ) :
    devLift (R := R) d 0 = OrderIso.refl _ := by
  apply OrderIso.ext
  funext x
  rw [devLift_eq_devProduct, devProduct_zero, RelIso.one_apply, OrderIso.refl_apply]

@[simp] theorem devLift_succ {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (x : RayCover R) :
    devLift d (r + 1) x = devLift d r (stepLift (affineWeight d r) x) := by
  simp only [devLift_eq_devProduct, devProduct_succ, RelIso.mul_apply]

@[simp] theorem devLift_rayShift {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (m : ℤ) (x : RayCover R) :
    devLift d r (rayShift m x) = rayShift m (devLift d r x) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih => simp [ih]

/-- Multiplicativity of `devLift` under addition of step counts. -/
theorem devLift_add {n : ℕ} (d : ZMod n → ℤ) (a b : ℕ) (x : RayCover R) :
    devLift d (a + b) x = devLift d a (devLift (fun i ↦ d (i + (a : ZMod n))) b x) := by
  simpa only [devLift_eq_devProduct, RelIso.mul_apply] using
    DFunLike.congr_fun (devProduct_add (stepLift (R := R)) d a b) x

/-- Congruence of `devLift` on initial segments where `affineWeight` agrees. -/
theorem devLift_congr {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (r : ℕ)
    (h : ∀ m < r, affineWeight d₁ m = affineWeight d₂ m) :
    devLift (R := R) d₁ r = devLift (R := R) d₂ r := by
  simpa only [devLift_eq_devProduct] using devProduct_congr (stepLift (R := R)) r h

/-- `devMatrix d r` sends `rayVec x` to a positive multiple of `rayVec (devLift d r x)`. -/
theorem exists_pos_smul_rayVec_devLift {n : ℕ} (d : ZMod n → ℤ) (r : ℕ) (x : RayCover R) :
    ∃ c : R, 0 < c ∧
      ((devMatrix d r : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ rayVec x =
        c • rayVec (devLift d r x) := by
  induction r generalizing x with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ r ih =>
    rw [devMatrix_succ, devLift_succ]
    exact exists_pos_smul_rayVec_mul (exists_pos_smul_rayVec_stepLift (affineWeight d r) x)
      (ih (stepLift (affineWeight d r) x))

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
    · rw [devLift_succ]
      refine (ih hpos).trans_le ((devLift (R := R) d r).monotone ?_)
      simp [Prod.Lex.le_iff]

/-- Increasing effective weights along a developing prefix increases the lifted map. -/
theorem devLift_le_of_affineWeight_le {n : ℕ} {d₁ d₂ : ZMod n → ℤ} (r : ℕ)
    (h : ∀ m < r, affineWeight d₁ m ≤ affineWeight d₂ m) (x : RayCover R) :
    devLift d₁ r x ≤ devLift d₂ r x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [devLift_succ, devLift_succ]
    refine (ih (fun m hm ↦ h m (Nat.lt_succ_of_lt hm)) _).trans
      ((devLift (R := R) d₂ r).monotone ?_)
    exact stepLift_le_stepLift_left (h r (Nat.lt_succ_self r)) x

/-- Monotonicity of `devLift` in the self-intersection sequence `d`. -/
theorem devLift_le_of_le {n : ℕ} {d₁ d₂ : ZMod n → ℤ} (h : ∀ i, d₁ i ≤ d₂ i)
    (r : ℕ) (x : RayCover R) : devLift d₁ r x ≤ devLift d₂ r x :=
  devLift_le_of_affineWeight_le r (fun m _ ↦ affineWeight_mono (h m)) x

/-- Strictly lowering some self-intersection number strictly lowers `devLift d n` at some point. -/
theorem exists_devLift_lt_of_le_of_ne {n : ℕ} [NeZero n] {d₁ d₂ : ZMod n → ℤ}
    (h : ∀ i, d₁ i ≤ d₂ i) (hne : d₁ ≠ d₂) :
    ∃ x : RayCover R, devLift d₁ n x < devLift d₂ n x := by
  obtain ⟨i, hi⟩ := (Pi.lt_def.mp (lt_of_le_of_ne (show d₁ ≤ d₂ from h) hne)).2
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
    have hle := devLift_le_of_le (fun t ↦ h (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x
    simpa only [x, OrderIso.apply_symm_apply] using hle
  have hstep1 : stepLift (affineWeight d₁ j) (toLex (0, ((0 : R) : WithBot R))) <
      stepLift (affineWeight d₂ j) (toLex (0, ((0 : R) : WithBot R))) := by
    have hij : d₁ (j : ZMod n) < d₂ (j : ZMod n) := by
      rwa [show (j : ZMod n) = i from ZMod.natCast_zmod_val i]
    exact stepLift_lt_stepLift_left (affineWeight_lt_of_lt hij) 0 0
  have hmid : devLift d₁ j (stepLift (affineWeight d₁ j) (toLex (0, ((0 : R) : WithBot R)))) <
      devLift d₁ j (stepLift (affineWeight d₂ j)
        (devLift (fun t ↦ d₂ (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x)) :=
    (devLift d₁ j).strictMono (hstep1.trans_le ((stepLift (affineWeight d₂ j)).monotone htail))
  have hx : devLift (fun t ↦ d₁ (t + ((j + 1 : ℕ) : ZMod n))) (n - (j + 1)) x =
      toLex (0, ((0 : R) : WithBot R)) := OrderIso.apply_symm_apply _ _
  rw [hx]
  exact hmid.trans_le (devLift_le_of_le h j _)

/-- Corner blow-up at a non-final index `k` preserves `devLift d n` literally. -/
theorem devLift_cornerBlowup_of_lt {n : ℕ} (d : ZMod n → ℤ) {k : Fin n}
    (hk : k.val + 1 < n) (x : RayCover R) :
    devLift (cornerBlowup d k) (n + 1) x = devLift d n x := by
  simpa only [devLift_eq_devProduct] using
    DFunLike.congr_fun (devProduct_cornerBlowup_of_lt (stepLift (R := R))
      stepLift_sub_one_mul_stepLift_neg_one_mul_stepLift_sub_one d hk) x

/-- Rotating a cycle conjugates `devLift d n` by `stepLift (affineWeight d 0)`. -/
theorem devLift_rotate {n : ℕ} (d : ZMod n → ℤ) (x : RayCover R) :
    devLift (fun i ↦ d (i + 1)) n x =
      (stepLift (affineWeight d 0)).symm (devLift d n (stepLift (affineWeight d 0) x)) := by
  have h := DFunLike.congr_fun (devProduct_rotate (stepLift (R := R)) d) x
  simp only [RelIso.mul_apply, ← devLift_eq_devProduct] at h
  apply (stepLift (affineWeight d 0)).injective
  rw [OrderIso.apply_symm_apply, h, RelIso.apply_inv_self]

end DevLift

/-! ### Winding number and monodromy obstructions -/

section WindingNumber

/-- When `monodromy d = 1`, `devLift d n` shifts `RayCover R` by a constant even number of
half-turns. -/
theorem exists_devLift_eq_rayShift_two_mul {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1) :
    ∃ w : ℤ, ∀ x : RayCover R, devLift d n x = rayShift (2 * w) x := by
  refine exists_forall_eq_rayShift_two_mul_of_pos_smul (g := OrderIso.refl _)
    (devLift_rayShift d n) (fun _ _ ↦ rfl) fun x ↦ ?_
  obtain ⟨c, hc, hv⟩ := exists_pos_smul_rayVec_devLift (R := R) d n x
  rw [← monodromy_def, hd, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hv
  exact ⟨c⁻¹, inv_pos.mpr hc, (eq_inv_smul_iff₀ hc.ne').mpr hv.symm⟩

/-- The winding number of a cycle `d` with trivial monodromy: `devLift d n` advances every point
of `RayCover R` by `2 * windingNumber hd` half-turns. -/
noncomputable def windingNumber {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1) : ℤ :=
  Classical.choose (exists_devLift_eq_rayShift_two_mul (R := ℚ) hd)

/-- Over any linearly ordered field `R`, `devLift d n` shifts every point by
`2 * windingNumber hd` half-turns. -/
theorem devLift_eq_rayShift_two_mul_windingNumber
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1) (x : RayCover R) :
    devLift (R := R) d n x = rayShift (2 * windingNumber hd) x := by
  have hQ := Classical.choose_spec (exists_devLift_eq_rayShift_two_mul (R := ℚ) hd)
  obtain ⟨k, hk⟩ := exists_devLift_eq_rayShift_two_mul (R := R) hd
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
  have := rayShift_lt_rayShift_iff_left.mp (show rayShift 0 (toLex (0, (⊥ : WithBot ℚ))) <
    rayShift (2 * windingNumber hd) (toLex (0, ⊥)) by simpa using h)
  omega

/-- A single lifted ray determines the winding number. -/
theorem windingNumber_eq_of_devLift_eq {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1)
    {x : RayCover R} {w : ℤ} (h : devLift d n x = rayShift (2 * w) x) :
    windingNumber hd = w := by
  rw [devLift_eq_rayShift_two_mul_windingNumber hd, rayShift_left_inj] at h
  omega

/-- Rotating a cycle preserves its winding number. -/
theorem windingNumber_rotate {n : ℕ} {d : ZMod n → ℤ} (hd : monodromy d = 1)
    (hd' : monodromy (fun i ↦ d (i + 1)) = 1) : windingNumber hd' = windingNumber hd := by
  apply windingNumber_eq_of_devLift_eq hd' (x := toLex (0, (⊥ : WithBot ℚ)))
  rw [devLift_rotate, devLift_eq_rayShift_two_mul_windingNumber hd,
    ← stepLift_rayShift, OrderIso.symm_apply_apply]

/-- Corner blow-up preserves the winding number. -/
theorem windingNumber_cornerBlowup {n : ℕ} (d : ZMod n → ℤ) (k : Fin n)
    (hd : monodromy d = 1) (hd' : monodromy (cornerBlowup d k) = 1) :
    windingNumber hd' = windingNumber hd := by
  have hn : 2 ≤ n := le_trans (by decide : 2 ≤ 3) (three_le_of_monodromy_eq_one k.pos hd)
  apply windingNumber_eq_of_devLift_eq hd' (x := toLex (0, (⊥ : WithBot ℚ)))
  by_cases hk : k.val + 1 < n
  · rw [devLift_cornerBlowup_of_lt d hk, devLift_eq_rayShift_two_mul_windingNumber hd]
  have h := devProduct_cornerBlowup_of_last (stepLift (R := ℚ))
    stepLift_sub_one_mul_stepLift_neg_one_mul_stepLift_sub_one hn d (k := k) (by omega)
  let g := cornerConjugator (stepLift (R := ℚ)) d k
  have hc (a : ℤ) : Commute (stepLift (R := ℚ) a) (rayShift (2 * windingNumber hd)) :=
    OrderIso.ext (funext (stepLift_rayShift _ _))
  have hg : Commute g (rayShift (2 * windingNumber hd)) := by
    rw [show g = cornerConjugator (stepLift (R := ℚ)) d k from rfl, cornerConjugator_def]
    exact (hc _).mul_left (hc _).inv_left
  have he : devLift (R := ℚ) (cornerBlowup d k) (n + 1) = g⁻¹ * devLift d n * g := by
    simpa only [devLift_eq_devProduct, g] using h
  have hw : devLift (R := ℚ) d n = rayShift (2 * windingNumber hd) :=
    OrderIso.ext (funext (devLift_eq_rayShift_two_mul_windingNumber hd))
  rw [he, hw, mul_assoc, ← hg.eq, inv_mul_cancel_left]

/-- A chain of corner blow-ups preserves `windingNumber`. -/
theorem CornerBlowupChain.windingNumber_eq {n n' : ℕ}
    {d : ZMod n → ℤ} {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d')
    (hd : monodromy d = 1) (hd' : monodromy d' = 1) :
    windingNumber hd' = windingNumber hd := by
  induction c with
  | refl => rfl
  | @step m d₁ _ k ih =>
    have hd₁ : monodromy d₁ = 1 := isConj_one_right.mp (hd' ▸ isConj_monodromy_cornerBlowup d₁ k)
    exact (windingNumber_cornerBlowup d₁ k hd₁ hd').trans (ih hd₁)

/-- Increasing the weights of a cycle with trivial monodromy cannot decrease its winding. -/
theorem windingNumber_le_of_le {n : ℕ} {d d₀ : ZMod n → ℤ}
    (hle : ∀ i, d i ≤ d₀ i) (hd : monodromy d = 1) (hd₀ : monodromy d₀ = 1) :
    windingNumber hd ≤ windingNumber hd₀ := by
  have hx := devLift_le_of_le hle n (toLex (0, (⊥ : WithBot ℚ)))
  rw [devLift_eq_rayShift_two_mul_windingNumber hd,
    devLift_eq_rayShift_two_mul_windingNumber hd₀, rayShift_le_rayShift_iff_left] at hx
  omega

/-- Increasing at least one weight strictly increases winding when both monodromies are trivial. -/
theorem windingNumber_lt_of_le_of_ne {n : ℕ} [NeZero n] {d d₀ : ZMod n → ℤ}
    (hle : ∀ i, d i ≤ d₀ i) (hne : d ≠ d₀)
    (hd : monodromy d = 1) (hd₀ : monodromy d₀ = 1) :
    windingNumber hd < windingNumber hd₀ := by
  obtain ⟨x, hx⟩ := exists_devLift_lt_of_le_of_ne (R := ℚ) hle hne
  rw [devLift_eq_rayShift_two_mul_windingNumber hd,
    devLift_eq_rayShift_two_mul_windingNumber hd₀] at hx
  have := rayShift_lt_rayShift_iff_left.mp hx; omega

/-- Strictly lowering any self-intersection number below a cycle with trivial monodromy and
winding number `1` destroys trivial monodromy. -/
theorem monodromy_ne_one_of_le_of_ne {n : ℕ} {d d₀ : ZMod n → ℤ}
    (hd₀ : monodromy d₀ = 1) (hw₀ : windingNumber hd₀ = 1)
    (hle : ∀ i, d i ≤ d₀ i) (hne : d ≠ d₀) : monodromy d ≠ 1 := by
  intro hd
  have hn : 1 ≤ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have h0 := windingNumber_eq_of_devLift_eq hd₀ (x := toLex (0, (⊥ : WithBot ℚ)))
        (w := 0) (by simp)
      omega
    · exact hn
  have : NeZero n := ⟨by omega⟩
  have hw := one_le_windingNumber hn hd
  have := windingNumber_lt_of_le_of_ne hle hne hd hd₀
  omega

/-- Below a cycle with trivial monodromy and winding number `1`, trivial monodromy holds only at
`d = d₀`. -/
theorem monodromy_eq_one_iff_eq_of_le {n : ℕ} {d d₀ : ZMod n → ℤ}
    (hd₀ : monodromy d₀ = 1) (hw₀ : windingNumber hd₀ = 1) (hle : ∀ i, d i ≤ d₀ i) :
    monodromy d = 1 ↔ d = d₀ :=
  ⟨fun hd ↦ by_contra fun hne ↦ monodromy_ne_one_of_le_of_ne hd₀ hw₀ hle hne hd,
   fun h ↦ h ▸ hd₀⟩

/-- No chain of corner blow-ups of a cycle obtained by strictly lowering entries below a cycle
with trivial monodromy and winding number `1` has trivial monodromy. -/
theorem CornerBlowupChain.monodromy_ne_one_of_le_of_ne {n n' : ℕ}
    {d d₀ : ZMod n → ℤ} {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d')
    (hd₀ : monodromy d₀ = 1) (hw₀ : windingNumber hd₀ = 1)
    (hle : ∀ i, d i ≤ d₀ i) (hne : d ≠ d₀) : monodromy d' ≠ 1 := fun hd' ↦
  TauCeti.LogCalabiYau.monodromy_ne_one_of_le_of_ne hd₀ hw₀ hle hne
    (isConj_one_right.mp (hd' ▸ c.isConj_monodromy))

end WindingNumber

/-! ### Concrete checks -/

section Checks

/-- The triangle of lines in `ℙ²` has winding number `1`. -/
theorem windingNumber_projectivePlane : windingNumber monodromy_projectivePlane = 1 := by
  apply windingNumber_eq_of_devLift_eq monodromy_projectivePlane
    (x := toLex (0, (⊥ : WithBot ℚ)))
  norm_num [devLift_succ]

open scoped Fin.CommRing in
/-- Every Hirzebruch surface `F_N` has winding number `1`. -/
theorem windingNumber_hirzebruch (N : ℤ) : windingNumber (monodromy_hirzebruch N) = 1 := by
  let d : ZMod 4 → ℤ := ![-N, 0, N, 0] ∘ (ZMod.finEquiv 4).symm
  have h0 : d 0 = -N := by
    simp only [d, Function.comp_apply, map_zero]
    rfl
  have h1 : d 1 = 0 := by
    simp only [d, Function.comp_apply, map_one]
    rfl
  have h2 : d 2 = N := by
    simp only [d, Function.comp_apply, map_ofNat]
    rfl
  have h3 : d 3 = 0 := by
    simp only [d, Function.comp_apply, map_ofNat]
    rfl
  apply windingNumber_eq_of_devLift_eq (monodromy_hirzebruch N)
    (x := toLex (0, (⊥ : WithBot ℚ)))
  rw [rayShift_apply]
  -- Use the local name `d` and write the four steps as `3 + 1` to apply the successor formula.
  change devLift (R := ℚ) d (3 + 1) (toLex (0, ⊥)) = toLex (2, ⊥)
  rw [devLift_succ, devLift_succ, devLift_succ, devLift_succ, devLift_zero, OrderIso.refl_apply]
  simp only [affineWeight_of_ne_one (by decide : (4 : ℕ) ≠ 1), Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, h0, h1, h2, h3, stepLift_bot]
  rcases lt_trichotomy (N : ℚ) 0 with hN | hN | hN
  · have hpos := neg_pos.mpr (inv_lt_zero.mpr hN)
    simp [stepSlope_of_neg hN, stepSlope_of_pos hpos]
  · have hN0 : N = 0 := by exact_mod_cast hN
    subst hN0
    simp
  · have hneg := neg_lt_zero.mpr (inv_pos.mpr hN)
    simp [stepSlope_of_pos hN, stepSlope_of_neg hneg]

/-- The double cycle `(1, 1, 1, 1, 1, 1)` has winding number `2`, showing that trivial monodromy
alone does not force winding number `1`. -/
theorem windingNumber_const_one_six :
    windingNumber monodromy_const_one_six = 2 := by
  have h3 (x : RayCover ℚ) :
      devLift (R := ℚ) (fun _ : ZMod 6 ↦ (1 : ℤ)) 3 x = rayShift 2 x := by
    rw [devLift_congr (d₂ := fun _ : ZMod 3 ↦ (1 : ℤ)) 3 fun _ _ ↦ by simp,
      devLift_eq_rayShift_two_mul_windingNumber monodromy_projectivePlane,
      windingNumber_projectivePlane]; simp
  apply windingNumber_eq_of_devLift_eq monodromy_const_one_six
    (x := toLex (0, (⊥ : WithBot ℚ)))
  rw [show (6 : ℕ) = 3 + 3 by rfl, devLift_add, h3, h3]
  norm_num

/-- Strictly lowering any self-intersection number of the `ℙ²` triangle `(1, 1, 1)` yields
nontrivial monodromy, even after arbitrary corner blow-ups. -/
theorem monodromy_ne_one_of_le_projectivePlane {n' : ℕ} {d : ZMod 3 → ℤ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') (hle : ∀ i, d i ≤ 1) (hne : d ≠ fun _ ↦ 1) :
    monodromy d' ≠ 1 :=
  c.monodromy_ne_one_of_le_of_ne monodromy_projectivePlane
    windingNumber_projectivePlane hle hne

end Checks

end TauCeti.LogCalabiYau
