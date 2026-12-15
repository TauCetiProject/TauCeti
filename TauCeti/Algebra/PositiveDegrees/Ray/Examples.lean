/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Ray.Basic
import Mathlib.Tactic.Linarith

/-!
# Examples of supported rays

Two computations in `ℤ × ℤ` show that supported rays are measured on actual allowed degrees.

* For the monoid `2ℕ e₁ + ℕ e₂` with coordinate-sum degree, the primitive vector `e₁` spans a
  supported ray whose degrees are the positive even multiples of `e₁`, although `e₁` itself is
  not an allowed degree.
* For the parabolic monoid `{0} ∪ {(a, b) | 1 ≤ a, |b| ≤ a²}` with degree `δ(a, b) = a`, the
  cutoffs are finite, yet every `(1, b)` is a supported primitive generator, of degree one. So
  infinitely many supported generators have degree one, while only finitely many supported rays
  carry an allowed degree of degree at most one (`TauCeti.PositiveDegrees.finite_raysAtOrder`).
-/

public section

namespace TauCeti.PositiveDegrees.Examples

/-! ### A supported ray whose generator is not allowed -/

/-- The monoid `2ℕ e₁ + ℕ e₂`: pairs with even nonnegative first and nonnegative second
coordinate. -/
def evenFstMonoid : AddSubmonoid (ℤ × ℤ) where
  carrier := {n | 0 ≤ n.1 ∧ Even n.1 ∧ 0 ≤ n.2}
  zero_mem' := ⟨le_rfl, Even.zero, le_rfl⟩
  add_mem' := fun ⟨ha, hea, hb⟩ ⟨hc, hec, hd⟩ =>
    ⟨add_nonneg ha hc, hea.add hec, add_nonneg hb hd⟩

/-- Membership in `2ℕ e₁ + ℕ e₂`. -/
@[simp]
theorem mem_evenFstMonoid {n : ℤ × ℤ} :
    n ∈ evenFstMonoid ↔ 0 ≤ n.1 ∧ Even n.1 ∧ 0 ≤ n.2 := Iff.rfl

/-- The monoid `2ℕ e₁ + ℕ e₂` graded by the coordinate sum. -/
def evenFstDegrees : PositiveDegrees (ℤ × ℤ) where
  monoid := evenFstMonoid
  degree := AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ
  degree_pos {n} hn hne := by
    obtain ⟨ha, -, hb⟩ := mem_evenFstMonoid.mp hn
    have : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
      by_contra! h
      exact hne (Prod.ext h.1 h.2)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    omega
  finite_le k := by
    refine ((Set.finite_Icc (0 : ℤ) k).prod (Set.finite_Icc (0 : ℤ) k)).subset ?_
    rintro n ⟨⟨ha, -, hb⟩, hk⟩
    simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd] at hk
    exact ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩

@[simp]
theorem evenFstDegrees_monoid : evenFstDegrees.monoid = evenFstMonoid := (rfl)

@[simp]
theorem evenFstDegrees_degree (n : ℤ × ℤ) : evenFstDegrees.degree n = n.1 + n.2 := (rfl)

/-- The supported ray of `2ℕ e₁ + ℕ e₂` spanned by the primitive vector `e₁ = (1, 0)`. -/
def evenFstRay : SupportedRay evenFstDegrees where
  generator := (1, 0)
  isPrimitive := isPrimitive_def.mpr ⟨LinearMap.fst ℤ ℤ ℤ, rfl⟩
  supported := ⟨2, two_pos, by simp⟩

@[simp]
theorem evenFstRay_generator : evenFstRay.generator = (1, 0) := (rfl)

/-- The generator `e₁` of the supported ray is not an allowed degree. -/
theorem evenFstRay_generator_notMem : evenFstRay.generator ∉ evenFstDegrees.monoid := by
  simp

/-- The degrees on the ray spanned by `e₁` are the positive even multiples of `e₁`. -/
theorem evenFstRay_rayDegrees :
    evenFstRay.rayDegrees = {n | 0 < n.1 ∧ Even n.1 ∧ n.2 = 0} := by
  ext ⟨a, b⟩
  simp only [SupportedRay.mem_rayDegrees, evenFstDegrees_monoid, mem_evenFstMonoid,
    evenFstRay_generator, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk.injEq,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, he, -⟩, c, hc, rfl, rfl⟩
    exact ⟨hc, he, rfl⟩
  · rintro ⟨ha, he, rfl⟩
    exact ⟨⟨ha.le, he, le_rfl⟩, a, ha, rfl, rfl⟩

/-! ### Infinitely many supported generators of degree one -/

/-- The parabolic monoid `{0} ∪ {(a, b) | 1 ≤ a, |b| ≤ a²}`. -/
def parabolicMonoid : AddSubmonoid (ℤ × ℤ) where
  carrier := {n | n = 0 ∨ 1 ≤ n.1 ∧ |n.2| ≤ n.1 ^ 2}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨hx, hx'⟩) (rfl | ⟨hy, hy'⟩)
    · exact Or.inl (zero_add 0)
    · simpa using Or.inr ⟨hy, hy'⟩
    · simpa using Or.inr ⟨hx, hx'⟩
    · refine Or.inr ⟨by dsimp; omega, ?_⟩
      have := abs_add_le x.2 y.2
      dsimp
      nlinarith

/-- Membership in the parabolic monoid includes the origin as a separate case. -/
@[simp]
theorem mem_parabolicMonoid {n : ℤ × ℤ} :
    n ∈ parabolicMonoid ↔ n = 0 ∨ 1 ≤ n.1 ∧ |n.2| ≤ n.1 ^ 2 := Iff.rfl

/-- The parabolic monoid graded by the first coordinate. Each cutoff lies in a finite box, since
`|b| ≤ a²` bounds the second coordinate. -/
def parabolicDegrees : PositiveDegrees (ℤ × ℤ) where
  monoid := parabolicMonoid
  degree := AddMonoidHom.fst ℤ ℤ
  degree_pos {n} hn hne := by
    obtain h | h := mem_parabolicMonoid.mp hn
    · exact (hne h).elim
    · exact h.1
  finite_le k := by
    refine ((Set.finite_Icc (0 : ℤ) k).prod (Set.finite_Icc (-(k : ℤ) ^ 2) (k ^ 2))).subset ?_
    rintro n ⟨hn, hk⟩
    simp only [AddMonoidHom.coe_fst] at hk
    obtain rfl | ⟨ha, hb⟩ := mem_parabolicMonoid.mp hn
    · exact ⟨⟨le_rfl, by simp⟩, ⟨by simp, by simp⟩⟩
    · have hsq : n.1 ^ 2 ≤ (k : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) hk 2
      exact ⟨⟨by omega, hk⟩, abs_le.mp (hb.trans hsq)⟩

@[simp]
theorem parabolicDegrees_monoid : parabolicDegrees.monoid = parabolicMonoid := (rfl)

@[simp]
theorem parabolicDegrees_degree (n : ℤ × ℤ) : parabolicDegrees.degree n = n.1 := (rfl)

/-- For every integer `b`, the primitive vector `(1, b)` spans a supported ray of the parabolic
monoid: its multiple `(a, a b)` is allowed as soon as `|b| ≤ a`. -/
def parabolicRay (b : ℤ) : SupportedRay parabolicDegrees where
  generator := (1, b)
  isPrimitive := isPrimitive_def.mpr ⟨LinearMap.fst ℤ ℤ ℤ, rfl⟩
  supported := by
    refine ⟨|b| + 1, by positivity, Or.inr ⟨?_, ?_⟩⟩
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      have := abs_nonneg b
      omega
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one, abs_mul, abs_of_pos
        (by positivity : 0 < |b| + 1)]
      nlinarith [abs_nonneg b]

@[simp]
theorem parabolicRay_generator (b : ℤ) : (parabolicRay b).generator = (1, b) := (rfl)

/-- Distinct second coordinates give distinct supported rays. -/
theorem parabolicRay_injective : Function.Injective parabolicRay := fun b c h => by
  simpa using congrArg SupportedRay.generator h

/-- Infinitely many supported primitive generators have degree one, even though only finitely
many supported rays carry an allowed degree of degree at most one. -/
theorem infinite_setOf_degree_generator_le_one :
    {w : SupportedRay parabolicDegrees | parabolicDegrees.degree w.generator ≤ 1}.Infinite :=
  Set.infinite_of_injective_forall_mem parabolicRay_injective fun b => by simp

end TauCeti.PositiveDegrees.Examples
