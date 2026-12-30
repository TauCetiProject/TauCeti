/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Algebra.Regular.SMul
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Affine combinations `u • x + (1 - u) • y` in a module

If `u` is `M`-regular (for instance a unit of the scalar ring), then `x = u • y + (1 - u) • x`
holds exactly when `x = y`: the equation says `u • x = u • y`. Such equations arise as module
relations whose two sides share a term, for example the relation of an under-strand at a crossing
of a link diagram whose incoming arc is also its outgoing arc.

If `c * a = 1`, then combining `a • x + (1 - a) • y` with `y` with weight `c` gives back `x`
(`TauCeti.smul_add_one_sub_smul_cancel`).

The braid relation `TauCeti.smul_add_one_sub_smul_braid_relation` compares two ways of crossing
three values pairwise by affine combinations. It is the self-distributivity of the Alexander
quandle, and gives the invariance of the Alexander module of a link diagram under the third
Reidemeister move.

When `2` is invertible in the scalars, the midpoint `2⁻¹ • (x + y)` plus and minus the half
difference `2⁻¹ • (x - y)` recover `x` and `y`
(`TauCeti.inv_two_smul_add_add_inv_two_smul_sub`, `TauCeti.inv_two_smul_add_sub_inv_two_smul_sub`),
and the midpoint `2⁻¹ • (x + x)` of `x` and itself is `x` (`TauCeti.inv_two_smul_add_self`). Every
additive map commutes with halving (`TauCeti.map_invOf_two_smul`).

Over a field, a vanishing combination `s • a + t • b = 0` with `t ≠ 0` solves for `b` as the
multiple `-(s / t) • a` of `a` (`TauCeti.eq_neg_div_smul_of_smul_add_smul_eq_zero`).

A scalar from a field acts on a nonzero vector of a module over an algebra by zero only if it is
zero (`TauCeti.algebraMap_smul_eq_zero_iff`).
-/

public section

namespace TauCeti

/-- If `u` is `M`-regular, then `x = u • y + (1 - u) • x` holds exactly when `x = y`. -/
@[simp]
theorem _root_.IsSMulRegular.eq_smul_add_one_sub_smul_iff {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {u : R} (hu : IsSMulRegular M u) {x y : M} :
    x = u • y + (1 - u) • x ↔ x = y := by
  rw [sub_smul, one_smul]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hux : u • x = u • y := by linear_combination (norm := abel) h
    exact hu hux
  · rintro rfl
    rw [add_sub_cancel]

/-- If `c * a = 1`, then the affine combination with weight `c` of `a • x + (1 - a) • y` and `y`
is `x`. -/
theorem smul_add_one_sub_smul_cancel {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {c a : R} (h : c * a = 1) (x y : M) :
    c • (a • x + (1 - a) • y) + (1 - c) • y = x := by
  simp only [smul_add, sub_smul, smul_sub, smul_smul, one_smul, h]
  abel

/-- **The braid relation for affine combinations.** Three strands enter a triangle with values
`a`, `b`, `c` and cross pairwise; at a crossing of two strands with entering values `x` and `y`,
they leave with `p • x + (1 - p) • y` and `q • y + (1 - q) • x`, where `p = 1` or `q = 1` according
to which strand is over. Passing the crossings in the order first–second, first–third,
second–third (with intermediate values `x₁`, `y₁`, `z₁`) or in the opposite order (with
intermediate values `x₁'`, `y₁'`, `z₁'`) gives the same three leaving values, as soon as the
strand on top acts on the other two by the same weight, up to inversion when it is read from
opposite sides. This is the self-distributivity of the Alexander quandle. -/
theorem smul_add_one_sub_smul_braid_relation {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {p₀ q₀ p₁ q₁ p₂ q₂ : R}
    (h : (p₀ = 1 ∧ p₁ = 1 ∧ q₀ = q₁ ∧ (p₂ = 1 ∨ q₂ = 1)) ∨
      (q₁ = 1 ∧ q₂ = 1 ∧ p₁ = p₂ ∧ (p₀ = 1 ∨ q₀ = 1)) ∨
      (q₀ = 1 ∧ p₂ = 1 ∧ p₀ * q₂ = 1 ∧ (p₁ = 1 ∨ q₁ = 1)))
    {a b c x₁ y₁ z₁ x₁' y₁' z₁' : M}
    (hx₁ : x₁ = p₀ • a + (1 - p₀) • b) (hy₁ : y₁ = q₀ • b + (1 - q₀) • a)
    (hz₁ : z₁ = q₁ • c + (1 - q₁) • x₁)
    (hy₁' : y₁' = p₂ • b + (1 - p₂) • c) (hz₁' : z₁' = q₂ • c + (1 - q₂) • b)
    (hx₁' : x₁' = p₁ • a + (1 - p₁) • z₁') :
    p₁ • x₁ + (1 - p₁) • c = p₀ • x₁' + (1 - p₀) • y₁' ∧
    p₂ • y₁ + (1 - p₂) • z₁ = q₀ • y₁' + (1 - q₀) • x₁' ∧
    q₂ • z₁ + (1 - q₂) • y₁ = q₁ • z₁' + (1 - q₁) • a := by
  subst hx₁ hy₁ hz₁ hy₁' hz₁' hx₁'
  rcases h with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl, rfl | rfl⟩ |
    ⟨rfl, rfl, h, rfl | rfl⟩
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first
    | module
    | linear_combination (norm := module) h • ((1 - q₁) • (a - b))
    | linear_combination (norm := module) h • ((1 - p₁) • (b - c))

/-- Halving commutes with every additive map, whether or not the map is compatible with the scalars:
half of `f x` is the only element whose double is `f x`. The scalars `R` and `S` on the two sides
are any semirings in which `2` is invertible. -/
theorem map_invOf_two_smul {M N F : Type*} [AddCommMonoid M] [AddCommMonoid N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (R S : Type*) [Semiring R] [Semiring S] [Module R M]
    [Module S N] [Invertible (2 : R)] [Invertible (2 : S)] (x : M) :
    f ((⅟2 : R) • x) = (⅟2 : S) • f x :=
  (invOf_smul_eq_iff.2 <| by
    rw [two_smul, ← map_add, ← smul_add, ← two_smul R x, invOf_smul_smul]).symm

section Midpoint

variable {R M : Type*} [DivisionSemiring R] [NeZero (2 : R)]

/-- Halving `x + x` gives `x`: the midpoint of `x` and `x` is `x`. -/
theorem inv_two_smul_add_self [AddCommMonoid M] [Module R M] (x : M) :
    (2⁻¹ : R) • (x + x) = x := by
  rw [← two_smul R x, inv_smul_smul₀ two_ne_zero]

variable [AddCommGroup M] [Module R M]

/-- The midpoint of `x` and `y` plus their half difference is `x`. -/
theorem inv_two_smul_add_add_inv_two_smul_sub (x y : M) :
    (2⁻¹ : R) • (x + y) + (2⁻¹ : R) • (x - y) = x := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul R x, inv_smul_smul₀ two_ne_zero]

/-- The midpoint of `x` and `y` minus their half difference is `y`. -/
theorem inv_two_smul_add_sub_inv_two_smul_sub (x y : M) :
    (2⁻¹ : R) • (x + y) - (2⁻¹ : R) • (x - y) = y := by
  rw [← smul_sub, add_sub_sub_cancel, ← two_smul R y, inv_smul_smul₀ two_ne_zero]

end Midpoint

/-- Over a field, a vanishing combination `s • a + t • b = 0` with `t ≠ 0` expresses `b` as the
multiple `-(s / t) • a` of `a`. -/
theorem eq_neg_div_smul_of_smul_add_smul_eq_zero {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {s t : K} (ht : t ≠ 0) {a b : M} (h : s • a + t • b = 0) :
    b = -(s / t) • a := by
  rw [← inv_smul_smul₀ ht b, eq_neg_of_add_eq_zero_right h]
  module

/-- Let `A` be an algebra over a field `k`, and `m` an element of an `A`-module. The image of
`c : k` in `A` kills `m` exactly when `c = 0` or `m = 0`. No action of `k` on the module is
assumed. -/
theorem algebraMap_smul_eq_zero_iff {k A M : Type*} [Semifield k] [Semiring A] [Algebra k A]
    [AddCommMonoid M] [Module A M] {c : k} {m : M} :
    algebraMap k A c • m = 0 ↔ c = 0 ∨ m = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simpa [hc] using ((IsUnit.mk0 c hc).map (algebraMap k A)).smul_eq_zero

end TauCeti
