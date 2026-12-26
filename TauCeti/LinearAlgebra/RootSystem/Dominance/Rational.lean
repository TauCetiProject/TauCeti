/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
public import TauCeti.LinearAlgebra.RootSystem.Dominance

/-!
# Rational dominance

Let `P` be a root pairing with base `b`. Write `μ ≤_ℚ λ` when some positive multiple of `λ - μ` is a
sum of simple roots (`RootPairing.Base.RatLE`), that is, when `λ - μ` lies in the saturation of the
monoid `Q⁺` of sums of simple roots. For a root datum over `ℤ` this says that `λ - μ` is a
combination of simple roots with nonnegative rational coefficients.

It is weaker than integral dominance `RootPairing.rootLE`, where `λ - μ` itself lies in `Q⁺`: a
fundamental weight `ω` of a semisimple root datum satisfies `0 ≤_ℚ ω`, but it need not lie in the
root lattice. The relation `RootPairing.rootConeLE` allows the nonnegative scalars of the
coefficient ring, so over `ℤ` it is integral dominance and not this relation.

## Main definitions

* `RootPairing.Base.RatLE`: the relation `μ ≤_ℚ λ`.

## Main results

* `RootPairing.Base.RatLE.refl`, `RootPairing.Base.RatLE.trans`, `RootPairing.Base.RatLE.antisymm`:
  rational dominance is a partial order, for a domain of coefficients of characteristic zero.
* `RootPairing.Base.ratLE_add_right_iff`, `RootPairing.Base.ratLE_add_left_iff`,
  `RootPairing.Base.RatLE.add`: it is compatible with addition.
* `RootPairing.Base.ratLE_zero_left_iff`: `0 ≤_ℚ x` exactly when `x` lies in the saturation of `Q⁺`.
* `RootPairing.Base.RatLE.toLinearMap_apply_lt`: a coweight positive on the simple roots is strictly
  monotone for it.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)

/-- **The rational dominance order** `μ ≤_ℚ λ`: some positive multiple of `λ - μ` is a sum of simple
roots. -/
def RatLE (μ lam : M) : Prop :=
  lam - μ ∈ (posRootCone P b).nsmulSaturation

/-- The defining criterion for rational dominance, through the saturation of the monoid of sums of
simple roots. -/
theorem ratLE_iff_sub_mem_nsmulSaturation {μ lam : M} :
    b.RatLE μ lam ↔ lam - μ ∈ (posRootCone P b).nsmulSaturation := Iff.rfl

/-- `μ ≤_ℚ λ` exactly when some positive multiple of `λ - μ` is a sum of simple roots. -/
theorem ratLE_iff {μ lam : M} :
    b.RatLE μ lam ↔ ∃ n : ℕ, 0 < n ∧ n • (lam - μ) ∈ posRootCone P b :=
  AddSubmonoid.mem_nsmulSaturation

/-- Integral dominance implies rational dominance. -/
theorem ratLE_of_rootLE {μ lam : M} (h : P.rootLE b μ lam) : b.RatLE μ lam :=
  AddSubmonoid.le_nsmulSaturation ((P.rootLE_iff_sub_mem_posRootCone b).mp h)

/-- The weights above zero in rational dominance are exactly the members of the saturation of the
monoid of sums of simple roots. -/
@[simp]
theorem ratLE_zero_left_iff (x : M) : b.RatLE 0 x ↔ x ∈ (posRootCone P b).nsmulSaturation := by
  rw [ratLE_iff_sub_mem_nsmulSaturation, sub_zero]

/-- Every weight is below itself in rational dominance. -/
@[refl, simp]
theorem RatLE.refl (x : M) : b.RatLE x x := by
  rw [ratLE_iff_sub_mem_nsmulSaturation, sub_self]
  exact zero_mem _

/-- Translating both weights on the right leaves rational dominance unchanged. -/
@[simp]
theorem ratLE_add_right_iff (x y z : M) : b.RatLE (x + z) (y + z) ↔ b.RatLE x y := by
  simp only [ratLE_iff_sub_mem_nsmulSaturation, add_sub_add_right_eq_sub]

/-- Translating both weights on the left leaves rational dominance unchanged. -/
@[simp]
theorem ratLE_add_left_iff (x y z : M) : b.RatLE (z + x) (z + y) ↔ b.RatLE x y := by
  simp only [ratLE_iff_sub_mem_nsmulSaturation, add_sub_add_left_eq_sub]

namespace RatLE

variable {b}

/-- Rational dominance is transitive. -/
theorem trans {x y z : M} (hxy : b.RatLE x y) (hyz : b.RatLE y z) : b.RatLE x z := by
  rw [ratLE_iff_sub_mem_nsmulSaturation] at *
  simpa only [sub_add_sub_cancel] using add_mem hyz hxy

/-- Rational dominance is compatible with adding comparisons. -/
theorem add {x₁ y₁ x₂ y₂ : M} (h₁ : b.RatLE x₁ y₁) (h₂ : b.RatLE x₂ y₂) :
    b.RatLE (x₁ + x₂) (y₁ + y₂) := by
  rw [ratLE_iff_sub_mem_nsmulSaturation] at *
  simpa only [add_sub_add_comm] using add_mem h₁ h₂

/-- Rational dominance is antisymmetric, for a domain of coefficients of characteristic zero. -/
theorem antisymm [CharZero R] [IsDomain R] {x y : M} (hxy : b.RatLE x y) (hyx : b.RatLE y x) :
    x = y := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  obtain ⟨m, hm, hxy⟩ := b.ratLE_iff.mp hxy
  obtain ⟨n, hn, hyx⟩ := b.ratLE_iff.mp hyx
  have h := (isPointed_posRootCone P b).eq_zero_of_mem_of_neg_mem (nsmul_mem hxy n) (by
    rw [← smul_neg, ← smul_neg, neg_sub, smul_comm]
    exact nsmul_mem hyx m)
  rw [smul_smul, ← Nat.cast_smul_eq_nsmul R, smul_eq_zero_iff_right
    (Nat.cast_ne_zero.mpr (Nat.mul_pos hn hm).ne'), sub_eq_zero] at h
  exact h.symm

/-- **A coweight positive on the simple roots is strictly monotone for rational dominance**: if
`x ≤_ℚ y` and `x ≠ y`, then `⟨x, c⟩ < ⟨y, c⟩`. -/
theorem toLinearMap_apply_lt [LinearOrder R] [IsStrictOrderedRing R] {x y : M} (h : b.RatLE x y)
    (hne : x ≠ y) {c : N} (hc : ∀ i ∈ b.support, 0 < P.root' i c) :
    P.toLinearMap x c < P.toLinearMap y c := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  obtain ⟨n, hn, h⟩ := b.ratLE_iff.mp h
  have hn' : (0 : R) < n := Nat.cast_pos.mpr hn
  rw [← Nat.cast_smul_eq_nsmul R] at h
  have h0 : (0 : M) ≠ (n : R) • (y - x) :=
    (smul_ne_zero hn'.ne' (sub_ne_zero.mpr hne.symm)).symm
  have := P.toLinearMap_apply_lt_of_rootLE_of_ne b ((P.rootLE_zero_left_iff b _).mpr h) h0 hc
  simpa [smul_eq_mul, mul_pos_iff_of_pos_left hn', sub_pos] using this

end RatLE

end RootPairing.Base
