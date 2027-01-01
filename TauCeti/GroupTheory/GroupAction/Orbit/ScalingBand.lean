/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.GroupTheory.Perm.Partition

/-!
# Half-open bands are fundamental domains for a scaling permutation

Let `φ` be a permutation of a type `Y` and let `r : Y → 𝕜` be a positive function, with values in
an Archimedean linearly ordered semifield satisfying `ExistsAddOfLE`, such that
`r (φ y) = q * r y` for a constant `q > 1`. Then every orbit of `φ^ℤ` meets each half-open band
`a ≤ r y < q * a` with `0 < a` exactly once. For the classical points of the punctured open disc
with `r y = -log ‖y‖`, these bands are the half-open annuli `ρ ^ q < ‖y‖ ≤ ρ`, the fundamental
domains of Frobenius used to build the Fargues–Fontaine curve.

## Main results

* `TauCeti.bijOn_orbitRelQuotient_mk_preimage_Ico`: the orbit map is a bijection from the band
  `a ≤ r y < q * a` onto the set of `φ`-orbits.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406, Lemma 6.2.5.
-/

public section

namespace TauCeti

variable {Y 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [ExistsAddOfLE 𝕜]
  [Archimedean 𝕜] {φ : Equiv.Perm Y} {r : Y → 𝕜} {q : 𝕜}

/-- **Every orbit meets a half-open band exactly once.** Let `r` be positive with
`r (φ y) = q * r y` and `q > 1`. For `0 < a`, the orbit map is a bijection from the band
`a ≤ r y < q * a` onto the set of `φ`-orbits. -/
theorem bijOn_orbitRelQuotient_mk_preimage_Ico (hr : ∀ y, 0 < r y) (hq : 1 < q)
    (hφ : ∀ y, r (φ y) = q * r y) {a : 𝕜} (ha : 0 < a) :
    Set.BijOn (Quotient.mk'' : Y → MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y)
      (r ⁻¹' Set.Ico a (q * a)) Set.univ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  refine ⟨fun _ _ => Set.mem_univ _, fun y hy z hz h => ?_, fun x _ => ?_⟩
  · -- If `z = φ ^ n y` and both lie in the band, then `q⁻¹ < q ^ n < q`, so `n = 0`.
    obtain ⟨n, rfl⟩ := (φ.orbitRel_zpowers_apply.mp (Quotient.exact' h))
    simp only [Set.mem_preimage, Set.mem_Ico, apply_zpow_apply_eq_zpow_mul hq0 hφ]
      at hy hz
    have h1 : q ^ n < q ^ (1 : ℤ) := by
      rw [zpow_one]
      exact lt_of_mul_lt_mul_right (hz.2.trans_le (mul_le_mul_of_nonneg_left hy.1
        (zero_lt_one.trans hq).le)) (hr y).le
    have h2 : q ^ (0 : ℤ) < q ^ (n + 1) := by
      rw [zpow_zero, zpow_add_one₀ hq0]
      refine lt_of_mul_lt_mul_right ?_ (hr y).le
      calc 1 * r y < q * a := by rw [one_mul]; exact hy.2
        _ ≤ q * (q ^ n * r y) := mul_le_mul_of_nonneg_left hz.1 (zero_lt_one.trans hq).le
        _ = q ^ n * q * r y := by ring
    rw [zpow_lt_zpow_iff_right₀ hq] at h1 h2
    obtain rfl : n = 0 := by omega
    rw [zpow_zero, Equiv.Perm.one_apply]
  · -- Move a representative `z` of the orbit into the band by a power of `φ`.
    induction x using Quotient.inductionOn with | h z =>
    obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (div_pos (hr z) ha) hq
    have hpos : (0 : 𝕜) < q ^ n := zpow_pos (zero_lt_one.trans hq) n
    refine ⟨(φ ^ (-n)) z, ?_, MulAction.orbitRel.Quotient.quotient_smul_eq
      (g := (⟨φ ^ (-n), Subgroup.zpow_mem_zpowers φ (-n)⟩ : Subgroup.zpowers φ))⟩
    rw [Set.mem_preimage, apply_zpow_apply_eq_zpow_mul hq0 hφ, zpow_neg, Set.mem_Ico,
      le_inv_mul_iff₀ hpos, inv_mul_lt_iff₀ hpos, ← mul_assoc, ← zpow_add_one₀ hq0]
    exact ⟨(le_div_iff₀ ha).1 hn.1, (div_lt_iff₀ ha).1 hn.2⟩

end TauCeti
