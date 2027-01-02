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
public import Mathlib.GroupTheory.GroupAction.Defs
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.GroupTheory.Perm.Partition

/-!
# A fundamental domain for the orbits of a scaling permutation

Let `φ` be a permutation of a type `Y`, and let `r : Y → 𝕜` be a positive function with values in an
Archimedean linearly ordered semifield satisfying `ExistsAddOfLE`, such as `ℝ` or `ℝ≥0`, with
`r (φ y) = q * r y` for a constant `q > 1`. This file shows that each half-open window
`a ≤ r y < q * a` with `a > 0` is a set of representatives of the `φ`-orbits. A sum over the orbit
set can therefore be computed as a sum over such a window.

## Main results

* `Equiv.Perm.bijOn_orbitRelQuotient_mk_preimage_Ico`: under the hypotheses above, for every
  `a > 0` the set `r ⁻¹' Set.Ico a (q * a)` contains exactly one point of each orbit of `φ`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406, Section 6.2, where `φ` is the Frobenius and the window is a half-open annulus.
-/

public section

namespace Equiv.Perm

/-- Let `r` be positive in an Archimedean linearly ordered semifield satisfying `ExistsAddOfLE`,
with `r (φ y) = q * r y` and `q > 1`. For every `a > 0`, the set of `y` with `a ≤ r y < q * a`
contains exactly one point of each orbit of `φ`. -/
theorem bijOn_orbitRelQuotient_mk_preimage_Ico {Y 𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [ExistsAddOfLE 𝕜] [Archimedean 𝕜] {φ : Equiv.Perm Y} {r : Y → 𝕜}
    {q a : 𝕜} (hr : ∀ y, 0 < r y) (hq : 1 < q) (hφ : ∀ y, r (φ y) = q * r y) (ha : 0 < a) :
    Set.BijOn (Quotient.mk'' : Y → MulAction.orbitRel.Quotient (Subgroup.zpowers φ) Y)
      (r ⁻¹' Set.Ico a (q * a)) _root_.Set.univ := by
  have hpow := TauCeti.apply_zpow_apply_eq_zpow_mul (zero_lt_one.trans hq).ne' hφ
  refine ⟨Set.mapsTo_univ _ _, fun y hy z hz h => ?_, fun x _ => ?_⟩
  · obtain ⟨n, rfl⟩ := φ.orbitRel_zpowers_apply.mp (Quotient.exact' h.symm)
    have hn : n = 0 := (TauCeti.existsUnique_zpow_mul_mem_Ico hq (hr z) ha).unique
      (by simpa only [Set.mem_preimage, hpow] using hy) (by simpa using hz)
    simp [hn]
  · induction x using Quotient.inductionOn with | h y =>
    obtain ⟨n, hn, -⟩ := TauCeti.existsUnique_zpow_mul_mem_Ico hq (hr y) ha
    exact ⟨(φ ^ n) y, by simpa only [Set.mem_preimage, hpow] using hn,
      Quotient.sound' (φ.orbitRel_zpowers_apply.mpr (sameCycle_zpow_left.mpr (.refl φ y)))⟩

end Equiv.Perm
