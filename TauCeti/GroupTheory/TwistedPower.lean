/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Divisible.Extension

/-!
# The homomorphism `x ↦ F x / x ^ q` for an endomorphism of finite order

Let `F` be an endomorphism of a commutative group `G` with `F^[m] = id`, and let `q` be an integer
with `q ^ m ≠ 1`. The homomorphism `F / zpowGroupHom q : x ↦ F x / x ^ q` is injective if `G` is
torsion-free, and its cokernel is finite if `G` is finitely generated. Both facts come from one
computation: if `F` acts on `x` as the power `q`, then `x ^ (q ^ m - 1) = 1`.

For a finitely generated torsion-free character group `G`, this map induces the torus map
`t ↦ F(t) * t ^ (-q)`. The injectivity and finite cokernel proved here imply that each fibre
is finite free by the results in `TauCeti/Algebra/AlgebraicGroup/DiagonalizableGroup/Fiber.lean`.

## Main results

* `MonoidHom.exists_map_eq_zpow_mul_of_isRootableBy`: solvability for divisible targets.
* `MonoidHom.injective_div_zpowGroupHom`: the injectivity.
* `MonoidHom.finite_quotient_range_div_zpowGroupHom`: the finiteness of the cokernel.
* `TauCeti.zpow_sub_one_eq_one_of_zpow_eq_self`: the computation.
-/

public section

/-- If an integer power of an element equals that element, subtracting one from the exponent
makes the power equal to one. -/
theorem TauCeti.zpow_sub_one_eq_one_of_zpow_eq_self {A : Type*} [Group A] {a : A} {n : ℤ}
    (h : a ^ n = a) : a ^ (n - 1) = 1 := by
  rw [zpow_sub_one, h, mul_inv_cancel]

namespace MonoidHom

variable {G : Type*} [CommGroup G] (F : G →* G) {m : ℕ} {q : ℤ}

/-- On a torsion-free group, `x ↦ F x / x ^ q` is injective if `F^[m] = id` and `q ^ m ≠ 1`. -/
theorem injective_div_zpowGroupHom [IsMulTorsionFree G] (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) : Function.Injective (F / zpowGroupHom q : G →* G) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  have hx' : F x = x ^ q := by simpa [div_eq_one] using hx
  have hm : F^[m] x = x ^ q ^ m := by
    simpa using Function.Commute.iterate_eq_of_map_eq (f := F) (g := (· ^ q))
      (fun y ↦ map_zpow F y q) m hx'
  have h1 : x ^ (q ^ m - 1) = 1 :=
    TauCeti.zpow_sub_one_eq_one_of_zpow_eq_self (by rw [← hm, hF x])
  exact (IsMulTorsionFree.zpow_eq_one_iff_left (sub_ne_zero.mpr hq)).mp h1

/-- For a finitely generated group, the cokernel of `x ↦ F x / x ^ q` is finite if `F^[m] = id` and
`q ^ m ≠ 1`. -/
theorem finite_quotient_range_div_zpowGroupHom [Group.FG G] (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) : Finite (G ⧸ (F / zpowGroupHom q : G →* G).range) := by
  refine CommGroup.finite_of_fg_isMulTorsion _ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨q ^ m - 1, sub_ne_zero.mpr hq, ?_⟩
  let t := QuotientGroup.mk' (F / zpowGroupHom q : G →* G).range
  have h : ∀ z, t (F z) = t z ^ q := by
    intro z
    rw [← map_zpow, ← div_eq_one, ← map_div]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
  have hm : t (F^[m] x) = t x ^ q ^ m := by
    simpa using Function.Semiconj.iterate_right (f := t) (ga := F) (gb := (· ^ q)) h m x
  exact TauCeti.zpow_sub_one_eq_one_of_zpow_eq_self (by rw [← hm, hF x])

/-- Suppose `G` is a torsion-free commutative group, `A` is a divisible commutative group,
`F^[m] = id` and `q ^ m ≠ 1`. For every homomorphism `u : G →* A`, there is a homomorphism
`t : G →* A` such that `t (F x) = t x ^ q * u x` for every `x`. -/
theorem exists_map_eq_zpow_mul_of_isRootableBy {G : Type*} [CommGroup G] [IsMulTorsionFree G]
    {F : G →* G} {m : ℕ} {q : ℤ} {A : Type*} [CommGroup A] [IsRootableBy A ℕ]
    (hF : ∀ x, F^[m] x = x) (hq : q ^ m ≠ 1) (u : G →* A) :
    ∃ t : G →* A, ∀ x, t (F x) = t x ^ q * u x := by
  obtain ⟨t, ht⟩ := MonoidHom.exists_comp_eq_of_injective_of_isRootableBy
    (F.injective_div_zpowGroupHom hF hq) u
  refine ⟨t, fun x ↦ ?_⟩
  rw [← ht]
  simp

end MonoidHom
