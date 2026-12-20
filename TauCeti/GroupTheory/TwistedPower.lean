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

Let `F` be an endomorphism of a commutative group `G` with `F ^ m = 1`, and let `q` be an integer
with `q ^ m ≠ 1`. The homomorphism `F / zpowGroupHom q : x ↦ F x / x ^ q` is injective if `G` is
torsion-free, and its cokernel is finite if `G` is finitely generated. Both facts come from one
computation: if `F` acts on `x` as the power `q`, then `x ^ (q ^ m - 1) = 1`.

## Main results

* `MonoidHom.exists_map_eq_zpow_mul_of_isRootableBy`: solvability for divisible targets.
* `MonoidHom.injective_div_zpowGroupHom`: the injectivity.
* `MonoidHom.finite_quotient_range_div_zpowGroupHom`: the finiteness of the cokernel.
* `TauCeti.zpow_pow_sub_one_eq_one_of_map_eq_zpow`: the computation.
-/

public section

/-- Let `F` be a self-map of `G`, let `t : G → A` satisfy `t (F x) = t x ^ q` for all `x`, and let
`F^[m] x = x`. Then `t x ^ (q ^ m - 1) = 1`. -/
theorem TauCeti.zpow_pow_sub_one_eq_one_of_map_eq_zpow {G A : Type*} [Group A] {F : G → G}
    {t : G → A} {q : ℤ} {m : ℕ} (h : ∀ x, t (F x) = t x ^ q) {x : G} (hF : F^[m] x = x) :
    t x ^ (q ^ m - 1) = 1 := by
  have hm : t (F^[m] x) = t x ^ q ^ m := by
    simpa using Function.Semiconj.iterate_right (f := t) (ga := F) (gb := (· ^ q)) h m x
  rw [zpow_sub_one, ← hm, hF, mul_inv_cancel]

namespace MonoidHom

variable {G : Type*} [CommGroup G] (F : G →* G) {m : ℕ} {q : ℤ}

/-- On a torsion-free group, `x ↦ F x / x ^ q` is injective if `F ^ m = 1` and `q ^ m ≠ 1`. -/
theorem injective_div_zpowGroupHom [IsMulTorsionFree G] (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) : Function.Injective (F / zpowGroupHom q : G →* G) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  have hx' : F x = x ^ q := by simpa [div_eq_one] using hx
  have hm : F^[m] x = x ^ q ^ m := by
    simpa using Function.Commute.iterate_eq_of_map_eq (f := F) (g := (· ^ q))
      (fun y ↦ map_zpow F y q) m hx'
  have h1 : x ^ (q ^ m - 1) = 1 := by rw [zpow_sub_one, ← hm, hF, mul_inv_cancel]
  exact (IsMulTorsionFree.zpow_eq_one_iff_left (sub_ne_zero.mpr hq)).mp h1

/-- For a finitely generated group, the cokernel of `x ↦ F x / x ^ q` is finite if `F ^ m = 1` and
`q ^ m ≠ 1`. -/
theorem finite_quotient_range_div_zpowGroupHom [Group.FG G] (hF : ∀ x, F^[m] x = x)
    (hq : q ^ m ≠ 1) : Finite (G ⧸ (F / zpowGroupHom q : G →* G).range) := by
  refine CommGroup.finite_of_fg_isMulTorsion _ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ y
  refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨q ^ m - 1, sub_ne_zero.mpr hq, ?_⟩
  refine TauCeti.zpow_pow_sub_one_eq_one_of_map_eq_zpow (fun z ↦ ?_) (hF x)
  rw [← map_zpow, ← div_eq_one, ← map_div]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩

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
