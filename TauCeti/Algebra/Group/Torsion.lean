/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Commuting with nonzero powers, and distinct powers along homomorphisms

In a monoid with unique roots, a unit commutes with a nonzero natural power of `x` exactly when
it commutes with `x`. In a group with unique roots, the same holds for nonzero integer powers.

`Group.isUnit` is registered as a simp lemma, so that `simp` discharges the unit hypothesis of
the natural-power lemmas in a group.

The natural powers of an element whose image under a homomorphism into a torsion-free cancellative
monoid is nontrivial are pairwise distinct. This is the pullback of Mathlib's
`IsMulTorsionFree.pow_right_injective` along the homomorphism.

Every element of a finite cancellative monoid has finite order, so its image in a
torsion-free monoid is trivial: such a monoid has only the trivial homomorphism into a torsion-free
monoid.

## Main results

* `Commute.pow_right_iff`, `Commute.zpow_left_iff`: with unique roots, commuting with a nonzero
  power of `x` is the same as commuting with `x`.
* `MonoidHom.pow_right_injective_of_map_ne_one` and its additive form
  `AddMonoidHom.nsmul_left_injective_of_map_ne_zero`: if `f a ≠ 1` with torsion-free target, then
  `n ↦ a ^ n` is injective.
* `MonoidHom.subsingleton_of_isMulTorsionFree` and its additive form
  `AddMonoidHom.subsingleton_of_isAddTorsionFree`: a finite cancellative monoid has only the
  trivial homomorphism into a torsion-free monoid.
* `Function.Injective.of_comp_eq_nsmul`: transfer injectivity when `v (a x) = n • l x` with
  `n ≠ 0`, `l` injective, and unique division on the codomain.
* `TauCeti.exists_pow_eq_iff_exists_pow_mul_natAbs_eq_zpow` and its additive form: with unique
  roots, an `m`-th root of `x` exists iff an `(m * |r|)`-th root of `x ^ r` exists, for any
  nonzero integer `r`.
-/

public section

attribute [simp] Group.isUnit

namespace Commute

section Monoid

variable {M : Type*} [Monoid M] [HasUniqueRoots M] {x y : M}

/-- In a monoid with unique roots, a unit commutes with a nonzero natural power of `x`
exactly when it commutes with `x`. -/
@[simp]
theorem pow_right_iff {n : ℕ} (hn : n ≠ 0) (hy : IsUnit y) :
    Commute y (x ^ n) ↔ Commute y x := by
  obtain ⟨u, rfl⟩ := hy
  rw [u.commute_iff_mul_inv_cancel, u.commute_iff_mul_inv_cancel, ← u.conj_pow,
    (pow_left_injective hn).eq_iff]

/-- In a monoid with unique roots, a unit commutes with a nonzero natural power of `x`
exactly when it commutes with `x`. -/
@[simp]
theorem pow_left_iff {n : ℕ} (hn : n ≠ 0) (hy : IsUnit y) :
    Commute (x ^ n) y ↔ Commute x y :=
  Commute.symm_iff.trans ((pow_right_iff hn hy).trans Commute.symm_iff)

end Monoid

section Group

variable {G : Type*} [Group G] [HasUniqueRoots G] {x y : G}

/-- In a group with unique roots, an element commutes with a nonzero integer power of `x`
exactly when it commutes with `x`. -/
@[simp]
theorem zpow_left_iff {n : ℤ} (hn : n ≠ 0) : Commute (x ^ n) y ↔ Commute x y :=
  ⟨fun h ↦ h.of_zpow_left hn, fun h ↦ h.zpow_left n⟩

/-- In a group with unique roots, an element commutes with a nonzero integer power of `x`
exactly when it commutes with `x`. -/
@[simp]
theorem zpow_right_iff {n : ℤ} (hn : n ≠ 0) : Commute y (x ^ n) ↔ Commute y x :=
  ⟨fun h ↦ h.of_zpow_right hn, fun h ↦ h.zpow_right n⟩

end Group

end Commute

/-- If a homomorphism into a torsion-free cancellative monoid sends `a` to a nontrivial element,
then the natural powers of `a` are pairwise distinct. -/
@[to_additive nsmul_left_injective_of_map_ne_zero /-- If an additive homomorphism into a
torsion-free cancellative additive monoid sends `a` to a nonzero element, then the natural
multiples of `a` are pairwise distinct. -/]
theorem MonoidHom.pow_right_injective_of_map_ne_one {M G : Type*} [Monoid M] [CancelMonoid G]
    [IsMulTorsionFree G] (f : M →* G) {a : M} (ha : f a ≠ 1) :
    Function.Injective fun n : ℕ => a ^ n :=
  .of_comp (f := f) <| by
    simpa only [Function.comp_def, map_pow] using IsMulTorsionFree.pow_right_injective ha

/-- A finite left-cancellative monoid has only the trivial homomorphism into a torsion-free monoid:
every element has finite order, and so does its image. -/
@[to_additive /-- A finite left-cancellative additive monoid has only the zero homomorphism into a
torsion-free additive monoid: every element has finite additive order, and so does its image. -/]
instance MonoidHom.subsingleton_of_isMulTorsionFree {M N : Type*} [LeftCancelMonoid M] [Finite M]
    [Monoid N] [IsMulTorsionFree N] : Subsingleton (M →* N) :=
  ⟨fun f g ↦ MonoidHom.ext fun m ↦
    ((f.isOfFinOrder (isOfFinOrder_of_finite m)).eq_one').trans
      ((g.isOfFinOrder (isOfFinOrder_of_finite m)).eq_one').symm⟩

/-- If `v (a x) = n • l x` for all `x` with `n ≠ 0`, `l` injective, and the codomain has unique
division, then `a` is injective. -/
lemma Function.Injective.of_comp_eq_nsmul {A B C : Type*} [AddMonoid C] [HasUniqueDiv C]
    {a : A → B} {v : B → C} {l : A → C} {n : ℕ} (hn : n ≠ 0) (h : ∀ x, v (a x) = n • l x)
    (hl : Function.Injective l) : Function.Injective a :=
  Function.Injective.of_comp (f := v) <|
    (funext h : v ∘ a = fun x ↦ n • l x) ▸ (nsmul_right_injective hn).comp hl

/-- In a group with unique roots, `x` is an `m`-th power if and only if `x ^ r` is an
`(m * |r|)`-th power, for any nonzero integer `r`. -/
@[to_additive /-- In an additive group with unique division, `x` is an `m`-th multiple if and only
if `r • x` is an `(m * |r|)`-th multiple, for any nonzero integer `r`. -/]
theorem TauCeti.exists_pow_eq_iff_exists_pow_mul_natAbs_eq_zpow {G : Type*} [Group G]
    [HasUniqueRoots G] (x : G) (m : ℕ) {r : ℤ} (hr : r ≠ 0) :
    (∃ y : G, y ^ m = x) ↔ ∃ y : G, y ^ (m * r.natAbs) = x ^ r := by
  have ha : r.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hr
  rcases r.eq_nat_or_neg with ⟨n, rfl | rfl⟩
  · have hn : n ≠ 0 := by simpa using ha
    simp only [Int.natAbs_natCast, zpow_natCast, pow_mul, pow_left_inj hn]
  · have hn : n ≠ 0 := by simpa using ha
    simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    refine Iff.trans ?_ (inv_surjective.exists (p := fun y => y ^ (m * n) = (x ^ n)⁻¹)).symm
    simp only [inv_pow, pow_mul, inv_inj, pow_left_inj hn]
