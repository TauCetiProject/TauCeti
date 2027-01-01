/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Group
import TauCeti.Algebra.Ring.Powers
import TauCeti.GroupTheory.OrderOfElement.InfiniteOrder

/-!
# Powers of homomorphisms and of their values

The natural powers `χ ^ n` of a monoid homomorphism `χ : G →* K` into a commutative semiring with
cancellation away from zero (`IsCancelMulZero`) are pairwise distinct whenever `χ` has infinite
range. This supplies families of distinct characters for Dedekind independence.

If a homomorphism `f` out of a group has finite image on the kernel of a second homomorphism `d`,
then two elements with the same value under `d` have values under `f` with a common nonzero power.
For `f` a representation of the Weil group of a local field with finite inertia image and `d` the
degree, this compares two lifts of Frobenius.

If `f : G →* H` is injective, `H` is commutative and `H / f(G)` has exponent dividing `e`, then the
`e`-th power map of `H` factors through `f`. So up to a multiple a homomorphism out of `G` extends
to `H`.

## Main results

* `MonoidHom.injective_pow_of_infinite_range`: the powers of a character with infinite range are
  pairwise distinct.
* `MonoidHom.exists_pow_eq_pow_of_finite_image_ker`: values of `f` at elements with the same image
  under `d` have a common nonzero power. So whether the value of `f` has finite order depends only
  on the image under `d` (`MonoidHom.isOfFinOrder_apply_iff_of_finite_image_ker`).
* `MonoidHom.isOfFinOrder_apply_of_finite_image_ker_of_isOfFinOrder`: if moreover `d` has values in
  `ℤ` and `f` sends one element that is not in the kernel of `d` to an element of finite order, then
  it does so for every element.
* `MonoidHom.exists_apply_eq_pow_of_injective`: the `e`-th power map factors through an injective
  homomorphism whose range contains all `e`-th powers.
* `MulHom.exists_pos_forall_pow_mem_range`: if each element of a finite set has some positive power
  in the range of a multiplicative map, one positive exponent works for the entire set.
-/

public section

namespace MonoidHom

/-- The natural powers of a monoid homomorphism into a commutative semiring with cancellation away
from zero are pairwise distinct if its range is infinite. -/
theorem injective_pow_of_infinite_range {G K : Type*} [MulOneClass G] [CommSemiring K]
    [IsCancelMulZero K] (χ : G →* K) (h : (Set.range χ).Infinite) :
    Function.Injective fun n : ℕ => χ ^ n := by
  intro m n hmn
  by_contra hne
  exact h ((TauCeti.finite_setOf_pow_eq_pow hne).subset <| Set.range_subset_iff.mpr fun g => by
    have hge := DFunLike.congr_fun hmn g
    rw [pow_apply, pow_apply] at hge
    exact hge)

/-- **Common powers.** If the image under `f` of the kernel of `d` is finite, then for two elements
`x` and `y` with `d x = d y` some nonzero powers of `f x` and `f y` with the same exponent agree. -/
theorem exists_pow_eq_pow_of_finite_image_ker {G M N : Type*} [Group G] [Monoid M]
    [MulOneClass N] (f : G →* M) (d : G →* N) (hf : (f '' (d.ker : Set G)).Finite) {x y : G}
    (h : d x = d y) : ∃ n : ℕ, n ≠ 0 ∧ f x ^ n = f y ^ n := by
  -- Every `x ^ k * (y ^ k)⁻¹` lies in the kernel of `d`, so two of them, for exponents `k₁` and
  -- `k₁ + n + 1`, have the same image under `f`.
  have hk (k : ℕ) : x ^ k * (y ^ k)⁻¹ ∈ d.ker := by
    rw [← div_eq_mul_inv, div_mem_ker_iff]
    exact (Con.ker d).pow k h
  obtain ⟨k₁, k₂, hlt, heq⟩ := hf.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ ↦ f (x ^ k * (y ^ k)⁻¹)) fun k ↦ Set.mem_image_of_mem f (hk k)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨n + 1, n.succ_ne_zero, ?_⟩
  calc f x ^ (n + 1)
      = f (x ^ k₁)⁻¹ * f (x ^ (k₁ + n + 1) * (y ^ (k₁ + n + 1))⁻¹) * f (y ^ (k₁ + n + 1)) := by
        simp only [← map_pow, ← map_mul]
        congr 1
        group
    _ = f (x ^ k₁)⁻¹ * f (x ^ k₁ * (y ^ k₁)⁻¹) * f (y ^ (k₁ + n + 1)) := by rw [heq]
    _ = f y ^ (n + 1) := by
        simp only [← map_pow, ← map_mul]
        congr 1
        group

/-- If the image under `f` of the kernel of `d` is finite, then whether `f x` has finite order
depends only on `d x`. -/
theorem isOfFinOrder_apply_iff_of_finite_image_ker {G M N : Type*} [Group G] [Monoid M]
    [MulOneClass N] (f : G →* M) (d : G →* N) (hf : (f '' (d.ker : Set G)).Finite) {x y : G}
    (h : d x = d y) : IsOfFinOrder (f x) ↔ IsOfFinOrder (f y) := by
  obtain ⟨n, hn, h⟩ := f.exists_pow_eq_pow_of_finite_image_ker d hf h
  exact ⟨fun hx ↦ .of_pow (h ▸ hx.pow) hn, fun hy ↦ .of_pow (h ▸ hy.pow) hn⟩

/-- Let `d` be a homomorphism to `ℤ` such that the image under `f` of its kernel is finite. If `f`
sends one element `x` with `d x ≠ 0` to an element of finite order, then it sends every element to
an element of finite order. -/
theorem isOfFinOrder_apply_of_finite_image_ker_of_isOfFinOrder {G M : Type*} [Group G] [Monoid M]
    (f : G →* M) (d : G →* Multiplicative ℤ) (hf : (f '' (d.ker : Set G)).Finite) {x : G}
    (hx : d x ≠ 1) (hfx : IsOfFinOrder (f x)) (y : G) : IsOfFinOrder (f y) := by
  -- The powers `y ^ d x` and `x ^ d y` have the same image under `d`.
  have h : d (y ^ (d x).toAdd) = d (x ^ (d y).toAdd) :=
    Multiplicative.toAdd.injective <| by simp [mul_comm]
  -- The values of `f` are units of `M`, so they have integer powers.
  have key := f.isOfFinOrder_apply_iff_of_finite_image_ker d hf h
  simp only [← f.coe_toHomUnits, Units.isOfFinOrder_val, map_zpow] at key hfx ⊢
  exact (TauCeti.isOfFinOrder_zpow_iff.1 (key.2 hfx.zpow)).resolve_right (toAdd_eq_zero.not.2 hx)

/-- **Quasi-inverses.** If the range of an injective homomorphism `f : G →* H` to a commutative
group contains the `e`-th power of every element, then there is a homomorphism `g : H →* G` such
that both composites of `f` and `g` are the `e`-th power map. -/
theorem exists_apply_eq_pow_of_injective {G H : Type*} [Group G] [CommGroup H] {f : G →* H}
    (hf : Function.Injective f) {e : ℕ} (he : ∀ y, y ^ e ∈ f.range) :
    ∃ g : H →* G, (∀ y, f (g y) = y ^ e) ∧ ∀ x, g (f x) = x ^ e := by
  let g : H →* G := (ofInjective hf).symm.toMonoidHom.comp ((powMonoidHom e).codRestrict f.range he)
  have hg (y : H) : f (g y) = y ^ e := apply_ofInjective_symm hf ⟨y ^ e, he y⟩
  exact ⟨g, hg, fun x ↦ hf <| by rw [hg, map_pow]⟩

end MonoidHom

/-- If each element of a finite set has some positive power in the range of a multiplicative map
into a monoid, one positive exponent works for the entire set. -/
theorem MulHom.exists_pos_forall_pow_mem_range {A B F : Type*} [Mul A] [Monoid B] [FunLike F A B]
    [MulHomClass F A B] (f : F) (D : Finset B)
    (hD : ∀ x ∈ D, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ Set.range f) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ D, x ^ m ∈ Set.range f := by
  have hpow {b : B} (hb : b ∈ Set.range f) {k : ℕ} (hk : 0 < k) : b ^ k ∈ Set.range f := by
    induction k, hk using Nat.le_induction with
    | base => simpa using hb
    | succ k _ ih =>
      obtain ⟨⟨x, hx⟩, y, hy⟩ := And.intro ih hb
      exact ⟨x * y, by rw [map_mul, hx, hy, pow_succ]⟩
  choose! n hn using hD
  have hm : 0 < ∏ x ∈ D, n x := Finset.prod_pos fun x hx ↦ (hn x hx).1
  refine ⟨_, hm, fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hx
  rw [hc, pow_mul]
  exact hpow (hn x hx).2 (Nat.pos_of_mul_pos_left (hc ▸ hm))
