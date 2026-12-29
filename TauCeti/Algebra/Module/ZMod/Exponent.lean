/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The exponent of a commutative monoid whose additive copy is a `ℤ/nℤ`-module

Scalars from `ZMod n` act on a `ZMod n`-module, so `n` kills it. Written multiplicatively, a
commutative monoid whose additive copy carries a `ZMod n`-module structure therefore has exponent
dividing `n`; for a prime `n` it is elementary abelian. This is the converse of
`AddCommMonoid.zmodModule` and `AddCommGroup.zmodModule`, which build the module structure out of
that divisibility, and it is what recovers the group-theoretic hypothesis from a module structure
that some other construction supplied. The additive form is the same statement, through
`AddMonoid.exponent_additive`.

In the other direction, the multiplicative copy of a `ZMod n`-module has exponent dividing `n`:
the `n`-th power of each of its elements is trivial. Conversely, `Additive.zmodModule` is
`AddCommGroup.zmodModule` for the additive copy of a commutative group written multiplicatively:
it builds the module structure from the hypothesis `x ^ n = 1`.

## Main definitions

* `Additive.zmodModule`: the `ZMod n`-module structure on the additive copy of a commutative group
  in which `x ^ n = 1` for all `x`.

## Main results

* `TauCeti.exponent_dvd_of_module_zmod`: a commutative monoid whose additive copy is a
  `ZMod n`-module has exponent dividing `n`.
* `Multiplicative.pow_eq_one_of_module_zmod`: the `n`-th power of an element of the multiplicative
  copy of a `ZMod n`-module is trivial.
* `Subgroup.exists_monoidHom_ofAdd_single`: in a commutative subgroup with `x ^ n = 1`, any finite
  family of elements is the family of values of a homomorphism from `(ZMod n) ^ A` at the unit
  vectors.
-/

public section

/-- The `ZMod n`-module structure on the additive copy `Additive G` of a commutative group `G` in
which `x ^ n = 1` for all `x`. It is `AddCommGroup.zmodModule` for `Additive G`; for `n = 0` there
is no condition, and it is the structure of `ℤ`-module.
See note [reducible non-instances]. -/
abbrev Additive.zmodModule {n : ℕ} {G : Type*} [CommGroup G] (h : ∀ x : G, x ^ n = 1) :
    Module (ZMod n) (Additive G) :=
  AddCommGroup.zmodModule fun x ↦ by rw [← ofMul_toMul x, ← ofMul_pow, h, ofMul_one]

namespace TauCeti

/-- A commutative monoid whose additive copy is a `ZMod n`-module has exponent dividing `n`, since
`n` kills every `ZMod n`-module. -/
theorem exponent_dvd_of_module_zmod {n : ℕ} {W : Type*} [CommMonoid W]
    [Module (ZMod n) (Additive W)] : Monoid.exponent W ∣ n :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun w ↦ Additive.ofMul.injective <| by
    rw [ofMul_pow, ofMul_one, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

end TauCeti

/-- The `n`-th power of an element of the multiplicative copy of a `ZMod n`-module is trivial,
since `n` kills every `ZMod n`-module. -/
theorem Multiplicative.pow_eq_one_of_module_zmod {n : ℕ} {G : Type*} [AddCommMonoid G]
    [Module (ZMod n) G] (x : Multiplicative G) : x ^ n = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

open scoped IsMulCommutative in
/-- Let `K` be a commutative subgroup of a group `G` in which `x ^ n = 1` for all `x`. For every
family `g : A → G` of elements of `K`, indexed by a finite type, there is a homomorphism from
`(ZMod n) ^ A` to `G`, with values in `K`, that takes the unit vector at `a` to `g a`. -/
theorem Subgroup.exists_monoidHom_ofAdd_single {n : ℕ} {G A : Type*} [Group G] [Finite A]
    [DecidableEq A] (K : Subgroup G) [IsMulCommutative K] (hK : ∀ x ∈ K, x ^ n = 1) {g : A → G}
    (hg : ∀ a, g a ∈ K) :
    ∃ φ : Multiplicative (A → ZMod n) →* G,
      φ.range ≤ K ∧ ∀ a, φ (.ofAdd (Pi.single a 1)) = g a := by
  have := Fintype.ofFinite A
  let : Module (ZMod n) (Additive K) := Additive.zmodModule fun x ↦ Subtype.ext (hK x x.property)
  let ψ := Fintype.linearCombination (ZMod n) fun a ↦ Additive.ofMul (⟨g a, hg a⟩ : K)
  refine ⟨K.subtype.comp (AddMonoidHom.toMultiplicativeLeft ψ.toAddMonoidHom), ?_, fun a ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact Subtype.property _
  · simp [ψ, Fintype.linearCombination_apply_single]
