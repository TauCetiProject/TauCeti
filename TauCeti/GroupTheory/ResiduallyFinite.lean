/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.RingTheory.Filtration
import TauCeti.GroupTheory.Finiteness

/-!
# Residually finite groups

In a residually finite group only the identity has roots of every positive order.
The roots need not be compatible.

Malcev's theorem: a surjective endomorphism `f` of a finitely generated residually finite group
`G` is injective. Indeed, for a finite quotient `π : G →* Q`, precomposition with `f` is an
injective self-map of the set `G →* Q`, which is finite because a finitely generated group has
only finitely many homomorphisms to a finite one (`IsMulFG.finite_monoidHom`). It is therefore a
bijection, so `π` factors through `f` and kills its kernel. Residual finiteness then forces the
kernel to be trivial. Free groups of finite rank are therefore Hopfian, which is how one
recognizes that a surjection between free groups of the same finite rank is an isomorphism.

## Main results

* `Group.ResiduallyFinite.eq_one_of_forall_exists_pow_eq`: an element with roots of every
  positive order is trivial.
* `TauCeti.iInf_range_powMonoidHom_eq_bot`: in the abelian case the positive power images
  have trivial intersection.
* `CommGroup.exists_notMem_range_powMonoidHom`: an element of a finitely generated commutative group
  whose order is a multiple of `q ≠ 1`, for example `0`, is not a `q ^ n`-th power for some `n`.
* `Group.ResiduallyFinite.injective_of_surjective`: a surjective endomorphism of a finitely
  generated residually finite group is injective.

## References

* A. I. Malcev, *On isomorphic matrix representations of infinite groups*, Mat. Sb. 8 (50)
  (1940), 405–422.
-/

public section

namespace Group.ResiduallyFinite

variable {G : Type*} [Group G] [Group.FG G] [Group.ResiduallyFinite G]

/-- **Malcev's theorem.** A surjective endomorphism of a finitely generated residually finite
group is injective: such a group is Hopfian. -/
theorem injective_of_surjective {f : G →* G} (hf : Function.Surjective f) :
    Function.Injective f := by
  refine (injective_iff_map_eq_one f).mpr fun x hx => ?_
  by_contra hx1
  obtain ⟨N, hxN⟩ := exists_finiteIndexNormalSubgroup_notMem x hx1
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  -- Precomposition with `f` is injective on the finite set of homomorphisms to `G ⧸ N`, hence
  -- surjective, so the quotient map factors through `f`.
  have hinj : Function.Injective fun ψ : G →* G ⧸ N.toSubgroup => ψ.comp f :=
    fun ψ χ h => (MonoidHom.cancel_right hf).mp h
  obtain ⟨ψ, hψ⟩ := Finite.surjective_of_injective hinj (QuotientGroup.mk' N.toSubgroup)
  have hπ : (QuotientGroup.mk' N.toSubgroup) x = 1 := by
    rw [← hψ, MonoidHom.comp_apply, hx, map_one]
  exact hxN ((QuotientGroup.eq_one_iff x).mp hπ)

end Group.ResiduallyFinite

/-- An element of a residually finite group with roots of every positive order is trivial. -/
@[to_additive /-- An element of a residually finite additive group divisible by every positive
integer is zero. -/]
theorem Group.ResiduallyFinite.eq_one_of_forall_exists_pow_eq {G : Type*} [Group G]
    [Group.ResiduallyFinite G] {x : G}
    (hx : ∀ n : ℕ+, ∃ y : G, y ^ (n : ℕ) = x) : x = 1 := by
  refine Group.eq_one_of_forall_finiteIndexNormalSubgroup x fun U ↦ ?_
  obtain ⟨y, rfl⟩ :=
    hx ⟨U.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  exact U.toSubgroup.pow_index_mem y

/-- In a residually finite abelian group the intersection of the images of all positive power
maps is trivial. -/
theorem TauCeti.iInf_range_powMonoidHom_eq_bot (A : Type*) [CommGroup A]
    [Group.ResiduallyFinite A] :
    ⨅ n : ℕ+, (powMonoidHom (n : ℕ) : A →* A).range = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  apply Group.ResiduallyFinite.eq_one_of_forall_exists_pow_eq
  intro n
  simpa only [powMonoidHom_apply] using
    MonoidHom.mem_range.mp (Subgroup.mem_iInf.mp hx n)

/-- **Elements that are not divisible by all powers of `q`.** Let `G` be a finitely generated
commutative group and let `q ≠ 1` divide the order of `a`, for example `a` of infinite order (then
`orderOf a = 0`). Then `a` is not a `q ^ n`-th power for some `n`. -/
theorem CommGroup.exists_notMem_range_powMonoidHom {G : Type*} [CommGroup G] [IsMulFG G] {a : G}
    {q : ℕ} (hq : q ≠ 1) (hqa : q ∣ orderOf a) :
    ∃ n : ℕ, a ∉ (powMonoidHom (q ^ n) : G →* G).range := by
  by_contra! hall
  -- By Krull's intersection theorem, `a` is fixed by a multiple of `q`.
  obtain ⟨⟨r, hr⟩, hra⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff (R := ℤ) (M := Additive G)
    (Ideal.span {(q : ℤ)}) (Additive.ofMul a)).1 <| (Submodule.mem_iInf _).2 fun i ↦ by
      obtain ⟨b, hb⟩ := hall i
      rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨Additive.ofMul b, Submodule.mem_top, by
        rw [← hb, ← Nat.cast_pow, natCast_zsmul, powMonoidHom_apply, ofMul_pow]⟩
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.1 hr
  have h1 : a ^ ((q : ℤ) * m - 1) = 1 := by
    rw [zpow_sub_one, mul_inv_eq_one]
    simpa only [toMul_zsmul, toMul_ofMul] using congrArg Additive.toMul hra
  have h2 := (Int.natCast_dvd_natCast.2 hqa).trans (orderOf_dvd_iff_zpow_eq_one.2 h1)
  have h3 : (q : ℤ) ∣ 1 := by simpa using (dvd_mul_right (q : ℤ) m).sub h2
  exact hq (Nat.dvd_one.1 (by exact_mod_cast h3))
