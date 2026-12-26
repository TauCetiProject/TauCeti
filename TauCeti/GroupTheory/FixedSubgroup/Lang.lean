/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.FixedPointFree
import Mathlib.Tactic.Group
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Group.Basic

/-!
# Surjective Lang maps and fixed lifts

The Lang map is written in Mathlib's convention as `MonoidHom.commutatorMap F`, namely
`t ↦ t / F t`. The right Lang map `x ↦ F x * x⁻¹` is surjective exactly when
`MonoidHom.commutatorMap F` is surjective.
The left defect `x⁻¹ * F x` translates fixedness of `x * y * x⁻¹` into a twisted conjugation
equation for `y`. For fixed `y`, the right defect translates fixedness of
`x⁻¹ * y * x` into a commutation condition. For commuting endomorphisms, fixedness of the right
Lang defect for one is equivalent to fixedness of the left Lang defect for the other, with the
roles of the endomorphisms exchanged. On a commutative group, every value of the Lang map of an
iterate of `F` is a value of the Lang map of `F`, by the telescoping product of the iterates, so
surjectivity for an iterate implies surjectivity for `F`. In particular, if an iterate is a power
map and the corresponding roots exist, the Lang map is surjective.

A surjective Lang map on an invariant subgroup corrects an element whose Frobenius defect
lies in that subgroup to a fixed element in the same coset. This is useful for lifting
fixed elements of a normalizer quotient; it does not require a finite kernel or claim
uniqueness of a fixed lift.

The telescoping calculation follows the argument of
`MonoidHom.FixedPointFree.prod_pow_eq_one` in Mathlib. The correction argument is the
usual torus correction in Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
-/

public section

namespace MonoidHom

section CommGroup

variable {T : Type*} [CommGroup T]

/-- On a commutative group, every value of the Lang map of an iterate of `F` is a value of the
Lang map of `F`. -/
theorem range_commutatorMap_iterate_subset (F : T →* T) (m : ℕ) :
    Set.range (commutatorMap ((⇑F)^[m])) ⊆ Set.range (commutatorMap F) := by
  rintro _ ⟨t, rfl⟩
  refine ⟨∏ i ∈ Finset.range m, (⇑F)^[i] t, ?_⟩
  simpa only [commutatorMap_apply, inv_div] using
    congrArg Inv.inv (TauCeti.map_prod_iterate_div F m t)

/-- On a commutative group, surjectivity of the Lang map of any iterate implies
surjectivity of the Lang map of the original endomorphism. -/
theorem surjective_commutatorMap_of_iterate (F : T →* T) (m : ℕ)
    (h : Function.Surjective (commutatorMap ((⇑F)^[m]))) :
    Function.Surjective (commutatorMap F) :=
  fun a ↦ F.range_commutatorMap_iterate_subset m (h a)

/-- If an iterate of `F` is the `Q`-th power map, and every element has a
`(Q - 1)`-st root, then the Lang map of `F` is surjective. -/
theorem surjective_commutatorMap_of_iterate_eq_pow (F : T →* T) {m Q : ℕ}
    (hF : ∀ t, (⇑F)^[m] t = t ^ Q)
    (hroot : Function.Surjective (fun t : T ↦ t ^ (Q - 1))) :
    Function.Surjective (commutatorMap F) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · -- `Q = 0`: the root map is constant, so `T` is trivial
    intro a
    obtain ⟨t, ht⟩ := hroot a
    obtain rfl : a = 1 := by simpa using ht.symm
    exact ⟨1, by simp [commutatorMap_apply]⟩
  apply F.surjective_commutatorMap_of_iterate m
  intro a
  obtain ⟨t, ht⟩ := hroot a⁻¹
  dsimp only at ht
  refine ⟨t, ?_⟩
  rw [commutatorMap_apply, hF, ← Nat.sub_add_cancel (by omega : 1 ≤ Q), pow_succ, ht]
  simp [div_eq_mul_inv, mul_comm]

end CommGroup

section Group

variable {T G : Type*} [Group T] [Group G]

/-- The right Lang map is surjective exactly when Mathlib's Lang map is surjective. -/
theorem surjective_map_mul_inv_iff_surjective_commutatorMap (F : G →* G) :
    Function.Surjective (fun x : G ↦ F x * x⁻¹) ↔ Function.Surjective (commutatorMap F) := by
  have h (x : G) : F x * x⁻¹ = (commutatorMap F x)⁻¹ := by simp [div_eq_mul_inv]
  simp only [h]
  exact Function.Surjective.of_comp_iff' (Equiv.inv G).bijective (commutatorMap F)

/-- Conjugation by `x` sends `y` to an `F`-fixed point exactly when the twist by `y`
fixes the left Lang defect of `x`. -/
theorem map_conj_eq_self_iff (F : G →* G) {δ x : G} (hx : x⁻¹ * F x = δ) (y : G) :
    F (x * y * x⁻¹) = x * y * x⁻¹ ↔ y * δ * (F y)⁻¹ = δ := by
  have hFx : F x = x * δ := by rw [← hx]; group
  simp only [map_mul, map_inv, hFx]
  constructor
  · intro h
    calc
      y * δ * (F y)⁻¹ = x⁻¹ * (x * y * x⁻¹) * (x * δ) * (F y)⁻¹ := by group
      _ = δ := by rw [← h]; group
  · intro h
    calc
      x * δ * F y * (x * δ)⁻¹ = x * (δ * F y) * (x * δ)⁻¹ := by group
      _ = x * y * x⁻¹ := by nth_rw 1 [← h]; group

/-- Conjugating a fixed point `u` by `x⁻¹` preserves fixedness exactly when `u` commutes
with the right Lang defect of `x`. -/
theorem map_inv_conj_eq_self_iff_commute (F : G →* G) (x : G) {u : G} (hu : F u = u) :
    F (x⁻¹ * u * x) = x⁻¹ * u * x ↔ Commute u (F x * x⁻¹) := by
  have h : x⁻¹⁻¹ * F x⁻¹ = (F x * x⁻¹)⁻¹ := by
    simp only [map_inv, mul_inv_rev, inv_inv]
  have hfix := F.map_conj_eq_self_iff h u
  rwa [inv_inv, hu, mul_inv_eq_iff_eq_mul, ← commute_iff_eq, Commute.inv_right_iff] at hfix

/-- Correct an element to a fixed element by left multiplication from an invariant
subgroup with surjective Lang map. The defect must lie in the subgroup's image. -/
@[to_additive exists_fixed_neg_add_of_surjective_id_sub
  /-- Correct an element to a fixed element by adding an element from an invariant subgroup
  on which the difference map `t ↦ t - f t` is surjective. -/]
theorem exists_fixed_inv_mul_of_surjective_commutatorMap (ι : T →* G)
    (f : T →* T) (F : G →* G) (hι : ∀ t, F (ι t) = ι (f t))
    (hf : Function.Surjective (fun t ↦ t / f t)) {n : G}
    (hn : n / F n ∈ ι.range) :
    ∃ t : T, F ((ι t)⁻¹ * n) = (ι t)⁻¹ * n := by
  obtain ⟨d, hd⟩ := hn
  obtain ⟨t, rfl⟩ := hf d
  have hc : ι t / F (ι t) = n / F n := by
    simpa only [hι, map_div] using hd
  refine ⟨t, ?_⟩
  apply mul_left_cancel (a := ι t)
  calc
    ι t * F ((ι t)⁻¹ * n) = (ι t / F (ι t)) * F n := by
      simp [div_eq_mul_inv, mul_assoc]
    _ = (n / F n) * F n := by rw [hc]
    _ = ι t * ((ι t)⁻¹ * n) := by simp

/-- Fixed points in the image of an equivariant map lift if its kernel is parametrized by an
invariant group with surjective Lang map. The parametrization need not be injective. -/
@[to_additive exists_fixed_lift_of_surjective_id_sub
  /-- A fixed point in the image lifts to a fixed point when the difference map
  `t ↦ t - f t` is surjective on a group parametrizing the kernel. -/]
theorem exists_fixed_lift_of_surjective_commutatorMap {H : Type*} [Group H]
    (ψ : G →* H) (j : T →* G) (hex : Function.MulExact j ψ)
    (f : T →* T) (F : G →* G) (F' : H →* H)
    (hψ : ∀ x, ψ (F x) = F' (ψ x)) (hj : ∀ t, F (j t) = j (f t))
    (hf : Function.Surjective (fun t ↦ t / f t)) {y : H} (hy_range : y ∈ Set.range ψ)
    (hy : F' y = y) :
    ∃ x : G, F x = x ∧ ψ x = y := by
  obtain ⟨n, hn⟩ := hy_range
  have hd : n / F n ∈ j.range := by
    apply (hex _).mp
    rw [map_div, hψ, hn, hy, div_self']
  obtain ⟨t, ht⟩ := j.exists_fixed_inv_mul_of_surjective_commutatorMap f F hj hf hd
  refine ⟨(j t)⁻¹ * n, ht, ?_⟩
  simp [hex.apply_apply_eq_one, hn]

end Group

end MonoidHom

namespace Monoid.End

/-- For commuting endomorphisms `F` and `D`, the right Lang defect for `D` at `x` is fixed
by `F` exactly when the left Lang defect for `F` at `x` is fixed by `D`. -/
theorem map_mul_inv_eq_self_iff_map_inv_mul_eq_self {G : Type*} [Group G]
    (F D : Monoid.End G) (h : Commute F D) (x : G) :
    F (D x * x⁻¹) = D x * x⁻¹ ↔ D (x⁻¹ * F x) = x⁻¹ * F x := by
  have hc : F (D x) = D (F x) := by
    simpa only [FunLike.coe_mul_eq_comp, Function.comp_apply] using DFunLike.congr_fun h.eq x
  simp only [map_mul, map_inv, ← hc]
  exact TauCeti.inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv.symm

end Monoid.End

/-- Fixed points in the image of an equivariant additive homomorphism lift when the difference map
`t ↦ f t - t` is surjective on a group parametrizing its kernel. -/
theorem AddMonoidHom.exists_fixed_lift_of_surjective_sub_id {T G H : Type*}
    [AddGroup T] [AddGroup G] [AddGroup H] (ψ : G →+ H) (j : T →+ G)
    (hex : Function.Exact j ψ) (f : T →+ T) (F : G →+ G) (F' : H →+ H)
    (hψ : ∀ x, ψ (F x) = F' (ψ x)) (hj : ∀ t, F (j t) = j (f t))
    (hf : Function.Surjective (fun t => f t - t)) {y : H} (hy_range : y ∈ Set.range ψ)
    (hy : F' y = y) : ∃ x : G, F x = x ∧ ψ x = y := by
  apply ψ.exists_fixed_lift_of_surjective_id_sub j hex f F F' hψ hj _ hy_range hy
  intro t
  obtain ⟨s, hs⟩ := hf (-t)
  exact ⟨s, by simpa only [neg_sub, neg_neg] using congrArg Neg.neg hs⟩
