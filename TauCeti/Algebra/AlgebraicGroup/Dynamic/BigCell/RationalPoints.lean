/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.Algebra.Hom.Interpolation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Rational points near the identity lie in the dynamic big cell

Let `λ` be a cocharacter of an affine group `G` of finite type over a field `k`. This file shows
that there is a function `f` on `G` with `f(1) ≠ 0` such that every rational point `x ∈ G(k)` with
`f(x) ≠ 0` is a product `x = u z v` with `u ∈ U(λ)(k)`, `z ∈ Z(λ)(k)` and `v ∈ U(-λ)(k)`. The
factors are unique by `TauCeti.Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq`.

The group `G` need not be smooth. If it is, then the product map `U(λ) × P(-λ) → G` is an open
immersion. In general `G(k)` is the group of rational points of the Zariski closure of `G(k)` in
`G`, which is smooth, and if `k` is infinite then `λ` factors through this closure.

## Main results

* `BialgHom.exists_forall_exists_unipotent_mul_levi_mul_unipotent_eq`: the factorization.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter

universe u v

namespace BialgHom

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Rational points near the identity lie in the big cell.** For a cocharacter `λ` of an affine
group `G` of finite type over a field `k`, there is a function `f` on `G` with `f(1) ≠ 0` such that
every `x ∈ G(k)` with `f(x) ≠ 0` is a product `u z v` of rational points `u` of `U(λ)`, `z` of
`Z(λ)` and `v` of `U(-λ)`. -/
theorem exists_forall_exists_unipotent_mul_levi_mul_unipotent_eq
    (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ f : H, Coalgebra.counit (R := k) f ≠ 0 ∧ ∀ x : WithConv (H →ₐ[k] k), x.ofConv f ≠ 0 →
      ∃ u ∈ unipotent k l, ∃ z ∈ levi k l, ∃ v ∈ unipotent k l.oppositeCocharacter,
        u * z * v = x := by
  cases finite_or_infinite k with
  | inl _ =>
    -- There are finitely many rational points, so some `f` vanishes at all of them except for `1`.
    classical
    have := Fintype.ofFinite (H →ₐ[k] k)
    obtain ⟨f, hf, h⟩ := AlgHom.exists_apply_ne_zero_and_forall_mem_apply_eq_zero
      (Finset.notMem_erase (1 : WithConv (H →ₐ[k] k)).ofConv Finset.univ)
    refine ⟨f, by simpa using hf, fun x hx ↦ ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, ?_⟩⟩
    have hx' : x = 1 := by
      by_contra hne
      exact hx (h _ (Finset.mem_erase.2 ⟨ofConv_injective.ne hne, Finset.mem_univ _⟩))
    simp [hx']
  | inr _ =>
    -- Replace `G` by the Zariski closure of `G(k)`, which is smooth and contains the image of `λ`.
    let I := HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k)))
    let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
    have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
    have hl := (range_pointsHom_le_quotientPointsSubgroup_iff (H := .of k H) I l).1
      (le_top.trans (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal _))
    let l' := Bialgebra.Quotient.liftBialgHom I.toIdeal l fun f hf ↦
      hl f (HopfIdeal.mem_toIdeal.1 hf)
    have hl' : l'.comp q = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
    obtain ⟨f, hf, h⟩ := l'.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq_of_mem (B := k)
      (one_mem _) (one_mem _)
    obtain ⟨f, rfl⟩ := hq f
    refine ⟨f, ?_, fun x hx ↦ ?_⟩
    · simpa using hf
    · obtain ⟨y, rfl⟩ := I.mem_range_mapDomain_mkBialgHom_iff.2 fun f hf ↦
        (HopfIdeal.mem_vanishingIdeal _ f).1 hf ⟨x, Subgroup.mem_top x⟩
      obtain ⟨u, hu, p, hp, rfl⟩ := h y (.mk0 _ (by simpa [q] using hx))
      obtain ⟨z, hz, v, hv, rfl⟩ : ∃ z ∈ levi k l'.oppositeCocharacter,
        ∃ v ∈ unipotent k l'.oppositeCocharacter, p = z * v := ⟨_, limit_mem_levi ⟨p, hp⟩, _,
          limit_inv_mul_mem_unipotent hp, (mul_inv_cancel_left _ _).symm⟩
      refine ⟨mapDomain q u, hl' ▸ mapDomain_mem_unipotent q l' hu, mapDomain q z,
        hl' ▸ mapDomain_mem_levi q l' (by rwa [levi_oppositeCocharacter] at hz), mapDomain q v, ?_,
        by rw [map_mul, map_mul, mul_assoc]⟩
      rw [← hl', oppositeCocharacter_comp]
      exact mapDomain_mem_unipotent q _ hv

end BialgHom
