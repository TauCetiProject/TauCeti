/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FieldPoints
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Density
import TauCeti.Algebra.GroupWithZero.Units.Basic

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

universe u

namespace BialgHom

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- Over a finite field the identity is an isolated rational point. -/
private theorem exists_forall_ofConv_ne_zero_imp_eq_one [Finite k] :
    ∃ f : H, Coalgebra.counit (R := k) f ≠ 0 ∧
      ∀ x : WithConv (H →ₐ[k] k), x.ofConv f ≠ 0 → x = 1 := by
  have : Finite (WithConv (H →ₐ[k] k)) := by
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
    refine Finite.of_injective (fun (x : WithConv (H →ₐ[k] k)) (h : s) ↦ x.ofConv h) fun x y h ↦ ?_
    exact ofConv_injective (AlgHom.ext_of_adjoin_eq_top hs fun a ha ↦ congrFun h ⟨a, ha⟩)
  have hex (x : WithConv (H →ₐ[k] k)) :
      ∃ f : H, Coalgebra.counit (R := k) f ≠ 0 ∧ (x.ofConv f ≠ 0 → x = 1) := by
    by_cases hx : x = 1
    · exact ⟨1, by simp, fun _ ↦ hx⟩
    obtain ⟨f, hf⟩ : ∃ f, x.ofConv f ≠ Coalgebra.counit (R := k) f := by
      by_contra! h
      exact hx (ofConv_injective (AlgHom.ext fun f ↦ (h f).trans (by simp)))
    refine ⟨f - algebraMap k H (x.ofConv f), ?_, fun h ↦ (h (by simp)).elim⟩
    simpa [sub_eq_zero] using hf.symm
  choose f hf hx using hex
  have := Fintype.ofFinite (WithConv (H →ₐ[k] k))
  refine ⟨∏ x, f x, ?_, fun x h ↦ hx x ?_⟩
  · rw [← Bialgebra.counitAlgHom_apply, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun x _ ↦ hf x
  · rw [map_prod] at h
    exact Finset.prod_ne_zero_iff.1 h x (Finset.mem_univ _)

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
    obtain ⟨f, hf, h⟩ := exists_forall_ofConv_ne_zero_imp_eq_one (k := k) (H := H)
    exact ⟨f, hf, fun x hx ↦ ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simp [h x hx]⟩⟩
  | inr _ =>
    -- Replace `G` by the Zariski closure of `G(k)`, which is smooth and contains the image of `λ`.
    let I := HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k)))
    let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
    have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
    have hl := (range_pointsHom_le_quotientPointsSubgroup_iff (H := .of k H) I l).1
      (le_top.trans (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal _))
    let l' := Bialgebra.Quotient.liftBialgHom I.toIdeal l hl
    have hl' : l'.comp q = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom _ _ _
    obtain ⟨f, hf, h⟩ := l'.exists_forall_exists_unipotent_mul_parabolic_eq (F := k) (B := k)
      (one_mem _) (one_mem _)
    obtain ⟨f, rfl⟩ := hq f
    refine ⟨f, ?_, fun x hx ↦ ?_⟩
    · simpa using hf
    · obtain ⟨y, rfl⟩ : ∃ y, mapDomain q y = x :=
        ⟨toConv (Ideal.Quotient.liftₐ I.toIdeal x.ofConv fun f hf ↦
          (HopfIdeal.mem_vanishingIdeal _ f).1 hf ⟨x, Subgroup.mem_top x⟩), by
            ext f
            simpa [q] using Ideal.Quotient.lift_mk I.toIdeal (x.ofConv : H →+* k) _⟩
      obtain ⟨u, hu, p, hp, rfl⟩ := h y (by simpa using hx)
      obtain ⟨z, hz, v, hv, rfl⟩ : ∃ z ∈ levi k l'.oppositeCocharacter,
        ∃ v ∈ unipotent k l'.oppositeCocharacter, p = z * v := ⟨_, limit_mem_levi ⟨p, hp⟩, _,
          limit_inv_mul_mem_unipotent hp, (mul_inv_cancel_left _ _).symm⟩
      refine ⟨mapDomain q u, hl' ▸ mapDomain_mem_unipotent q l' hu, mapDomain q z,
        hl' ▸ mapDomain_mem_levi q l' (by rwa [levi_oppositeCocharacter] at hz), mapDomain q v, ?_,
        by rw [map_mul, map_mul, mul_assoc]⟩
      rw [← hl', oppositeCocharacter_comp]
      exact mapDomain_mem_unipotent q _ hv

end BialgHom
