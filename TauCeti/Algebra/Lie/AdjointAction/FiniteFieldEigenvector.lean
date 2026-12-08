/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Lie.AdjointAction.Frobenius
import TauCeti.FieldTheory.Finite.ProdXSubC

/-!
# Eigenvectors of an inner derivation with eigenvalues in a finite field

Let `K` be a finite field with `q` elements and `ι : K →+* D` a ring map into a ring `D`. Let
`u ∈ D` commute with the image of `ι` and satisfy `u ^ q = u`. In the characteristic `p` of `K`,
the inner derivation `δ = ad u` satisfies `δ ^ q = ad (u ^ q) = δ`
(`TauCeti.LieAlgebra.ad_pow_expChar_pow`), and `δ` commutes with left multiplication by the
image of `ι`. The factorization `X ^ q - X = ∏ c : K, (X - c)`
(`TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X`) then shows: if `u` is not central,
then some `δ - ι c` with `c ≠ 0` has a nonzero kernel vector `y`, that is,
`u * y - y * u = ι c * y`.

This is step 4 of Herstein's proof that a domain with periodic commutators is commutative
(`TauCeti.mul_comm_of_commutator_pow_eq_self`).

## Main statements

* `TauCeti.exists_ne_zero_mul_sub_mul_eq_mul`: the eigenvector `y ≠ 0` with eigenvalue `ι c`,
  `c ≠ 0`.

## References

* I. N. Herstein, A condition for the commutativity of rings, *Canad. J. Math.* 9 (1957),
  583–586: Theorem 1.
-/

public section

open Polynomial

namespace TauCeti

attribute [local instance] LieRing.ofAssociativeRing in
/-- Let `K` be a field with `q = Nat.card K` and `ι : K →+* D` a ring map whose image commutes
with `u`. If `u ^ q = u` and `u` is not central (so `K` is finite), then the inner derivation
`y ↦ u * y - y * u` has an eigenvector `y ≠ 0` with an eigenvalue `ι c`, `c ≠ 0`. -/
theorem exists_ne_zero_mul_sub_mul_eq_mul {D K : Type*} [Ring D] [Field K]
    (ι : K →+* D) {u : D} (hu : ∀ k, Commute (ι k) u) (hq : u ^ Nat.card K = u)
    (hx : ∃ x, u * x ≠ x * u) :
    ∃ c : K, c ≠ 0 ∧ ∃ y : D, y ≠ 0 ∧ u * y - y * u = ι c * y := by
  classical
  obtain ⟨x, hx⟩ := hx
  have : Nontrivial D := nontrivial_of_ne _ _ hx
  -- If `K` is infinite, then `Nat.card K = 0` and `hq` says that `u = 1` is central.
  have : Finite K := not_infinite_iff_finite.mp fun _ => hx (by
    rw [← hq, Nat.card_eq_zero_of_infinite, pow_zero, one_mul, mul_one])
  have := Fintype.ofFinite K
  obtain ⟨p, hchar, k, hp, hcard⟩ := FiniteField.card' K
  have := Fact.mk hp
  have : CharP D p := charP_of_injective_ringHom ι.injective p
  let L : D →+* Module.End ℤ D := (Algebra.lmul ℤ D).toRingHom
  let δ : Module.End ℤ D := LieAlgebra.ad ℤ D u
  have hδL : δ = LinearMap.mulLeft ℤ u - LinearMap.mulRight ℤ u :=
    congrFun (LieAlgebra.ad_eq_lmul_left_sub_lmul_right (R := ℤ) D) u
  have hδ : δ ^ Fintype.card K = δ := by
    rw [hcard, ← TauCeti.LieAlgebra.ad_pow_expChar_pow p u k, ← hcard,
      ← Nat.card_eq_fintype_card, hq]
  have hL : ∀ a, L a = LinearMap.mulLeft ℤ a := fun a => LinearMap.ext fun y => by
    simp only [L, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', LinearMap.mulLeft_apply]
  have hcomm : ∀ c, Commute ((L.comp ι) c) δ := fun c => by
    rw [RingHom.comp_apply, hδL, ← hL u]
    exact ((hu c).map L).sub_right (by rw [hL]; exact LinearMap.commute_mulLeft_right (ι c) u)
  let φ : K[X] →+* Module.End ℤ D := eval₂RingHom' (L.comp ι) δ hcomm
  have hφX : φ X = δ := by simp only [φ, eval₂RingHom'_apply, eval₂_X]
  have hφ : ∀ y, φ X y = u * y - y * u := fun y => by
    rw [hφX, hδL, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have hφC : ∀ c y, φ (C c) y = ι c * y := fun c y => by
    simp only [φ, eval₂RingHom'_apply, eval₂_C, RingHom.comp_apply, hL,
      LinearMap.mulLeft_apply]
  have hfac : (X : K[X]) * ∏ c ∈ Finset.univ.erase 0, (X - C c) = X ^ Fintype.card K - X := by
    rw [← TauCeti.FiniteField.prod_X_sub_C_eq_X_pow_card_sub_X,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : K)), C_0, sub_zero]
  have hφq : φ (X ^ Fintype.card K - X) = 0 := by
    simp only [map_sub, map_pow, hφX, hδ, sub_self]
  have hprod : φ (∏ c ∈ Finset.univ.erase 0, (X - C c)) (u * x - x * u) = 0 := by
    have h : φ (∏ c ∈ Finset.univ.erase 0, (X - C c)) * φ X = 0 := by
      rw [← map_mul, mul_comm, hfac, hφq]
    rw [← hφ, ← mul_apply_eq_comp, h, LinearMap.zero_apply]
  -- Some factor `δ - c`, `c ≠ 0`, of the product is not injective.
  obtain ⟨c, hc, y, hy, hcy⟩ :
      ∃ c ∈ Finset.univ.erase 0, ∃ y : D, y ≠ 0 ∧ φ (X - C c) y = 0 := by
    by_contra! hne
    have hinj : Function.Injective (φ (∏ c ∈ Finset.univ.erase 0, (X - C c))) :=
      Finset.prod_induction _ (fun r => Function.Injective (φ r))
        (fun a b ha hb => by rw [map_mul, FunLike.coe_mul_eq_comp]; exact ha.comp hb)
        (by rw [map_one, FunLike.coe_one_eq_id]; exact Function.injective_id)
        fun c hc => (injective_iff_map_eq_zero (φ (X - C c))).mpr fun y hy =>
          by_contra fun h => hne c hc y h hy
    exact sub_ne_zero.mpr hx (hinj (hprod.trans (map_zero _).symm))
  refine ⟨c, Finset.ne_of_mem_erase hc, y, hy, ?_⟩
  rwa [map_sub, LinearMap.sub_apply, hφ, hφC, sub_eq_zero] at hcy

end TauCeti
