/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
import TauCeti.FieldTheory.FunctionField.Consequences.LinearSystem.Generation
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# Rigidity of automorphisms of a function field

Let `F / k` be a function field of genus `g` with exact constant field `k`. An automorphism
`σ ∈ Aut(F / k)` that fixes `2g + 3` distinct rational places is the identity. This is the
rigidity statement behind the finiteness of `Aut(F / k)` in genus at least two: an automorphism
group acting on a finite set of at least `2g + 3` rational places embeds into the permutations
of that set.

The places need not be rational. If `σ` fixes a divisor `D` of degree at least `2g + 1` and acts
trivially on the residue fields at places outside its support of total degree larger than
`deg D`, then `σ` fixes the sections of `L(D)`, which generate `F`, so `σ` is the identity. At a
rational place every automorphism fixing the place acts trivially on its residue field `k`, which
gives the rational statement with `D = (2g + 1) P`. Over a finite constant field the residue
fields are finite, which is how the general form proves finiteness of `Aut(F / k)` in every genus
(`TauCeti.finite_algEquiv_of_finite`).

## Main results

* `TauCeti.eq_one_of_degree_lt_sum_degree`: an automorphism fixing a divisor `D` with
  `deg D ≥ 2g + 1` and acting trivially on the residues at places outside the support of `D` of
  total degree larger than `deg D` is the identity.
* `TauCeti.eq_one_of_smul_eq_of_mul_degree_lt_sum_degree`: the case `D = (2g + 1) P` for a place
  `P` fixed by the automorphism.
* `TauCeti.eq_one_of_two_mul_genus_add_three_le_card`: an automorphism of `F / k` fixing at
  least `2g + 3` rational places is the identity.
* `TauCeti.eq_of_forall_smul_eq_of_two_mul_genus_add_three_le_card`: two automorphisms agreeing
  on at least `2g + 3` rational places are equal.
* `TauCeti.encard_setOf_degree_eq_one_inter_fixedBy_le`: an automorphism of `F / k` other than
  the identity fixes at most `2g + 2` rational places.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.6.6 and Exercise 3.17.
* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser, 2006,
  Chapter 9.
-/

public section

open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

section Aut

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Rigidity of automorphisms at places of any degree**: over an exact constant field, let
`σ ∈ Aut(F / k)` fix a divisor `D` of degree at least `2g + 1` and act trivially on the residues at
a finite set `T` of places outside the support of `D`, that is, `v_Q(σ z - z) < 1` for `Q ∈ T` and
every `z` integral at `Q`. If the places of `T` have total degree larger than `deg D`, then `σ` is
the identity. -/
theorem eq_one_of_degree_lt_sum_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {σ : F ≃ₐ[k] F} {D : Divisor k F} (hD : σ • D = D)
    (hgD : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree D) {T : Finset (Place k F)}
    (hT : ∀ Q ∈ T, (∀ z ∈ Q.integers, Q.valuation (σ z - z) < 1) ∧ D.coeff Q = 0)
    (hdeg : Divisor.degree D < ∑ Q ∈ T, (Q.degree : ℤ)) : σ = 1 :=
  -- `σ` fixes `L(D)` pointwise, and `L(D)` generates `F` over `k`.
  IntermediateField.algEquiv_eq_one_of_adjoin_eq_top
    (Divisor.adjoin_riemannRochSpace_eq_top hF hex hgD) fun _ hz ↦
      apply_eq_self_of_mem_riemannRochSpace_of_degree_lt_sum hF hD hT hdeg hz

/-- **Rigidity at a fixed place**: over an exact constant field, an automorphism `σ` of `F / k`
fixing a place `P` and acting trivially on the residues at a finite set `T` of other places is
the identity, once the places of `T` have total degree larger than `(2g + 1) deg P`. This is
`TauCeti.eq_one_of_degree_lt_sum_degree` for `D = (2g + 1) P`. -/
theorem eq_one_of_smul_eq_of_mul_degree_lt_sum_degree (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {σ : F ≃ₐ[k] F} {P : Place k F} (hP : σ • P = P)
    {T : Finset (Place k F)}
    (hT : ∀ Q ∈ T, Q ≠ P ∧ ∀ z ∈ Q.integers, Q.valuation (σ z - z) < 1)
    (hdeg : ((2 * genus k F + 1) * P.degree : ℕ) < ∑ Q ∈ T, (Q.degree : ℤ)) : σ = 1 := by
  refine eq_one_of_degree_lt_sum_degree hF hex
    (D := ((2 * genus k F + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) (T := T) ?_ ?_
    (fun Q hQ ↦ ⟨(hT Q hQ).2, by simp [WeilDivisor.coeff_ofPoint_of_ne (hT Q hQ).1]⟩) ?_
  · rw [smul_comm, WeilDivisor.smul_ofPoint, hP]
  · rw [Divisor.degree_zsmul, Divisor.degree_ofPoint]
    have := P.one_le_degree_of_isFunctionField hF
    push_cast
    nlinarith
  · rwa [Divisor.degree_zsmul, Divisor.degree_ofPoint, ← Nat.cast_mul]

/-- **Rigidity of automorphisms of a function field** (Stichtenoth, Exercise 3.17): over an exact
constant field, an automorphism of `F / k` fixing at least `2g + 3` distinct rational places is
the identity. -/
theorem eq_one_of_two_mul_genus_add_three_le_card (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {σ : F ≃ₐ[k] F} {S : Finset (Place k F)}
    (hS : ∀ P ∈ S, P.degree = 1 ∧ σ • P = P) (hcard : 2 * genus k F + 3 ≤ S.card) :
    σ = 1 := by
  classical
  obtain ⟨P, hPS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  -- Fix `P ∈ S` and use the `2g + 2` other places of `S`.
  refine eq_one_of_smul_eq_of_mul_degree_lt_sum_degree hF hex (hS P hPS).2 (T := S.erase P)
    (fun Q hQ ↦ ?_) ?_
  · obtain ⟨hQP, hQS⟩ := Finset.mem_erase.mp hQ
    exact ⟨hQP, fun z hz ↦ Place.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one σ Q
      (hS Q hQS).2 (hS Q hQS).1 hz⟩
  · rw [Finset.sum_congr rfl fun Q hQ ↦ by rw [(hS Q (Finset.mem_of_mem_erase hQ)).1,
      Nat.cast_one], Finset.sum_const, nsmul_one, Finset.card_erase_of_mem hPS, (hS P hPS).1]
    push_cast
    omega

/-- **Automorphisms are determined by their action on `2g + 3` rational places**: over an exact
constant field, two automorphisms of `F / k` that move each place of a set of at least `2g + 3`
rational places to the same place are equal. Hence `Aut(F / k)` acts faithfully on every invariant
set of at least `2g + 3` rational places. -/
theorem eq_of_forall_smul_eq_of_two_mul_genus_add_three_le_card (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {σ τ : F ≃ₐ[k] F} {S : Finset (Place k F)}
    (hS : ∀ P ∈ S, P.degree = 1 ∧ σ • P = τ • P) (hcard : 2 * genus k F + 3 ≤ S.card) :
    σ = τ := by
  refine (inv_mul_eq_one.mp (eq_one_of_two_mul_genus_add_three_le_card hF hex
    (fun P hP ↦ ⟨(hS P hP).1, ?_⟩) hcard)).symm
  rw [mul_smul, (hS P hP).2, inv_smul_smul]

/-- **Rigidity as a bound on fixed rational places**: over an exact constant field, an
automorphism of `F / k` other than the identity fixes at most `2g + 2` rational places. -/
theorem encard_setOf_degree_eq_one_inter_fixedBy_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {σ : F ≃ₐ[k] F} (hσ : σ ≠ 1) :
    ({P : Place k F | P.degree = 1} ∩ MulAction.fixedBy (Place k F) σ).encard ≤
      2 * genus k F + 2 := by
  by_contra! h
  have h3 : ((2 * genus k F + 3 : ℕ) : ℕ∞) ≤
      ({P : Place k F | P.degree = 1} ∩ MulAction.fixedBy (Place k F) σ).encard := by
    rw [show 2 * genus k F + 3 = 2 * genus k F + 2 + 1 by ring]
    push_cast
    exact Order.add_one_le_of_lt h
  obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h3
  have htfin : t.Finite := Set.finite_of_encard_eq_coe ht
  refine hσ (eq_one_of_two_mul_genus_add_three_le_card hF hex (S := htfin.toFinset)
    (fun P hP ↦ hts (htfin.mem_toFinset.mp hP)) ?_)
  rw [htfin.encard_eq_coe_toFinset_card] at ht
  exact_mod_cast ht.ge

end Aut

end TauCeti
