/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
public import TauCeti.FieldTheory.FunctionField.Consequences.PointSeparation

import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Automorphisms moving every rational place by the same divisor class

Let `F / k` be a function field and `σ ∈ Aut(F / k)`. For a rational place `P` consider the
degree-zero divisor class `[σP - P]`. This file proves that `σ` is the identity as soon as this
class takes the same value at each of `2g + 3` rational places, provided the genus `g` is at
least two. Over an algebraically closed field every place is rational and there are infinitely
many, so there it suffices that the class does not depend on `P`.

Writing `φ(P) = [P - P₀]` for the Abel–Jacobi map normalized at a rational place `P₀`, the
hypothesis reads `φ(σP) = φ(σP₀) + φ(P)`. This is what the rigidity lemma for abelian varieties
gives for an automorphism `σ` in a connected algebraic group acting on a curve, in Rosenlicht's
proof that a curve of genus at least two over an algebraically closed field has finitely many
automorphisms. The conclusion `σ = 1` follows from Riemann–Roch alone, without the geometry of
the Jacobian. If `σP₀ = P₀`, then every `σP` is linearly equivalent to `P`, and a rational place
is the only effective divisor in its class in positive genus. If `Q = σP₀ ≠ P₀`, then
`Q + P ∼ σP + P₀` gives `ℓ(Q + P) ≥ 2` for `P ≠ P₀`, and adding such places to `Q` one at a time
produces divisors `D` of large degree with `ℓ(D) ≥ deg D`, against `ℓ(D) = deg D + 1 - g`.

The genus bounds are sharp: in genus one the translations of an elliptic function field move
every rational place by the same class, and in genus zero every degree-zero divisor is principal.

## Main results

* `TauCeti.eq_one_of_forall_divisorClass_pointDifference_smul_eq_zero`: in positive genus, an
  automorphism with `[σP - P] = 0` at `2g + 3` rational places is the identity.
* `TauCeti.eq_one_of_forall_divisorClass_pointDifference_smul_eq`: in genus at least two, an
  automorphism with `[σP - P] = [σP₀ - P₀]` at `2g + 3` rational places, for any place `P₀`,
  is the identity.
* `TauCeti.eq_one_of_forall_divisorClass_pointDifference_smul_eq_of_isAlgClosed`: the same over
  an algebraically closed field, where every place is rational, for the class constant on all
  places.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, proof of the Theorem, p. 4.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.5.17.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **An automorphism moving every rational place within its class is the identity** in
positive genus: if `σ ∈ Aut(F / k)` satisfies `[σP - P] = 0` at each place of a set `S` of at
least `2g + 3` rational places, then `σ = 1`. In genus zero every degree-zero divisor is
principal, so positive genus is needed. -/
theorem eq_one_of_forall_divisorClass_pointDifference_smul_eq_zero (hF : IsFunctionField k F)
    (hg : 0 < genus k F) {σ : F ≃ₐ[k] F} {S : Finset (Place k F)}
    (hS : ∀ P ∈ S, P.degree = 1 ∧
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P) P) = 0)
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    σ = 1 := by
  obtain ⟨P, hPS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  refine eq_one_of_two_mul_genus_add_three_le_card hF
    (P.isIntegrallyClosedIn_of_degree_eq_one (hS P hPS).1) (fun Q hQ ↦ ⟨(hS Q hQ).1, ?_⟩) hcard
  have h := (hS Q hQ).2
  rw [WeilDivisor.pointDifference, map_sub, sub_eq_zero] at h
  exact (Place.eq_of_linearlyEquivalent_ofPoint_of_genus_pos hF hg (hS Q hQ).1
    ((Place.orderSystem hF).divisorClass_eq_iff.mp h).symm).symm

/-- **An automorphism moving every rational place by the same divisor class is the identity**
in genus at least two (Rosenlicht, §2): if `σ ∈ Aut(F / k)`, `P₀` is any place and
`[σP - P] = [σP₀ - P₀]` at each place of a set `S` of at least `2g + 3` rational places, then
`σ = 1`. With `φ(P) = [P - P₀]`, the hypothesis reads `φ(σP) = φ(σP₀) + φ(P)` on `S`. The
proof rebases the class at a rational place of `S`.

In genus one the translations of an elliptic function field satisfy the hypothesis without
being the identity, so the bound on the genus is needed. -/
theorem eq_one_of_forall_divisorClass_pointDifference_smul_eq (hF : IsFunctionField k F)
    (hg : 2 ≤ genus k F) {σ : F ≃ₐ[k] F} {P₀ : Place k F} {S : Finset (Place k F)}
    (hS : ∀ P ∈ S, P.degree = 1 ∧
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P) P) =
        (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P₀) P₀))
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    σ = 1 := by
  classical
  set c := Place.orderSystem hF
  -- rebase the common class at a rational place `P₁ ∈ S`
  obtain ⟨P₁, hP₁S⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  replace hS : ∀ P ∈ S, P.degree = 1 ∧
      c.divisorClass (WeilDivisor.pointDifference (σ • P) P) =
        c.divisorClass (WeilDivisor.pointDifference (σ • P₁) P₁) :=
    fun P hP ↦ ⟨(hS P hP).1, (hS P hP).2.trans (hS P₁ hP₁S).2.symm⟩
  clear P₀
  have hex := P₁.isIntegrallyClosedIn_of_degree_eq_one (hS P₁ hP₁S).1
  set Q := σ • P₁ with hQdef
  have hQ : Q.degree = 1 := by rw [hQdef, Place.degree_smul, (hS P₁ hP₁S).1]
  -- if `σ` fixes `P₁`, every class `[σP - P]` vanishes
  by_cases hQP₁ : Q = P₁
  · refine eq_one_of_forall_divisorClass_pointDifference_smul_eq_zero hF (by omega)
      (fun P hP ↦ ⟨(hS P hP).1, ?_⟩) hcard
    rw [(hS P hP).2, hQP₁, WeilDivisor.pointDifference_self, map_zero]
  exfalso
  -- otherwise `Q + P ∼ σP + P₁` gives `ℓ(Q + P) > ℓ(Q)` for every `P ∈ S` other than `P₁`
  set T := S.erase P₁
  have hT : ∀ P ∈ T, Divisor.dim (WeilDivisor.ofPoint Q : Divisor k F) <
      Divisor.dim (WeilDivisor.ofPoint Q + WeilDivisor.ofPoint P) := by
    intro P hP
    obtain ⟨hPP₁, hPS⟩ := Finset.mem_erase.mp hP
    refine Divisor.dim_ofPoint_lt_dim_ofPoint_add_ofPoint hF (by omega) hQ hQP₁ hPP₁ (R := σ • P) ?_
    have h := (hS P hPS).2
    rw [WeilDivisor.pointDifference, WeilDivisor.pointDifference, map_sub, map_sub] at h
    rw [← c.divisorClass_eq_iff, map_add, map_add]
    exact (sub_eq_sub_iff_add_eq_add.mp h).symm
  -- adding the places of `T` one at a time gives `ℓ(D) ≥ deg D` for `D = Q + ∑_{T} P`
  have hchain := Divisor.dim_add_card_le_dim_add_ofFinset hF hT
  have hdimQ : Divisor.dim (WeilDivisor.ofPoint Q : Divisor k F) = 1 :=
    Divisor.dim_ofPoint_eq_one_of_genus_pos hF hex (by omega) hQ
  have hTcard : S.card - 1 ≤ T.card := Finset.card_sub_one_le_card_erase
  have hdeg : Divisor.degree (WeilDivisor.ofPoint Q + WeilDivisor.ofFinset T : Divisor k F) =
      T.card + 1 := by
    rw [Divisor.degree_add, Divisor.degree_ofPoint, hQ, WeilDivisor.ofFinset_eq_sum, map_sum,
      Finset.sum_congr rfl fun P hP ↦ by
        rw [Divisor.degree_ofPoint,
          (hS P (Finset.mem_of_mem_erase hP)).1]]
    simp [add_comm]
  -- while Riemann–Roch gives `ℓ(D) = deg D + 1 - g`
  have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := WeilDivisor.ofPoint Q + WeilDivisor.ofFinset T) (by rw [hdeg]; omega)
  rw [hdeg] at hRR
  omega

/-- **An automorphism moving every place by the same divisor class is the identity**, over an
algebraically closed field and in genus at least two: if `[σP - P] = [σP₀ - P₀]` for every
place `P`, then `σ = 1`. -/
theorem eq_one_of_forall_divisorClass_pointDifference_smul_eq_of_isAlgClosed [IsAlgClosed k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) {σ : F ≃ₐ[k] F} (P₀ : Place k F)
    (h : ∀ P : Place k F,
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P) P) =
        (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P₀) P₀)) :
    σ = 1 := by
  obtain ⟨S, -, hS⟩ :=
    (Place.infinite_setOf_degree_eq_one hF).exists_subset_card_eq (2 * genus k F + 3)
  exact eq_one_of_forall_divisorClass_pointDifference_smul_eq hF hg
    (fun P _ ↦ ⟨P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, h P⟩) hS.ge

end TauCeti
