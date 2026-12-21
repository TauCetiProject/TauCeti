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
class does not depend on `P`, provided the genus is at least two.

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

* `TauCeti.Divisor.dim_add_card_le_dim_add_ofFinset`: if adding each place of a finite set `T`
  to `D` raises `ℓ`, then adding all of `T` raises `ℓ` by at least `#T`.
* `TauCeti.eq_one_of_forall_divisorClass_pointDifference_smul_eq_zero`: in positive genus, an
  automorphism with `[σP - P] = 0` at `2g + 3` rational places is the identity.
* `TauCeti.eq_one_of_forall_divisorClass_pointDifference_smul_eq`: in genus at least two, an
  automorphism with `[σP - P] = [σP₀ - P₀]` at `2g + 3` rational places is the identity.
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

/-- If adding each place `P` of a finite set `T` to the divisor `D` raises `ℓ`, then adding all
of `T` raises `ℓ` by at least the number of places: `ℓ(D) + #T ≤ ℓ(D + ∑_{P ∈ T} P)`. -/
theorem Divisor.dim_add_card_le_dim_add_ofFinset (hF : IsFunctionField k F) {D : Divisor k F}
    {T : Finset (Place k F)}
    (hT : ∀ P ∈ T, Divisor.dim D < Divisor.dim (D + WeilDivisor.ofPoint P)) :
    Divisor.dim D + T.card ≤ Divisor.dim (D + WeilDivisor.ofFinset T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert P T hPT ih =>
    have ih := ih fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)
    -- a section `f ∈ L(D + P)` outside `L(D)`, with a pole of order `D(P) + 1` at `P`
    obtain ⟨f, hf, hfD⟩ := exists_mem_notMem_of_lt (Divisor.riemannRochSpace_lt_of_dim_lt
      (riemannRochSpace_mono (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg P)))
      (hT P (Finset.mem_insert_self P T)))
    have hord : P.ord f = -(D + WeilDivisor.ofPoint P).coeff P :=
      Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf (by rwa [add_sub_cancel_right])
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hfD (Submodule.zero_mem _)
    -- it lies in `L(D + P + ∑_{T} P')` but not in `L(D + ∑_{T} P')`
    have hlt : riemannRochSpace (D + WeilDivisor.ofFinset T) <
        riemannRochSpace (D + WeilDivisor.ofFinset (insert P T)) := by
      rw [WeilDivisor.ofFinset_insert hPT]
      refine lt_iff_le_and_exists_mem_notMem.mpr ⟨riemannRochSpace_mono ?_, f, ?_, fun hfT ↦ ?_⟩
      · rw [← add_assoc]
        exact add_le_add_left (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg P)) _
      · refine riemannRochSpace_mono ?_ hf
        rw [← add_assoc]
        exact le_add_of_nonneg_right (WeilDivisor.ofFinset_nonneg T)
      · have h := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfT P
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_ofFinset, hPT, ite_false,
          WeilDivisor.coeff_ofPoint_self] at h hord
        omega
    have := Divisor.dim_lt_dim_of_riemannRochSpace_lt hF hlt
    rw [Finset.card_insert_of_notMem hPT]
    omega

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

/-- If `Q + P` is linearly equivalent to `R + P₀` for rational `Q` and places `P`, `Q` other
than `P₀`, then in positive genus `ℓ(Q) < ℓ(Q + P)`: the two effective divisors differ at `P₀`, so
`ℓ(Q + P) ≠ 1 = ℓ(Q)`. -/
private theorem dim_ofPoint_lt_dim_ofPoint_add_ofPoint (hF : IsFunctionField k F)
    (hg : 0 < genus k F) {P P₀ Q R : Place k F} (hQ : Q.degree = 1) (hQP₀ : Q ≠ P₀)
    (hPP₀ : P ≠ P₀)
    (h : (Place.orderSystem hF).LinearlyEquivalent
      (WeilDivisor.ofPoint Q + WeilDivisor.ofPoint P) (WeilDivisor.ofPoint R +
        WeilDivisor.ofPoint P₀)) :
    Divisor.dim (WeilDivisor.ofPoint Q : Divisor k F) <
      Divisor.dim (WeilDivisor.ofPoint Q + WeilDivisor.ofPoint P) := by
  have hdimQ : Divisor.dim (WeilDivisor.ofPoint Q : Divisor k F) = 1 :=
    Divisor.dim_ofPoint_eq_one_of_genus_pos hF (Q.isIntegrallyClosedIn_of_degree_eq_one hQ) hg hQ
  have hle := Divisor.dim_mono hF
    (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg P) :
      (WeilDivisor.ofPoint Q : Divisor k F) ≤ WeilDivisor.ofPoint Q + WeilDivisor.ofPoint P)
  refine lt_of_le_of_ne hle fun hdim ↦ ?_
  have heq := Divisor.eq_of_linearlyEquivalent_of_dim_eq_one hF
    (add_nonneg (WeilDivisor.ofPoint_nonneg Q) (WeilDivisor.ofPoint_nonneg P))
    (add_nonneg (WeilDivisor.ofPoint_nonneg R) (WeilDivisor.ofPoint_nonneg P₀))
    (by rw [← hdim, hdimQ]) h
  have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff P₀) heq
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self,
    WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPP₀),
    WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQP₀)] at hcoeff
  have := WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg R) P₀
  rw [WeilDivisor.coeff_zero] at this
  omega

/-- **An automorphism moving every rational place by the same divisor class is the identity**
in genus at least two (Rosenlicht, §2): if `σ ∈ Aut(F / k)`, `P₀` is a rational place and
`[σP - P] = [σP₀ - P₀]` at each place of a set `S` of at least `2g + 3` rational places, then
`σ = 1`. With `φ(P) = [P - P₀]`, the hypothesis reads `φ(σP) = φ(σP₀) + φ(P)` on `S`.

In genus one the translations of an elliptic function field satisfy the hypothesis without
being the identity, so the bound on the genus is needed. -/
theorem eq_one_of_forall_divisorClass_pointDifference_smul_eq (hF : IsFunctionField k F)
    (hg : 2 ≤ genus k F) {σ : F ≃ₐ[k] F} {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {S : Finset (Place k F)}
    (hS : ∀ P ∈ S, P.degree = 1 ∧
      (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P) P) =
        (Place.orderSystem hF).divisorClass (WeilDivisor.pointDifference (σ • P₀) P₀))
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    σ = 1 := by
  classical
  have hex := P₀.isIntegrallyClosedIn_of_degree_eq_one hP₀
  set c := Place.orderSystem hF
  set Q := σ • P₀ with hQdef
  have hQ : Q.degree = 1 := by rw [hQdef, Place.degree_smul, hP₀]
  -- if `σ` fixes `P₀`, every class `[σP - P]` vanishes
  by_cases hQP₀ : Q = P₀
  · refine eq_one_of_forall_divisorClass_pointDifference_smul_eq_zero hF (by omega)
      (fun P hP ↦ ⟨(hS P hP).1, ?_⟩) hcard
    rw [(hS P hP).2, hQP₀, WeilDivisor.pointDifference_self, map_zero]
  exfalso
  -- otherwise `Q + P ∼ σP + P₀` gives `ℓ(Q + P) > ℓ(Q)` for every `P ∈ S` other than `P₀`
  set T := S.erase P₀
  have hT : ∀ P ∈ T, Divisor.dim (WeilDivisor.ofPoint Q : Divisor k F) <
      Divisor.dim (WeilDivisor.ofPoint Q + WeilDivisor.ofPoint P) := by
    intro P hP
    obtain ⟨hPP₀, hPS⟩ := Finset.mem_erase.mp hP
    refine dim_ofPoint_lt_dim_ofPoint_add_ofPoint hF (by omega) hQ hQP₀ hPP₀ (R := σ • P) ?_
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
    (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
    (fun P _ ↦ ⟨P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, h P⟩) hS.ge

end TauCeti
