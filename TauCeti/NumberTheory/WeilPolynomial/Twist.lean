/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.Power
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.NumberTheory.MahlerMeasure

/-!
# Polynomial twists and the twist degree

Two monic polynomials `P` and `Q` are *twists* of each other at a positive exponent `r`, written
`TauCeti.IsTwistOver r P Q`, if their `r`-th Weil powers agree. At each exponent this is an
equivalence relation on the monic polynomials. The *twist degree* `TauCeti.twistDegree P Q` is the
least exponent at which `P` and `Q` are twists, and `0` if there is none.

For example, `X² - 3X + 3` and `X² + 3X + 3` have the same second Weil power `X² - 3X + 9` and the
same third Weil power `X² + 27`. So their twist degree is `2`, and it does not divide every
exponent at which they are twists.

If `P` and `Q` are the characteristic polynomials of the Frobenius of two abelian varieties over a
finite field, then `P` and `Q` are twists at exponent `r` when the two polynomials of the
Frobenius over the extension of degree `r` agree. A polynomial twist of `P` need not come from an
abelian variety.

## Main definitions

* `TauCeti.IsTwistOver r P Q`: `P` and `Q` are twists at the exponent `r`.
* `TauCeti.twistDegree P Q`: the least exponent at which `P` and `Q` are twists.

## Main results

* `TauCeti.IsTwistOver.refl`, `TauCeti.IsTwistOver.symm`, `TauCeti.IsTwistOver.trans`: the
  equivalence relation at a fixed exponent.
* `TauCeti.IsTwistOver.of_dvd`: twists at exponent `r` are twists at every positive multiple.
* `TauCeti.weilPower_eq_weilPower_iff`: over an algebraically closed field, the `r`-th Weil powers
  of `P` and `Q` agree exactly when the `r`-th powers of their roots agree with multiplicity.
* `TauCeti.IsTwistOver.rootMultiplicity_zero_eq`: over a reduced ring, twists have the same
  multiplicity of the root `0`.
* `TauCeti.IsWeilPolynomial.of_isTwistOver`: a twist of a Weil `q`-polynomial is a Weil
  `q`-polynomial.
* `TauCeti.finite_setOf_exists_isTwistOver`: an integer polynomial has only finitely many twists
  with integer coefficients, over all exponents together.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R] {P Q : R[X]} {r s : ℕ}

/-- `P` and `Q` are twists of each other at the exponent `r`: the exponent is positive, both
polynomials are monic, and their `r`-th Weil powers agree. -/
def IsTwistOver (r : ℕ) (P Q : R[X]) : Prop :=
  0 < r ∧ ∃ (hP : P.Monic) (hQ : Q.Monic), weilPower hP r = weilPower hQ r

/-- The defining formula of `IsTwistOver`. -/
theorem isTwistOver_def :
    IsTwistOver r P Q ↔
      0 < r ∧ ∃ (hP : P.Monic) (hQ : Q.Monic), weilPower hP r = weilPower hQ r := by
  rw [IsTwistOver]

/-- Two monic polynomials are twists at a positive exponent exactly when their Weil powers at this
exponent agree. -/
theorem isTwistOver_iff (hP : P.Monic) (hQ : Q.Monic) :
    IsTwistOver r P Q ↔ 0 < r ∧ weilPower hP r = weilPower hQ r := by
  rw [isTwistOver_def]
  exact and_congr_right fun _ ↦ ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hP, hQ, h⟩⟩

namespace IsTwistOver

/-- An exponent at which two polynomials are twists is positive. -/
theorem pos (h : IsTwistOver r P Q) : 0 < r :=
  (isTwistOver_def.1 h).1

/-- The first of two twists is monic. -/
theorem monic_left (h : IsTwistOver r P Q) : P.Monic :=
  (isTwistOver_def.1 h).2.fst

/-- The second of two twists is monic. -/
theorem monic_right (h : IsTwistOver r P Q) : Q.Monic :=
  (isTwistOver_def.1 h).2.snd.fst

/-- The Weil powers of twists at exponent `r` agree. -/
theorem weilPower_eq (h : IsTwistOver r P Q) (hP : P.Monic) (hQ : Q.Monic) :
    weilPower hP r = weilPower hQ r :=
  ((isTwistOver_iff hP hQ).1 h).2

/-- A monic polynomial is a twist of itself at every positive exponent. -/
protected theorem refl (hP : P.Monic) (hr : 0 < r) : IsTwistOver r P P :=
  (isTwistOver_iff hP hP).2 ⟨hr, rfl⟩

/-- Being twists at exponent `r` is symmetric. -/
@[symm]
protected theorem symm (h : IsTwistOver r P Q) : IsTwistOver r Q P :=
  (isTwistOver_iff h.monic_right h.monic_left).2 ⟨h.pos, (h.weilPower_eq _ _).symm⟩

/-- Being twists at exponent `r` is transitive. -/
@[trans]
protected theorem trans {S : R[X]} (h : IsTwistOver r P Q) (h' : IsTwistOver r Q S) :
    IsTwistOver r P S :=
  (isTwistOver_iff h.monic_left h'.monic_right).2
    ⟨h.pos, (h.weilPower_eq _ h.monic_right).trans (h'.weilPower_eq _ _)⟩

/-- Twists at exponent `r` are twists at every positive multiple of `r`. -/
theorem of_dvd (h : IsTwistOver r P Q) (hrs : r ∣ s) (hs : 0 < s) : IsTwistOver s P Q := by
  obtain ⟨t, rfl⟩ := hrs
  refine (isTwistOver_iff h.monic_left h.monic_right).2 ⟨hs, ?_⟩
  rw [← weilPower_weilPower h.monic_left, ← weilPower_weilPower h.monic_right]
  simp only [h.weilPower_eq h.monic_left h.monic_right]

/-- The images of twists under a ring homomorphism are twists at the same exponent. -/
theorem map {S : Type*} [CommRing S] (h : IsTwistOver r P Q) (f : R →+* S) :
    IsTwistOver r (P.map f) (Q.map f) := by
  refine (isTwistOver_iff (h.monic_left.map f) (h.monic_right.map f)).2 ⟨h.pos, ?_⟩
  rw [← map_weilPower f h.monic_left, ← map_weilPower f h.monic_right,
    h.weilPower_eq h.monic_left h.monic_right]

/-- Twists have the same degree. -/
theorem natDegree_eq (h : IsTwistOver r P Q) : P.natDegree = Q.natDegree := by
  simpa using congrArg natDegree (h.weilPower_eq h.monic_left h.monic_right)

end IsTwistOver

/-- `P` and `Q` are twists at exponent `r` exactly when `Q` and `P` are. -/
theorem isTwistOver_comm : IsTwistOver r P Q ↔ IsTwistOver r Q P :=
  ⟨.symm, .symm⟩

/-- No polynomials are twists at the exponent `0`. -/
@[simp]
theorem not_isTwistOver_zero : ¬ IsTwistOver 0 P Q :=
  fun h ↦ lt_irrefl 0 h.pos

/-- Twists at the exponent `1` are equal. -/
@[simp]
theorem isTwistOver_one_iff : IsTwistOver 1 P Q ↔ P.Monic ∧ P = Q := by
  refine ⟨fun h ↦ ⟨h.monic_left, ?_⟩, ?_⟩
  · simpa using h.weilPower_eq h.monic_left h.monic_right
  · rintro ⟨hP, rfl⟩
    exact .refl hP one_pos

/-- The twist degree of two polynomials: the least exponent at which they are twists, and `0` if
there is no such exponent. -/
noncomputable def twistDegree (P Q : R[X]) : ℕ :=
  sInf {r | IsTwistOver r P Q}

/-- The defining formula of `twistDegree`. -/
theorem twistDegree_def (P Q : R[X]) : twistDegree P Q = sInf {r | IsTwistOver r P Q} := by
  rw [twistDegree]

/-- The twist degree is symmetric. -/
theorem twistDegree_comm (P Q : R[X]) : twistDegree P Q = twistDegree Q P := by
  simp only [twistDegree_def, isTwistOver_comm (P := P) (Q := Q)]

/-- The twist degree is at most every exponent at which the polynomials are twists. -/
theorem twistDegree_le (h : IsTwistOver r P Q) : twistDegree P Q ≤ r := by
  rw [twistDegree_def]
  exact Nat.sInf_le h

/-- If the twist degree is positive, the polynomials are twists at the twist degree. -/
theorem isTwistOver_twistDegree (h : 0 < twistDegree P Q) :
    IsTwistOver (twistDegree P Q) P Q := by
  rw [twistDegree_def] at h ⊢
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf h)

/-- The twist degree is positive exactly when the polynomials are twists at some exponent. -/
theorem twistDegree_pos_iff : 0 < twistDegree P Q ↔ ∃ r, IsTwistOver r P Q := by
  refine ⟨fun h ↦ ⟨_, isTwistOver_twistDegree h⟩, fun h ↦ ?_⟩
  have hmem : IsTwistOver (sInf {r | IsTwistOver r P Q}) P Q :=
    Nat.sInf_mem (s := {r | IsTwistOver r P Q}) h
  rw [twistDegree_def]
  exact hmem.pos

/-- The twist degree of a monic polynomial with itself is `1`. -/
@[simp]
theorem twistDegree_self (hP : P.Monic) : twistDegree P P = 1 :=
  le_antisymm (twistDegree_le (.refl hP one_pos))
    (twistDegree_pos_iff.mpr ⟨1, .refl hP one_pos⟩)

/-- The twist degree of a monic polynomial `P` with `Q` is `1` exactly when `P = Q`. -/
@[simp]
theorem twistDegree_eq_one_iff (hP : P.Monic) : twistDegree P Q = 1 ↔ P = Q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ht := isTwistOver_twistDegree (h ▸ one_pos : 0 < twistDegree P Q)
    rw [h] at ht
    exact (isTwistOver_one_iff.1 ht).2
  · rintro rfl
    exact twistDegree_self hP

section Roots

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Let `P` and `Q` split over a field `K` containing `R`. Their `r`-th Weil powers agree exactly
when the `r`-th powers of their roots in `K` agree, with multiplicity. -/
theorem weilPower_eq_weilPower_iff_of_splits (hP : P.Monic) (hQ : Q.Monic)
    (hsP : (P.map (algebraMap R K)).Splits) (hsQ : (Q.map (algebraMap R K)).Splits) (r : ℕ) :
    weilPower hP r = weilPower hQ r ↔
      (P.aroots K).map (· ^ r) = (Q.aroots K).map (· ^ r) := by
  refine ⟨fun h ↦ ?_, fun h ↦ map_injective _ (FaithfulSMul.algebraMap_injective R K) ?_⟩
  · rw [← aroots_weilPower_of_splits hP hsP, ← aroots_weilPower_of_splits hQ hsQ, h]
  · have hprod := congrArg (fun m : Multiset K ↦ (m.map fun a ↦ X - C a).prod) h
    simpa only [map_weilPower_of_splits hP hsP, map_weilPower_of_splits hQ hsQ,
      Multiset.map_map, Function.comp_def] using hprod

/-- Over an algebraically closed field `K` containing `R`, the `r`-th Weil powers of `P` and `Q`
agree exactly when the `r`-th powers of their roots agree, with multiplicity. -/
theorem weilPower_eq_weilPower_iff [IsAlgClosed K] (hP : P.Monic) (hQ : Q.Monic) (r : ℕ) :
    weilPower hP r = weilPower hQ r ↔
      (P.aroots K).map (· ^ r) = (Q.aroots K).map (· ^ r) :=
  weilPower_eq_weilPower_iff_of_splits hP hQ (IsAlgClosed.splits _) (IsAlgClosed.splits _) r

end Roots

/-- The case of an integral domain of `IsTwistOver.rootMultiplicity_zero_eq`. -/
private theorem rootMultiplicity_zero_eq_of_isDomain [IsDomain R] (h : IsTwistOver r P Q) :
    P.rootMultiplicity 0 = Q.rootMultiplicity 0 := by
  classical
  let K := AlgebraicClosure (FractionRing R)
  have hinj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective R _)
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  have key (S : R[X]) : S.rootMultiplicity 0 = ((S.aroots K).map (· ^ r)).count 0 := by
    rw [eq_rootMultiplicity_map hinj, map_zero, ← count_roots, ← aroots_def,
      Multiset.count_map, Multiset.count_eq_card_filter_eq]
    simp only [eq_comm (a := (0 : K)), pow_eq_zero_iff h.pos.ne']
  rw [key, key, (weilPower_eq_weilPower_iff h.monic_left h.monic_right r).mp (h.weilPower_eq _ _)]

/-- Over a reduced ring, twists have the same multiplicity of the root `0`. -/
theorem IsTwistOver.rootMultiplicity_zero_eq [IsReduced R] (h : IsTwistOver r P Q) :
    P.rootMultiplicity 0 = Q.rootMultiplicity 0 := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim P Q]
  have key {A B : R[X]} (h : IsTwistOver r A B) :
      A.rootMultiplicity 0 ≤ B.rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff h.monic_right.ne_zero, map_zero, sub_zero, X_pow_dvd_iff]
    intro d hd
    refine (nilpotent_iff_mem_prime.mpr fun J hJ ↦ ?_).eq_zero
    let f := Ideal.Quotient.mk J
    have hf := h.map f
    have hdvd : (X - C 0) ^ A.rootMultiplicity 0 ∣ A := pow_rootMultiplicity_dvd A 0
    have hle : A.rootMultiplicity 0 ≤ (B.map f).rootMultiplicity 0 := by
      rw [← rootMultiplicity_zero_eq_of_isDomain hf, le_rootMultiplicity_iff hf.monic_left.ne_zero]
      simpa using Polynomial.map_dvd f hdvd
    rw [le_rootMultiplicity_iff hf.monic_right.ne_zero, map_zero, sub_zero, X_pow_dvd_iff] at hle
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [f] using hle d hd)
  exact le_antisymm (key h) (key h.symm)

/-- A twist of a Weil `q`-polynomial is a Weil `q`-polynomial. -/
theorem IsWeilPolynomial.of_isTwistOver {q : ℕ} {P Q : ℤ[X]} (hP : IsWeilPolynomial q P)
    (h : IsTwistOver r P Q) : IsWeilPolynomial q Q :=
  (isWeilPolynomial_weilPower_iff h.monic_right h.pos).mp
    (h.weilPower_eq hP.monic h.monic_right ▸ hP.weilPower r)

/-- An integer polynomial `P` has only finitely many twists with integer coefficients, over all
exponents together. -/
theorem finite_setOf_exists_isTwistOver (P : ℤ[X]) :
    {Q : ℤ[X] | ∃ r, IsTwistOver r P Q}.Finite := by
  -- A root of a twist has the same modulus as some root of `P`, so the roots are bounded.
  refine (Polynomial.finite_monic_norm_aroots_le P.natDegree
    ((P.aroots ℂ).map (‖·‖)).sum).subset ?_
  rintro Q ⟨r, h⟩
  refine ⟨h.monic_right, h.natDegree_eq.ge, fun z hz ↦ ?_⟩
  have hz' : z ^ r ∈ (P.aroots ℂ).map (· ^ r) := by
    rw [(weilPower_eq_weilPower_iff h.monic_left h.monic_right r).mp (h.weilPower_eq _ _)]
    exact Multiset.mem_map_of_mem _ hz
  obtain ⟨α, hα, hαz⟩ := Multiset.mem_map.mp hz'
  have hnorm : ‖z‖ = ‖α‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) h.pos.ne').mp
    (by rw [← norm_pow, ← norm_pow, hαz])
  rw [hnorm]
  exact Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ hα)

end TauCeti
