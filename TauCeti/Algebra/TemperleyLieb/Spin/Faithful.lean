/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.CupVector
public import TauCeti.Combinatorics.Enumerative.DyckWord.BoolWord
import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import TauCeti.Data.List.Lex
import TauCeti.LinearAlgebra.Basis.OfTriangular
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.FiniteType

/-!
# The spin model of the Temperley–Lieb algebras is faithful

For a unit `q` of a commutative ring `R`, the spin representation
`TauCeti.TemperleyLieb.spinRep q` represents the Temperley–Lieb algebra on `n` strands at the loop
value `δ = -(q + q⁻¹)` on the functions of `n` spins, that is, on the `n`-th tensor power of `R²`.
This file proves that it is injective for every commutative ring `R` and every unit `q`
(`TauCeti.TemperleyLieb.spinRep_injective`). No quantum integer has to be invertible, so roots of
unity and `q = ±1` in positive characteristic are included, where the algebra need not be
semisimple.

## The proof

The proof uses the action on functions of infinite sequences of spins of
`TauCeti.Algebra.TemperleyLieb.Spin.Stream`. An element of the algebra on `n` strands is applied to
the vector of `n` nested cups, and the result is evaluated at the words of the Dyck words of length
`2 * n` (`TauCeti.TemperleyLieb.dyckEval`). The orbit of the nested cups contains every vector
obtained by inserting `n` cups one at a time
(`TauCeti.TemperleyLieb.IsCupVector.mem_cupOrbit`). For each Dyck word `b` one of these vectors has
an invertible value at `b` and vanishes at all words of the same length that are greater than `b` in
the lexicographic order. So the evaluation is a surjection from the algebra onto a free module of
rank `catalan n`. The algebra is itself free of rank `catalan n`, so the evaluation is bijective,
and it factors through the spin representation.

## Main definitions

* `TauCeti.TemperleyLieb.dyckEval`: the evaluation at the Dyck words.

## Main results

* `TauCeti.TemperleyLieb.dyckEval_bijective`: the evaluation at the Dyck words is bijective.
* `TauCeti.TemperleyLieb.spinRep_injective`: the spin representation is injective.

## References

* F. M. Goodman and H. Wenzl, *The Temperley–Lieb algebra at roots of unity*, Pacific J. Math. 161
  (1993), 307–334.
* H. H. Andersen, C. Stroppel and D. Tubbenhauer, *Cellular structures using `U_q`-tilting modules*,
  Pacific J. Math. 292 (2018), 21–59.
-/

public section

open Module

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- Inserting `true, false` in the greater of two words, and two distinct letters at the same
position in the smaller one, keeps the lexicographic order. -/
private theorem append_le_append {x y : Bool} (hxy : x ≠ y) {a a' c c' : List Bool}
    (hl : a'.length = a.length) (h : a' ++ c' ≤ a ++ c) :
    a' ++ x :: y :: c' ≤ a ++ true :: false :: c := by
  rcases lt_trichotomy a' a with ha | rfl | ha
  · exact (List.Lex.append_of_length_eq ha hl _ _ : _ < _).le
  · have hc : c' ≤ c := by
      by_contra! hc
      exact h.not_gt (List.append_left_lt hc)
    rcases hc.eq_or_lt with rfl | hc
    · cases x <;> cases y <;> try contradiction
      · exact (List.append_left_lt (List.Lex.rel (by decide))).le
      · exact le_rfl
    · cases x <;> cases y <;> try contradiction
      · exact (List.append_left_lt (List.Lex.rel (by decide))).le
      · exact (List.append_left_lt (List.Lex.cons (List.Lex.cons hc))).le
  · exact absurd h (not_le.2 (List.Lex.append_of_length_eq ha hl.symm _ _))

/-- For each Dyck word there is a cup vector with that word as leading term. -/
private theorem exists_isCupVector (n : ℕ) (p : DyckWord) (hp : p.semilength = n) :
    ∃ v : SpinFun R, IsCupVector q n v ∧ IsUnit (v (p.boolWord ++ₛ .const false)) ∧
      ∀ d : List Bool, d.length = 2 * n → v (d ++ₛ .const false) ≠ 0 → d ≤ p.boolWord := by
  induction n generalizing p with
  | zero =>
    refine ⟨1, .one, isUnit_one, fun d hd _ ↦ ?_⟩
    rw [List.length_eq_zero_iff.1 hd,
      List.length_eq_zero_iff.1 (p.length_boolWord.trans (by rw [hp, mul_zero]))]
  | succ n ih =>
    obtain ⟨p', a, c, hpac, hp'⟩ := DyckWord.exists_boolWord_eq_append_true_false (p := p)
      (by rintro rfl; simp at hp)
    have hl := p.length_boolWord
    have hl' := p'.length_boolWord
    rw [hpac] at hl
    rw [hp'] at hl'
    simp only [List.length_append, List.length_cons] at hl hl'
    obtain ⟨v, hv, hu, hle⟩ := ih p' (by omega)
    rw [hp'] at hu hle
    refine ⟨cupAt q a.length v, hv.cup (by omega), ?_, fun d hd h ↦ ?_⟩
    · rw [hpac, Stream'.append_append_stream, Stream'.cons_append_stream,
        Stream'.cons_append_stream, cupAt_append, ← Stream'.append_append_stream]
      exact IsUnit.mul (by simp) hu
    · obtain ⟨a', x, y, c', ha, rfl⟩ : ∃ a' x y c', a'.length = a.length ∧
          d = a' ++ x :: y :: c' := by
        have h2 : 2 ≤ (d.drop a.length).length := by simp; omega
        match hd' : d.drop a.length, h2 with
        | x :: y :: c', _ =>
          exact ⟨d.take a.length, x, y, c', by simp; omega, by rw [← hd', List.take_append_drop]⟩
      rw [Stream'.append_append_stream, Stream'.cons_append_stream, Stream'.cons_append_stream,
        ← ha, cupAt_append, ← Stream'.append_append_stream] at h
      rw [hpac]
      refine append_le_append (fun hxy ↦ h ?_) ha
        (hle _ (by simp at hd ⊢; omega) (right_ne_zero_of_mul h))
      rw [hxy, spinCup_self, zero_mul]

section Eval

variable {δ : R} (hδ : δ = -((q : R) + ((q⁻¹ : Rˣ) : R))) {n : ℕ}

/-- An element of the Temperley–Lieb algebra on `n` strands, applied to `n` nested cups and
evaluated at the Dyck words with `n` up steps. -/
def dyckEval (n : ℕ) : TemperleyLieb R δ n →ₗ[R] {p : DyckWord // p.semilength = n} → R :=
  LinearMap.pi fun p ↦ (LinearMap.proj (p.val.boolWord ++ₛ .const false)).comp
    ((LinearMap.applyₗ (nestedCup q n)).comp (streamRep q hδ n).toLinearMap)

@[simp]
theorem dyckEval_apply (x : TemperleyLieb R δ n) (p : {p : DyckWord // p.semilength = n}) :
    dyckEval q hδ n x p =
      streamRep q hδ n x (nestedCup q n) (p.val.boolWord ++ₛ .const false) := (rfl)

/-- The evaluation at the Dyck words is surjective. -/
private theorem dyckEval_surjective : Function.Surjective (dyckEval (n := n) q hδ) := by
  classical
  rw [← LinearMap.range_eq_top]
  let W := {l : List Bool // l.length = 2 * n}
  have : Finite W := (List.finite_length_eq Bool (2 * n)).to_subtype
  let w (p : {p : DyckWord // p.semilength = n}) : W :=
    ⟨p.val.boolWord, by rw [p.val.length_boolWord, p.property]⟩
  have hw : Function.Injective w := fun p p' h ↦
    Subtype.ext (DyckWord.boolWord_injective (congrArg Subtype.val h))
  choose v hv hu hle using fun p : {p : DyckWord // p.semilength = n} ↦
    exists_isCupVector (R := R) q n p.val p.property
  choose x hx using fun p ↦ (hv p).mem_cupOrbit q hδ
  have hval (p p') : dyckEval q hδ n (x p) p' = v p (p'.val.boolWord ++ₛ .const false) :=
    congrFun (hx p) _
  let b := Pi.basisFun R {p : DyckWord // p.semilength = n}
  refine b.eq_top_of_mem_of_sub_smul_mem_span_image_apply_lt w
    (v := fun p ↦ dyckEval q hδ n (x p)) (u := fun p ↦ dyckEval q hδ n (x p) p)
    (fun p ↦ by rw [hval]; exact hu p) (fun p ↦ ?_) (fun p ↦ ⟨x p, rfl⟩)
  rw [Basis.mem_span_image]
  intro p' hp'
  have hne : (dyckEval q hδ n (x p) - dyckEval q hδ n (x p) p • b p) p' ≠ 0 := by
    simpa [b] using Finsupp.mem_support_iff.1 hp'
  have hpp : p' ≠ p := by
    rintro rfl
    simp [b] at hne
  have h : v p (p'.val.boolWord ++ₛ .const false) ≠ 0 := by
    rw [← hval]
    simpa [b, hpp] using hne
  exact lt_of_le_of_ne (hle p _ (w p').property h) fun h ↦ hpp (hw (Subtype.ext h))

/-- **Evaluation at the Dyck words is bijective.** An element of the Temperley–Lieb algebra on `n`
strands is determined by the values at the Dyck words of its action on `n` nested cups, and these
values are arbitrary. -/
theorem dyckEval_bijective : Function.Bijective (dyckEval (n := n) q hδ) := by
  refine ⟨?_, dyckEval_surjective q hδ⟩
  let E : JonesWord n ≃ {p : DyckWord // p.semilength = n} := Fintype.equivOfCardEq <| by
    rw [card_jonesWord, DyckWord.card_dyckWord_semilength_eq_catalan]
  let B := (basisJonesWord (linearIndependent_jonesWord_eval R δ n)).reindex E
  have h := OrzechProperty.injective_of_surjective_endomorphism
    ((dyckEval q hδ n).comp B.equivFun.symm.toLinearMap)
    ((dyckEval_surjective q hδ).comp B.equivFun.symm.surjective)
  intro x y hxy
  refine B.equivFun.injective (h ?_)
  simpa using hxy

/-- **The spin model is faithful.** Over every commutative ring and for every unit `q`, the spin
representation of the Temperley–Lieb algebra on `n` strands at the loop value `-(q + q⁻¹)` is
injective. -/
theorem spinRep_injective : Function.Injective (spinRep (n := n) q hδ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ (dyckEval_bijective q hδ).injective ?_
  ext p
  rw [dyckEval_apply, streamRep_eq_zero q hδ hx, map_zero]
  rfl

end Eval

end TauCeti.TemperleyLieb
