/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Gotzmann
public import TauCeti.RingTheory.MvPolynomial.Ideal.Macaulay

/-!
# Hilbert functions of homogeneous ideals

These examples illustrate Macaulay's characterisation of the Hilbert functions of homogeneous
ideals and Gotzmann's representation of their values in large degrees. Write `a^⟨d⟩` for
`Nat.macaulayUpper d a`.

* `1, 3, 3, 2, 0, 0, …` is an O-sequence, because `3^⟨2⟩ = 4`, `2^⟨3⟩ = 2` and `0^⟨d⟩ = 0`. So it is
  the Hilbert function of a homogeneous ideal in three variables.
* `1, 3, 5, 8, …` is not an O-sequence, because `5 = C(3, 2) + C(2, 1)` gives
  `5^⟨2⟩ = C(4, 3) + C(3, 2) = 7`.
* In no variables the only Hilbert function of a proper homogeneous ideal is `1, 0, 0, …`.
* The ideal of a nonzero form of degree `e` in `a + 2` variables has the Gotzmann representation
  `a, …, a` with `e` entries. For `x²` in two variables this is `0, 0`, so the Hilbert function is
  eventually `2`; for a quadric in three variables it is `1, 1`, so it is eventually
  `(d + 1) + d = 2d + 1`.
* A Hilbert function that is eventually zero has the empty Gotzmann representation.

## References

* G. Favacchio, *A numerical property of Hilbert functions and lex segment ideals*,
  arXiv:1710.09358v3 (2018), Definition 1.1 (O-sequences).
* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*, Theorem 2.8 and
  Definition 3.10.
-/

public section

open Filter MvPolynomial Nat TauCeti

namespace TauCeti.Examples.HilbertFunction

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k]

/-- The sequence `1, 3, 3, 2, 0, 0, …` is an O-sequence. -/
theorem isOSequence_one_three_three_two : IsOSequence ([1, 3, 3, 2].getD · 0) where
  zero := rfl
  succ_le_macaulayUpper d _ := by
    match d with
    | 1 =>
      exact (show 3 ≤ choose 4 2 by decide).trans_eq (macaulayUpper_choose (m := 3) one_pos).symm
    | 2 =>
      exact (show 2 ≤ choose 4 3 by decide).trans_eq (macaulayUpper_choose (m := 3) two_pos).symm
    | d + 3 => simp

/-- Some proper homogeneous ideal in three variables has Hilbert function `1, 3, 3, 2, 0, 0, …`. -/
example : ∃ I : Ideal (MvPolynomial (Fin 3) k), I.IsHomogeneous (homogeneousSubmodule (Fin 3) k) ∧
    I ≠ ⊤ ∧ ∀ d, I.hilbertFunction d = [1, 3, 3, 2].getD d 0 :=
  Ideal.exists_isHomogeneous_hilbertFunction_eq_iff.2 ⟨isOSequence_one_three_three_two, le_rfl⟩

/-- `5^⟨2⟩ = 7`, because `5 = C(3, 2) + C(2, 1)`. -/
theorem macaulayUpper_two_five : macaulayUpper 2 5 = 7 :=
  (macaulayUpper_choose_add (d := 1) (m := 3) (a := 2) (by decide)).trans
    (congrArg (4 + ·) (macaulayUpper_choose (m := 2) one_pos))

/-- A sequence `h` with `h 2 = 5` and `h 3 = 8`, such as `1, 3, 5, 8, …`, is not an O-sequence. -/
example {h : ℕ → ℕ} (h2 : h 2 = 5) (h3 : h 3 = 8) : ¬ IsOSequence h := fun hh ↦ by
  simpa [h2, h3, macaulayUpper_two_five] using hh.succ_le_macaulayUpper 2 two_pos

/-- In no variables the only Hilbert function of a proper homogeneous ideal is `1, 0, 0, …`. -/
example {h : ℕ → ℕ} :
    (∃ I : Ideal (MvPolynomial (Fin 0) k), I.IsHomogeneous (homogeneousSubmodule (Fin 0) k) ∧
      I ≠ ⊤ ∧ ∀ d, I.hilbertFunction d = h d) ↔ h = Pi.single 0 1 := by
  rw [Ideal.exists_isHomogeneous_hilbertFunction_eq_iff, Fintype.card_fin]
  constructor
  · rintro ⟨hh, h1⟩
    funext d
    rcases d.eq_zero_or_pos with rfl | hd
    · simp [hh.zero]
    · simp [hh.eq_zero_of_le (Nat.le_zero.1 h1) hd, hd.ne']
  · rintro rfl
    exact ⟨⟨by simp, fun d _ ↦ by simp⟩, by simp⟩

/-- The Gotzmann sum of the list with `e` entries `a`, in degree `e + s`, is the difference between
the numbers of monomials of degrees `e + s` and `s` in `a + 2` variables. -/
theorem gotzmannSum_replicate_add (e a s : ℕ) :
    (List.replicate e a).gotzmannSum (e + s) + (a + 2).multichoose s =
      (a + 2).multichoose (e + s) := by
  induction e generalizing s with
  | zero => simp
  | succ e ih =>
    have h := ih s
    rw [show e + 1 + s = e + s + 1 by omega, List.replicate_succ, List.gotzmannSum_cons_succ,
      multichoose_succ_succ, add_assoc, h, multichoose_eq (a + 1),
      show a + 1 + (e + s + 1) - 1 = e + s + 1 + a by omega, ← choose_symm_add, add_comm]

/-- The Hilbert function of the ideal of a nonzero form of degree `e` in `a + 2` variables is
eventually the Gotzmann sum of the list with `e` entries `a`. -/
theorem eventually_hilbertFunction_span_singleton {a e : ℕ} {f : MvPolynomial (Fin (a + 2)) k}
    (hf : f.IsHomogeneous e) (hf0 : f ≠ 0) :
    ∀ᶠ d in atTop,
      (Ideal.span {f}).hilbertFunction d = (List.replicate e a).gotzmannSum d := by
  filter_upwards [eventually_ge_atTop e] with d hd
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hcolon : (⊥ : Ideal (MvPolynomial (Fin (a + 2)) k)).colon {f} = ⊥ := by
    ext g
    simp [Submodule.mem_colon_singleton, hf0]
  have h := (Ideal.IsHomogeneous.bot (homogeneousSubmodule (Fin (a + 2)) k)
    ).hilbertFunction_sup_span_singleton_add hf s
  rw [bot_sup_eq, hcolon, Ideal.hilbertFunction_bot, Ideal.hilbertFunction_bot, Fintype.card_fin,
    ← gotzmannSum_replicate_add] at h
  exact Nat.add_right_cancel h

/-- The Gotzmann representation of the ideal of a nonzero form of degree `e` in `a + 2` variables
is the list with `e` entries `a`. -/
theorem eventually_hilbertFunction_span_singleton_iff {a e : ℕ}
    {f : MvPolynomial (Fin (a + 2)) k} (hf : f.IsHomogeneous e) (hf0 : f ≠ 0) (l : List ℕ) :
    (l.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, (Ideal.span {f}).hilbertFunction d = l.gotzmannSum d) ↔
      l = List.replicate e a := by
  have hI : (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule (Fin (a + 2)) k) :=
    Ideal.homogeneous_span _ _ fun _ hg ↦ ⟨e, by simpa [Set.mem_singleton_iff.1 hg] using hf⟩
  have hrep := eventually_hilbertFunction_span_singleton hf hf0
  refine ⟨fun h ↦ hI.existsUnique_gotzmannRepresentation.unique h ⟨by simp, hrep⟩, ?_⟩
  rintro rfl
  exact ⟨by simp, hrep⟩

/-- The Gotzmann representation of the ideal of `x²` in two variables is `0, 0`. -/
example (l : List ℕ) :
    (l.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop,
      (Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) k)}).hilbertFunction d = l.gotzmannSum d) ↔
      l = [0, 0] :=
  eventually_hilbertFunction_span_singleton_iff (isHomogeneous_X_pow 0 2)
    (pow_ne_zero 2 (X_ne_zero 0)) l

/-- The Gotzmann representation of the ideal of a nonzero quadratic form in three variables is
`1, 1`. -/
example {q : MvPolynomial (Fin 3) k} (hq : q.IsHomogeneous 2) (hq0 : q ≠ 0) (l : List ℕ) :
    (l.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, (Ideal.span {q}).hilbertFunction d = l.gotzmannSum d) ↔
      l = [1, 1] :=
  eventually_hilbertFunction_span_singleton_iff hq hq0 l

/-- A Hilbert function that is eventually zero has the empty Gotzmann representation. -/
example {n : ℕ} {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (h0 : ∀ᶠ d in atTop, I.hilbertFunction d = 0) {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    (h : ∀ᶠ d in atTop, I.hilbertFunction d = l.gotzmannSum d) : l = [] :=
  hI.existsUnique_gotzmannRepresentation.unique ⟨hl, h⟩ ⟨.nil, by simpa using h0⟩

end TauCeti.Examples.HilbertFunction
