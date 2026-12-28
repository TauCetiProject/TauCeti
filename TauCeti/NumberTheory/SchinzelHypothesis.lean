/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.Polynomial.Eval.ModEq
import TauCeti.Algebra.Polynomial.Map.ZMod
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Bouniakowsky's conjecture and Schinzel's Hypothesis (H)

An integer polynomial `f` is a *Bouniakowsky polynomial* if its leading coefficient is positive
and it has no fixed prime divisor: for every prime `p` there is an integer `n` with `p ∤ f(n)`.
A family `F` of integer polynomials is a *Schinzel tuple* if every leading coefficient is positive
and for every prime `p` there is one integer `n` with `p ∤ F i (n)` for all `i`. The argument `n`
is common to the whole family: `X` and `X + 1` are Bouniakowsky polynomials, but one of `n` and
`n + 1` is always even, so they do not form a Schinzel tuple.

*Bouniakowsky's conjecture* asserts that an irreducible Bouniakowsky polynomial takes positive
prime values at infinitely many natural numbers. *Schinzel's Hypothesis (H)* asserts the same,
simultaneously, for every finite Schinzel tuple of irreducible polynomials. Both are defined here
as propositions. They are not proved and are not introduced as axioms; a result that depends on
one of them takes it as an explicit hypothesis.

## Main definitions

* `Polynomial.IsBouniakowskyPolynomial f`: positive leading coefficient and no fixed prime divisor.
* `Polynomial.BouniakowskyAdmissible f`: `f` is an irreducible Bouniakowsky polynomial.
* `TauCeti.IsSchinzelTuple F`: positive leading coefficients and, for each prime `p`, a common
  argument at which `p` divides no value.
* `TauCeti.SchinzelAdmissible F`: `F` is a Schinzel tuple of irreducible polynomials.
* `TauCeti.primeArguments F`: the set of natural numbers at which every `F i` takes a positive
  prime value.
* `TauCeti.BouniakowskyConjecture`, `TauCeti.SchinzelHypothesisH`: the two conjectures.

## Main results

* `Polynomial.isBouniakowskyPolynomial_iff_exists_eval_map_ne_zero`,
  `TauCeti.isSchinzelTuple_iff_exists_eval_map_ne_zero`: the local conditions in terms of the
  reductions modulo `p`.
* `Polynomial.isBouniakowskyPolynomial_iff_exists_nat_lt`,
  `TauCeti.isSchinzelTuple_iff_exists_nat_lt`: at each prime `p` the candidate arguments can be
  taken among `0, …, p - 1`; for a single polynomial or a finite family this makes the local
  condition at `p` a finite check.
* `TauCeti.isSchinzelTuple_iff_prod`: for a finite family, the shared local condition is the local
  condition for the product.
* `Polynomial.isPrimitive_of_forall_exists_not_dvd_eval`: an integer polynomial with no fixed
  prime divisor is primitive; in particular a Bouniakowsky polynomial is
  (`Polynomial.IsBouniakowskyPolynomial.isPrimitive`).
* `Polynomial.IsBouniakowskyPolynomial.natDegree_pos`,
  `Polynomial.BouniakowskyAdmissible.natDegree_pos`: a Bouniakowsky polynomial that is not a unit,
  in particular an admissible one, is not constant.
* `TauCeti.schinzelAdmissible_iff_of_unique`: a one-entry family is Schinzel-admissible exactly
  when its entry is Bouniakowsky-admissible.
* `TauCeti.SchinzelHypothesisH.infinite_primeArguments`: Hypothesis (H), stated for tuples indexed
  by `Fin k`, applies to families indexed by any finite type.
* `TauCeti.SchinzelHypothesisH.bouniakowskyConjecture`: Hypothesis (H) implies Bouniakowsky's
  conjecture.

## References

* A. N. Skorobogatov and E. Sofos, *Schinzel Hypothesis on average and rational points*,
  Invent. Math. 231 (2023), 673–739, §1, pp. 674–675.
* The formalization, including the supporting lemmas on values modulo `n` in
  `TauCeti.Algebra.Polynomial.Eval.ModEq` and `TauCeti.Algebra.Polynomial.Map.ZMod`, is adapted
  from the one by CraziedAres in
  https://github.com/TauCetiProject/TauCeti/pull/48083.
-/

public section

namespace Polynomial

variable {f : ℤ[X]}

/-! ### Bouniakowsky polynomials -/

/-- An integer polynomial is a Bouniakowsky polynomial if its leading coefficient is positive and
for every prime `p` some integer value `f(n)` is not divisible by `p`. Irreducibility is not
required; see `Polynomial.BouniakowskyAdmissible`. -/
@[mk_iff]
structure IsBouniakowskyPolynomial (f : ℤ[X]) : Prop where
  /-- The leading coefficient is positive. -/
  leadingCoeff_pos : 0 < f.leadingCoeff
  /-- No prime divides every integer value. -/
  exists_not_dvd_eval (p : ℕ) (hp : p.Prime) : ∃ n : ℤ, ¬(p : ℤ) ∣ f.eval n

/-- An integer polynomial is Bouniakowsky-admissible if it is an irreducible Bouniakowsky
polynomial. -/
@[mk_iff]
structure BouniakowskyAdmissible (f : ℤ[X]) : Prop extends IsBouniakowskyPolynomial f where
  /-- The polynomial is irreducible. -/
  irreducible : Irreducible f

/-- A polynomial is a Bouniakowsky polynomial exactly when its leading coefficient is positive
and, for every prime `p`, its reduction modulo `p` does not vanish identically on `ZMod p`. -/
theorem isBouniakowskyPolynomial_iff_exists_eval_map_ne_zero :
    IsBouniakowskyPolynomial f ↔ 0 < f.leadingCoeff ∧ ∀ p : ℕ, p.Prime →
      ∃ a : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval a ≠ 0 := by
  rw [isBouniakowskyPolynomial_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p _ ↦ ?_
  simpa only [forall_const] using
    (exists_forall_eval_map_intCastRingHom_zmod_ne_zero_iff fun _ : Unit ↦ f).symm

/-- The local condition of a Bouniakowsky polynomial is a finite check at each prime: an argument
avoiding divisibility by `p` can be taken among the natural numbers below `p`. -/
theorem isBouniakowskyPolynomial_iff_exists_nat_lt :
    IsBouniakowskyPolynomial f ↔ 0 < f.leadingCoeff ∧ ∀ p : ℕ, p.Prime →
      ∃ n < p, ¬(p : ℤ) ∣ f.eval (n : ℤ) := by
  rw [isBouniakowskyPolynomial_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  simpa only [forall_const] using
    (exists_nat_lt_forall_not_dvd_eval_iff (fun _ : Unit ↦ f) hp.ne_zero).symm

/-- An integer polynomial with no fixed prime divisor is primitive: a constant `r` dividing it
divides every value, so a prime factor of a nonunit `r` would be a fixed prime divisor. -/
theorem isPrimitive_of_forall_exists_not_dvd_eval
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬(p : ℤ) ∣ f.eval n) : f.IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.2 fun r hr ↦ ?_
  by_contra hu
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd fun h ↦ hu (Int.isUnit_iff_natAbs_eq.2 h)
  obtain ⟨n, hn⟩ := h p hp
  exact hn ((Int.natCast_dvd.2 hpr).trans (by simpa only [eval_C] using eval_dvd (x := n) hr))

/-- A Bouniakowsky polynomial is primitive. -/
theorem IsBouniakowskyPolynomial.isPrimitive (hf : IsBouniakowskyPolynomial f) : f.IsPrimitive :=
  isPrimitive_of_forall_exists_not_dvd_eval hf.exists_not_dvd_eval

/-- A Bouniakowsky polynomial that is not a unit is not constant. Irreducibility is not needed. -/
theorem IsBouniakowskyPolynomial.natDegree_pos (hf : IsBouniakowskyPolynomial f)
    (hu : ¬IsUnit f) : 0 < f.natDegree :=
  hf.isPrimitive.natDegree_pos_of_not_isUnit hu

/-- A Bouniakowsky-admissible polynomial is not constant, since an irreducible polynomial is not a
unit. -/
theorem BouniakowskyAdmissible.natDegree_pos (hf : BouniakowskyAdmissible f) :
    0 < f.natDegree :=
  hf.toIsBouniakowskyPolynomial.natDegree_pos hf.irreducible.not_isUnit

end Polynomial

open Polynomial

namespace TauCeti

variable {ι κ : Type*} {F : ι → ℤ[X]}

/-! ### Schinzel tuples -/

/-- A family of integer polynomials is a Schinzel tuple if every leading coefficient is positive
and for every prime `p` there is one integer `n` such that no value `F i (n)` is divisible by `p`.
Irreducibility is not required; see `TauCeti.SchinzelAdmissible`. -/
@[mk_iff]
structure IsSchinzelTuple (F : ι → ℤ[X]) : Prop where
  /-- Every leading coefficient is positive. -/
  leadingCoeff_pos (i : ι) : 0 < (F i).leadingCoeff
  /-- For each prime there is a common argument at which it divides no value. -/
  exists_forall_not_dvd_eval (p : ℕ) (hp : p.Prime) : ∃ n : ℤ, ∀ i, ¬(p : ℤ) ∣ (F i).eval n

/-- A family of integer polynomials is Schinzel-admissible if it is a Schinzel tuple of
irreducible polynomials. -/
@[mk_iff]
structure SchinzelAdmissible (F : ι → ℤ[X]) : Prop extends IsSchinzelTuple F where
  /-- Every polynomial of the family is irreducible. -/
  irreducible (i : ι) : Irreducible (F i)

/-- A family is a Schinzel tuple exactly when every leading coefficient is positive and, for every
prime `p`, some residue class modulo `p` is a root of none of the reductions modulo `p`. -/
theorem isSchinzelTuple_iff_exists_eval_map_ne_zero :
    IsSchinzelTuple F ↔ (∀ i, 0 < (F i).leadingCoeff) ∧ ∀ p : ℕ, p.Prime →
      ∃ a : ZMod p, ∀ i, ((F i).map (Int.castRingHom (ZMod p))).eval a ≠ 0 := by
  simp only [isSchinzelTuple_iff, exists_forall_eval_map_intCastRingHom_zmod_ne_zero_iff]

/-- At each prime `p`, a common argument at which `p` divides no value of a Schinzel tuple can be
taken among the natural numbers below `p`. For a finite family this makes the local condition at
`p` a finite check. -/
theorem isSchinzelTuple_iff_exists_nat_lt :
    IsSchinzelTuple F ↔ (∀ i, 0 < (F i).leadingCoeff) ∧ ∀ p : ℕ, p.Prime →
      ∃ n < p, ∀ i, ¬(p : ℤ) ∣ (F i).eval (n : ℤ) := by
  rw [isSchinzelTuple_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ hp ↦
    (exists_nat_lt_forall_not_dvd_eval_iff F hp.ne_zero).symm

/-- **The shared local condition is the local condition for the product.** A finite family is a
Schinzel tuple exactly when every leading coefficient is positive and, for every prime `p`, some
value of the product of the family is not divisible by `p`. -/
theorem isSchinzelTuple_iff_prod [Fintype ι] :
    IsSchinzelTuple F ↔ (∀ i, 0 < (F i).leadingCoeff) ∧
      ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬(p : ℤ) ∣ (∏ i, F i).eval n := by
  rw [isSchinzelTuple_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ exists_congr fun n ↦ ?_
  simp [eval_prod, (Nat.prime_iff_prime_int.1 hp).dvd_finsetProd_iff]

/-- A member of a Schinzel tuple is a Bouniakowsky polynomial. -/
theorem IsSchinzelTuple.isBouniakowskyPolynomial (hF : IsSchinzelTuple F) (i : ι) :
    IsBouniakowskyPolynomial (F i) :=
  ⟨hF.leadingCoeff_pos i, fun p hp ↦ (hF.exists_forall_not_dvd_eval p hp).imp fun _ hn ↦ hn i⟩

/-- A member of a Schinzel-admissible family is Bouniakowsky-admissible. -/
theorem SchinzelAdmissible.bouniakowskyAdmissible (hF : SchinzelAdmissible F) (i : ι) :
    BouniakowskyAdmissible (F i) :=
  ⟨hF.isBouniakowskyPolynomial i, hF.irreducible i⟩

/-- Reindexing a Schinzel tuple along any map, for instance passing to a subfamily, gives a
Schinzel tuple. -/
theorem IsSchinzelTuple.comp (hF : IsSchinzelTuple F) (g : κ → ι) : IsSchinzelTuple (F ∘ g) :=
  ⟨fun k ↦ hF.leadingCoeff_pos (g k),
    fun p hp ↦ (hF.exists_forall_not_dvd_eval p hp).imp fun _ hn k ↦ hn (g k)⟩

/-- Reindexing a Schinzel-admissible family along any map, for instance passing to a subfamily,
gives a Schinzel-admissible family. -/
theorem SchinzelAdmissible.comp (hF : SchinzelAdmissible F) (g : κ → ι) :
    SchinzelAdmissible (F ∘ g) :=
  ⟨hF.toIsSchinzelTuple.comp g, fun k ↦ hF.irreducible (g k)⟩

/-- A one-entry family is a Schinzel tuple exactly when its entry is a Bouniakowsky polynomial. -/
@[simp]
theorem isSchinzelTuple_iff_of_unique [Unique ι] :
    IsSchinzelTuple F ↔ IsBouniakowskyPolynomial (F default) := by
  simp only [isSchinzelTuple_iff, isBouniakowskyPolynomial_iff, Unique.forall_iff]

/-- A one-entry family is Schinzel-admissible exactly when its entry is
Bouniakowsky-admissible. -/
@[simp]
theorem schinzelAdmissible_iff_of_unique [Unique ι] :
    SchinzelAdmissible F ↔ BouniakowskyAdmissible (F default) := by
  simp only [schinzelAdmissible_iff, bouniakowskyAdmissible_iff, Unique.forall_iff,
    isSchinzelTuple_iff_of_unique]

/-- The empty family is a Schinzel tuple. -/
@[simp]
theorem isSchinzelTuple_of_isEmpty [IsEmpty ι] (F : ι → ℤ[X]) : IsSchinzelTuple F :=
  ⟨isEmptyElim, fun _ _ ↦ ⟨0, isEmptyElim⟩⟩

/-- The empty family is Schinzel-admissible. -/
@[simp]
theorem schinzelAdmissible_of_isEmpty [IsEmpty ι] (F : ι → ℤ[X]) : SchinzelAdmissible F :=
  ⟨isSchinzelTuple_of_isEmpty F, isEmptyElim⟩

/-! ### Simultaneous prime values -/

/-- The set of natural numbers `n` at which every polynomial of the family takes a positive prime
value. -/
def primeArguments (F : ι → ℤ[X]) : Set ℕ :=
  {n | ∀ i, 0 < (F i).eval (n : ℤ) ∧ ((F i).eval (n : ℤ)).natAbs.Prime}

/-- Membership in `primeArguments F`. -/
@[simp]
theorem mem_primeArguments {n : ℕ} :
    n ∈ primeArguments F ↔ ∀ i, 0 < (F i).eval (n : ℤ) ∧ ((F i).eval (n : ℤ)).natAbs.Prime :=
  Iff.rfl

/-- Reindexing a family, for instance passing to a subfamily, can only enlarge its set of prime
arguments. -/
theorem primeArguments_subset_comp (F : ι → ℤ[X]) (g : κ → ι) :
    primeArguments F ⊆ primeArguments (F ∘ g) :=
  fun _ hn k ↦ hn (g k)

/-- For a one-entry family, the prime arguments are the natural numbers at which the entry takes a
positive prime value. -/
@[simp]
theorem primeArguments_of_unique [Unique ι] (F : ι → ℤ[X]) :
    primeArguments F =
      {n : ℕ | 0 < (F default).eval (n : ℤ) ∧ ((F default).eval (n : ℤ)).natAbs.Prime} := by
  ext n
  simp only [mem_primeArguments, Unique.forall_iff, Set.mem_ofPred_eq]

/-- For the empty family the condition is vacuous: every natural number is a prime argument. -/
@[simp]
theorem primeArguments_of_isEmpty [IsEmpty ι] (F : ι → ℤ[X]) : primeArguments F = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ isEmptyElim

/-! ### The conjectures -/

/-- **Bouniakowsky's conjecture**: every irreducible Bouniakowsky polynomial takes a positive
prime value at infinitely many natural numbers. This is the statement of the conjecture, not a
theorem. -/
def BouniakowskyConjecture : Prop :=
  ∀ f : ℤ[X], BouniakowskyAdmissible f →
    {n : ℕ | 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).natAbs.Prime}.Infinite

/-- The statement of Bouniakowsky's conjecture. -/
theorem bouniakowskyConjecture_def :
    BouniakowskyConjecture ↔ ∀ f : ℤ[X], BouniakowskyAdmissible f →
      {n : ℕ | 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).natAbs.Prime}.Infinite :=
  Iff.rfl

/-- **Schinzel's Hypothesis (H)**: for every finite Schinzel tuple of irreducible polynomials
there are infinitely many natural numbers at which all of them take positive prime values. This is
the statement of the hypothesis, not a theorem. See
`TauCeti.SchinzelHypothesisH.infinite_primeArguments` for families indexed by any finite type. -/
def SchinzelHypothesisH : Prop :=
  ∀ (k : ℕ) (F : Fin k → ℤ[X]), SchinzelAdmissible F → (primeArguments F).Infinite

/-- The statement of Schinzel's Hypothesis (H). -/
theorem schinzelHypothesisH_def :
    SchinzelHypothesisH ↔
      ∀ (k : ℕ) (F : Fin k → ℤ[X]), SchinzelAdmissible F → (primeArguments F).Infinite :=
  Iff.rfl

/-- Schinzel's Hypothesis (H) applies to a Schinzel-admissible family indexed by any finite
type. -/
theorem SchinzelHypothesisH.infinite_primeArguments [Finite ι] (h : SchinzelHypothesisH)
    (hF : SchinzelAdmissible F) : (primeArguments F).Infinite := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine (h k (F ∘ e.symm) (hF.comp e.symm)).mono ?_
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    primeArguments_subset_comp (F ∘ e.symm) e

/-- Schinzel's Hypothesis (H) implies Bouniakowsky's conjecture, which is its case of a one-entry
tuple. -/
theorem SchinzelHypothesisH.bouniakowskyConjecture (h : SchinzelHypothesisH) :
    BouniakowskyConjecture := fun f hf ↦ by
  simpa only [primeArguments_of_unique] using
    h.infinite_primeArguments (F := fun _ : Unit ↦ f) (schinzelAdmissible_iff_of_unique.2 hf)

/-! ### Examples -/

/-- `X + 1` is Bouniakowsky-admissible: it is irreducible and its value at `0` is `1`. -/
example : BouniakowskyAdmissible (X + C 1) where
  leadingCoeff_pos := by simp only [leadingCoeff_X_add_C, zero_lt_one]
  exists_not_dvd_eval p hp := ⟨0, by simpa [Int.natCast_dvd] using hp.ne_one⟩
  irreducible := (monic_X_add_C 1).irreducible_of_degree_eq_one (degree_X_add_C 1)

/-- Every value of `X ^ 2 + X + 2` is even, so it is not Bouniakowsky-admissible; it is not even a
Bouniakowsky polynomial. -/
example : ¬IsBouniakowskyPolynomial (X ^ 2 + X + C 2) := fun h ↦ by
  obtain ⟨n, hn⟩ := h.exists_not_dvd_eval 2 Nat.prime_two
  refine hn ?_
  have := Int.two_dvd_mul_add_one n
  simp only [eval_add, eval_pow, eval_X, eval_C, Nat.cast_ofNat]
  grind

/-- `X` and `X + 1` are each Bouniakowsky-admissible (the second by the first example), but the
pair is not a Schinzel tuple: one of `n`, `n + 1` is always even. Admissibility of each entry is
not enough. -/
example : BouniakowskyAdmissible X ∧ ¬IsSchinzelTuple ![X, X + C 1] := by
  refine ⟨⟨⟨by simp, fun p hp ↦ ⟨1, by simpa [Int.natCast_dvd] using hp.ne_one⟩⟩,
    irreducible_X⟩, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := h.exists_forall_not_dvd_eval 2 Nat.prime_two
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval_X, eval_add,
    eval_C] at hn
  omega

/-- The empty tuple is Schinzel-admissible, and every natural number is a prime argument for
it. -/
example : SchinzelAdmissible ![] ∧ primeArguments ![] = Set.univ :=
  ⟨schinzelAdmissible_of_isEmpty _, primeArguments_of_isEmpty _⟩

/-- `X * (X + 2)` is a Bouniakowsky polynomial, since its value at `-1` is `-1`, but it is
reducible, so it is not Bouniakowsky-admissible. -/
example : IsBouniakowskyPolynomial (X * (X + C 2)) ∧ ¬BouniakowskyAdmissible (X * (X + C 2)) := by
  refine ⟨⟨?_, fun p hp ↦ ⟨-1, by simpa [Int.natCast_dvd] using hp.ne_one⟩⟩, fun h ↦ ?_⟩
  · simp only [leadingCoeff_mul, leadingCoeff_X, leadingCoeff_X_add_C, one_mul, zero_lt_one]
  · exact (h.irreducible.isUnit_or_isUnit rfl).elim not_isUnit_X (not_isUnit_X_add_C 2)

end TauCeti
