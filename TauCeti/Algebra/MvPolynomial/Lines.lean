/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.MvPolynomial.Polynomial
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder

/-!
# Functions that are polynomial of bounded degree on lines

Let `K` be an infinite field and `ι` a finite type. A function `f : (ι → K) → K` is a polynomial
function if it is the evaluation map of some `P : MvPolynomial ι K`. This file proves that `f` is a
polynomial function of total degree at most `d` as soon as its restriction `t ↦ f (t • v + w)` to
every affine line is a polynomial function of `t` of degree at most `d`
(`MvPolynomial.exists_totalDegree_le_forall_eval_eq_of_line`). If moreover
`f (c • y) = c ^ d * f y` for all `y` and all `c` in an infinite subset of `K`, for instance the
integers in a field of characteristic zero, the polynomial is homogeneous of degree `d`
(`MvPolynomial.exists_isHomogeneous_forall_eval_eq_of_line`). This is the input for showing that
the degree function on a finite-dimensional space of rational endomorphisms of an abelian variety
is a homogeneous polynomial function (Milne, Proposition 10.13).

The uniform bound `d` on the degrees along lines is part of the hypothesis, and the proof uses it:
it interpolates at `d + 1` nodes. Over a finite field the total degree bound fails: on `𝔽₂²` the
function `(x, y) ↦ x y` has degree at most one on every line, since `t ^ 2 = t` on `𝔽₂`, but it
is not affine.

The proof first treats functions that are polynomial of degree at most `d` in each variable
separately (`MvPolynomial.exists_forall_eval_eq_of_update`), by induction on the number of
variables: Lagrange interpolation at `d + 1` distinct nodes writes the coefficients of the last
variable as linear combinations of the values of `f` on `d + 1` parallel hyperplanes, and the
restriction of `f` to each of those hyperplanes is a polynomial function by induction.
The bound on the total degree is then read off along lines through the origin: the restriction
`t ↦ P (t • v)` is the polynomial whose `j`-th coefficient is the value at `v` of the homogeneous
component of degree `j` of `P` (`MvPolynomial.totalDegree_le_of_forall_natDegree_aeval_C_mul_X_le`
in `TauCeti.RingTheory.MvPolynomial.DirectionalOrder`), and homogeneity is read off from the
scaling identity (`MvPolynomial.isHomogeneous_of_forall_eval_smul`, in the same file).

## Main results

* `MvPolynomial.exists_forall_eval_eq_of_update`: a function that is polynomial of degree at most
  `d` in each variable separately is a polynomial function.
* `MvPolynomial.exists_totalDegree_le_forall_eval_eq_of_line`: a function that is polynomial of
  degree at most `d` on every line is a polynomial function of total degree at most `d`.
* `MvPolynomial.exists_isHomogeneous_forall_eval_eq_of_line`: the homogeneous version.

## References

* J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Lemma 10.12, for the statement and the
  inductive proof.
-/

public section

open scoped Polynomial

namespace MvPolynomial

variable {K ι : Type*} [Field K]

/-- The hypothesis of `MvPolynomial.exists_forall_eval_eq_of_update`: in each variable separately,
`f` is a polynomial of degree at most `d`. -/
private def IsPolynomialInEachVariable (d : ℕ) {α : Type*} [DecidableEq α] (f : (α → K) → K) :
    Prop :=
  ∀ (i : α) (y : α → K), ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (Function.update y i t)

/-- The inductive step of `MvPolynomial.exists_forall_eval_eq_of_update`, adding one variable.
Lagrange interpolation at `d + 1` distinct nodes `a j` writes `f` as a combination of its
restrictions to the hyperplanes where the new variable equals `a j`, each of which is a polynomial
function in the remaining variables. -/
private theorem exists_forall_eval_eq_of_update_option [Infinite K] {d : ℕ} {α : Type*}
    (IH : ∀ [DecidableEq α] (f : (α → K) → K), IsPolynomialInEachVariable d f →
      ∃ P : MvPolynomial α K, ∀ y, eval y P = f y)
    [DecidableEq (Option α)] (f : (Option α → K) → K) (hf : IsPolynomialInEachVariable d f) :
    ∃ P : MvPolynomial (Option α) K, ∀ y, eval y P = f y := by
  classical
  let a : Fin (d + 1) → K := fun j => Infinite.natEmbedding K j
  have ha : Function.Injective a := fun j k hjk =>
    Fin.ext ((Infinite.natEmbedding K).injective hjk)
  -- `join t y` is the point whose new coordinate is `t` and whose other coordinates are `y`.
  let join : K → (α → K) → Option α → K := fun t y o => o.elim t y
  choose Q hQ using fun j => IH (fun y => f (join (a j) y)) fun i y => by
    obtain ⟨p, hp, hpe⟩ := hf (some i) (join (a j) y)
    refine ⟨p, hp, fun t => ?_⟩
    rw [hpe]
    congr 1
    funext o
    cases o <;> simp [join, Function.update_apply]
  refine ⟨∑ j, rename some (Q j) *
    Polynomial.aeval (X none) (Lagrange.basis Finset.univ a j), fun x => ?_⟩
  obtain ⟨p, hp, hpe⟩ := hf none x
  have hdeg : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hval : ∀ j, p.eval (a j) = f (join (a j) (x ∘ some)) := fun j => by
    rw [hpe]
    congr 1
    funext o
    cases o <;> simp [join]
  have hx : f x = p.eval (x none) := by rw [hpe, Function.update_eq_self]
  rw [hx, Lagrange.eq_interpolate ha.injOn hdeg, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, eval_rename, hQ, eval_polynomial_aeval, eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, hval, mul_comm]

/-- **Separately polynomial functions are polynomial.** A function on `ι → K`, for a finite type
`ι`, that is a polynomial of degree at most `d` in each variable when the others are fixed is the
evaluation map of a multivariate polynomial. Over a finite field every function on `ι → K` is a
polynomial function, so the hypothesis only matters over infinite fields. -/
theorem exists_forall_eval_eq_of_update [Finite ι] [DecidableEq ι] (f : (ι → K) → K) (d : ℕ)
    (h : ∀ (i : ι) (y : ι → K), ∃ p : K[X], p.natDegree ≤ d ∧
      ∀ t, p.eval t = f (Function.update y i t)) :
    ∃ P : MvPolynomial ι K, ∀ y, eval y P = f y := by
  rcases finite_or_infinite K with hK | hK
  · cases nonempty_fintype K
    obtain ⟨P, -, hP⟩ := Submodule.mem_map.mp
      ((map_restrict_dom_evalₗ K ι).symm ▸ Submodule.mem_top (x := f))
    exact ⟨P, congr_fun hP⟩
  revert f
  refine Finite.induction_empty_option
    (P := fun α => ∀ [DecidableEq α] (f : (α → K) → K), IsPolynomialInEachVariable d f →
      ∃ P : MvPolynomial α K, ∀ y, eval y P = f y) ?_ ?_
    (fun IH _ f hf => exists_forall_eval_eq_of_update_option IH f hf) ι
  · -- Transport along an equivalence by renaming the variables.
    intro α β e IH _ f hf
    classical
    obtain ⟨Q, hQ⟩ := IH (fun x => f (x ∘ e.symm)) fun i x => by
      obtain ⟨p, hp, hpe⟩ := hf (e i) (x ∘ e.symm)
      refine ⟨p, hp, fun t => ?_⟩
      rw [hpe]
      dsimp only
      rw [Function.update_comp_equiv, Equiv.symm_symm]
    refine ⟨rename e Q, fun y => ?_⟩
    rw [eval_rename, hQ, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  · -- With no variables a function is constant.
    intro _ f _
    exact ⟨C (f default), fun y => by rw [eval_C, Subsingleton.elim y default]⟩

/-- **Functions polynomial on lines are polynomial** (Milne, Lemma 10.12). Over an infinite
field, a function on `ι → K`, for a finite type `ι`, whose restriction `t ↦ f (t • v + w)` to every
line is a polynomial of degree at most `d` is the evaluation map of a multivariate polynomial of
total degree at most `d`. -/
theorem exists_totalDegree_le_forall_eval_eq_of_line [Infinite K] [Finite ι] (f : (ι → K) → K)
    (d : ℕ) (h : ∀ v w : ι → K, ∃ p : K[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = f (t • v + w)) :
    ∃ P : MvPolynomial ι K, P.totalDegree ≤ d ∧ ∀ y, eval y P = f y := by
  classical
  obtain ⟨P, hP⟩ := exists_forall_eval_eq_of_update f d fun i y => by
    obtain ⟨p, hp, hpe⟩ := h (Pi.single i 1) (Function.update y i 0)
    refine ⟨p, hp, fun t => ?_⟩
    rw [hpe]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  refine ⟨P, totalDegree_le_of_forall_natDegree_aeval_C_mul_X_le fun v => ?_, hP⟩
  obtain ⟨p, hp, hpe⟩ := h v 0
  -- `p` is the restriction of `P` to the line through `0` and `v`.
  have hpP : p = aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) P :=
    Polynomial.funext fun t => by
      have hline := eval_aeval_C_add_C_mul_X P 0 v t
      simp only [Pi.zero_apply, map_zero, zero_add] at hline
      rw [hpe, add_zero, ← hP, hline]
  exact hpP ▸ hp

/-- **Homogeneous functions polynomial on lines are homogeneous polynomials.** If a function `f`
on `ι → K`, for a finite type `ι`, is polynomial of degree at most `e` on every line, and
`f (c • y) = c ^ d * f y` for all `y` and all `c` in an infinite subset `S` of `K`, then `f` is the
evaluation map of a polynomial that is homogeneous of degree `d`. -/
theorem exists_isHomogeneous_forall_eval_eq_of_line [Finite ι] (f : (ι → K) → K) (d e : ℕ)
    (h : ∀ v w : ι → K, ∃ p : K[X], p.natDegree ≤ e ∧ ∀ t, p.eval t = f (t • v + w))
    {S : Set K} (hS : S.Infinite) (hf : ∀ c ∈ S, ∀ y, f (c • y) = c ^ d * f y) :
    ∃ P : MvPolynomial ι K, P.IsHomogeneous d ∧ ∀ y, eval y P = f y := by
  have : Infinite K := hS.to_subtype.of_injective Subtype.val Subtype.val_injective
  obtain ⟨P, -, hP⟩ := exists_totalDegree_le_forall_eval_eq_of_line f e h
  exact ⟨P, isHomogeneous_of_forall_eval_smul hS fun c hc y => by
    rw [hP, hP, hf c hc, smul_eq_mul], hP⟩

end MvPolynomial
