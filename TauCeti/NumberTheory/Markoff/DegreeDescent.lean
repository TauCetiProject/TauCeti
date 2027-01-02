/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Degree descent for polynomial solutions of Markoff type equations

Over an integral domain `R`, consider the equation `M(P) = k` for triples of polynomials `P`,
where
```
M(x) = ∑ αᵢ xᵢ + β₀ x₁ x₂ + β₁ x₀ x₂ + β₂ x₀ x₁ +
  ∑ εᵢ xᵢ² - x₀ x₁ x₂
```
and each `εᵢ` is a unit. These equations include the parametric Markoff type
equations studied by Ghosh and Sarnak, for which `R = ℤ` and `ε₀ = ε₁ = 1`.

If there is a polynomial solution with all three coordinates nonconstant, then there is one at
the same level with exactly one constant coordinate. So, to decide whether a level has a
nonconstant polynomial solution, it is enough to consider solutions with exactly one constant
coordinate. The statement does not record the Vieta moves used in its proof.

## Main results

* `TauCeti.natDegree_eq_zero_of_markoff_type`: a solution with two constant coordinates is
  constant.
* `TauCeti.exists_eq_C_of_markoff_type`: if all coordinates of a solution are nonconstant, there
  is a solution of the same level with exactly one constant coordinate.

## References

* A. Ghosh and P. Sarnak, *Integral points on Markoff type cubic surfaces*, Invent. Math. 229
  (2022), 689–749, §5.1, Lemma 5.1.
-/

public section

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R]

private noncomputable def form (ε α β : Fin 3 → R) (P : Fin 3 → R[X]) : R[X] :=
  C (α 0) * P 0 + C (α 1) * P 1 + C (α 2) * P 2 +
    C (β 0) * P 1 * P 2 + C (β 1) * P 0 * P 2 + C (β 2) * P 0 * P 1 +
    C (ε 0) * P 0 ^ 2 + C (ε 1) * P 1 ^ 2 + C (ε 2) * P 2 ^ 2 -
    P 0 * P 1 * P 2

private lemma form_shift (ε α β : Fin 3 → R) (P : Fin 3 → R[X]) (s : Fin 3) :
    form (fun i => ε (i + s)) (fun i => α (i + s)) (fun i => β (i + s))
      (fun i => P (i + s)) = form ε α β P := by
  fin_cases s <;> simp [form, Fin.add_def] <;> ring

private lemma form_vieta {ε α β : Fin 3 → R} {P : Fin 3 → R[X]} {k v : R}
    (hv : ε 2 * v = 1) (hM : form ε α β P = C k) :
    form ε α β (Function.update P 2
      (C v * (P 0 * P 1 - C (α 2) - C (β 0) * P 1 - C (β 1) * P 0) - P 2)) = C k := by
  have h20 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (1 : Fin 3) ≠ 2 := by decide
  have he : (C (ε 2) : R[X]) * C v = 1 := by rw [← C_mul, hv, C_1]
  simp only [form, Function.update_self, Function.update_of_ne h20,
    Function.update_of_ne h21]
  dsimp only [form] at hM
  linear_combination hM +
    ((C v * (P 0 * P 1 - C (α 2) - C (β 0) * P 1 - C (β 1) * P 0) - 2 * P 2) *
      (P 0 * P 1 - C (α 2) - C (β 0) * P 1 - C (β 1) * P 0)) * he

variable [IsDomain R]

private lemma false_of_add_lt {ε α β : Fin 3 → R} {P : Fin 3 → R[X]} {k : R}
    (hε : ε 2 ≠ 0) (hM : form ε α β P = C k)
    (h : (P 0).natDegree + (P 1).natDegree < (P 2).natDegree) : False := by
  have heq : C (ε 2) * P 2 ^ 2 =
      C k - C (α 0) * P 0 - C (α 1) * P 1 - C (α 2) * P 2 -
        C (β 0) * P 1 * P 2 - C (β 1) * P 0 * P 2 - C (β 2) * P 0 * P 1 -
        C (ε 0) * P 0 ^ 2 - C (ε 1) * P 1 ^ 2 + P 0 * P 1 * P 2 := by
    dsimp only [form] at hM
    linear_combination hM
  have hlt : (C (ε 2) * P 2 ^ 2).natDegree < 2 * (P 2).natDegree := by
    rw [heq]
    compute_degree
    omega
  rw [natDegree_C_mul hε, natDegree_pow] at hlt
  exact lt_irrefl _ hlt

private lemma natDegree_two_eq_add_of_markoff_type {ε α β : Fin 3 → R}
    {P : Fin 3 → R[X]} {k : R}
    (hε : ε 2 ≠ 0) (hP : ∀ i, 0 < (P i).natDegree)
    (h02 : (P 0).natDegree ≤ (P 2).natDegree) (h12 : (P 1).natDegree ≤ (P 2).natDegree)
    (hM : form ε α β P = C k) :
    (P 2).natDegree = (P 0).natDegree + (P 1).natDegree := by
  have h2 := hP 2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : ∀ i, P i ≠ 0 := fun i hi => by have := hP i; simp [hi] at this
    have heq : P 0 * P 1 * P 2 =
        C (α 0) * P 0 + C (α 1) * P 1 + C (α 2) * P 2 +
          C (β 0) * P 1 * P 2 + C (β 1) * P 0 * P 2 + C (β 2) * P 0 * P 1 +
          C (ε 0) * P 0 ^ 2 + C (ε 1) * P 1 ^ 2 + C (ε 2) * P 2 ^ 2 - C k := by
      dsimp only [form] at hM
      linear_combination -hM
    have hdegree : (P 0 * P 1 * P 2).natDegree <
        (P 0).natDegree + (P 1).natDegree + (P 2).natDegree := by
      rw [heq]
      compute_degree
      omega
    rw [natDegree_mul (mul_ne_zero (hp 0) (hp 1)) (hp 2),
      natDegree_mul (hp 0) (hp 1)] at hdegree
    exact lt_irrefl _ hdegree
  · exact false_of_add_lt hε hM hgt

private lemma vieta_third {ε α β : Fin 3 → R} {P : Fin 3 → R[X]} {k : R}
    (hε : IsUnit (ε 2)) (hP : ∀ i, 0 < (P i).natDegree)
    (h02 : (P 0).natDegree ≤ (P 2).natDegree) (h12 : (P 1).natDegree ≤ (P 2).natDegree)
    (hM : form ε α β P = C k) :
    ∃ z : R[X], form ε α β (Function.update P 2 z) = C k ∧
      z.natDegree < (P 2).natDegree := by
  have hd := natDegree_two_eq_add_of_markoff_type hε.ne_zero hP h02 h12 hM
  obtain ⟨u, hu⟩ := hε
  let v : R := ↑u⁻¹
  have hv : ε 2 * v = 1 := by rw [← hu]; exact u.mul_inv
  let z : R[X] := C v *
    (P 0 * P 1 - C (α 2) - C (β 0) * P 1 - C (β 1) * P 0) - P 2
  have he : (C (ε 2) : R[X]) * C v = 1 := by rw [← C_mul, hv, C_1]
  refine ⟨z, ?_, ?_⟩
  · exact form_vieta hv hM
  · by_cases hz : z = 0
    · have := hP 2
      simpa [hz] using this
    · let rest : R[X] := C (α 0) * P 0 + C (α 1) * P 1 + C (β 2) * P 0 * P 1 +
        C (ε 0) * P 0 ^ 2 + C (ε 1) * P 1 ^ 2 - C k
      have hprod : P 2 * z = C v * rest := by
        dsimp only [z, rest]
        dsimp only [form] at hM
        linear_combination -C v * hM + P 2 ^ 2 * he
      have h0 := hP 0
      have h1 := hP 1
      have hp : P 2 ≠ 0 := by
        intro h
        have := hP 2
        simp [h] at this
      have hr : rest.natDegree ≤ 2 * max (P 0).natDegree (P 1).natDegree := by
        dsimp only [rest]
        compute_degree
        omega
      have hdeg : (P 2).natDegree + z.natDegree ≤ rest.natDegree := by
        rw [← natDegree_mul hp hz, hprod]
        exact natDegree_C_mul_le _ _
      omega

private lemma descent_step {ε α β : Fin 3 → R} {P : Fin 3 → R[X]} {k : R}
    (hε : ∀ i, IsUnit (ε i)) (hP : ∀ i, 0 < (P i).natDegree)
    (hM : form ε α β P = C k) :
    ∃ (m : Fin 3) (z : R[X]),
      form ε α β (Function.update P m z) = C k ∧ z.natDegree < (P m).natDegree := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => (P i).natDegree
  let s : Fin 3 := m - 2
  have hback : 2 + s = m := add_sub_cancel 2 m
  have hs : ∀ i : Fin 3, (P (i + s)).natDegree ≤ (P (2 + s)).natDegree := by
    intro i
    rw [hback]
    exact hm _
  let Ps : Fin 3 → R[X] := fun i => P (i + s)
  have hMs : form (fun i => ε (i + s)) (fun i => α (i + s)) (fun i => β (i + s)) Ps =
      C k := (form_shift ε α β P s).trans hM
  obtain ⟨z, hzM, hz⟩ := vieta_third (P := Ps) (hε (2 + s)) (fun i => hP (i + s))
    (hs 0) (hs 1) hMs
  let Q : Fin 3 → R[X] := Function.update P (2 + s) z
  have hQs : (fun i => Q (i + s)) = Function.update Ps 2 z :=
    Function.update_comp_eq_of_injective' P (add_left_injective s) 2 z
  have hQM : form ε α β Q = C k := by
    rw [← form_shift ε α β Q s, hQs]
    exact hzM
  exact ⟨2 + s, z, hQM, hz⟩

private lemma descent (ε α β : Fin 3 → R) (k : R) (hε : ∀ i, IsUnit (ε i)) (N : ℕ) :
    ∀ P : Fin 3 → R[X],
      (P 0).natDegree + (P 1).natDegree + (P 2).natDegree = N →
      (∀ i, 0 < (P i).natDegree) → form ε α β P = C k →
      ∃ (i : Fin 3) (q : R) (Q : Fin 3 → R[X]),
        form ε α β Q = C k ∧ Q i = C q ∧ ∀ j, j ≠ i → 0 < (Q j).natDegree := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro P hN hP hM
    obtain ⟨m, z, hQM, hlt⟩ := descent_step hε hP hM
    let Q : Fin 3 → R[X] := Function.update P m z
    have hQ : ∀ j, j ≠ m → Q j = P j := fun j hj => Function.update_of_ne hj _ _
    by_cases hq : z.natDegree = 0
    · refine ⟨m, z.coeff 0, Q, hQM, ?_, fun j hj => ?_⟩
      · simpa [Q] using eq_C_of_natDegree_eq_zero hq
      · rw [hQ j hj]
        exact hP j
    · have hpos : ∀ j, 0 < (Q j).natDegree := by
        intro j
        by_cases hj : j = m
        · subst hj
          simpa [Q] using Nat.pos_of_ne_zero hq
        · rw [hQ j hj]
          exact hP j
      have hsum : (Q 0).natDegree + (Q 1).natDegree + (Q 2).natDegree < N := by
        have hle (j : Fin 3) : (Q j).natDegree ≤ (P j).natDegree := by
          by_cases hj : j = m
          · subst hj
            simpa [Q] using hlt.le
          · rw [hQ j hj]
        have l0 := hle 0
        have l1 := hle 1
        have l2 := hle 2
        have hq' : (Q m).natDegree < (P m).natDegree := by
          simpa [Q] using hlt
        fin_cases m <;> dsimp at hq' <;> omega
      exact ih _ hsum Q rfl hpos hQM

/-- If two coordinates of a polynomial solution of a Markoff type equation over an integral
domain are constant, then the remaining coordinate is constant as well, provided its square
coefficient is nonzero. -/
theorem natDegree_eq_zero_of_markoff_type {ε α β : Fin 3 → R} {P : Fin 3 → R[X]} {k : R}
    {i : Fin 3} (hε : ε i ≠ 0)
    (hM : C (α 0) * P 0 + C (α 1) * P 1 + C (α 2) * P 2 +
      C (β 0) * P 1 * P 2 + C (β 1) * P 0 * P 2 + C (β 2) * P 0 * P 1 +
      C (ε 0) * P 0 ^ 2 + C (ε 1) * P 1 ^ 2 + C (ε 2) * P 2 ^ 2 -
      P 0 * P 1 * P 2 = C k)
    (hP : ∀ j, j ≠ i → (P j).natDegree = 0) :
    (P i).natDegree = 0 := by
  have key (s : Fin 3) (he : ε (2 + s) ≠ 0)
      (hc : ∀ j : Fin 3, j ≠ 2 → (P (j + s)).natDegree = 0) :
      (P (2 + s)).natDegree = 0 := by
    by_contra h
    apply false_of_add_lt (P := fun j => P (j + s)) he ((form_shift ε α β P s).trans hM)
    simp only [hc 0 (by decide), hc 1 (by decide), add_zero]
    exact Nat.pos_of_ne_zero h
  have back : 2 + (i - 2) = i := add_sub_cancel 2 i
  have h := key (i - 2) (by rwa [back]) (fun j hj => hP _ (fun heq =>
    hj (add_right_cancel (heq.trans back.symm))))
  rwa [back] at h

/-- **Degree descent for Markoff type equations** (Ghosh–Sarnak, Lemma 5.1). Let `R` be an
integral domain and let each `εᵢ` be a unit. If three polynomials of positive
degree solve the Markoff type equation at level `k`, then there is a solution at the same level
in which exactly one coordinate is constant. -/
theorem exists_eq_C_of_markoff_type {ε α β : Fin 3 → R} {P : Fin 3 → R[X]} {k : R}
    (hε : ∀ i, IsUnit (ε i)) (hP : ∀ i, 0 < (P i).natDegree)
    (hM : C (α 0) * P 0 + C (α 1) * P 1 + C (α 2) * P 2 +
      C (β 0) * P 1 * P 2 + C (β 1) * P 0 * P 2 + C (β 2) * P 0 * P 1 +
      C (ε 0) * P 0 ^ 2 + C (ε 1) * P 1 ^ 2 + C (ε 2) * P 2 ^ 2 -
      P 0 * P 1 * P 2 = C k) :
    ∃ (i : Fin 3) (q : R) (Q : Fin 3 → R[X]),
      C (α 0) * Q 0 + C (α 1) * Q 1 + C (α 2) * Q 2 +
        C (β 0) * Q 1 * Q 2 + C (β 1) * Q 0 * Q 2 + C (β 2) * Q 0 * Q 1 +
        C (ε 0) * Q 0 ^ 2 + C (ε 1) * Q 1 ^ 2 + C (ε 2) * Q 2 ^ 2 -
        Q 0 * Q 1 * Q 2 = C k ∧
      Q i = C q ∧ ∀ j, j ≠ i → 0 < (Q j).natDegree :=
  descent ε α β k hε _ P rfl hP hM

end TauCeti
