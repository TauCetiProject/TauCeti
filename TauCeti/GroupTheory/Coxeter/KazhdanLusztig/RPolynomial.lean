/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Degree
public import TauCeti.GroupTheory.Coxeter.Hecke.Basis
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Existence of the R-polynomials

The R-polynomials of a Coxeter system are read off from the inverses of the standard basis
elements of its Iwahori–Hecke algebra. Over `ℤ[v, v⁻¹]`, with the normalized quadratic relation
`T_s ^ 2 = (v - v⁻¹) T_s + 1`, write
`T_(w⁻¹)⁻¹ = Σ_u a(u, w) T_u`. Peeling a right descent `s` of `w` off
`T_(w⁻¹) = T_s T_((ws)⁻¹)` and using `T_s⁻¹ = T_s - (v - v⁻¹)` gives a recursion for the
coefficients `a(u, w)` which holds for *every* right descent of `w`
(`CoxeterMatrix.HeckeAlgebra.basisTw_repr_inverse_Tw_inv_of_isRightDescent`). After the
rescaling `(-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(w) - ℓ(u)) a(u, w)` it becomes the defining
recursion of the R-polynomials at `q = v ^ 2`. Since the coefficients are intrinsic to the
algebra, consistency between different descent choices is automatic: Matsumoto's theorem makes
each `T_w` independent of the chosen reduced expression, and the Hecke basis theorem makes the
coefficients `a(u, w)` intrinsic.

Induction on the length shows that each rescaled coefficient is the image of a polynomial in
`q` under the injective substitution `q ↦ v ^ 2`. This defines `CoxeterSystem.rPolynomial`,
which satisfies `TauCeti.RConditions` (`CoxeterSystem.rConditions_rPolynomial`); with the
uniqueness already established this gives `CoxeterSystem.existsUnique_rConditions`.

## Main definitions

* `CoxeterSystem.rPolynomial`: the R-polynomials of a Coxeter system.

## Main results

* `CoxeterSystem.basisTw_repr_inverse_Tw_inv`: the coefficients of `T_(w⁻¹)⁻¹` are the
  R-polynomials, with their sign and power of `v`.
* `CoxeterSystem.rConditions_rPolynomial`: the R-polynomials satisfy the defining conditions.
* `CoxeterSystem.existsUnique_rConditions`: exactly one family satisfies them.
* `TauCeti.RConditions.eq_rPolynomial`: every family satisfying them is
  `CoxeterSystem.rPolynomial`.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Theorem 5.1.1, for the statement.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Stud. Adv. Math. 29 (1990),
  §§7.4–7.5, for the construction from the inverses `T_(w⁻¹)⁻¹` and their coefficient
  recursion (`CoxeterMatrix.HeckeAlgebra.inverse_Tw_inv_of_isRightDescent`,
  `CoxeterMatrix.HeckeAlgebra.basisTw_repr_inverse_Tw_inv_of_isRightDescent`).
-/

public section

open Polynomial

namespace CoxeterSystem

open CoxeterMatrix.HeckeAlgebra LaurentPolynomial TauCeti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The coefficient `a(u, w)` of `T_u` in `T_(w⁻¹)⁻¹`, over `ℤ[v, v⁻¹]` with the normalized
parameter `v - v⁻¹`. -/
private noncomputable def invCoeff (u w : W) : ℤ[T;T⁻¹] :=
  (basisTw (T 1 - T (-1)) cs).repr (Ring.inverse (Tw (T 1 - T (-1)) cs w⁻¹)) u

/-- The rescaled coefficient `(-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(w) - ℓ(u)) a(u, w)` of `T_u` in
`T_(w⁻¹)⁻¹`. -/
private noncomputable def rCoeff (u w : W) : ℤ[T;T⁻¹] :=
  (-1) ^ (cs.length u + cs.length w) * T ((cs.length w : ℤ) - cs.length u) * invCoeff cs u w

variable {cs}

open scoped Classical in
private theorem invCoeff_of_isRightDescent {w : W} {i : B} (hw : cs.IsRightDescent w i)
    (u : W) :
    invCoeff cs u w = invCoeff cs (u * cs.simple i) (w * cs.simple i) -
      if cs.IsRightDescent u i then 0 else (T 1 - T (-1)) * invCoeff cs u (w * cs.simple i) :=
  basisTw_repr_inverse_Tw_inv_of_isRightDescent hw u

private theorem rCoeff_one [DecidableEq W] (u : W) : rCoeff cs u 1 = if u = 1 then 1 else 0 := by
  -- The identity is the basis vector `T_1`, so its coordinates are `Finsupp.single 1 1`.
  have h : (1 : M.HeckeAlgebra (T 1 - T (-1) : ℤ[T;T⁻¹])) = basisTw (T 1 - T (-1)) cs 1 := by
    rw [coe_basisTw, Tw_one]
  simp only [rCoeff, invCoeff, inv_one, Tw_one, Ring.inverse_one]
  rw [h, Module.Basis.repr_self, Finsupp.single_apply]
  obtain rfl | hu := eq_or_ne u 1
  · simp
  · simp [hu]

private theorem rCoeff_descent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : cs.IsRightDescent u i) :
    rCoeff cs u w = rCoeff cs (u * cs.simple i) (w * cs.simple i) := by
  have hwl := cs.isRightDescent_iff.mp hw
  have hul := cs.isRightDescent_iff.mp hu
  simp only [rCoeff, invCoeff_of_isRightDescent hw, hu, ↓reduceIte, sub_zero]
  rw [← hwl, ← hul]
  congr 2
  · ring
  · congr 1; push_cast; ring

private theorem rCoeff_ascent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : ¬cs.IsRightDescent u i) :
    rCoeff cs u w = T 2 * rCoeff cs (u * cs.simple i) (w * cs.simple i) +
      (T 2 - 1) * rCoeff cs u (w * cs.simple i) := by
  have hwl := cs.isRightDescent_iff.mp hw
  have hul := cs.not_isRightDescent_iff.mp hu
  simp only [rCoeff, invCoeff_of_isRightDescent hw, hu, ↓reduceIte]
  rw [← hwl, hul]
  generalize cs.length u = m
  generalize cs.length (w * cs.simple i) = n
  generalize invCoeff cs (u * cs.simple i) (w * cs.simple i) = a
  generalize invCoeff cs u (w * cs.simple i) = b
  -- The monomial identities behind the recursion coefficients `v ^ 2` and `v ^ 2 - 1`.
  have h₁ : (T 2 * T ((n : ℤ) - (m + 1 : ℕ)) : ℤ[T;T⁻¹]) = T (((n + 1 : ℕ) : ℤ) - m) := by
    rw [← T_add]; congr 1; push_cast; ring
  have h₂ : (T 2 * T ((n : ℤ) - m) : ℤ[T;T⁻¹]) = T (((n + 1 : ℕ) : ℤ) - m) * T 1 := by
    simp only [← T_add]; congr 1; push_cast; ring
  have h₃ : (T ((n : ℤ) - m) : ℤ[T;T⁻¹]) = T (((n + 1 : ℕ) : ℤ) - m) * T (-1) := by
    rw [← T_add]; congr 1; push_cast; ring
  calc _ = (-1) ^ (m + n + 1) * (T 2 * T ((n : ℤ) - (m + 1 : ℕ))) * a +
        (-1) ^ (m + n) * (T 2 * T ((n : ℤ) - m) - T ((n : ℤ) - m)) * b := by
          rw [h₁, h₂, h₃]; ring
    _ = _ := by ring

private theorem exists_toLaurent_expand_eq_rCoeff (u w : W) :
    ∃ p : ℤ[X], toLaurent (expand ℤ 2 p) = rCoeff cs u w := by
  classical
  induction w using cs.induction_on_rightDescent generalizing u with
  | one => exact ⟨if u = 1 then 1 else 0, by rw [rCoeff_one]; split_ifs <;> simp⟩
  | step w i hi ih =>
    by_cases hu : cs.IsRightDescent u i
    · rw [rCoeff_descent hi hu]
      exact ih _
    · obtain ⟨p, hp⟩ := ih (u * cs.simple i)
      obtain ⟨p', hp'⟩ := ih u
      refine ⟨X * p + (X - 1) * p', ?_⟩
      rw [rCoeff_ascent hi hu, ← hp, ← hp']
      simp

variable (cs)

/-- **The R-polynomials** of a Coxeter system. They are defined through the Iwahori–Hecke algebra
over `ℤ[v, v⁻¹]` with parameter `v - v⁻¹`: the coefficient of `T_u` in `T_(w⁻¹)⁻¹` is
`(-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(u) - ℓ(w)) R(u, w)(v ^ 2)`
(`CoxeterSystem.basisTw_repr_inverse_Tw_inv`). They are characterized by `TauCeti.RConditions`
(`TauCeti.RConditions.eq_rPolynomial`). -/
noncomputable def rPolynomial (u w : W) : ℤ[X] :=
  (exists_toLaurent_expand_eq_rCoeff (cs := cs) u w).choose

variable {cs}

private theorem toLaurent_expand_rPolynomial (u w : W) :
    toLaurent (expand ℤ 2 (rPolynomial cs u w)) = rCoeff cs u w :=
  (exists_toLaurent_expand_eq_rCoeff u w).choose_spec

/-- An R-polynomial is determined by its rescaled coefficient, since `q ↦ v ^ 2` is injective. -/
private theorem rPolynomial_eq_iff {u w : W} {p : ℤ[X]} :
    rPolynomial cs u w = p ↔ rCoeff cs u w = toLaurent (expand ℤ 2 p) := by
  rw [← toLaurent_expand_rPolynomial]
  exact (toLaurent_injective.comp (expand_injective two_pos)).eq_iff.symm

variable (cs)

/-- **The R-polynomials in the Hecke algebra.** Over `ℤ[v, v⁻¹]`, with quadratic relation
`T_s ^ 2 = (v - v⁻¹) T_s + 1`, the coefficient of `T_u` in `T_(w⁻¹)⁻¹` is
`(-1) ^ (ℓ(u) + ℓ(w)) v ^ (ℓ(u) - ℓ(w)) R(u, w)(v ^ 2)`. -/
theorem basisTw_repr_inverse_Tw_inv (u w : W) :
    (basisTw (T 1 - T (-1)) cs).repr (Ring.inverse (Tw (T 1 - T (-1)) cs w⁻¹)) u =
      (-1) ^ (cs.length u + cs.length w) * T ((cs.length u : ℤ) - cs.length w) *
        toLaurent (expand ℤ 2 (rPolynomial cs u w)) := by
  rw [← invCoeff, toLaurent_expand_rPolynomial, rCoeff]
  -- The two signs multiply to an even power of `-1`, and the two powers of `v` cancel.
  generalize cs.length u + cs.length w = k
  have hsign : (-1 : ℤ[T;T⁻¹]) ^ (k + k) = 1 := Even.neg_one_pow ⟨k, rfl⟩
  have hT : T ((cs.length u : ℤ) - cs.length w) * T ((cs.length w : ℤ) - cs.length u) =
      (1 : ℤ[T;T⁻¹]) := by
    rw [← T_add]; simp
  calc invCoeff cs u w = ((-1) ^ k * (-1) ^ k) *
        (T ((cs.length u : ℤ) - cs.length w) * T ((cs.length w : ℤ) - cs.length u)) *
          invCoeff cs u w := by
        rw [← pow_add, hsign, hT, one_mul, one_mul]
    _ = _ := by ring

/-- **Existence of the R-polynomials**: `CoxeterSystem.rPolynomial` satisfies the defining support,
normalization and right-descent conditions, for every choice of right descent. -/
theorem rConditions_rPolynomial : RConditions cs (rPolynomial cs) := by
  classical
  have hdesc : ∀ u w i, cs.IsRightDescent w i → cs.IsRightDescent u i →
      rPolynomial cs u w = rPolynomial cs (u * cs.simple i) (w * cs.simple i) :=
    fun u w i hw hu ↦ rPolynomial_eq_iff.mpr <| by
      rw [rCoeff_descent hw hu, toLaurent_expand_rPolynomial]
  have hasc : ∀ u w i, cs.IsRightDescent w i → ¬cs.IsRightDescent u i →
      rPolynomial cs u w = X * rPolynomial cs (u * cs.simple i) (w * cs.simple i) +
        (X - 1) * rPolynomial cs u (w * cs.simple i) :=
    fun u w i hw hu ↦ rPolynomial_eq_iff.mpr <| by
      simp [toLaurent_expand_rPolynomial, rCoeff_ascent hw hu]
  have hone : ∀ u, rPolynomial cs u 1 = if u = 1 then 1 else 0 := fun u ↦
    rPolynomial_eq_iff.mpr <| by rw [rCoeff_one]; split_ifs <;> simp
  refine ⟨fun u w huw ↦ ?_, fun w ↦ ?_, hdesc, hasc⟩
  · induction w using cs.induction_on_rightDescent generalizing u with
    | one =>
      have hu : u ≠ 1 := by rintro rfl; exact huw (cs.bruhatLE_refl 1)
      simp [hone, hu]
    | step w i hi ih =>
      have hws : ¬cs.BruhatLE u (w * cs.simple i) := fun h ↦
        huw (h.trans (cs.bruhatStep_mul_simple_of_isRightDescent i hi).bruhatLE)
      by_cases hu : cs.IsRightDescent u i
      · rw [hdesc u w i hi hu, ih]
        intro h
        refine huw ?_
        simpa using h.mul_simple_of_not_isRightDescent i
          (cs.isRightDescent_iff_not_isRightDescent_mul.mp hi)
      · rw [hasc u w i hi hu, ih _ hws, ih]
        · simp
        · exact fun h ↦ hws ((cs.bruhatStep_mul_simple i
            (cs.not_isRightDescent_iff.mp hu ▸ Nat.lt_succ_self _)).bruhatLE.trans h)
  · induction w using cs.induction_on_rightDescent with
    | one => simp [hone]
    | step w i hi ih => rw [hdesc w w i hi hi, ih]

/-- **Existence and uniqueness of the R-polynomials**: exactly one family of integer polynomials
satisfies the support, normalization and right-descent conditions `TauCeti.RConditions`. -/
theorem existsUnique_rConditions : ∃! R : W → W → ℤ[X], RConditions cs R :=
  ⟨rPolynomial cs, rConditions_rPolynomial cs, fun _ hR ↦ hR.eq (rConditions_rPolynomial cs)⟩

variable {cs}

/-- The diagonal R-polynomials are one. -/
@[simp]
theorem rPolynomial_self (w : W) : rPolynomial cs w w = 1 :=
  (rConditions_rPolynomial cs).diagonal w

/-- An R-polynomial vanishes exactly outside Bruhat order. -/
@[simp]
theorem rPolynomial_eq_zero_iff {u w : W} : rPolynomial cs u w = 0 ↔ ¬cs.BruhatLE u w :=
  (rConditions_rPolynomial cs).eq_zero_iff u w

/-- The R-polynomial from the identity to a simple reflection is `q - 1`. -/
@[simp]
theorem rPolynomial_one_simple (i : B) : rPolynomial cs 1 (cs.simple i) = X - 1 :=
  (rConditions_rPolynomial cs).one_simple i

/-- The R-polynomials with upper endpoint the identity. -/
theorem rPolynomial_one [DecidableEq W] (u : W) :
    rPolynomial cs u 1 = if u = 1 then 1 else 0 :=
  (rConditions_rPolynomial cs).apply_one u

/-- A common right descent cancels from both endpoints of an R-polynomial. -/
theorem rPolynomial_eq_of_isRightDescent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : cs.IsRightDescent u i) :
    rPolynomial cs u w = rPolynomial cs (u * cs.simple i) (w * cs.simple i) :=
  (rConditions_rPolynomial cs).descent u w i hw hu

/-- A right descent of the upper endpoint alone gives the two-term R-polynomial recursion. -/
theorem rPolynomial_eq_of_not_isRightDescent {u w : W} {i : B} (hw : cs.IsRightDescent w i)
    (hu : ¬cs.IsRightDescent u i) :
    rPolynomial cs u w = X * rPolynomial cs (u * cs.simple i) (w * cs.simple i) +
      (X - 1) * rPolynomial cs u (w * cs.simple i) :=
  (rConditions_rPolynomial cs).ascent u w i hw hu

/-- The R-polynomial from the identity to a reduced word `s t s`. -/
theorem rPolynomial_one_simple_mul_simple_mul_simple {i j : B}
    (hlen : cs.length (cs.simple i * cs.simple j * cs.simple i) = 3) :
    cs.rPolynomial 1 (cs.simple i * cs.simple j * cs.simple i) =
      X ^ 3 - 2 * X ^ 2 + 2 * X - 1 := by
  have hred : cs.IsReduced [i, j, i] := by
    simpa [IsReduced, wordProd_cons, mul_assoc] using hlen
  have hst : cs.length (cs.simple i * cs.simple j) = 2 := by
    simpa [wordProd_cons] using (hred.take 2).eq
  have hi : cs.IsRightDescent (cs.simple i * cs.simple j * cs.simple i) i := by
    simpa [wordProd_cons, mul_assoc] using hred.isRightDescent_wordProd_concat (ω := [i, j])
  have hj : cs.IsRightDescent (cs.simple i * cs.simple j) j := by
    simpa [wordProd_cons] using (hred.take 2).isRightDescent_wordProd_concat (ω := [i])
  have hji : ¬cs.BruhatLE (cs.simple j) (cs.simple i) := fun h => by
    simp [cs.simple_bruhatLE_simple_iff.mp h] at hst
  have hstne : ¬cs.BruhatLE (cs.simple i * cs.simple j) (cs.simple i) := by
    intro h
    have := h.length_le
    simp [hst] at this
  have hn : ¬cs.IsRightDescent (cs.simple i) j := by
    simp [IsRightDescent, hst]
  rw [rPolynomial_eq_of_not_isRightDescent hi (cs.not_isRightDescent_one i), one_mul,
    simple_mul_simple_cancel_right, rPolynomial_eq_of_not_isRightDescent hj hn,
    simple_mul_simple_cancel_right, rPolynomial_eq_of_not_isRightDescent hj
      (cs.not_isRightDescent_one j), one_mul, simple_mul_simple_cancel_right,
    rPolynomial_eq_zero_iff.mpr hji, rPolynomial_eq_zero_iff.mpr hstne]
  simp only [rPolynomial_self, rPolynomial_one_simple, mul_zero, zero_add, mul_one]
  ring

end CoxeterSystem

namespace TauCeti

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Any family satisfying `TauCeti.RConditions` is the family of R-polynomials. -/
theorem RConditions.eq_rPolynomial {R : W → W → ℤ[X]} (hR : RConditions cs R) :
    R = cs.rPolynomial :=
  hR.eq cs.rConditions_rPolynomial

end TauCeti
