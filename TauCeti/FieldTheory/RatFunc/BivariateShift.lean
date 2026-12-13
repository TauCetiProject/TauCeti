/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.MvPolynomial.Fin.Two.Specialization

/-!
# Rational functions of two variables and their shifts

Bivariate polynomials over a commutative ring `K` are `MvPolynomial (Fin 2) K`, with `n = X 0`
and `k = X 1`, and rational functions of `n, k` form `TauCeti.RatFunc₂ K`, the fraction ring of
`MvPolynomial (Fin 2) K` (a field when `K` is an integral domain). This file defines the shift
`R(n, k) ↦ R(n + s, k + t)` for `s t : ℤ`, first of polynomials and then, over an integral
domain, of rational functions, and shows that the shifts compose additively, so that every shift
of rational functions is an automorphism. Over an
integral domain of characteristic zero, a rational function with `r(n, k + 1) = r(n, k)` is a
quotient `p(n) / q(n)` of polynomials in `n` alone.

## Main definitions

* `TauCeti.RatFunc₂ K`: the rational functions of `n = X 0` and `k = X 1`.
* `TauCeti.RatFunc₂.polyShift s t`: the shift `P(n, k) ↦ P(n + s, k + t)` of polynomials.
* `TauCeti.RatFunc₂.shift s t`: the shift `R(n, k) ↦ R(n + s, k + t)` of rational functions.
* `TauCeti.RatFunc₂.polyN p`: a polynomial `p(n)` in `n` alone, as a rational function.
* `TauCeti.evalNK n k P`: the value `P(n, k)` of a bivariate polynomial at `(n, k) : ℕ × ℤ`.

## Main results

* `TauCeti.RatFunc₂.polyShift_polyShift`, `TauCeti.RatFunc₂.eval_polyShift`: shifts of
  polynomials compose additively, and `P(n + s, k + t)` takes the value `P(x₀ + s, x₁ + t)` at `x`.
* `TauCeti.RatFunc₂.polyShift_injective`: the shift of polynomials, followed by the embedding
  into rational functions, is injective.
* `TauCeti.RatFunc₂.shift_shift`, `TauCeti.RatFunc₂.shift_zero_zero`,
  `TauCeti.RatFunc₂.shift_bijective`: shifts compose additively, the shift `(0, 0)` is the
  identity, and every shift is bijective.
* `TauCeti.RatFunc₂.polyN_injective`, `TauCeti.RatFunc₂.shift_polyN`: `polyN` is injective, and
  the shift of a polynomial in `n` is `p(n + s)`.
* `TauCeti.RatFunc₂.exists_eq_polyN_div_of_shift_eq`: over an integral domain of characteristic
  zero, a rational function invariant under `k ↦ k + 1` is a quotient of polynomials in `n`.

## References

* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, Section 5.2, pp. 90–94.

The shifts and the invariance theorem are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), files `COMB/Hypergeometric/ShiftRatio.lean` and
`COMB/Hypergeometric/ShiftInvariant.lean`.
-/

public section

namespace TauCeti

/-- The rational functions `R(n, k)` of `n = X 0` and `k = X 1` over `K`: the fraction ring of
the bivariate polynomials `MvPolynomial (Fin 2) K`, a field when `K` is an integral domain. -/
abbrev RatFunc₂ (K : Type*) [CommRing K] : Type _ := FractionRing (MvPolynomial (Fin 2) K)

/-- The value `P(n, k)` of a bivariate polynomial at `(n, k) : ℕ × ℤ`, where `n = X 0` and
`k = X 1`. -/
abbrev evalNK {K : Type*} [CommRing K] (n : ℕ) (k : ℤ) (P : MvPolynomial (Fin 2) K) : K :=
  MvPolynomial.eval ![(n : K), (k : K)] P

namespace RatFunc₂

open MvPolynomial

section CommRing

variable {K : Type*} [CommRing K]

/-- The shift `P(n, k) ↦ P(n + s, k + t)` of bivariate polynomials. -/
noncomputable def polyShift (s t : ℤ) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 + C (s : K), X 1 + C (t : K)]

/-- The defining formula of `polyShift`. -/
theorem polyShift_def (s t : ℤ) :
    polyShift (K := K) s t = aeval ![X 0 + C (s : K), X 1 + C (t : K)] := (rfl)

/-- The shift sends `n` to `n + s`. -/
@[simp]
theorem polyShift_X_zero (s t : ℤ) : polyShift (K := K) s t (X 0) = X 0 + C (s : K) := by
  simp [polyShift_def]

/-- The shift sends `k` to `k + t`. -/
@[simp]
theorem polyShift_X_one (s t : ℤ) : polyShift (K := K) s t (X 1) = X 1 + C (t : K) := by
  simp [polyShift_def]

/-- The value of a shifted polynomial: `P(n + s, k + t)` at `x` is `P(x₀ + s, x₁ + t)`. -/
theorem eval_polyShift (x : Fin 2 → K) (s t : ℤ) (P : MvPolynomial (Fin 2) K) :
    eval x (polyShift s t P) = eval ![x 0 + s, x 1 + t] P := by
  rw [← aeval_eq_eval, ← aeval_eq_eval, polyShift_def, comp_aeval_apply]
  refine congrArg (fun v ↦ aeval v P) (funext fun i ↦ ?_)
  fin_cases i <;> simp

/-- Shifts of polynomials compose additively. -/
theorem polyShift_comp_polyShift (s t s' t' : ℤ) :
    (polyShift (K := K) s t).comp (polyShift s' t') = polyShift (s + s') (t + t') := by
  ext i : 2
  fin_cases i <;> simp [add_assoc]

/-- Shifts of polynomials compose additively. -/
@[simp]
theorem polyShift_polyShift (s t s' t' : ℤ) (P : MvPolynomial (Fin 2) K) :
    polyShift s t (polyShift s' t' P) = polyShift (s + s') (t + t') P := by
  rw [← polyShift_comp_polyShift, AlgHom.comp_apply]

/-- The shift `(0, 0)` of polynomials is the identity. -/
@[simp]
theorem polyShift_zero_zero (P : MvPolynomial (Fin 2) K) : polyShift 0 0 P = P := by
  have h : polyShift (K := K) 0 0 = AlgHom.id K _ := by
    ext i : 2
    fin_cases i <;> simp
  rw [h, AlgHom.id_apply]

/-- The shift by `(-s, -t)` undoes the shift by `(s, t)`. -/
theorem polyShift_neg_polyShift (s t : ℤ) (P : MvPolynomial (Fin 2) K) :
    polyShift (-s) (-t) (polyShift s t P) = P := by
  simp

/-- The shift of polynomials followed by the embedding into rational functions is injective;
this makes `RatFunc₂.shift` well defined. -/
theorem polyShift_injective (s t : ℤ) :
    Function.Injective ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
      (polyShift s t)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
    (Function.LeftInverse.injective (polyShift_neg_polyShift s t))

/-- The shift of a polynomial `p(n)` in `n` alone is `p(n + s)`. -/
@[simp]
theorem polyShift_toMvPolynomial (s t : ℤ) (p : Polynomial K) :
    polyShift s t (p.toMvPolynomial (0 : Fin 2)) =
      (p.comp (Polynomial.X + Polynomial.C (s : K))).toMvPolynomial (0 : Fin 2) := by
  have h : (polyShift (K := K) s t).comp (Polynomial.toMvPolynomial (0 : Fin 2)) =
      (Polynomial.toMvPolynomial (0 : Fin 2)).comp
        (Polynomial.aeval (Polynomial.X + Polynomial.C (s : K))) :=
    Polynomial.algHom_ext (by simp)
  rw [Polynomial.comp_eq_aeval, ← AlgHom.comp_apply, h, AlgHom.comp_apply]

/-- A polynomial `p(n)` in `n` alone, as a rational function of `n, k`. -/
noncomputable def polyN : Polynomial K →ₐ[K] RatFunc₂ K :=
  (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
    (Polynomial.toMvPolynomial (0 : Fin 2))

/-- The defining formula of `polyN`. -/
theorem polyN_def : polyN (K := K) =
    (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
      (Polynomial.toMvPolynomial (0 : Fin 2)) := (rfl)

/-- `polyN p` is the image of `p(X 0)`. -/
theorem polyN_apply (p : Polynomial K) :
    polyN p = algebraMap _ (RatFunc₂ K) (p.toMvPolynomial (0 : Fin 2)) := by
  rw [polyN_def, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']

/-- The variable of `polyN` is `n = X 0`. -/
@[simp]
theorem polyN_X :
    polyN (Polynomial.X : Polynomial K) =
      algebraMap (MvPolynomial (Fin 2) K) (RatFunc₂ K) (X 0) := by
  rw [polyN_apply, Polynomial.toMvPolynomial_X]

/-- A polynomial in `n` is determined by its image as a rational function. -/
theorem polyN_injective : Function.Injective (polyN (K := K)) := by
  rw [polyN_def, AlgHom.coe_comp]
  exact (IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
    (Polynomial.toMvPolynomial_injective 0)

end CommRing

section IsDomain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The shift `R(n, k) ↦ R(n + s, k + t)` of rational functions. -/
noncomputable def shift (s t : ℤ) : RatFunc₂ K →ₐ[K] RatFunc₂ K :=
  IsFractionRing.liftAlgHom (polyShift_injective s t)

/-- The shift of rational functions extends the shift of polynomials. -/
@[simp]
theorem shift_algebraMap (s t : ℤ) (P : MvPolynomial (Fin 2) K) :
    shift s t (algebraMap _ (RatFunc₂ K) P) = algebraMap _ (RatFunc₂ K) (polyShift s t P) := by
  rw [shift, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']

/-- Shifts of rational functions compose additively. -/
@[simp]
theorem shift_shift (s t s' t' : ℤ) (x : RatFunc₂ K) :
    shift s t (shift s' t' x) = shift (s + s') (t + t') x := by
  obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) x
  simp only [map_div₀, shift_algebraMap, polyShift_polyShift]

/-- The shift `(0, 0)` of rational functions is the identity. -/
@[simp]
theorem shift_zero_zero (x : RatFunc₂ K) : shift 0 0 x = x := by
  obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) x
  simp only [map_div₀, shift_algebraMap, polyShift_zero_zero]

/-- Every shift of rational functions is bijective, with inverse the opposite shift. -/
theorem shift_bijective (s t : ℤ) : Function.Bijective (shift (K := K) s t) := by
  refine Function.bijective_iff_has_inverse.2 ⟨shift (-s) (-t), fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp

/-- The shift of a polynomial in `n` is `p(n + s)`. -/
@[simp]
theorem shift_polyN (s t : ℤ) (p : Polynomial K) :
    shift s t (polyN p) = polyN (p.comp (Polynomial.X + Polynomial.C (s : K))) := by
  rw [polyN_apply, polyN_apply, shift_algebraMap, polyShift_toMvPolynomial]

/-- A rational function fixed by `k ↦ k + 1` is fixed by `k ↦ k + i` for every `i : ℕ`. -/
theorem shift_zero_natCast_of_shift_eq {r : RatFunc₂ K} (hr : shift 0 1 r = r) (i : ℕ) :
    shift 0 i r = r := by
  induction i with
  | zero => exact shift_zero_zero r
  | succ i ih => rw [Nat.cast_succ, add_comm, ← zero_add (0 : ℤ), ← shift_shift, ih, hr]

/-- If `f / g` is fixed by `k ↦ k + 1`, then `f(a, b + i) g(a, b) = f(a, b) g(a, b + i)` for every
`i : ℕ`. -/
private theorem eval_mul_eval_eq_of_shift_eq {f g : MvPolynomial (Fin 2) K}
    (hr : shift 0 1 (algebraMap _ (RatFunc₂ K) f / algebraMap _ _ g) =
      algebraMap _ (RatFunc₂ K) f / algebraMap _ _ g) (i : ℕ) (a b : K) :
    eval ![a, b + i] f * eval ![a, b] g = eval ![a, b] f * eval ![a, b + i] g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K)
  have h := shift_zero_natCast_of_shift_eq hr i
  have hsg : algebraMap _ (RatFunc₂ K) (polyShift 0 i g) ≠ 0 := by
    simpa using (map_ne_zero_iff _ (polyShift_injective (K := K) 0 i)).2 hg
  rw [map_div₀, shift_algebraMap, shift_algebraMap,
    div_eq_div_iff hsg ((map_ne_zero_iff _ hinj).2 hg), ← map_mul, ← map_mul] at h
  simpa [eval_polyShift] using congrArg (eval ![a, b]) (hinj h)

/-- Over an integral domain of characteristic zero: if `f(a, b + i) g(a, b) = f(a, b) g(a, b + i)`
for all `a, b` and `i : ℕ`, then `f(n, k) g(n, m) = f(n, m) g(n, k)` as polynomials. This is the
step of the proof of `exists_eq_polyN_div_of_shift_eq` after the evaluation of the invariance. -/
private theorem mul_aeval_eq_of_eval_mul_eval_eq [CharZero K] {f g : MvPolynomial (Fin 2) K}
    (h : ∀ (i : ℕ) (a b : K),
      eval ![a, b + i] f * eval ![a, b] g = eval ![a, b] f * eval ![a, b + i] g) (m : K) :
    f * (aeval ![Polynomial.X, Polynomial.C m] g).toMvPolynomial (0 : Fin 2) =
      (aeval ![Polynomial.X, Polynomial.C m] f).toMvPolynomial (0 : Fin 2) * g := by
  refine MvPolynomial.funext fun y ↦ ?_
  -- `U(k) = f(y₀, k) g(y₀, m) - f(y₀, m) g(y₀, k)` vanishes at `m + i` for every `i : ℕ`
  have hU : aeval ![Polynomial.C (y 0), Polynomial.X] f * Polynomial.C (eval ![y 0, m] g) -
      Polynomial.C (eval ![y 0, m] f) * aeval ![Polynomial.C (y 0), Polynomial.X] g = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (fun _ _ hij ↦ Nat.cast_injective (add_left_cancel hij) : Function.Injective
        fun i : ℕ ↦ m + i) fun i ↦ by
      simp [Polynomial.IsRoot, eval_aeval_C_X, h i (y 0) m]
  have hy := congrArg (Polynomial.eval (y 1)) hU
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_aeval_C_X,
    Polynomial.eval_zero, sub_eq_zero] at hy
  have hpt : y = ![y 0, y 1] := by ext i; fin_cases i <;> simp
  rw [← hpt] at hy
  rw [map_mul, map_mul, eval_toMvPolynomial, eval_toMvPolynomial, eval_aeval_X_C, eval_aeval_X_C,
    hy]

/-- Over an integral domain of characteristic zero, a rational function `r(n, k)` with
`r(n, k + 1) = r(n, k)` is a quotient `p(n) / q(n)` of polynomials in `n` alone. -/
theorem exists_eq_polyN_div_of_shift_eq [CharZero K] {r : RatFunc₂ K} (hr : shift 0 1 r = r) :
    ∃ p q : Polynomial K, q ≠ 0 ∧ r = polyN p / polyN q := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) r
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  obtain ⟨x, hx⟩ : ∃ x, eval x g ≠ 0 := by
    by_contra! h
    exact hg0 (MvPolynomial.funext fun x ↦ by simpa using h x)
  -- `g(x₀, ·)` is a nonzero polynomial, so it does not vanish at some natural number `m`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, eval ![x 0, (m : K)] g ≠ 0 := by
    by_contra! h
    have h0 : aeval ![Polynomial.C (x 0), Polynomial.X] g = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
        Nat.cast_injective fun i : ℕ ↦ by simp [Polynomial.IsRoot, eval_aeval_C_X, h i]
    refine hx ?_
    have hpt : x = ![x 0, x 1] := by ext i; fin_cases i <;> simp
    rw [hpt, ← eval_aeval_C_X, h0, Polynomial.eval_zero]
  have hq : aeval ![Polynomial.X, Polynomial.C (m : K)] g ≠ 0 := fun h ↦ hm <| by
    rw [← eval_aeval_X_C, h, Polynomial.eval_zero]
  refine ⟨aeval ![Polynomial.X, Polynomial.C (m : K)] f, _, hq, ?_⟩
  rw [div_eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hg0)
    ((map_ne_zero_iff _ polyN_injective).2 hq), polyN_apply, polyN_apply, ← map_mul, ← map_mul,
    mul_aeval_eq_of_eval_mul_eval_eq (eval_mul_eval_eq_of_shift_eq hr)]

end IsDomain

end RatFunc₂

end TauCeti
