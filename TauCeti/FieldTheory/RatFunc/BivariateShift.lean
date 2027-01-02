/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.MvPolynomial.Fin.Two.Specialization
import TauCeti.Algebra.MvPolynomial.Funext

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

* `TauCeti.RatFunc₂.polyShift_eq_taylor`: the shift of polynomials by `(s, t)` is the Taylor shift
  `MvPolynomial.taylor` at the point `(s, t)`.
* `TauCeti.RatFunc₂.polyShift_polyShift`, `TauCeti.RatFunc₂.eval_polyShift`: shifts of
  polynomials compose additively, and `P(n + s, k + t)` takes the value `P(x₀ + s, x₁ + t)` at `x`;
  at a point of `ℕ × ℤ` and for `s ∈ ℕ` this is `TauCeti.RatFunc₂.evalNK_polyShift`.
* `TauCeti.RatFunc₂.irreducible_polyShift_iff`: a shift of a polynomial is irreducible if and
  only if the polynomial is.
* `TauCeti.exists_evalNK_ne_zero`: over an integral domain of characteristic zero, a nonzero
  polynomial has a nonzero value on `ℕ × ℤ`.
* `TauCeti.RatFunc₂.polyShift_eq_zero_iff`: a shift of a polynomial vanishes only if the
  polynomial does.
* `TauCeti.RatFunc₂.polyShift_injective`: the shift of polynomials, followed by the embedding
  into rational functions, is injective.
* `TauCeti.RatFunc₂.shift_shift`, `TauCeti.RatFunc₂.shift_zero_zero`,
  `TauCeti.RatFunc₂.shift_bijective`: shifts compose additively, the shift `(0, 0)` is the
  identity, and every shift is bijective.
* `TauCeti.RatFunc₂.polyN_injective`, `TauCeti.RatFunc₂.shift_polyN`: `polyN` is injective, and
  the shift of a polynomial in `n` is `p(n + s)`; in particular it is invariant under the shifts
  in `k` (`TauCeti.RatFunc₂.shift_zero_polyN`).
* `TauCeti.RatFunc₂.shift_zero_one_shift_one_zero_mul_div`: for compatible shift quotients
  `u` and `v` with `h(n, k + 1) v = h`, the quotient `h(n + 1, k) u / h` is invariant under
  `k ↦ k + 1`.
* `TauCeti.RatFunc₂.exists_eq_polyN_div_of_shift_eq`: over an integral domain of characteristic
  zero, a rational function invariant under `k ↦ k + 1` is a quotient of polynomials in `n`.

## References

* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Texts and Monographs in Symbolic Computation,
  Springer, 2011, Section 5.2, pp. 90–94.

The shifts and the invariance theorem are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), files `COMB/Hypergeometric/ShiftRatio.lean` and
`COMB/Hypergeometric/ShiftInvariant.lean`. The proof of
`TauCeti.RatFunc₂.shift_zero_one_shift_one_zero_mul_div` is adapted from the same repository,
file `COMB/Hypergeometric/Telescoper.lean`.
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

/-- Over a domain of characteristic zero a nonzero polynomial has a nonzero value on `ℕ × ℤ`. -/
theorem exists_evalNK_ne_zero {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {D : MvPolynomial (Fin 2) K} (hD : D ≠ 0) :
    ∃ (n : ℕ) (k : ℤ), evalNK n k D ≠ 0 := by
  obtain ⟨x, -, hx⟩ := MvPolynomial.exists_natCast_eval_ne_zero_of_degreeOf_le hD fun _ ↦ le_rfl
  refine ⟨x 0, x 1, ?_⟩
  have he : ![(x 0 : K), ((x 1 : ℤ) : K)] = fun i ↦ (x i : K) := by
    ext i
    fin_cases i <;> simp
  rwa [evalNK, he]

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

/-- The shift by `(s, t)` is the Taylor shift `P ↦ P(X + a)` at `a = (s, t)`. -/
theorem polyShift_eq_taylor (s t : ℤ) : polyShift (K := K) s t = taylor ![(s : K), (t : K)] := by
  ext i : 2
  fin_cases i <;> simp [polyShift_def]

/-- The shift sends `n` to `n + s`. -/
@[simp]
theorem polyShift_X_zero (s t : ℤ) : polyShift (K := K) s t (X 0) = X 0 + C (s : K) := by
  simp [polyShift_eq_taylor]

/-- The shift sends `k` to `k + t`. -/
@[simp]
theorem polyShift_X_one (s t : ℤ) : polyShift (K := K) s t (X 1) = X 1 + C (t : K) := by
  simp [polyShift_eq_taylor]

/-- The value of a shifted polynomial: `P(n + s, k + t)` at `x` is `P(x₀ + s, x₁ + t)`. -/
theorem eval_polyShift (x : Fin 2 → K) (s t : ℤ) (P : MvPolynomial (Fin 2) K) :
    eval x (polyShift s t P) = eval ![x 0 + s, x 1 + t] P := by
  rw [polyShift_eq_taylor, eval_taylor]
  congr 2
  ext i
  fin_cases i <;> simp

/-- Shifts of polynomials compose additively. -/
theorem polyShift_comp_polyShift (s t s' t' : ℤ) :
    (polyShift (K := K) s t).comp (polyShift s' t') = polyShift (s + s') (t + t') :=
  AlgHom.ext fun P ↦ by simp [polyShift_eq_taylor, taylor_taylor]

/-- Shifts of polynomials compose additively. -/
@[simp]
theorem polyShift_polyShift (s t s' t' : ℤ) (P : MvPolynomial (Fin 2) K) :
    polyShift s t (polyShift s' t' P) = polyShift (s + s') (t + t') P := by
  rw [← polyShift_comp_polyShift, AlgHom.comp_apply]

/-- The shift `(0, 0)` of polynomials is the identity. -/
@[simp]
theorem polyShift_zero_zero (P : MvPolynomial (Fin 2) K) : polyShift 0 0 P = P := by
  have h : ![((0 : ℤ) : K), ((0 : ℤ) : K)] = 0 := by
    ext i
    fin_cases i <;> simp
  rw [polyShift_eq_taylor, h, taylor_zero]

/-- The shift by `(-s, -t)` undoes the shift by `(s, t)`. -/
theorem polyShift_neg_polyShift (s t : ℤ) (P : MvPolynomial (Fin 2) K) :
    polyShift (-s) (-t) (polyShift s t P) = P := by
  simpa [polyShift_eq_taylor] using taylor_neg_taylor ![(s : K), (t : K)] P

/-- If `Q` is associated to none of its shifts `Q(n + i, k)`, `i ≥ 1`, then no two of the
polynomials `Q(n + i, k)`, `i ∈ ℤ`, are associated. -/
theorem not_associated_polyShift {Q : MvPolynomial (Fin 2) K}
    (hshift : ∀ i : ℕ, i ≠ 0 → ¬Associated (polyShift i 0 Q) Q) {i j : ℤ} (hij : i ≠ j) :
    ¬Associated (polyShift i 0 Q) (polyShift j 0 Q) := by
  wlog hlt : j < i generalizing i j
  · exact fun ha ↦ this hij.symm (by omega) ha.symm
  refine fun ha ↦ hshift (i - j).toNat (by omega) ?_
  have h := ha.map (polyShift (-j) 0)
  rwa [polyShift_polyShift, polyShift_polyShift, add_zero, neg_add_cancel,
    polyShift_zero_zero, neg_add_eq_sub,
    ← Int.toNat_of_nonneg (sub_nonneg.2 hlt.le)] at h

/-- The shift of polynomials followed by the embedding into rational functions is injective;
this makes `RatFunc₂.shift` well defined. -/
theorem polyShift_injective (s t : ℤ) :
    Function.Injective ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
      (polyShift s t)) := by
  rw [polyShift_eq_taylor]
  exact (IsFractionRing.injective (MvPolynomial (Fin 2) K) (RatFunc₂ K)).comp
    (taylor_injective _)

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

/-- A shift of a polynomial vanishes only if the polynomial does. -/
@[simp]
theorem polyShift_eq_zero_iff {s t : ℤ} {P : MvPolynomial (Fin 2) K} :
    polyShift s t P = 0 ↔ P = 0 :=
  map_eq_zero_iff _ (Function.LeftInverse.injective (polyShift_neg_polyShift s t))

/-- The shifts of a polynomial are irreducible if and only if the polynomial is. -/
@[simp]
theorem irreducible_polyShift_iff {s t : ℤ}
    {Q : MvPolynomial (Fin 2) K} : Irreducible (polyShift s t Q) ↔ Irreducible Q := by
  rw [polyShift_eq_taylor, irreducible_taylor_iff]

/-- The value of a shifted polynomial at a point of `ℕ × ℤ`: `P(n + s, k + t)` at `(n, k)` is
`P` at `(n + s, k + t)`, for `s : ℕ` and `t : ℤ`. -/
theorem evalNK_polyShift (n : ℕ) (k : ℤ) (s : ℕ) (t : ℤ) (P : MvPolynomial (Fin 2) K) :
    evalNK n k (polyShift s t P) = evalNK (n + s) (k + t) P := by
  simp only [evalNK, eval_polyShift, Nat.cast_add, Int.cast_add, Int.cast_natCast,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The value of `P(n, k + 1)` at `(n, k)` is the value of `P` at `(n, k + 1)`. -/
theorem evalNK_polyShift_zero_one (n : ℕ) (k : ℤ) (P : MvPolynomial (Fin 2) K) :
    evalNK n k (polyShift 0 1 P) = evalNK n (k + 1) P := by
  simpa using evalNK_polyShift n k 0 1 P

end CommRing

section IsDomain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- The shift `R(n, k) ↦ R(n + s, k + t)` of rational functions. -/
noncomputable def shift (s t : ℤ) : RatFunc₂ K →ₐ[K] RatFunc₂ K :=
  IsFractionRing.liftAlgHom (polyShift_injective s t)

/-- The defining formula of `shift`. -/
theorem shift_def (s t : ℤ) :
    shift (K := K) s t = IsFractionRing.liftAlgHom (polyShift_injective s t) := (rfl)

/-- The shift of rational functions extends the shift of polynomials. -/
@[simp]
theorem shift_algebraMap (s t : ℤ) (P : MvPolynomial (Fin 2) K) :
    shift s t (algebraMap _ (RatFunc₂ K) P) = algebraMap _ (RatFunc₂ K) (polyShift s t P) := by
  simp [shift_def, IsFractionRing.liftAlgHom_apply]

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

/-- A polynomial in `n` alone is invariant under the shifts in `k`. Not `@[simp]`: `simp` proves
it from `TauCeti.RatFunc₂.shift_polyN`. -/
theorem shift_zero_polyN (t : ℤ) (p : Polynomial K) : shift 0 t (polyN p) = polyN p := by
  simp

/-- A rational function fixed by `k ↦ k + 1` is fixed by `k ↦ k + i` for every `i : ℕ`. -/
theorem shift_zero_natCast_of_shift_eq {r : RatFunc₂ K} (hr : shift 0 1 r = r) (i : ℕ) :
    shift 0 i r = r := by
  induction i with
  | zero => exact shift_zero_zero r
  | succ i ih =>
    -- Shift by `i`, then by `1`.
    have h := shift_shift (K := K) 0 1 0 i r
    rw [ih, hr, add_zero, add_comm (1 : ℤ)] at h
    rw [Nat.cast_succ]
    exact h.symm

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

/-- For compatible shift quotients `u` and `v`, if `h(n, k + 1) v = h`, then
`h(n + 1, k) u / h` is invariant under `k ↦ k + 1`. -/
theorem shift_zero_one_shift_one_zero_mul_div {u v h : RatFunc₂ K}
    (huv : shift 0 1 u * v = shift 1 0 v * u) (hh : shift 0 1 h * v = h) :
    shift 0 1 (shift 1 0 h * u / h) = shift 1 0 h * u / h := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have hA : shift 0 1 h ≠ 0 := fun hA ↦ h0 (by rw [← hh, hA, zero_mul])
  have hcomm : shift 0 1 (shift 1 0 h) =
      shift 1 0 (shift 0 1 h) := by
    rw [shift_shift, shift_shift, add_comm (0 : ℤ), add_comm (1 : ℤ)]
  have e1 := congrArg (shift 1 0) hh
  rw [map_mul] at e1
  rw [map_div₀, map_mul, hcomm, div_eq_div_iff hA h0, ← e1]
  linear_combination (-(shift 1 0 (shift 0 1 h) *
      shift 0 1 u)) * hh +
    shift 1 0 (shift 0 1 h) * shift 0 1 h * huv

/-- Over an integral domain of characteristic zero, a rational function `r(n, k)` with
`r(n, k + 1) = r(n, k)` is a quotient `p(n) / q(n)` of polynomials in `n` alone. -/
theorem exists_eq_polyN_div_of_shift_eq [CharZero K] {r : RatFunc₂ K} (hr : shift 0 1 r = r) :
    ∃ p q : Polynomial K, q ≠ 0 ∧ r = polyN p / polyN q := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) K) r
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  -- `g` does not vanish at some point `x`, so its specialization `g(·, x₁)` is nonzero.
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hg0
  have hpt : ![x 0, x 1] = x := FinVec.etaExpand_eq x
  have hq : aeval ![Polynomial.X, Polynomial.C (x 1)] g ≠ 0 := fun h ↦ hx <| by
    rw [← hpt, ← eval_aeval_X_C, h, Polynomial.eval_zero]
  refine ⟨aeval ![Polynomial.X, Polynomial.C (x 1)] f, _, hq, ?_⟩
  rw [div_eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hg0)
    ((map_ne_zero_iff _ polyN_injective).2 hq), polyN_apply, polyN_apply, ← map_mul, ← map_mul,
    mul_aeval_eq_of_eval_mul_eval_eq (eval_mul_eval_eq_of_shift_eq hr)]

end IsDomain

end RatFunc₂

end TauCeti
