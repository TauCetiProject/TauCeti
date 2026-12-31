/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.NumberTheory.LSeries.MonicPolynomial
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import TauCeti.RingTheory.AdjoinRoot.Minpoly
import TauCeti.RingTheory.AdjoinRoot.Trace

/-!
# The `L`-polynomial of an additive character sum

Let `ψ` be an additive character of a finite commutative ring `F` and `f ∈ F[X]`. For a monic
polynomial `g`, put

`μ_f(g) = ψ(Tr_{F[X]/(g)}(f))` (`AddChar.traceWeight ψ f g`),

the value of `ψ` at the trace of `f mod g`. Over a field in which `g` splits, that trace is
`∑_{g(α) = 0} f(α)`, so `μ_f(X - c) = ψ(f(c))` and `μ_f` is multiplicative on monic polynomials. Its
`L`-series `L(μ_f, T) = ∑_g μ_f(g) T ^ deg g` (`TauCeti.Polynomial.lSeries`) therefore has the
character sum `∑_x ψ(f(x))` as its coefficient of `T`. Here these facts are proved over any
commutative ring `F`, without roots, from the description of the trace through the characteristic
polynomial (`TauCeti.RingTheory.AdjoinRoot.Trace`).

When the degree `n` of `f` is prime to the characteristic and `ψ` is nontrivial, `L(μ_f, T)` is a
polynomial of degree less than `n`. Indeed, by Newton's identities, changing the coefficient of
`X ^ (e - n)` of a monic `g` of degree `e ≥ n` by `t` changes the trace of `f mod g` by
`-n f_n t` (`AdjoinRoot.trace_mk_sub_trace_mk`), so the sum of `μ_f` over the monic polynomials of
degree `e` is invariant under multiplication by `ψ(n f_n t)` for every `t`, and vanishes. Over a
finite commutative ring the hypothesis is that `x ↦ ψ(n f_n x)` is nontrivial. The polynomial
`L(μ_f, T)` is the one whose reciprocal roots control Weil's bound
`|∑_x ψ(f(x))| ≤ (n - 1) √q`.

## Main definitions

* `AddChar.traceWeight ψ f`: the function `g ↦ ψ(Tr_{F[X]/(g)}(f))` on `F[X]`.

## Main results

* `AddChar.extensionSum_traceWeight`: the lifted sum of `μ_f` over a finite extension `E` is
  `∑_{x ∈ E} ψ(Tr_{E/F}(f(x)))`.
* `AddChar.traceWeight_X_sub_C`: `μ_f(X - c) = ψ(f(c))`.
* `AddChar.isMonicMultiplicative_traceWeight`: `μ_f` is multiplicative on monic polynomials.
* `AddChar.traceWeight_minpoly_pow`: at the minimal polynomial `P` of an element `α` of an
  extension `E / F` of fields, `μ_f(P) ^ ([E : F] / deg P) = ψ(Tr_{E/F}(f(α)))`.
* `AddChar.coeff_one_lSeries_traceWeight`: the coefficient of `T` in `L(μ_f, T)` is
  `∑_x ψ(f(x))`.
* `AddChar.coeff_lSeries_traceWeight_eq_zero`: the coefficient sums of `L(μ_f, T)` vanish in every
  degree `e ≥ deg f` when `x ↦ ψ(n f_n x)` is nontrivial.
* `AddChar.exists_degree_lt_coe_eq_lSeries_traceWeight`: under the same hypothesis `L(μ_f, T)` is a
  polynomial of degree less than `deg f`; over a finite field,
  `AddChar.exists_degree_lt_coe_eq_lSeries_traceWeight_of_ne_one` asks only for `ψ ≠ 1` and
  `deg f` prime to the characteristic.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. U.S.A. 34 (1948), 204–207.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, Chapter 5, §4 (character sums with
  polynomial arguments and their `L`-functions).
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach*, Lecture Notes in
  Mathematics 536, Springer, 1976, Chapter II.
-/

public section

open Polynomial TauCeti.Polynomial Finset

namespace AddChar

section Weight

variable {F R : Type*} [CommRing F] [Monoid R]

/-- The function `μ_f(g) = ψ(Tr_{F[X]/(g)}(f))` on `F[X]`: the value of the additive character `ψ`
at the trace of `f mod g` in `AdjoinRoot g`. Its values at monic `g` are the ones that matter: they
make it multiplicative on monic polynomials (`AddChar.isMonicMultiplicative_traceWeight`), and
they are the terms of its `L`-series. -/
noncomputable def traceWeight (ψ : AddChar F R) (f g : F[X]) : R :=
  ψ (Algebra.trace F (AdjoinRoot g) (AdjoinRoot.mk g f))

/-- The defining formula of `AddChar.traceWeight`. -/
theorem traceWeight_apply (ψ : AddChar F R) (f g : F[X]) :
    ψ.traceWeight f g = ψ (Algebra.trace F (AdjoinRoot g) (AdjoinRoot.mk g f)) :=
  (rfl)

/-- `μ_f(X - c) = ψ(f(c))`. -/
@[simp]
theorem traceWeight_X_sub_C (ψ : AddChar F R) (f : F[X]) (c : F) :
    ψ.traceWeight f (X - C c) = ψ (f.eval c) := by
  simp [traceWeight_apply]

/-- `μ_f(1) = 1`: the algebra `AdjoinRoot 1` is zero. -/
@[simp]
theorem traceWeight_one (ψ : AddChar F R) (f : F[X]) : ψ.traceWeight f 1 = 1 := by
  rw [traceWeight_apply, AdjoinRoot.mk_eq_zero.2 (one_dvd f), map_zero, map_zero_eq_one]

/-- `μ_f(g h) = μ_f(g) μ_f(h)` for monic `g` and `h`. -/
theorem traceWeight_mul (ψ : AddChar F R) (f : F[X]) {g h : F[X]} (hg : g.Monic) (hh : h.Monic) :
    ψ.traceWeight f (g * h) = ψ.traceWeight f g * ψ.traceWeight f h := by
  rw [traceWeight_apply, AdjoinRoot.trace_mk_mul hg hh, map_add_eq_mul, traceWeight_apply,
    traceWeight_apply]

/-- `μ_f` is multiplicative on monic polynomials. -/
theorem isMonicMultiplicative_traceWeight (ψ : AddChar F R) (f : F[X]) :
    IsMonicMultiplicative (ψ.traceWeight f) :=
  isMonicMultiplicative_iff.2
    ⟨ψ.traceWeight_one f, fun _ _ hg hh ↦ ψ.traceWeight_mul f hg hh⟩

/-- At the minimal polynomial `P` of an element `α` of an extension of fields `E / F`,
`μ_f(P) ^ ([E : F] / deg P) = ψ(Tr_{E/F}(f(α)))`.
In infinite dimension the rank and trace vanish. For finite `E`, summing over `α ∈ E` gives
`TauCeti.Polynomial.lSeriesPowerSum (ψ.traceWeight f) [E : F]` on the left and the character sum
`∑_{α ∈ E} ψ(Tr_{E/F}(f(α)))` on the right. -/
theorem traceWeight_minpoly_pow {F E R : Type*} [Field F] [Field E] [Algebra F E]
    [Monoid R] (ψ : AddChar F R) (f : F[X]) (α : E) :
    ψ.traceWeight f (minpoly F α) ^ (Module.finrank F E / (minpoly F α).natDegree) =
      ψ (Algebra.trace F E (aeval α f)) := by
  by_cases hfin : FiniteDimensional F E
  swap
  · simp [Module.finrank_of_not_finite hfin, TauCeti.Algebra.trace_eq_zero_of_not_finite hfin]
  open IntermediateField in
  have hα : IsIntegral F α := .of_finite F α
  -- `f(α)` is the image of `f mod P` under `AdjoinRoot P ≅ F⟮α⟯`, and
  -- `[E : F⟮α⟯] = [E : F] / deg P`.
  have hy : aeval α f = algebraMap F⟮α⟯ E (aeval (AdjoinSimple.gen F α) f) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [traceWeight_apply, ← Algebra.trace_eq_of_algEquiv (adjoinRootEquivAdjoin F hα),
    IntermediateField.adjoinRootEquivAdjoin_mk,
    ← map_nsmul_eq_pow, finrank_div_natDegree_minpoly, hy,
    ← Algebra.trace_trace (R := F) (S := F⟮α⟯) (T := E), Algebra.trace_algebraMap,
    LinearMap.map_smul_of_tower]

/-- Changing the coefficient of `X ^ (e - n)`, `n = deg f`, of a monic polynomial of degree `e` by
`t` multiplies `μ_f` by `ψ(-n f_n t)`. -/
private theorem traceWeight_monicOfCoeff_add_single [Nontrivial F] (ψ : AddChar F R) (f : F[X])
    {e : ℕ} (hn : 0 < f.natDegree) (he : f.natDegree ≤ e) (c : Fin e → F) (t : F) :
    ψ.traceWeight f (monicOfCoeff (c + Pi.single ⟨e - f.natDegree, by omega⟩ t)) =
      ψ.traceWeight f (monicOfCoeff c) * ψ (-(f.natDegree * f.leadingCoeff * t)) := by
  set n := f.natDegree
  set i : Fin e := ⟨e - n, by omega⟩
  -- The coefficient of `X ^ (e - k)` of `monicOfCoeff c` is `c (e - k)`.
  have hcoeff (d : Fin e → F) {k : ℕ} (hk : 0 < k) (hke : k ≤ e) :
      (monicOfCoeff d).coeff (e - k) = d ⟨e - k, by omega⟩ :=
    coeff_monicOfCoeff d ⟨e - k, by omega⟩
  have hdeg : (monicOfCoeff (c + Pi.single i t)).natDegree = (monicOfCoeff c).natDegree := by
    simp
  have htr := AdjoinRoot.trace_mk_sub_trace_mk (monic_monicOfCoeff c)
    (monic_monicOfCoeff (c + Pi.single i t)) hdeg (n := n) (by simpa using he) le_rfl
    fun k hk hkn ↦ by
      rw [natDegree_monicOfCoeff, hcoeff _ hk (by omega), hcoeff _ hk (by omega), Pi.add_apply,
        Pi.single_eq_of_ne (by simp [i, Fin.ext_iff]; omega), add_zero]
  rw [natDegree_monicOfCoeff, hcoeff _ hn he, hcoeff _ hn he, Pi.add_apply, Pi.single_eq_same,
    add_sub_cancel_left, sub_eq_iff_eq_add] at htr
  rw [traceWeight_apply, htr, add_comm, map_add_eq_mul, traceWeight_apply, leadingCoeff, neg_mul,
    mul_assoc]

end Weight

section LSeries

/-- The coefficient of `T` in `L(μ_f, T)` is the character sum `∑_x ψ(f(x))`. -/
theorem coeff_one_lSeries_traceWeight {F R : Type*} [CommRing F] [Fintype F] [Semiring R]
    (ψ : AddChar F R) (f : F[X]) :
    PowerSeries.coeff 1 (lSeries (ψ.traceWeight f)) = ∑ x : F, ψ (f.eval x) := by
  rw [coeff_lSeries_eq_sum_monicOfCoeff, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) F).symm,
    ← Equiv.sum_comp (Equiv.neg F)]
  refine sum_congr rfl fun a _ ↦ ?_
  have hmonic : monicOfCoeff ((Equiv.funUnique (Fin 1) F).symm (-a)) = X - C a := by
    nontriviality F
    rw [← monicOfCoeff_coeff (monic_X_sub_C a) (natDegree_X_sub_C a)]
    congr 1
    ext i
    simp [Fin.eq_zero i]
  rw [Equiv.neg_apply, hmonic, traceWeight_X_sub_C]

variable {F R : Type*} [CommRing F] [Finite F] [CommSemiring R] [IsLeftCancelMulZero R]

/-- **The coefficient sums of `L(μ_f, T)` vanish from degree `deg f` on.** Let `n = deg f` and
suppose that the character `x ↦ ψ(n f_n x)` is nontrivial (over a field: `ψ ≠ 1`, `f ≠ 0` and `n`
prime to the characteristic). Then `∑_{g monic, deg g = e} ψ(Tr_{F[X]/(g)}(f)) = 0` for every
`e ≥ n`. -/
theorem coeff_lSeries_traceWeight_eq_zero {ψ : AddChar F R} {f : F[X]}
    (hψ : ψ.mulShift (f.natDegree * f.leadingCoeff) ≠ 1) {e : ℕ} (he : f.natDegree ≤ e) :
    PowerSeries.coeff e (lSeries (ψ.traceWeight f)) = 0 := by
  have := Fintype.ofFinite F
  have hn : 0 < f.natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hψ ?_
    rw [h, Nat.cast_zero, zero_mul, mulShift_zero]
  have : Nontrivial F := by
    refine not_subsingleton_iff_nontrivial.1 fun _ ↦ hψ ?_
    rw [Subsingleton.elim (_ * _ : F) 0, mulShift_zero]
  obtain ⟨x, hx⟩ := ne_one_iff.1 hψ
  rw [mulShift_apply] at hx
  rw [coeff_lSeries_eq_sum_monicOfCoeff]
  set S := ∑ c : Fin e → F, ψ.traceWeight f (monicOfCoeff c)
  -- Translating the coefficient of `X ^ (e - n)` by `-x` permutes the terms of `S` and multiplies
  -- every term by `ψ(n f_n x) ≠ 1`.
  have hshift : ∑ c : Fin e → F,
      ψ.traceWeight f (monicOfCoeff (c + Pi.single ⟨e - f.natDegree, by omega⟩ (-x))) = S :=
    Fintype.sum_equiv (Equiv.addRight _) _ (fun c ↦ ψ.traceWeight f (monicOfCoeff c))
      fun c ↦ by rw [Equiv.coe_addRight]
  have hS : S = S * ψ (f.natDegree * f.leadingCoeff * x) := by
    conv_lhs => rw [← hshift]
    simp only [traceWeight_monicOfCoeff_add_single ψ f hn he, mul_neg, neg_neg, S, sum_mul]
  exact eq_zero_of_mul_eq_self_right hx hS.symm

/-- **`L(μ_f, T)` is a polynomial of degree less than `deg f`** when the character
`x ↦ ψ(n f_n x)`, `n = deg f`, is nontrivial. -/
theorem exists_degree_lt_coe_eq_lSeries_traceWeight {ψ : AddChar F R} {f : F[X]}
    (hψ : ψ.mulShift (f.natDegree * f.leadingCoeff) ≠ 1) :
    ∃ P : R[X], P.degree < f.natDegree ∧ (P : PowerSeries R) = lSeries (ψ.traceWeight f) :=
  exists_degree_lt_coe_eq_lSeries _ fun _ he ↦ coeff_lSeries_traceWeight_eq_zero hψ he

end LSeries

/-- **`L(μ_f, T)` is a polynomial of degree less than `deg f`** over a finite field, for a
nontrivial additive character `ψ` and a polynomial `f` whose degree is nonzero in `F`, that is,
positive and prime to the characteristic. -/
theorem exists_degree_lt_coe_eq_lSeries_traceWeight_of_ne_one {F R : Type*} [Field F] [Finite F]
    [CommSemiring R] [IsLeftCancelMulZero R] {ψ : AddChar F R} (hψ : ψ ≠ 1) {f : F[X]}
    (hf : (f.natDegree : F) ≠ 0) :
    ∃ P : R[X], P.degree < f.natDegree ∧ (P : PowerSeries R) = lSeries (ψ.traceWeight f) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  exact exists_degree_lt_coe_eq_lSeries_traceWeight
    (IsPrimitive.of_ne_one hψ (mul_ne_zero hf (leadingCoeff_ne_zero.2 hf0)))

/-- Summing the weight over a finite extension `E` gives the character sum of the traces of
`f(x)`: `extensionSum E (ψ.traceWeight f) = ∑_{x ∈ E} ψ(Tr_{E/F}(f(x)))`. -/
theorem extensionSum_traceWeight {F R : Type*} [Field F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] [Semiring R] (ψ : AddChar F R) (f : F[X]) :
    TauCeti.Polynomial.extensionSum E (ψ.traceWeight f) =
      ∑ x : E, ψ (Algebra.trace F E (aeval x f)) := by
  simp only [TauCeti.Polynomial.extensionSum_def, traceWeight_minpoly_pow]

end AddChar
