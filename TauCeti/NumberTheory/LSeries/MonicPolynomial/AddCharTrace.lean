/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.NumberTheory.LSeries.MonicPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.RingTheory.AdjoinRoot.Trace

/-!
# The `L`-polynomial of an additive character sum

For a finite field `F`, an additive character `ψ` and a polynomial `f`, assign each monic `g`
the weight `ψ(Tr(f mod g))`. This weight is multiplicative. If `ψ` is nontrivial and
`n = deg f` is nonzero in `F`, its `L`-series is a polynomial of degree less than `n`.

For `d ≥ n`, translating the coefficient of degree `d - n` permutes the monic moduli of
degree `d` and multiplies every weight by the same character value. Choosing this value
different from one forces the coefficient sum to vanish.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Chapter 5, Exponential sums.
-/

public section

open Finset Polynomial IntermediateField
open scoped Polynomial IntermediateField

namespace TauCeti.Polynomial

variable {R T : Type*} [CommRing R] [Monoid T]

/-- The weight of a monic modulus `g` obtained by applying `ψ` to the trace of `f` in
`R[X]/(g)`. Its values on monic polynomials define an `L`-series. -/
noncomputable def addCharTrace (ψ : AddChar R T) (f g : R[X]) : T :=
  ψ (Algebra.trace R (AdjoinRoot g) (AdjoinRoot.mk g f))

/-- The value of the trace character on an arbitrary modulus. -/
theorem addCharTrace_apply (ψ : AddChar R T) (f g : R[X]) :
    addCharTrace ψ f g = ψ (Algebra.trace R (AdjoinRoot g) (AdjoinRoot.mk g f)) := by
  rw [addCharTrace]

/-- The trace character is multiplicative on all monic polynomials. -/
theorem isMonicMultiplicative_addCharTrace (ψ : AddChar R T) (f : R[X]) :
    IsMonicMultiplicative (addCharTrace ψ f) := by
  rw [isMonicMultiplicative_iff]
  constructor
  · rw [addCharTrace, AdjoinRoot.trace_mk_eq_trace_aeval_companion monic_one, Matrix.trace]
    simp [natDegree_one]
  · intro g h hg hh
    simp [addCharTrace, AdjoinRoot.trace_mk_mul_modulus hg hh, AddChar.map_add_eq_mul]

/-- A linear modulus gives the original additive character evaluated at `f(a)`. -/
@[simp] theorem addCharTrace_X_sub_C (ψ : AddChar R T) (f : R[X]) (a : R) :
    addCharTrace ψ f (X - C a) = ψ (f.eval a) := by
  rw [addCharTrace, AdjoinRoot.trace_mk_X_sub_C]

/-- For a nontrivial character and `deg f` nonzero in the base field, the coefficient sums
vanish from degree `deg f` on. -/
theorem coeff_lSeries_addCharTrace_eq_zero {F K : Type*} [Field F] [Finite F] [Semiring K]
    [IsRightCancelMulZero K] {ψ : AddChar F K} (hψ : ψ ≠ 1) {f : F[X]} (hn : (f.natDegree : F) ≠ 0)
    {d : ℕ} (hd : f.natDegree ≤ d) : PowerSeries.coeff d (lSeries (addCharTrace ψ f)) = 0 := by
  classical
  let := Fintype.ofFinite F
  have hpos : 0 < f.natDegree := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  have hcoef := mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)) hn
  obtain ⟨x, hx⟩ : ∃ x : F, ψ x ≠ 1 := by
    by_contra! h
    exact hψ (by ext x; simpa using h x)
  let a := -x / (f.leadingCoeff * f.natDegree)
  let j : Fin d := ⟨d - f.natDegree, by omega⟩
  rw [coeff_lSeries_eq_sum_monicOfCoeff]
  by_contra hs
  apply hx
  apply mul_right_cancel₀ hs
  rw [one_mul, mul_sum, ← Equiv.sum_comp (Equiv.addRight (Pi.single j a))
    fun c : Fin d → F ↦ addCharTrace ψ f (monicOfCoeff c)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Equiv.coe_addRight, monicOfCoeff_add_single, addCharTrace, addCharTrace,
    ← AddChar.map_add_eq_mul]
  have he := AdjoinRoot.trace_mk_add_monomial_modulus (monic_monicOfCoeff c) hpos
    (by simpa using hd) a
  rw [natDegree_monicOfCoeff] at he
  rw [he]
  congr 1
  have ha : (f.leadingCoeff * (f.natDegree : F)) * a = -x := by
    dsimp only [a]
    exact mul_div_cancel₀ (-x) hcoef
  rw [ha, sub_neg_eq_add, add_comm]

/-- The additive character sum has an `L`-polynomial of degree strictly less than `deg f`. -/
theorem exists_degree_lt_coe_eq_lSeries_addCharTrace {F K : Type*} [Field F] [Finite F] [Semiring K]
    [IsRightCancelMulZero K] {ψ : AddChar F K} (hψ : ψ ≠ 1) {f : F[X]}
    (hn : (f.natDegree : F) ≠ 0) :
    ∃ P : K[X], P.degree < f.natDegree ∧ (P : PowerSeries K) = lSeries (addCharTrace ψ f) :=
  exists_degree_lt_coe_eq_lSeries _ fun _ hd ↦ coeff_lSeries_addCharTrace_eq_zero hψ hn hd

/-- A minimal polynomial contributes the trace-lifted value at `x`, with multiplicity
`[E : F] / deg (minpoly F x)`. In an infinite extension both sides are the character at zero. -/
theorem addCharTrace_minpoly_pow {F E T : Type*} [Field F] [Field E] [Algebra F E]
    [Monoid T] (ψ : AddChar F T) (f : F[X]) (x : E) :
    addCharTrace ψ f (minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree) =
      ψ (Algebra.trace F E (aeval x f)) := by
  by_cases h : FiniteDimensional F E
  swap
  · have htr : Algebra.trace F E = 0 := Algebra.trace_eq_zero_of_not_exists_basis F <| by
      rintro ⟨s, ⟨b⟩⟩
      exact h b.finiteDimensional_of_finite
    simp [Module.finrank_of_not_finite h, htr]
  let e := IntermediateField.adjoinRootEquivAdjoin F (Algebra.IsIntegral.isIntegral x)
  let y := aeval (AdjoinSimple.gen F x) f
  have hey : e (AdjoinRoot.mk (minpoly F x) f) = y := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
    rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]
  have hy : algebraMap F⟮x⟯ E y = aeval x f := by
    exact (aeval_algHom_apply F⟮x⟯.val (AdjoinSimple.gen F x) f).symm
  have he := Algebra.trace_eq_of_algEquiv e (AdjoinRoot.mk (minpoly F x) f)
  have hd : Module.finrank F E / (minpoly F x).natDegree = Module.finrank F⟮x⟯ E := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      ← Module.finrank_mul_finrank F F⟮x⟯ E, Nat.mul_div_cancel_left _ Module.finrank_pos]
  rw [addCharTrace, hd, ← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [← hy, ← Algebra.trace_trace (R := F) (S := F⟮x⟯) (T := E) (algebraMap F⟮x⟯ E y),
    Algebra.trace_algebraMap, map_nsmul]
  rw [← hey, he]

end TauCeti.Polynomial
