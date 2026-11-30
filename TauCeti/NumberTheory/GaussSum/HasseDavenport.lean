/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaussSum.Canonical
public import TauCeti.NumberTheory.LSeries.MonicPolynomial
public import TauCeti.NumberTheory.MulChar.LiftNorm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# The Hasse–Davenport lifting relation for Gauss sums

For a finite extension `E / F` of finite fields of degree `n = [E : F]`, a multiplicative
character `χ` of `F` and an additive character `ψ` of `F` with values in an integral domain `R`,
the Hasse–Davenport lifting relation states that

`-g(χ ∘ N_{E/F}, ψ ∘ Tr_{E/F}) = (-g(χ, ψ)) ^ n`,

provided `χ` and `ψ` are not both trivial (`TauCeti.hasseDavenport_lift`). Over `ℂ` with the
canonical additive character `ψ_F` (`TauCeti.FiniteField.stdAddChar`), which is always nontrivial
and lifts to `ψ_E`, this reads `-(χ.liftNorm E).gauss = (-χ.gauss) ^ [E : F]` for every
multiplicative character `χ`, including the trivial one (`MulChar.gauss_liftNorm`).

The proof is Ireland–Rosen's polynomial `L`-series argument. Define the monic-polynomial weight

`λ(g) = χ((-1) ^ deg g · g(0)) · ψ(-nextCoeff g)`

(`MulChar.hasseDavenportWeight`). Over any commutative ring `F`, `λ` is multiplicative on monic
polynomials (`MulChar.isMonicMultiplicative_hasseDavenportWeight`). The degree-`1` coefficient of
`L(λ, T)` is `g(χ, ψ)` (`MulChar.coeff_lSeries_hasseDavenportWeight_one`), and for `d ≥ 2` the
degree-`d` coefficient factors as `(#F) ^ (d - 2) · (∑_a χ a) · (∑_b ψ b)`
(`MulChar.coeff_lSeries_hasseDavenportWeight_of_two_le`), which vanishes over an integral domain `R`
whenever `χ ≠ 1 ∨ ψ ≠ 1`. Thus `L(λ, T) = 1 + g(χ, ψ) T`
(`TauCeti.lSeries_hasseDavenportWeight_eq`). On the other hand, for every `α ∈ E`, evaluating
`λ(minpoly F α) ^ ([E : F] / deg(minpoly F α))` via `Algebra.norm_eq_norm_adjoin` and
`trace_eq_finrank_mul_minpoly_nextCoeff` gives `(χ ∘ N_{E/F})(α) · (ψ ∘ Tr_{E/F})(α)`, so
`extensionSum E λ = g(χ.liftNorm E, ψ.liftTrace E)` (`TauCeti.extensionSum_hasseDavenportWeight`).
Comparing with the root-power identity (`TauCeti.Polynomial.extensionSum_eq_neg_sum_pow`) yields
`TauCeti.hasseDavenport_lift`.

## Main definitions

* `MulChar.hasseDavenportWeight`: the weight `g ↦ χ((-1) ^ deg g · g(0)) * ψ(-nextCoeff g)` on
  `F[X]`.

## Main results

* `MulChar.hasseDavenportWeight_apply`, `MulChar.hasseDavenportWeight_one`,
  `MulChar.hasseDavenportWeight_X_sub_C`: evaluation formulas for `MulChar.hasseDavenportWeight`.
* `MulChar.isMonicMultiplicative_hasseDavenportWeight`: `MulChar.hasseDavenportWeight` is monic
  multiplicative.
* `MulChar.coeff_lSeries_hasseDavenportWeight_one`,
  `MulChar.coeff_lSeries_hasseDavenportWeight_of_two_le`: coefficients of
  `L(χ.hasseDavenportWeight ψ, T)`.
* `TauCeti.lSeries_hasseDavenportWeight_eq`: `L(λ, T) = 1 + g(χ, ψ) T` when `χ ≠ 1 ∨ ψ ≠ 1` and
  the values lie in an integral domain `R`.
* `TauCeti.extensionSum_hasseDavenportWeight`:
  `extensionSum E (χ.hasseDavenportWeight ψ) = gaussSum (χ.liftNorm E) (ψ.liftTrace E)`.
* `TauCeti.hasseDavenport_lift`: `-g(χ.liftNorm E, ψ.liftTrace E) = (-g(χ, ψ)) ^ [E : F]` when
  `χ ≠ 1 ∨ ψ ≠ 1` and the values lie in an integral domain `R`.
* `MulChar.gauss_liftNorm`: `-(χ.liftNorm E).gauss = (-χ.gauss) ^ [E : F]`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Chapter 11,
  §4, Theorem 1.
* R. Lidl and H. Niederreiter, *Finite Fields*, Chapter 5, §5.2.
-/

public section

open Finset Polynomial

namespace MulChar

section Weight

/-- The monic-polynomial weight `λ(g) = χ((-1) ^ deg g · g(0)) · ψ(-nextCoeff g)` used in the
`L`-series proof of the Hasse–Davenport relation. For a monic polynomial `g`, `(-1) ^ deg g · g(0)`
is the product of its roots and `-nextCoeff g` is their sum. -/
noncomputable def hasseDavenportWeight {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) (g : F[X]) : R :=
  χ ((-1) ^ g.natDegree * g.coeff 0) * ψ (-g.nextCoeff)

/-- Evaluation formula for `MulChar.hasseDavenportWeight`. -/
theorem hasseDavenportWeight_apply {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) (g : F[X]) :
    χ.hasseDavenportWeight ψ g = χ ((-1) ^ g.natDegree * g.coeff 0) * ψ (-g.nextCoeff) :=
  (rfl)

/-- `MulChar.hasseDavenportWeight` sends `1` to `1`. -/
@[simp]
theorem hasseDavenportWeight_one {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) : χ.hasseDavenportWeight ψ 1 = 1 := by
  rw [hasseDavenportWeight_apply, ← C_1, nextCoeff_C_eq_zero]
  simp

/-- On `X - C a`, `MulChar.hasseDavenportWeight` evaluates to `χ a * ψ a`. -/
@[simp]
theorem hasseDavenportWeight_X_sub_C {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) (a : F) :
    χ.hasseDavenportWeight ψ (X - C a) = χ a * ψ a := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have h1 : a = 1 := Subsingleton.elim a 1
    have h0 : a = 0 := Subsingleton.elim a 0
    rw [Subsingleton.elim (X - C a) 1, hasseDavenportWeight_one, h1, map_one, ← h1, h0,
      AddChar.map_zero_eq_one, mul_one]
  · simp [hasseDavenportWeight_apply, nextCoeff_X_sub_C]

/-- `MulChar.hasseDavenportWeight` is multiplicative on monic polynomials over any commutative
ring. -/
theorem isMonicMultiplicative_hasseDavenportWeight {F R : Type*} [CommRing F]
    [CommMonoidWithZero R] (χ : MulChar F R) (ψ : AddChar F R) :
    TauCeti.Polynomial.IsMonicMultiplicative (χ.hasseDavenportWeight ψ) := by
  refine TauCeti.Polynomial.isMonicMultiplicative_iff.2
    ⟨χ.hasseDavenportWeight_one ψ, fun g h hg hh ↦ ?_⟩
  have hcoeff : (-1 : F) ^ (g * h).natDegree * (g * h).coeff 0 =
      ((-1) ^ g.natDegree * g.coeff 0) * ((-1) ^ h.natDegree * h.coeff 0) := by
    calc (-1 : F) ^ (g * h).natDegree * (g * h).coeff 0
        = (-1 : F) ^ g.natDegree * (-1) ^ h.natDegree * (g.coeff 0 * h.coeff 0) := by
          rw [hg.natDegree_mul hh, pow_add, mul_coeff_zero]
      _ = ((-1) ^ g.natDegree * g.coeff 0) * ((-1) ^ h.natDegree * h.coeff 0) := by ring
  simp only [hasseDavenportWeight_apply, hcoeff, map_mul, hg.nextCoeff_mul hh, neg_add,
    AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The degree-`1` coefficient of `L(χ.hasseDavenportWeight ψ, T)` is the Gauss sum `g(χ, ψ)`. -/
theorem coeff_lSeries_hasseDavenportWeight_one {F R : Type*} [CommRing F] [Fintype F]
    [CommRing R] (χ : MulChar F R) (ψ : AddChar F R) :
    PowerSeries.coeff 1 (TauCeti.Polynomial.lSeries (χ.hasseDavenportWeight ψ)) =
      gaussSum χ ψ := by
  rw [TauCeti.Polynomial.coeff_one_lSeries, gaussSum]
  simp [hasseDavenportWeight_X_sub_C]

/-- For `d ≥ 2`, the degree-`d` coefficient of `L(χ.hasseDavenportWeight ψ, T)` factors as
`(#F) ^ (d - 2) * (∑ a, χ a) * (∑ b, ψ b)`. -/
theorem coeff_lSeries_hasseDavenportWeight_of_two_le {F R : Type*} [CommRing F] [Fintype F]
    [CommSemiring R] (χ : MulChar F R) (ψ : AddChar F R) {d : ℕ} (hd : 2 ≤ d) :
    PowerSeries.coeff d (TauCeti.Polynomial.lSeries (χ.hasseDavenportWeight ψ)) =
      (Nat.card F ^ (d - 2) : R) * (∑ a : F, χ a) * (∑ b : F, ψ b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  rw [TauCeti.Polynomial.coeff_lSeries_eq_sum_monicOfCoeff]
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hpoly (c : Fin (k + 2) → F) : TauCeti.Polynomial.monicOfCoeff c = 1 :=
      Subsingleton.elim _ _
    have hchi (a : F) : χ a = 1 := Subsingleton.elim a 1 ▸ map_one χ
    have hpsi (b : F) : ψ b = 1 := Subsingleton.elim b 0 ▸ AddChar.map_zero_eq_one ψ
    have hcard : Fintype.card F = 1 := Fintype.card_eq_one_iff.2 ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    simp [hpoly, hchi, hpsi, hcard]
  · rw [← (Fin.consEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type]
    simp_rw [← (Fin.snocEquiv fun _ ↦ F).sum_comp, Fintype.sum_prod_type,
      Fin.consEquiv_apply, Fin.snocEquiv_apply]
    have hsub : k + 2 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
    have hterm (a b : F) (r : Fin k → F) :
        χ.hasseDavenportWeight ψ
            (TauCeti.Polynomial.monicOfCoeff (Fin.cons a (Fin.snoc r b))) =
          χ ((-1) ^ (k + 2) * a) * ψ (-b) := by
      have hdeg : (TauCeti.Polynomial.monicOfCoeff (Fin.cons a (Fin.snoc r b))).natDegree =
          k + 2 :=
        TauCeti.Polynomial.natDegree_monicOfCoeff _
      have h0 : (TauCeti.Polynomial.monicOfCoeff (Fin.cons a (Fin.snoc r b))).coeff 0 = a := by
        simpa using TauCeti.Polynomial.coeff_monicOfCoeff (Fin.cons a (Fin.snoc r b)) 0
      have hnext :
          (TauCeti.Polynomial.monicOfCoeff (Fin.cons a (Fin.snoc r b))).nextCoeff = b := by
        rw [nextCoeff_of_natDegree_pos (by omega), hdeg, hsub]
        simpa [← Fin.succ_last] using
          TauCeti.Polynomial.coeff_monicOfCoeff (Fin.cons a (Fin.snoc r b)) (Fin.last (k + 1))
      rw [hasseDavenportWeight_apply, hdeg, h0, hnext]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Nat.card_eq_fintype_card]
    have ha : ∑ a : F, χ ((-1) ^ (k + 2) * a) = ∑ a : F, χ a :=
      Fintype.sum_equiv (Units.mulLeft ((-1 : Fˣ) ^ (k + 2))) _ _ fun a ↦ by simp
    have hb : ∑ b : F, ψ (-b) = ∑ b : F, ψ b :=
      Fintype.sum_equiv (Equiv.neg F) _ _ fun _ ↦ rfl
    rw [ha, hb]
    push_cast
    ring

end Weight

end MulChar

namespace TauCeti

/-- When at least one of `χ` and `ψ` is nontrivial over a domain `R`, the `L`-series of
`MulChar.hasseDavenportWeight` is the linear polynomial `1 + g(χ, ψ) T`. -/
theorem lSeries_hasseDavenportWeight_eq {F R : Type*} [CommRing F] [Fintype F] [CommRing R]
    [IsDomain R] {χ : MulChar F R} {ψ : AddChar F R} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    Polynomial.lSeries (χ.hasseDavenportWeight ψ) =
      1 + PowerSeries.C (gaussSum χ ψ) * PowerSeries.X := by
  ext d
  rcases d with _ | _ | k
  · simp [Polynomial.constantCoeff_lSeries,
      (χ.isMonicMultiplicative_hasseDavenportWeight ψ).map_one]
  · simp [χ.coeff_lSeries_hasseDavenportWeight_one]
  · rw [χ.coeff_lSeries_hasseDavenportWeight_of_two_le ψ (by omega)]
    rcases h with hχ | hψ
    · simp [MulChar.sum_eq_zero_of_ne_one hχ, PowerSeries.coeff_X, mul_comm (PowerSeries.C _)]
    · simp [AddChar.sum_eq_zero_of_ne_one hψ, PowerSeries.coeff_X, mul_comm (PowerSeries.C _)]

section HasseDavenport

open scoped IntermediateField

/-- The lifted sum `TauCeti.Polynomial.extensionSum E (χ.hasseDavenportWeight ψ)` over a finite
extension `E / F` equals the Gauss sum `g(χ.liftNorm E, ψ.liftTrace E)`. -/
theorem extensionSum_hasseDavenportWeight {F : Type*} [Field F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] {R : Type*} [CommRing R] (χ : MulChar F R) (ψ : AddChar F R) :
    Polynomial.extensionSum E (χ.hasseDavenportWeight ψ) =
      gaussSum (χ.liftNorm E) (ψ.liftTrace E) := by
  have : Module.Finite F E := .of_finite
  rw [Polynomial.extensionSum_def, gaussSum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα : IsIntegral F α := .of_finite F α
  let P := minpoly F α
  let pb := IntermediateField.adjoin.powerBasis hα
  have hdegpos : 0 < P.natDegree := (minpoly.natDegree_pos hα)
  have hdiv : Module.finrank F E / P.natDegree = Module.finrank F⟮α⟯ E := by
    rw [← Module.finrank_mul_finrank F F⟮α⟯ E, IntermediateField.adjoin.finrank hα,
      Nat.mul_div_cancel_left _ hdegpos]
  have hnorm : Algebra.norm F α =
      ((-1) ^ P.natDegree * P.coeff 0) ^ (Module.finrank F E / P.natDegree) := by
    rw [Algebra.norm_eq_norm_adjoin F α, ← IntermediateField.adjoin.powerBasis_gen hα,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb,
      IntermediateField.adjoin.powerBasis_dim hα,
      IntermediateField.adjoin.powerBasis_gen hα, IntermediateField.minpoly_gen F α, hdiv]
  have htrace : Algebra.trace F E α =
      (Module.finrank F E / P.natDegree) • (-P.nextCoeff) := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff F α, hdiv, nsmul_eq_mul]
  rw [MulChar.hasseDavenportWeight_apply, mul_pow, ← map_pow, ← AddChar.map_nsmul_eq_pow,
    ← hnorm, ← htrace, MulChar.liftNorm_apply, AddChar.liftTrace_apply]

/-- **The Hasse–Davenport lifting relation.** For a finite extension `E / F` of finite fields and
characters `χ` and `ψ` of `F` with values in an integral domain `R` that are not both trivial,
`-g(χ ∘ N_{E/F}, ψ ∘ Tr_{E/F}) = (-g(χ, ψ)) ^ [E : F]`. -/
theorem hasseDavenport_lift {F : Type*} [Field F] [Fintype F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] {R : Type*} [CommRing R] [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R)
    (h : χ ≠ 1 ∨ ψ ≠ 1) :
    -gaussSum (χ.liftNorm E) (ψ.liftTrace E) = (-gaussSum χ ψ) ^ Module.finrank F E := by
  have hL : Polynomial.lSeries (χ.hasseDavenportWeight ψ) =
      ∏ _ : Unit, (1 - PowerSeries.C (-gaussSum χ ψ) * PowerSeries.X) := by
    simp [lSeries_hasseDavenportWeight_eq h, sub_eq_add_neg]
  have hroot := Polynomial.extensionSum_eq_neg_sum_pow E
    (χ.isMonicMultiplicative_hasseDavenportWeight ψ) (fun _ : Unit ↦ -gaussSum χ ψ) hL
  rw [extensionSum_hasseDavenportWeight, Fintype.sum_unique] at hroot
  simpa using congrArg Neg.neg hroot

end HasseDavenport

end TauCeti

namespace MulChar

/-- **The Hasse–Davenport lifting relation for canonical Gauss sums.** For a finite extension
`E / F` of finite fields and every complex multiplicative character `χ` of `F`,
`-(χ.liftNorm E).gauss = (-χ.gauss) ^ [E : F]`. No nontriviality hypothesis on `χ` is needed
because the canonical additive character is nontrivial. -/
theorem gauss_liftNorm {F : Type*} [Field F] [Finite F] (E : Type*) [Field E] [Finite E]
    [Algebra F E] (χ : MulChar F ℂ) :
    -(χ.liftNorm E).gauss = (-χ.gauss) ^ Module.finrank F E := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite E
  rw [gauss_def, gauss_def, ← TauCeti.FiniteField.liftTrace_stdAddChar (F := F) E]
  exact TauCeti.hasseDavenport_lift E χ (TauCeti.FiniteField.stdAddChar F)
    (Or.inr (TauCeti.FiniteField.stdAddChar_ne_one F))

end MulChar
