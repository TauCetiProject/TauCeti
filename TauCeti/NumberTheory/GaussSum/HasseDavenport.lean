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
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# The Hasse–Davenport lifting relation and quadratic Gauss sums

For a finite extension `E / F` of finite fields of degree `n = [E : F]`, a multiplicative
character `χ` of `F` and an additive character `ψ` of `F`, the Hasse–Davenport lifting relation
states that

`-g(χ ∘ N_{E/F}, ψ ∘ Tr_{E/F}) = (-g(χ, ψ)) ^ n`,

provided `χ` and `ψ` are not both trivial (`TauCeti.hasseDavenport_lift`). Over `ℂ` with the
canonical additive character `ψ_F` (`TauCeti.FiniteField.stdAddChar`), which is always nontrivial
and lifts to `ψ_E`, this reads `-(χ.liftNorm E).gauss = (-χ.gauss) ^ [E : F]` for every
multiplicative character `χ`, including the trivial one (`MulChar.gauss_liftNorm`).

The proof is Ireland–Rosen's polynomial `L`-series argument. Define the monic-polynomial weight

`λ(g) = χ((-1) ^ deg g · g(0)) · ψ(-nextCoeff g)`

(`TauCeti.hasseDavenportWeight`). Over any commutative ring `F`, `λ` is multiplicative on monic
polynomials (`TauCeti.isMonicMultiplicative_hasseDavenportWeight`). The degree-`1` coefficient of
`L(λ, T)` is `g(χ, ψ)`, and for `d ≥ 2` the degree-`d` coefficient factors as
`(#F) ^ (d - 2) · (∑_a χ a) · (∑_b ψ b)`, which vanishes over an integral domain whenever
`χ ≠ 1 ∨ ψ ≠ 1`. Thus `L(λ, T) = 1 + g(χ, ψ) T`. On the other hand, for every `α ∈ E`,
evaluating `λ(minpoly F α) ^ ([E : F] / deg(minpoly F α))` via `Algebra.norm_eq_norm_adjoin` and
`trace_eq_finrank_mul_minpoly_nextCoeff` gives `(χ ∘ N_{E/F})(α) · (ψ ∘ Tr_{E/F})(α)`, so
`extensionSum E λ = g(χ.liftNorm E, ψ.liftTrace E)`. Comparing with the root-power identity
(`TauCeti.Polynomial.extensionSum_eq_neg_sum_pow`) yields `hasseDavenport_lift`.

Specializing to the quadratic character over `𝔽_p` (`p ≠ 2`), whose canonical Gauss sum is
evaluated by `TauCeti.sum_range_cexp_two_pi_I_sq_div` (`TauCeti.gauss_quadraticChar_zmod`), and
lifting to `F` of cardinality `q = p ^ f` via `MulChar.liftNorm_quadraticChar`, yields the
explicit sign of the quadratic Gauss sum over every finite field of odd characteristic:
`g(η_F) = (-1) ^ (f - 1) · (ε_p √p) ^ f`, where `ε_p = 1` for `p ≡ 1 (mod 4)` and `ε_p = i` for
`p ≡ 3 (mod 4)` (`TauCeti.gauss_quadraticChar`).

## Main definitions

* `TauCeti.hasseDavenportWeight`: the weight `g ↦ χ((-1) ^ deg g · g(0)) * ψ(-nextCoeff g)` on
  `F[X]`.

## Main results

* `TauCeti.isMonicMultiplicative_hasseDavenportWeight`: `hasseDavenportWeight` is monic
  multiplicative.
* `TauCeti.lSeries_hasseDavenportWeight_eq`: `L(λ, T) = 1 + g(χ, ψ) T` when `χ ≠ 1 ∨ ψ ≠ 1`.
* `TauCeti.extensionSum_hasseDavenportWeight`:
  `extensionSum E (hasseDavenportWeight χ ψ) = gaussSum (χ.liftNorm E) (ψ.liftTrace E)`.
* `TauCeti.hasseDavenport_lift`: `-g(χ.liftNorm E, ψ.liftTrace E) = (-g(χ, ψ)) ^ [E : F]` when
  `χ ≠ 1 ∨ ψ ≠ 1`.
* `MulChar.gauss_liftNorm`: `-(χ.liftNorm E).gauss = (-χ.gauss) ^ [E : F]`.
* `TauCeti.gauss_quadraticChar_zmod`: evaluation of the canonical quadratic Gauss sum over `ZMod p`
  for an odd prime `p`.
* `TauCeti.gauss_quadraticChar`: evaluation of the canonical quadratic Gauss sum over any finite
  field of odd characteristic.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Chapter 11,
  §4, Theorem 1.
* R. Lidl and H. Niederreiter, *Finite Fields*, Chapter 5, §5.2.
-/

public section

open Finset Polynomial

namespace TauCeti

section Weight

/-- The monic-polynomial weight `λ(g) = χ((-1) ^ deg g · g(0)) · ψ(-nextCoeff g)` used in the
`L`-series proof of the Hasse–Davenport relation. For a monic polynomial `g`, `(-1) ^ deg g · g(0)`
is the product of its roots and `-nextCoeff g` is their sum. -/
noncomputable def hasseDavenportWeight {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) (g : F[X]) : R :=
  χ ((-1) ^ g.natDegree * g.coeff 0) * ψ (-g.nextCoeff)

/-- `TauCeti.hasseDavenportWeight` sends `1` to `1`. -/
@[simp]
theorem hasseDavenportWeight_one {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) : hasseDavenportWeight χ ψ 1 = 1 := by
  rw [hasseDavenportWeight, ← C_1, nextCoeff_C_eq_zero]
  simp

/-- On `X - C a`, `TauCeti.hasseDavenportWeight` evaluates to `χ a * ψ a`. -/
@[simp]
theorem hasseDavenportWeight_X_sub_C {F R : Type*} [CommRing F] [CommMonoidWithZero R]
    (χ : MulChar F R) (ψ : AddChar F R) (a : F) :
    hasseDavenportWeight χ ψ (X - C a) = χ a * ψ a := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have h1 : a = 1 := Subsingleton.elim a 1
    have h0 : a = 0 := Subsingleton.elim a 0
    rw [Subsingleton.elim (X - C a) 1, hasseDavenportWeight_one, h1, map_one, ← h1, h0,
      AddChar.map_zero_eq_one, mul_one]
  · simp [hasseDavenportWeight, nextCoeff_X_sub_C]

/-- `TauCeti.hasseDavenportWeight` is multiplicative on monic polynomials over any commutative
ring. -/
theorem isMonicMultiplicative_hasseDavenportWeight {F R : Type*} [CommRing F]
    [CommMonoidWithZero R] (χ : MulChar F R) (ψ : AddChar F R) :
    Polynomial.IsMonicMultiplicative (hasseDavenportWeight χ ψ) := by
  refine Polynomial.isMonicMultiplicative_iff.2 ⟨hasseDavenportWeight_one χ ψ, fun g h hg hh ↦ ?_⟩
  simp only [hasseDavenportWeight, hg.natDegree_mul hh, pow_add, mul_coeff_zero,
    hg.nextCoeff_mul hh, neg_add, AddChar.map_add_eq_mul]
  rw [show (-1 : F) ^ g.natDegree * (-1) ^ h.natDegree * (g.coeff 0 * h.coeff 0) =
      ((-1) ^ g.natDegree * g.coeff 0) * ((-1) ^ h.natDegree * h.coeff 0) by ring, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The degree-`1` coefficient of `L(hasseDavenportWeight χ ψ, T)` is the Gauss sum `g(χ, ψ)`. -/
theorem coeff_lSeries_hasseDavenportWeight_one {F R : Type*} [CommRing F] [Fintype F]
    [CommRing R] (χ : MulChar F R) (ψ : AddChar F R) :
    PowerSeries.coeff 1 (Polynomial.lSeries (hasseDavenportWeight χ ψ)) = gaussSum χ ψ := by
  rw [Polynomial.coeff_lSeries_eq_sum_monicOfCoeff,
    ← (Equiv.funUnique (Fin 1) F).symm.sum_comp, gaussSum]
  refine Fintype.sum_equiv (Equiv.neg F) _ _ fun a ↦ ?_
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hneg : (Equiv.neg F) a = 1 := Subsingleton.elim _ 1
    have hzero : (Equiv.neg F) a = 0 := Subsingleton.elim _ 0
    rw [Subsingleton.elim (Polynomial.monicOfCoeff ((Equiv.funUnique (Fin 1) F).symm a)) 1,
      hasseDavenportWeight_one, hneg, map_one, ← hneg, hzero, AddChar.map_zero_eq_one, mul_one]
  · have hmono : Polynomial.monicOfCoeff ((Equiv.funUnique (Fin 1) F).symm a) = X - C (-a) := by
      rw [← Polynomial.monicOfCoeff_coeff (monic_X_sub_C (-a)) (natDegree_X_sub_C (-a))]
      congr 1
      ext i
      simp [Fin.eq_zero i]
    rw [hmono, hasseDavenportWeight_X_sub_C, Equiv.neg_apply]

/-- Splitting a tuple `Fin (k + 2) → F` into its first entry, last entry, and middle `k`
entries. -/
private def finAddTwoEquiv (F : Type*) (k : ℕ) : (F × F × (Fin k → F)) ≃ (Fin (k + 2) → F) where
  toFun p := Fin.cons p.1 (Fin.snoc p.2.2 p.2.1)
  invFun c := (c 0, Fin.tail c (Fin.last k), Fin.init (Fin.tail c))
  left_inv p := by simp
  right_inv c := by simp

/-- For `d ≥ 2`, the degree-`d` coefficient of `L(hasseDavenportWeight χ ψ, T)` factors as
`(#F) ^ (d - 2) * (∑ a, χ a) * (∑ b, ψ b)`. -/
theorem coeff_lSeries_hasseDavenportWeight_of_two_le {F R : Type*} [CommRing F] [Fintype F]
    [CommSemiring R] (χ : MulChar F R) (ψ : AddChar F R) {d : ℕ} (hd : 2 ≤ d) :
    PowerSeries.coeff d (Polynomial.lSeries (hasseDavenportWeight χ ψ)) =
      (Nat.card F ^ (d - 2) : R) * (∑ a : F, χ a) * (∑ b : F, ψ b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  rw [Polynomial.coeff_lSeries_eq_sum_monicOfCoeff]
  rcases subsingleton_or_nontrivial F with hF | hF
  · have hpoly (c : Fin (k + 2) → F) : Polynomial.monicOfCoeff c = 1 := Subsingleton.elim _ _
    have hchi (a : F) : χ a = 1 := Subsingleton.elim a 1 ▸ map_one χ
    have hpsi (b : F) : ψ b = 1 := Subsingleton.elim b 0 ▸ AddChar.map_zero_eq_one ψ
    have hcard : Fintype.card F = 1 := Fintype.card_eq_one_iff.2 ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    simp [hpoly, hchi, hpsi, hcard]
  · rw [← (finAddTwoEquiv F k).sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hterm (a b : F) (r : Fin k → F) :
        hasseDavenportWeight χ ψ (Polynomial.monicOfCoeff (finAddTwoEquiv F k (a, b, r))) =
          χ ((-1) ^ (k + 2) * a) * ψ (-b) := by
      have hdeg : (Polynomial.monicOfCoeff (finAddTwoEquiv F k (a, b, r))).natDegree = k + 2 :=
        Polynomial.natDegree_monicOfCoeff _
      have h0 : (Polynomial.monicOfCoeff (finAddTwoEquiv F k (a, b, r))).coeff 0 = a := by
        simpa [finAddTwoEquiv] using
          Polynomial.coeff_monicOfCoeff (finAddTwoEquiv F k (a, b, r)) 0
      have hnext : (Polynomial.monicOfCoeff (finAddTwoEquiv F k (a, b, r))).nextCoeff = b := by
        rw [nextCoeff_of_natDegree_pos (by omega), hdeg, show k + 2 - 1 = k + 1 by omega]
        simpa [finAddTwoEquiv] using
          Polynomial.coeff_monicOfCoeff (finAddTwoEquiv F k (a, b, r)) (Fin.last (k + 1))
      rw [hasseDavenportWeight, hdeg, h0, hnext]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    rw [Nat.card_eq_fintype_card]
    have ha : ∑ a : F, χ ((-1) ^ (k + 2) * a) = ∑ a : F, χ a :=
      Fintype.sum_equiv (Units.mulLeft ((-1 : Fˣ) ^ (k + 2))) _ _ fun a ↦ by simp
    have hb : ∑ b : F, ψ (-b) = ∑ b : F, ψ b :=
      Fintype.sum_equiv (Equiv.neg F) _ _ fun _ ↦ rfl
    rw [ha, hb]
    push_cast
    ring

/-- When at least one of `χ` and `ψ` is nontrivial over a domain `R`, the `L`-series of
`TauCeti.hasseDavenportWeight` is the linear polynomial `1 + g(χ, ψ) T`. -/
theorem lSeries_hasseDavenportWeight_eq {F R : Type*} [CommRing F] [Fintype F] [CommRing R]
    [IsDomain R] {χ : MulChar F R} {ψ : AddChar F R} (h : χ ≠ 1 ∨ ψ ≠ 1) :
    Polynomial.lSeries (hasseDavenportWeight χ ψ) =
      1 + PowerSeries.C (gaussSum χ ψ) * PowerSeries.X := by
  ext d
  rcases d with _ | _ | k
  · simp [Polynomial.constantCoeff_lSeries,
      (isMonicMultiplicative_hasseDavenportWeight χ ψ).map_one]
  · simp [coeff_lSeries_hasseDavenportWeight_one]
  · rw [coeff_lSeries_hasseDavenportWeight_of_two_le χ ψ (by omega)]
    rcases h with hχ | hψ
    · simp [MulChar.sum_eq_zero_of_ne_one hχ, PowerSeries.coeff_X, mul_comm (PowerSeries.C _)]
    · simp [AddChar.sum_eq_zero_of_ne_one hψ, PowerSeries.coeff_X, mul_comm (PowerSeries.C _)]

end Weight

section HasseDavenport

open scoped IntermediateField

/-- The lifted sum `TauCeti.Polynomial.extensionSum E (hasseDavenportWeight χ ψ)` over a finite
extension `E / F` equals the Gauss sum `g(χ.liftNorm E, ψ.liftTrace E)`. -/
theorem extensionSum_hasseDavenportWeight {F : Type*} [Field F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] {R : Type*} [CommRing R] (χ : MulChar F R) (ψ : AddChar F R) :
    Polynomial.extensionSum E (hasseDavenportWeight χ ψ) =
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
  rw [hasseDavenportWeight, mul_pow, ← map_pow, ← AddChar.map_nsmul_eq_pow, ← hnorm, ← htrace,
    MulChar.liftNorm_apply, AddChar.liftTrace_apply]

/-- **The Hasse–Davenport lifting relation.** For a finite extension `E / F` of finite fields and
characters `χ` and `ψ` of `F` with values in an integral domain `R` that are not both trivial,
`-g(χ ∘ N_{E/F}, ψ ∘ Tr_{E/F}) = (-g(χ, ψ)) ^ [E : F]`. -/
theorem hasseDavenport_lift {F : Type*} [Field F] [Fintype F] (E : Type*) [Field E] [Fintype E]
    [Algebra F E] {R : Type*} [CommRing R] [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R)
    (h : χ ≠ 1 ∨ ψ ≠ 1) :
    -gaussSum (χ.liftNorm E) (ψ.liftTrace E) = (-gaussSum χ ψ) ^ Module.finrank F E := by
  have hL : Polynomial.lSeries (hasseDavenportWeight χ ψ) =
      ∏ _ : Unit, (1 - PowerSeries.C (-gaussSum χ ψ) * PowerSeries.X) := by
    simp [lSeries_hasseDavenportWeight_eq h, sub_eq_add_neg]
  have hroot := Polynomial.extensionSum_eq_neg_sum_pow E
    (isMonicMultiplicative_hasseDavenportWeight χ ψ) (fun _ : Unit ↦ -gaussSum χ ψ) hL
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

namespace TauCeti

section QuadraticGaussSum

/-- Simplifies `(1 + i) / 2 * (1 + (-i) ^ p)` to `1` when `p ≡ 1 (mod 4)` and `i` when
`p ≡ 3 (mod 4)` for an odd prime `p`. -/
private theorem one_add_I_div_two_mul_one_add_neg_I_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (1 + Complex.I) / 2 * (1 + (-Complex.I) ^ p) =
      if p % 4 = 1 then (1 : ℂ) else Complex.I := by
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hI4 : (-Complex.I) ^ 4 = 1 := by ring_nf; rw [Complex.I_pow_four]
  have hpow : (-Complex.I) ^ p = (-Complex.I) ^ (p % 4) := by
    conv_lhs => rw [← Nat.div_add_mod p 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  rw [hpow]
  rcases hp4 with h | h <;> rw [h]
  · simp only [↓reduceIte, pow_one]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    rw [show (-Complex.I) ^ 3 = Complex.I by ring_nf; rw [Complex.I_pow_three]; ring]
    ring_nf
    rw [Complex.I_sq]
    norm_num

/-- **The canonical quadratic Gauss sum over `ZMod p`.** For an odd prime `p`, the canonical Gauss
sum of the quadratic character of `ZMod p` equals `√p` when `p ≡ 1 (mod 4)` and `i √p` when
`p ≡ 3 (mod 4)`. -/
theorem gauss_quadraticChar_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)).gauss =
      (if p % 4 = 1 then (1 : ℂ) else Complex.I) * √p := by
  rw [MulChar.gauss_zmod]
  have hZp : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hsum : ∑ u : ZMod p, ZMod.stdAddChar u = 0 :=
    AddChar.sum_eq_zero_of_ne_one fun h ↦ hprim one_ne_zero (by simp [h])
  have hsq := sum_comp_mul_sq (F := ZMod p) (M := ℂ) hZp (a := 1) one_ne_zero ZMod.stdAddChar
  simp only [one_mul, add_smul, one_smul, zsmul_eq_mul, sum_add_distrib, hsum, zero_add] at hsq
  have hgauss : gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
      ZMod.stdAddChar = ∑ t : ZMod p, ZMod.stdAddChar (t ^ 2) := by
    rw [gaussSum]
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
    exact hsq.symm
  have hrange : ∑ t : ZMod p, ZMod.stdAddChar (t ^ 2) =
      ∑ r ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) ^ 2 / p) := by
    refine Finset.sum_bij' (fun t _ ↦ t.val) (fun r _ ↦ (r : ZMod p))
      (fun t _ ↦ Finset.mem_range.2 (ZMod.val_lt t)) (fun r _ ↦ Finset.mem_univ _)
      (fun t _ ↦ ZMod.natCast_zmod_val t)
      (fun r hr ↦ by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)])
      fun t _ ↦ ?_
    have ht : (((t.val : ℤ) ^ 2 : ℤ) : ZMod p) = t ^ 2 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [← ht, ZMod.stdAddChar_coe]
    push_cast
    rfl
  rw [hgauss, hrange, sum_range_cexp_two_pi_I_sq_div p,
    one_add_I_div_two_mul_one_add_neg_I_pow hp]

/-- **The sign of the quadratic Gauss sum over a finite field.** For a finite field `F` of odd
characteristic with `#F = p ^ f` (`p` prime), the canonical Gauss sum of the quadratic character
of `F` equals `(-1) ^ (f - 1) * (ε_p * √p) ^ f`, where `ε_p = 1` if `p ≡ 1 (mod 4)` and
`ε_p = i` if `p ≡ 3 (mod 4)`. -/
theorem gauss_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {p f : ℕ} [Fact p.Prime] (hq : Nat.card F = p ^ f) :
    ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).gauss =
      (-1) ^ (f - 1) * ((if p % 4 = 1 then (1 : ℂ) else Complex.I) * √p) ^ f := by
  let q := ringChar F
  have hqPrime : Fact q.Prime := ⟨CharP.char_is_prime F q⟩
  let : Algebra (ZMod q) F := ZMod.algebra F q
  have hcard : q ^ Module.finrank (ZMod q) F = p ^ f := by
    nth_rw 1 [← Nat.card_zmod q]
    rw [← Module.natCard_eq_pow_finrank (K := ZMod q) (V := F), hq]
  have hm : 0 < Module.finrank (ZMod q) F := Module.finrank_pos
  have hqp : q = p := by
    have hdvd : p ∣ q := (Fact.out : p.Prime).dvd_of_dvd_pow (hcard ▸ dvd_pow_self p (by
      intro hf0
      rw [hf0, pow_zero] at hcard
      have := one_lt_pow₀ hqPrime.out.one_lt hm.ne'
      omega))
    exact ((Nat.dvd_prime hqPrime.out).mp hdvd).resolve_left (Fact.out : p.Prime).ne_one |>.symm
  subst hqp
  have hf : Module.finrank (ZMod q) F = f :=
    Nat.pow_right_injective hqPrime.out.two_le hcard
  have hlift := MulChar.gauss_liftNorm F
    ((quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ))
  rw [MulChar.liftNorm_ringHomComp, MulChar.liftNorm_quadraticChar, hf,
    gauss_quadraticChar_zmod q hF] at hlift
  have hneg := congrArg Neg.neg hlift
  rw [neg_neg, neg_eq_neg_one_mul ((if q % 4 = 1 then (1 : ℂ) else Complex.I) * √q),
    mul_pow] at hneg
  have hfpos : 1 ≤ f := hf ▸ hm
  have hsign : -((-1 : ℂ) ^ f) = (-1 : ℂ) ^ (f - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hfpos, pow_add, pow_one]
    ring
  rw [hneg, ← neg_mul, hsign]

end QuadraticGaussSum

end TauCeti
