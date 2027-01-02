/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Milnor.GradedDual
public import TauCeti.Algebra.SteenrodAlgebra.AdemFamily
public import TauCeti.Algebra.SteenrodAlgebra.Admissible.Sequence
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.List.Lex
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Span.Unitriangular

/-!
# Reduced powers in the dual of the Milnor Hopf algebra

Let `R` be a commutative ring of exponential characteristic `p`. The functional `P^i` on the Milnor
Hopf algebra `R[ξ₁, ξ₂, …]` is dual to `ξ₁ ^ i` with respect to the monomial basis. For `R = 𝔽_p`
these functionals are Milnor's description of the reduced powers, and of the Steenrod squares
`Sq^i` if `p = 2`. This file computes their products for convolution, and proves that the products
`P^i₁ ⋯ P^iₖ` over admissible sequences are linearly independent and, if `p ≠ 1`, span the graded
dual. So they form a basis of the graded dual if `p` is a prime. If `R = 𝔽_p`, the functionals `P^i`
satisfy the Adem relations.

Multiplying a functional on the left by `P^i` amounts to composing it with an operator on
`R[ξ₁, ξ₂, …]`. These operators are the coefficients of the algebra homomorphism
`x ↦ ∑ᵢ (x ◁ P^i) X ^ i`, which sends `ξₙ₊₁` to `ξₙ₊₁ + ξₙ X ^ p ^ n`
(`TauCeti.MilnorHopfAlgebra.totalPower`). Its value on a monomial `ξ₁ ^ r₁ ξ₂ ^ r₂ ⋯` therefore has
degree `r₁ + r₂ p + r₃ p ^ 2 + ⋯` in `X`, with leading coefficient `ξ₁ ^ r₂ ξ₂ ^ r₃ ⋯`. It follows
by induction that the pairing between admissible products and monomials is unitriangular, if the
monomial with exponents `rⱼ = iⱼ - p iⱼ₊₁` is matched with the admissible sequence `i₁, …, iₖ` and
the sequences are ordered lexicographically. This is Milnor's argument.

## Main definitions

* `TauCeti.MilnorHopfAlgebra.reducedPower`: the functional dual to `ξ₁ ^ i`.
* `TauCeti.MilnorHopfAlgebra.totalPower`: the algebra homomorphism `ξₙ₊₁ ↦ ξₙ₊₁ + ξₙ X ^ p ^ n`.

## Main results

* `TauCeti.MilnorHopfAlgebra.reducedPower_eq_toConv_coord`: `P^i` is a coordinate functional of the
  monomial basis.
* `TauCeti.MilnorHopfAlgebra.ofConv_reducedPower_xi_one_pow_mul`,
  `TauCeti.MilnorHopfAlgebra.ofConv_reducedPower_xi_mul`: the values of `P^i` on multiples of
  `ξ₁ ^ k` and of `ξₙ` for `n > 1`.
* `TauCeti.MilnorHopfAlgebra.ofConv_reducedPower_mul`: left multiplication by `P^i` is composition
  with the coefficient of `X ^ i` of `totalPower`.
* `TauCeti.MilnorHopfAlgebra.ofConv_reducedPower_mul_reducedPower`: the products `P^i P^j`.
* `TauCeti.MilnorHopfAlgebra.ofConv_prod_reducedPower_admissibleExponent` and
  `TauCeti.MilnorHopfAlgebra.ofConv_prod_reducedPower_eq_zero_of_lt`: the pairing is unitriangular.
* `TauCeti.MilnorHopfAlgebra.linearIndependent_prod_reducedPower`: the admissible products are
  linearly independent.
* `TauCeti.MilnorHopfAlgebra.span_prod_reducedPower`: they span the graded dual if `p ≠ 1`.
* `TauCeti.MilnorHopfAlgebra.isAdemFamily_reducedPower_mul_reducedPower`: the Adem relations over
  `𝔽_p`, for a prime `p`.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §§4–6.
-/

public section

open Finset Polynomial TensorProduct

namespace TauCeti

namespace MilnorHopfAlgebra

universe u

variable (R : Type u) [CommRing R] (p : ℕ)

/-- The quotient map `R[ξ₁, ξ₂, …] → R[ξ₁]`. -/
private noncomputable def toPolynomial : MilnorHopfAlgebra R p →ₐ[R] R[X] :=
  lift fun n ↦ if n = 0 then X else 0

/-- **The reduced power `P^i`** in the dual of the Milnor Hopf algebra: the functional which takes
the value `1` on `ξ₁ ^ i` and `0` on the other monomials in the `ξₙ`
(`TauCeti.MilnorHopfAlgebra.ofConv_reducedPower_prod`). -/
noncomputable def reducedPower (i : ℕ) : ConvolutionDual R (MilnorHopfAlgebra R p) :=
  WithConv.toConv (lcoeff R i ∘ₗ (toPolynomial R p).toLinearMap)

/-- The algebra homomorphism `ξₙ₊₁ ↦ ξₙ₊₁ + ξₙ X ^ p ^ n`. The coefficients of `X ^ i` are the
operators on the Milnor Hopf algebra through which the reduced powers `P^i` act on functionals by
left multiplication (`TauCeti.MilnorHopfAlgebra.ofConv_reducedPower_mul`). -/
noncomputable def totalPower : MilnorHopfAlgebra R p →ₐ[R] (MilnorHopfAlgebra R p)[X] :=
  lift fun n ↦ C (xi (n + 1)) + C (xi n) * X ^ p ^ n

variable {R p}

@[simp]
theorem totalPower_xi_succ (n : ℕ) :
    totalPower R p (xi (n + 1)) = C (xi (n + 1)) + C (xi n) * X ^ p ^ n :=
  lift_xi_succ _ n

private theorem toPolynomial_xi_succ (n : ℕ) :
    toPolynomial R p (xi (n + 1)) = if n = 0 then X else 0 := by
  rw [toPolynomial, lift_xi_succ]

private theorem ofConv_reducedPower (i : ℕ) (x : MilnorHopfAlgebra R p) :
    (reducedPower R p i).ofConv x = (toPolynomial R p x).coeff i := rfl

/-- The values of `P^i` on monomials. -/
@[simp]
theorem ofConv_reducedPower_prod (i : ℕ) (c : ℕ →₀ ℕ) :
    (reducedPower R p i).ofConv (c.prod fun s k ↦ xi (s + 1) ^ k) =
      if c = Finsupp.single 0 i then 1 else 0 := by
  rw [ofConv_reducedPower, map_finsuppProd]
  simp only [map_pow, toPolynomial, lift_xi_succ]
  by_cases hc : ∃ s, s ≠ 0 ∧ c s ≠ 0
  · obtain ⟨s, hs, hcs⟩ := hc
    rw [Finsupp.prod, prod_eq_zero (Finsupp.mem_support_iff.2 hcs) (by simp [hs, hcs]), coeff_zero,
      ite_eq_right]
    rintro rfl
    simp [hs] at hcs
  · push Not at hc
    obtain ⟨k, rfl⟩ : ∃ k, c = Finsupp.single 0 k := ⟨c 0, by
      ext s
      by_cases hs : s = 0
      · simp [hs]
      · simp [hs, hc s hs]⟩
    rw [Finsupp.prod_single_index (by simp), ite_eq_left rfl, coeff_X_pow]
    simp [(Finsupp.single_injective 0).eq_iff, eq_comm]

/-- The reduced power `P^i` is the coordinate functional of `ξ₁ ^ i` for the monomial basis. -/
theorem reducedPower_eq_toConv_coord (i : ℕ) :
    reducedPower R p i = WithConv.toConv ((monomialBasis R p).coord (Finsupp.single 0 i)) := by
  refine WithConv.ofConv_injective ((monomialBasis R p).ext fun c ↦ ?_)
  rw [monomialBasis_apply, ofConv_reducedPower_prod, ← monomialBasis_apply, WithConv.ofConv_toConv,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The value of `P^i` at `ξ₁ ^ k x` is the value of `P^(i - k)` at `x`, or zero if `i < k`. -/
theorem ofConv_reducedPower_xi_one_pow_mul (i k : ℕ) (x : MilnorHopfAlgebra R p) :
    (reducedPower R p i).ofConv (xi 1 ^ k * x) =
      if k ≤ i then (reducedPower R p (i - k)).ofConv x else 0 := by
  have h : toPolynomial R p (xi 1) = X := by simpa using toPolynomial_xi_succ 0
  simp [ofConv_reducedPower, h, coeff_X_pow_mul']

/-- `P^i` vanishes on the multiples of `ξₙ` for `n > 1`. -/
theorem ofConv_reducedPower_xi_mul {n : ℕ} (hn : 1 < n) (i : ℕ) (x : MilnorHopfAlgebra R p) :
    (reducedPower R p i).ofConv (xi n * x) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simp [ofConv_reducedPower, toPolynomial_xi_succ]

/-! ### Monomials and degrees -/

/-- For `p > 1` there are finitely many monomials of bounded degree. -/
private theorem finite_setOf_weight_le {p : ℕ} (hp : 1 < p) (d : ℕ) :
    {c : ℕ →₀ ℕ | c.weight (fun s ↦ p ^ (s + 1) - 1) ≤ d}.Finite := by
  have hw (s : ℕ) : s < p ^ (s + 1) - 1 := by
    have : s + 1 < p ^ (s + 1) := Nat.lt_pow_self hp
    lia
  exact Finsupp.finite_of_nat_weight_le_of_finite_le _ (fun s ↦ Nat.ne_zero_of_lt (hw s)) d
    ((Set.finite_lt_nat d).subset fun s hs ↦ (hw s).trans_le hs)

variable (R p) in
/-- The polynomials over the Milnor Hopf algebra which are homogeneous of degree `d`, where `ξₙ` has
degree `p ^ n - 1` and `X` has degree `p - 1`. The degrees are integers, so that the coefficient of
`X ^ i` has degree `d - (p - 1) i`. -/
private noncomputable def homogeneousSubmodule (d : ℤ) : Submodule R (MilnorHopfAlgebra R p)[X] :=
  ⨅ i : ℕ, (MvPolynomial.weightedHomogeneousSubmodule R (fun s ↦ ((p ^ (s + 1) - 1 : ℕ) : ℤ))
    (d - (p - 1) * i)).comap ((mvPolynomialEquiv R p).symm.toLinearMap ∘ₗ
      (lcoeff (MilnorHopfAlgebra R p) i).restrictScalars R)

private theorem mem_homogeneousSubmodule {d : ℤ} {f : (MilnorHopfAlgebra R p)[X]} :
    f ∈ homogeneousSubmodule R p d ↔ ∀ i : ℕ, ((mvPolynomialEquiv R p).symm
      (f.coeff i)).IsWeightedHomogeneous (fun s ↦ ((p ^ (s + 1) - 1 : ℕ) : ℤ))
        (d - (p - 1) * i) := by
  simp [homogeneousSubmodule]

private instance : SetLike.GradedMonoid (homogeneousSubmodule R p) where
  one_mem := mem_homogeneousSubmodule.2 fun i ↦ by
    rw [Polynomial.coeff_one]
    split_ifs with hi
    · simpa [hi] using MvPolynomial.isWeightedHomogeneous_one R _
    · simpa using MvPolynomial.isWeightedHomogeneous_zero R _ _
  mul_mem d e f g hf hg := mem_homogeneousSubmodule.2 fun i ↦ by
    rw [Polynomial.coeff_mul, map_sum]
    refine .sum _ _ _ fun ij hij ↦ ?_
    rw [map_mul]
    convert (mem_homogeneousSubmodule.1 hf ij.1).mul (mem_homogeneousSubmodule.1 hg ij.2) using 1
    rw [← mem_antidiagonal.1 hij]
    push_cast
    ring

section Bialgebra

variable [ExpChar R p]

/-- `P^0` is the unit of the dual. -/
@[simp]
theorem reducedPower_zero : reducedPower R p 0 = 1 := by
  have h : (aeval (0 : R)).comp (toPolynomial R p) = counitAlgHom R p :=
    algHom_ext fun n ↦ by by_cases hn : n = 0 <;> simp [toPolynomial, hn]
  refine WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
  rw [ofConv_reducedPower, coeff_zero_eq_aeval_zero, ← AlgHom.comp_apply, h,
    ← AlgHom.toLinearMap_apply, counitAlgHom_toLinearMap]
  simp [LinearMap.convOne_def]

/-- **Left multiplication by a reduced power**, as an operator on the Milnor Hopf algebra. -/
theorem ofConv_reducedPower_mul (i : ℕ) (φ : ConvolutionDual R (MilnorHopfAlgebra R p))
    (x : MilnorHopfAlgebra R p) :
    (reducedPower R p i * φ).ofConv x = φ.ofConv ((totalPower R p x).coeff i) := by
  -- `totalPower` is the comultiplication followed by `Θ`, which maps the first factor to `R[X]`.
  let Θ : MilnorHopfAlgebra R p ⊗[R] MilnorHopfAlgebra R p →ₐ[R] (MilnorHopfAlgebra R p)[X] :=
    Algebra.TensorProduct.lift ((mapAlgHom (Algebra.ofId R _)).comp (toPolynomial R p)) CAlgHom
      fun _ _ ↦ Commute.all _ _
  have hΘ : Θ.comp (comulAlgHom R p) = totalPower R p := by
    refine algHom_ext fun n ↦ ?_
    have h : ∀ q ∈ antidiagonal n, q ≠ (0, n) →
        Θ ((xi (q.1 + 1) ^ p ^ q.2) ⊗ₜ[R] xi q.2) = 0 := by
      rintro ⟨i, j⟩ hq hne
      have hi : i ≠ 0 := by
        rintro rfl
        simp_all
      simp [Θ, toPolynomial, hi, (expChar_pos R p).ne']
    rw [AlgHom.comp_apply, comulAlgHom_xi, Finset.Nat.sum_antidiagonal_succ, map_add, map_sum,
      sum_eq_single (0, n) h (by simp)]
    simp [Θ, toPolynomial, mul_comm (X ^ p ^ n)]
  have key (w : MilnorHopfAlgebra R p ⊗[R] MilnorHopfAlgebra R p) :
      TensorProduct.lid R _ ((reducedPower R p i).ofConv.rTensor _ w) = (Θ w).coeff i := by
    induction w with
    | add v w hv hw => simp only [map_add, coeff_add, hv, hw]
    | tmul x y => simp [Θ, ofConv_reducedPower, coeff_mul_C, Algebra.smul_def]
  rw [ConvolutionDual.mul_apply_eq_rTensor, ← comulAlgHom_toLinearMap, AlgHom.toLinearMap_apply,
    key, ← hΘ, AlgHom.comp_apply]

/-- **Products of two reduced powers**: the value of `P^i P^j` on `x` is the coefficient of
`X ^ i Y ^ j` in the image of `x` under the homomorphism `ξ₁ ↦ X + Y`, `ξ₂ ↦ X ^ p Y`, `ξₙ ↦ 0` for
`n > 2`. Polynomials in `X` and `Y` are regarded as polynomials in `X` over the polynomials in
`Y`. -/
theorem ofConv_reducedPower_mul_reducedPower (i j : ℕ) (x : MilnorHopfAlgebra R p) :
    (reducedPower R p i * reducedPower R p j).ofConv x =
      ((lift (fun n ↦ if n = 0 then X + C X else if n = 1 then X ^ p * C X else 0) x :
        R[X][X]).coeff i).coeff j := by
  have h : (mapAlgHom (toPolynomial R p)).comp (totalPower R p) =
      lift fun n ↦ if n = 0 then X + C X else if n = 1 then X ^ p * C X else 0 := by
    refine algHom_ext fun n ↦ ?_
    rcases n with - | - | n
    · simp [toPolynomial, add_comm]
    · simp [toPolynomial, X_pow_mul_C]
    · simp [toPolynomial]
  rw [ofConv_reducedPower_mul, ofConv_reducedPower, ← h]
  simp

/-- **The reduced powers satisfy the Adem relations** in the dual of the Milnor Hopf algebra over
`𝔽_p`. -/
theorem isAdemFamily_reducedPower_mul_reducedPower (p : ℕ) [Fact p.Prime] :
    IsAdemFamily p fun i j ↦ reducedPower (ZMod p) p i * reducedPower (ZMod p) p j := by
  refine isAdemFamily_iff.2 fun i j hij ↦ WithConv.ofConv_injective (LinearMap.ext fun x ↦ ?_)
  -- The products are given by a homomorphism to `𝔽_p[X, Y]` with values in `𝔽_p[X + Y, X ^ p Y]`.
  let f : MilnorHopfAlgebra (ZMod p) p →ₐ[ZMod p] (ZMod p)[X][X] :=
    lift fun n ↦ if n = 0 then X + C X else if n = 1 then X ^ p * C X else 0
  have hf : f x ∈ Algebra.adjoin (ZMod p) {X + C X, X ^ p * C X} := by
    have hx : f x ∈ f.range := ⟨x, rfl⟩
    rw [range_lift] at hx
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)
    · exact Subalgebra.zero_mem _
  have h (i j : ℕ) : (reducedPower (ZMod p) p i * reducedPower (ZMod p) p j).ofConv x =
      ((f x).coeff i).coeff j := ofConv_reducedPower_mul_reducedPower i j x
  simp only [WithConv.ofConv_sum, LinearMap.sum_apply, ← Int.cast_smul_eq_zsmul (ZMod p),
    WithConv.ofConv_smul, LinearMap.smul_apply, h]
  simpa only [← Int.cast_smul_eq_zsmul (ZMod p)] using
    isAdemFamily_iff.1 (isAdemFamily_coeff_coeff_of_mem_adjoin hf) i j hij

/-! ### The pairing with admissible products -/

/-- The value of `totalPower` on a monomial has degree at most `∑ c s * p ^ s`, and the coefficient
in this degree is `∏ ξ s ^ c s`. -/
private theorem totalPower_prod (c : ℕ →₀ ℕ) :
    (totalPower R p (c.prod fun s k ↦ xi (s + 1) ^ k)).natDegree ≤ c.weight (fun s ↦ p ^ s) ∧
      (totalPower R p (c.prod fun s k ↦ xi (s + 1) ^ k)).coeff (c.weight fun s ↦ p ^ s) =
        c.prod fun s k ↦ xi s ^ k := by
  have h (s : ℕ) : (C (xi (s + 1)) + C (xi s) * X ^ p ^ s : (MilnorHopfAlgebra R p)[X]).natDegree ≤
      p ^ s := by compute_degree
  have hpow (s : ℕ) (_ : s ∈ c.support) := natDegree_pow_le_of_le (c s) (h s)
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, map_prod, map_pow,
    totalPower_xi_succ]
  refine ⟨(natDegree_prod_le _ _).trans (Finset.sum_le_sum hpow), ?_⟩
  rw [coeff_prod_sum_eq_of_natDegree_le _ _ _ hpow]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [coeff_pow_of_natDegree_le (h s)]
  simp [coeff_C, (expChar_pos R p).ne']

/-- The value of `P^i φ` on the monomial of an admissible sequence `j, j₁, …` with `j ≤ i`: it is
the value of `φ` on the monomial of `j₁, …` if `i = j`, and zero otherwise. -/
private theorem ofConv_reducedPower_mul_admissibleExponent_cons {i j : ℕ} {l : List ℕ}
    (hl : IsAdmissibleSequence p (j :: l)) (hij : j ≤ i)
    (φ : ConvolutionDual R (MilnorHopfAlgebra R p)) :
    (reducedPower R p i * φ).ofConv
        ((admissibleExponent p (j :: l)).prod fun s k ↦ xi (s + 1) ^ k) =
      if i = j then φ.ofConv ((admissibleExponent p l).prod fun s k ↦ xi (s + 1) ^ k) else 0 := by
  obtain ⟨hdeg, hcoeff⟩ := totalPower_prod (R := R) (p := p) (admissibleExponent p (j :: l))
  rw [hl.weight_pow_admissibleExponent, List.headD_cons] at hdeg hcoeff
  rw [ofConv_reducedPower_mul]
  split_ifs with h
  · rw [h, hcoeff, admissibleExponent_cons, Finsupp.prod_add_index' (by simp) fun _ _ _ ↦
      pow_add _ _ _, Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index_inj (add_left_injective 1)]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (by lia), map_zero]

/-- **The diagonal of Milnor's pairing**: for an admissible sequence `i₁, …, iₖ`, the product
`P^i₁ ⋯ P^iₖ` takes the value `1` on the monomial with exponents `iⱼ - p iⱼ₊₁`. -/
theorem ofConv_prod_reducedPower_admissibleExponent {l : List ℕ} (hl : IsAdmissibleSequence p l) :
    (l.map (reducedPower R p)).prod.ofConv
      ((admissibleExponent p l).prod fun s k ↦ xi (s + 1) ^ k) = 1 := by
  induction l with
  | nil => simp [LinearMap.convOne_def]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ofConv_reducedPower_mul_admissibleExponent_cons hl le_rfl,
      ite_eq_left rfl, ih (isAdmissibleSequence_cons.1 hl).2.2]

/-- **Milnor's pairing is triangular**: for a sequence `i₁, …, iₖ` of positive integers, the product
`P^i₁ ⋯ P^iₖ` vanishes on the monomial of any admissible sequence which is smaller than
`i₁, …, iₖ` in the lexicographic order. -/
theorem ofConv_prod_reducedPower_eq_zero_of_lt {l l' : List ℕ} (hl : IsAdmissibleSequence p l)
    (hl' : 0 ∉ l') (h : l < l') :
    (l'.map (reducedPower R p)).prod.ofConv
      ((admissibleExponent p l).prod fun s k ↦ xi (s + 1) ^ k) = 0 := by
  induction l' generalizing l with
  | nil => simp at h
  | cons i' l' ih =>
    rw [List.mem_cons, not_or] at hl'
    rw [List.map_cons, List.prod_cons]
    cases l with
    | nil =>
      rw [ofConv_reducedPower_mul]
      simp [coeff_one, Ne.symm hl'.1]
    | cons i l =>
      have hle : i ≤ i' := List.head_le_of_lt h
      rw [ofConv_reducedPower_mul_admissibleExponent_cons hl hle]
      split_ifs with hi
      · subst hi
        exact ih (isAdmissibleSequence_cons.1 hl).2.2 hl'.2 (by simpa using h)
      · rfl

variable (R p) in
/-- **The admissible products of reduced powers are linearly independent.** -/
theorem linearIndependent_prod_reducedPower :
    LinearIndependent R fun l : {l // IsAdmissibleSequence p l} ↦
      ((l : List ℕ).map (reducedPower R p)).prod := by
  refine .of_dual_eq_zero_of_not_lt_of_isRightRegular _ (fun l ↦ (LinearMap.applyₗ
    ((admissibleExponent p l).prod fun s k ↦ xi (s + 1) ^ k)) ∘ₗ
      (WithConv.linearEquiv R _).toLinearMap) (fun l ↦ (l : List ℕ)) (fun l l' hne hlt ↦ ?_)
    fun l ↦ ?_
  · simpa using ofConv_prod_reducedPower_eq_zero_of_lt (R := R) l.property
      (isAdmissibleSequence_iff.1 l'.property).2
      ((not_lt.1 hlt).lt_of_ne fun h ↦ hne (Subtype.ext h))
  · simpa [ofConv_prod_reducedPower_admissibleExponent l.property] using
      (isRegular_one (R := R)).right

/-! ### The graded dual -/

private theorem totalPower_xi_succ_mem_homogeneousSubmodule (s : ℕ) :
    totalPower R p (xi (s + 1)) ∈ homogeneousSubmodule R p ((p ^ (s + 1) - 1 : ℕ) : ℤ) := by
  have hp : 0 < p := expChar_pos R p
  have hcast (n : ℕ) : ((p ^ n - 1 : ℕ) : ℤ) = p ^ n - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp)]
    simp
  rw [totalPower_xi_succ]
  refine Submodule.add_mem _ (mem_homogeneousSubmodule.2 fun i ↦ ?_)
    (mem_homogeneousSubmodule.2 fun i ↦ ?_)
  · rw [coeff_C]
    split_ifs with hi
    · simpa [hi] using MvPolynomial.isWeightedHomogeneous_X R _ s
    · simpa using MvPolynomial.isWeightedHomogeneous_zero R _ _
  · rw [coeff_C_mul_X_pow]
    split_ifs with hi
    · have hd : ((p ^ (s + 1) - 1 : ℕ) : ℤ) - (p - 1) * i = ((p ^ s - 1 : ℕ) : ℤ) := by
        rw [hcast, hcast, hi]
        push_cast
        ring
      rw [hd]
      cases s with
      | zero => simpa using MvPolynomial.isWeightedHomogeneous_one R _
      | succ s => simpa using MvPolynomial.isWeightedHomogeneous_X R _ s
    · simpa using MvPolynomial.isWeightedHomogeneous_zero R _ _

private theorem totalPower_prod_mem_homogeneousSubmodule (c : ℕ →₀ ℕ) :
    totalPower R p (c.prod fun s k ↦ xi (s + 1) ^ k) ∈
      homogeneousSubmodule R p (c.weight fun s ↦ ((p ^ (s + 1) - 1 : ℕ) : ℤ)) := by
  rw [map_finsuppProd, Finsupp.weight_apply]
  simp only [map_pow]
  exact SetLike.prod_pow_mem_graded _ _ _ _ fun s _ ↦
    totalPower_xi_succ_mem_homogeneousSubmodule s

/-- **Products of reduced powers are homogeneous**: `P^i₁ ⋯ P^iₖ` vanishes on the monomials whose
degree is not `(p - 1) (i₁ + ⋯ + iₖ)`, where `ξₙ` has degree `p ^ n - 1`. -/
theorem ofConv_prod_reducedPower_eq_zero_of_weight_ne {l : List ℕ} {c : ℕ →₀ ℕ}
    (h : c.weight (fun s ↦ p ^ (s + 1) - 1) ≠ (p - 1) * l.sum) :
    (l.map (reducedPower R p)).prod.ofConv (c.prod fun s k ↦ xi (s + 1) ^ k) = 0 := by
  induction l generalizing c with
  | nil =>
    obtain ⟨s, hs⟩ : ∃ s, c s ≠ 0 := by
      by_contra! hc
      exact h (by simp [show c = 0 from Finsupp.ext hc])
    rw [List.map_nil, List.prod_nil, ← reducedPower_zero, ofConv_reducedPower_prod,
      ite_eq_right fun hc ↦ hs (by simp [hc])]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ofConv_reducedPower_mul]
    refine (Submodule.span_le (p := LinearMap.ker (l.map (reducedPower R p)).prod.ofConv)).2 ?_
      ((monomialBasis R p).mem_span_repr_support _)
    rintro _ ⟨d, hd, rfl⟩
    rw [mem_coe, Finsupp.mem_support_iff, monomialBasis_repr] at hd
    rw [SetLike.mem_coe, LinearMap.mem_ker, monomialBasis_apply]
    refine ih fun hdl ↦ h ?_
    have hw := mem_homogeneousSubmodule.1 (totalPower_prod_mem_homogeneousSubmodule c) i hd
    have hcast (e : ℕ →₀ ℕ) : e.weight (fun s ↦ ((p ^ (s + 1) - 1 : ℕ) : ℤ)) =
        (e.weight fun s ↦ p ^ (s + 1) - 1 : ℕ) :=
      Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) _ e
    rw [hcast, hcast, hdl] at hw
    have hp : 1 ≤ p := expChar_pos R p
    rw [List.sum_cons]
    zify [hp] at hw ⊢
    linear_combination -hw

/-- The functionals dual to monomials are combinations of admissible products: this inverts the
unitriangular matrix of Milnor's pairing in each degree. -/
private theorem toConv_coord_mem_span (hp : 1 < p) (c : ℕ →₀ ℕ) :
    WithConv.toConv ((monomialBasis R p).coord c) ∈
      Submodule.span R (Set.range fun l : {l // IsAdmissibleSequence p l} ↦
        ((l : List ℕ).map (reducedPower R p)).prod) := by
  classical
  have hp₀ : p ≠ 0 := by lia
  obtain ⟨⟨l, hl⟩, rfl⟩ := (admissibleExponentEquiv hp₀).surjective c
  rw [admissibleExponentEquiv_apply]
  -- The admissible sequences of the same degree form a finite set. In the reversed order, each
  -- product is the functional dual to its own monomial plus a combination of the earlier ones.
  let S : Set (List ℕ) := {l' | IsAdmissibleSequence p l' ∧ l'.sum = l.sum}
  have hS : S.Finite := .of_injOn (t := {c | c.weight (fun s ↦ p ^ (s + 1) - 1) ≤
      (p - 1) * l.sum}) (fun l' h ↦ by
        simp [Set.mem_ofPred_eq, h.1.weight_pow_sub_one_admissibleExponent, h.2])
    (admissibleExponent_injOn.mono fun _ h ↦ h.1) (finite_setOf_weight_le hp _)
  have : Finite S := hS
  have hspan := TauCeti.Submodule.span_image_eq_span_image_of_sub_mem_span_image_apply_lt (R := R)
    (OrderDual.toDual : S ≃ Sᵒᵈ) (s := Set.univ)
    (x := fun m ↦ WithConv.toConv ((monomialBasis R p).coord (admissibleExponent p (m : List ℕ))))
    (z := fun m ↦ ((m : List ℕ).map (reducedPower R p)).prod)
    (fun ⟨m, hm⟩ _ ↦ ?_) fun _ _ _ _ ↦ Set.mem_univ _
  · refine Submodule.span_mono ?_ (hspan.ge (Submodule.subset_span
      ⟨⟨l, hl, rfl⟩, Set.mem_univ _, rfl⟩))
    rintro _ ⟨m, -, rfl⟩
    exact ⟨⟨m, m.property.1⟩, rfl⟩
  have hsum := (monomialBasis R p).sum_dual_apply_smul_coord_of_forall_notMem
    (m.map (reducedPower R p)).prod.ofConv (s := hS.toFinset.image (admissibleExponent p))
    fun c hc ↦ ?_
  · simp only [monomialBasis_apply] at hsum
    rw [sum_image fun a ha b hb ↦ admissibleExponent_injOn (hS.mem_toFinset.1 ha).1
      (hS.mem_toFinset.1 hb).1, ← add_sum_erase _ _ (hS.mem_toFinset.2 hm),
      ofConv_prod_reducedPower_admissibleExponent hm.1, one_smul] at hsum
    rw [← WithConv.toConv_ofConv (m.map (reducedPower R p)).prod, ← hsum, WithConv.toConv_add,
      add_sub_cancel_left, WithConv.toConv_sum]
    refine Submodule.sum_mem _ fun a ha ↦ ?_
    rw [mem_erase, hS.mem_toFinset] at ha
    rw [WithConv.toConv_smul]
    rcases lt_or_gt_of_ne ha.1 with h | h
    · rw [ofConv_prod_reducedPower_eq_zero_of_lt ha.2.1 (isAdmissibleSequence_iff.1 hm.1).2 h,
        zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha.2⟩, h, rfl⟩)
  · obtain ⟨⟨m', hm'⟩, rfl⟩ := (admissibleExponentEquiv hp₀).surjective c
    rw [admissibleExponentEquiv_apply] at hc ⊢
    rw [monomialBasis_apply]
    refine ofConv_prod_reducedPower_eq_zero_of_weight_ne fun h ↦ hc ?_
    rw [hm'.weight_pow_sub_one_admissibleExponent] at h
    refine mem_image_of_mem _ (hS.mem_toFinset.2 ⟨hm', ?_⟩)
    rw [Nat.eq_of_mul_eq_mul_left (by lia) h, hm.2]

/-- For `p ≠ 1`, the reduced powers belong to the graded dual. -/
theorem reducedPower_mem_gradedDual (hp : p ≠ 1) (i : ℕ) :
    reducedPower R p i ∈ gradedDual R p := by
  rw [mem_gradedDual_iff_exists_forall_le_weight hp]
  refine ⟨i * (p - 1) + 1, fun c hc ↦ ?_⟩
  rw [ofConv_reducedPower_prod, ite_eq_right]
  rintro rfl
  simp [Finsupp.weight_single] at hc

variable (R p) in
/-- **The admissible products of reduced powers span the graded dual** of the Milnor Hopf algebra
for `p ≠ 1`. The graded dual is the union of the finite subalgebras dual to the quotients by the
ideals `chainHopfIdeal R p N`. For `p ≠ 1` it consists of the functionals which vanish on all
monomials of large degree, by
`TauCeti.MilnorHopfAlgebra.mem_gradedDual_iff_exists_forall_le_weight`. -/
theorem span_prod_reducedPower (hp : p ≠ 1) :
    Submodule.span R (Set.range fun l : {l // IsAdmissibleSequence p l} ↦
      ((l : List ℕ).map (reducedPower R p)).prod) =
      Subalgebra.toSubmodule (gradedDual R p) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun φ hφ ↦ ?_
  · rintro _ ⟨l, rfl⟩
    refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact reducedPower_mem_gradedDual hp i
  · rw [Subalgebra.mem_toSubmodule, mem_gradedDual_iff_exists_forall_le_weight hp] at hφ
    obtain ⟨d, hd⟩ := hφ
    have hp : 1 < p := lt_of_le_of_ne (expChar_pos R p) hp.symm
    have h := (monomialBasis R p).sum_dual_apply_smul_coord_of_forall_notMem φ.ofConv
      (s := (finite_setOf_weight_le hp d).toFinset) fun c hc ↦ by
        rw [monomialBasis_apply]
        exact hd c (le_of_lt (by simpa using hc))
    rw [← WithConv.toConv_ofConv φ, ← h, WithConv.toConv_sum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    rw [WithConv.toConv_smul]
    exact Submodule.smul_mem _ _ (toConv_coord_mem_span hp c)

end Bialgebra

end MilnorHopfAlgebra

end TauCeti
