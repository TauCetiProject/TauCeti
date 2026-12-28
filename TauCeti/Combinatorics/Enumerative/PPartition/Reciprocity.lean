/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.InvVars
public import TauCeti.Combinatorics.Enumerative.PPartition.ComplLabel
public import TauCeti.Combinatorics.Enumerative.PPartition.MvGeneratingFunction

/-!
# Reciprocity for the generating function of P-partitions

Let `P` be a finite poset with `p` elements and `γ : P → L` an injective labelling. The generating
function `F_(P,γ) = ∑_f ∏_t x_t^(f t)` of the `(P, γ)`-partitions
(`TauCeti.pPartitionMvGenFun`) is a rational function: Stanley's theorem writes it as the sum over
the linear extensions `w` of `P` of the fractions `N_w / D_w`. This file takes that sum in the field
of rational functions, `TauCeti.pPartitionRatFun R γ`, and shows that it is the value of the series:
`TauCeti.pPartitionRatFun R γ = A / B` exactly when `F_(P,γ) B = A` as power series, for polynomials
`A` and `B ≠ 0` (`TauCeti.pPartitionRatFun_eq_div_iff`).

**Stanley's reciprocity theorem** compares `γ` with the labelling `γ'` obtained by reversing the
order of the labels, which exchanges the weak and the strict inequalities in the definition of a
P-partition:

`x_P F_(P,γ')(x) = (-1)^p F_(P,γ)(1/x)`, where `x_P = ∏_t x_t`

(`TauCeti.invVars_pPartitionRatFun`). Here `F ↦ F(1/x)` is the substitution `x_t ↦ x_t⁻¹` in
rational functions, `MvPolynomial.invVars`. For a natural labelling `γ` it relates the generating
functions of the monotone and of the strictly monotone maps `P → ℕ`. The theorem holds for each
linear extension separately. Inverting the variables in `D_w = ∏_i (1 - s_i)` gives
`(-1)^p D_w / ∏_i s_i`, and the descents of the label word for `γ'` are the ascents of the word for
`γ`, so that `x_P N_w N'_w = ∏_i s_i` (`TauCeti.suffixMonomial_zero_mul_pPartitionConeNum_mul`).

The labelling `γ'` is written `OrderDual.toDual ∘ γ`, as in the reciprocity theorem for the order
polynomial (`TauCeti.orderPolynomial_comp_neg_X`). The complementary labelling
`TauCeti.complLabel γ`, with natural numbers as labels, has the same rational function
(`TauCeti.pPartitionRatFun_complLabel`), and `TauCeti.prod_X_mul_pPartitionRatFun_complLabel` is
the theorem in that form.

## Main definitions

* `TauCeti.pPartitionRatFun R γ`: the generating function of the `(P, γ)`-partitions as a rational
  function.

## Main results

* `TauCeti.exists_pPartitionRatFun_eq_div`, `TauCeti.pPartitionRatFun_eq_div_iff`: it is the value
  of the power series `TauCeti.pPartitionMvGenFun R γ`.
* `TauCeti.pPartitionRatFun_congr_label`: it depends on `γ` only through the covering pairs that `γ`
  labels decreasingly.
* `TauCeti.invVars_pPartitionConeNum_div_pPartitionConeDenom`: reciprocity for one cone.
* `TauCeti.invVars_pPartitionRatFun`, `TauCeti.prod_X_mul_pPartitionRatFun_complLabel`: Stanley's
  reciprocity theorem.

## References

* R. P. Stanley, *Ordered structures and partitions*, Memoirs of the AMS 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15.3, Lemma 3.15.9 and
  Theorem 3.15.10. Stanley's P-partitions are order-reversing.
* I. M. Gessel, *A historical survey of P-partitions*, arXiv:1506.03508, §7.1.
-/

public section

namespace TauCeti

open Finset
open Function (Injective)

variable {P L : Type*} {n : ℕ}

section Cone

variable (R : Type*) [CommRing R] [IsDomain R]

/-- Inverting the variables inverts the monomials `s_i`. -/
@[simp]
theorem invVars_algebraMap_suffixMonomial (w : Fin n → P) (i : ℕ) :
    MvPolynomial.invVars (algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R))
        (suffixMonomial R w i)) =
      (algebraMap (MvPolynomial P R) _ (suffixMonomial R w i))⁻¹ := by
  simp [suffixMonomial_def, map_prod]

/-- Inverting the variables inverts the monomial `N_w`. -/
@[simp]
theorem invVars_algebraMap_pPartitionConeNum [LT L] [DecidableLT L] (γ : P → L) (w : Fin n → P) :
    MvPolynomial.invVars (algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R))
        (pPartitionConeNum R γ w)) =
      (algebraMap (MvPolynomial P R) _ (pPartitionConeNum R γ w))⁻¹ := by
  simp [pPartitionConeNum_def, map_prod]

/-- Inverting the variables in `D_w = ∏_(i < n) (1 - s_i)` gives `(-1)^n D_w / ∏_(i < n) s_i`. -/
theorem invVars_algebraMap_pPartitionConeDenom (w : Fin n → P) :
    MvPolynomial.invVars (algebraMap (MvPolynomial P R) _ (pPartitionConeDenom R w)) =
      (-1) ^ n * algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R))
        (pPartitionConeDenom R w) /
          algebraMap (MvPolynomial P R) _ (∏ i : Fin n, suffixMonomial R w i) := by
  have h (i : Fin n) := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial P R)
    (FractionRing (MvPolynomial P R)))).mpr (suffixMonomial_ne_zero R w i)
  rw [pPartitionConeDenom_def, map_prod, map_prod, map_prod,
    ← Fin.prod_const n (-1 : FractionRing _), ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [map_sub, map_one, invVars_algebraMap_suffixMonomial]
  field_simp [h i]
  ring

/-- **Reciprocity for a cone** [Stanley, Lemma 3.15.9]: for a word `w : Fin n → P` with distinct
labels, inverting the variables in `N_w / D_w` gives `(-1)^n s_0 N'_w / D_w`, where `N'_w` is the
numerator for `γ` with the order of the labels reversed. -/
theorem invVars_pPartitionConeNum_div_pPartitionConeDenom [LinearOrder L] {γ : P → L}
    {w : Fin n → P} (h : Injective (γ ∘ w)) :
    MvPolynomial.invVars (algebraMap (MvPolynomial P R) _ (pPartitionConeNum R γ w) /
        algebraMap (MvPolynomial P R) _ (pPartitionConeDenom R w)) =
      (-1) ^ n * (algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R))
        (suffixMonomial R w 0) *
          (algebraMap (MvPolynomial P R) _ (pPartitionConeNum R (OrderDual.toDual ∘ γ) w) /
            algebraMap (MvPolynomial P R) _ (pPartitionConeDenom R w))) := by
  have hinj := IsFractionRing.injective (MvPolynomial P R) (FractionRing (MvPolynomial P R))
  have hD := (map_ne_zero_iff _ hinj).mpr (pPartitionConeDenom_ne_zero R w)
  have hs := (map_ne_zero_iff _ hinj).mpr (suffixMonomial_ne_zero R w 0)
  have hN := (map_ne_zero_iff _ hinj).mpr (pPartitionConeNum_ne_zero R γ w)
  have hN' := (map_ne_zero_iff _ hinj).mpr (pPartitionConeNum_ne_zero R (OrderDual.toDual ∘ γ) w)
  rw [map_div₀, invVars_algebraMap_pPartitionConeNum, invVars_algebraMap_pPartitionConeDenom,
    ← suffixMonomial_zero_mul_pPartitionConeNum_mul R h, map_mul, map_mul]
  field_simp
  rw [← pow_mul, mul_comm n, pow_mul, neg_one_sq, one_pow]

end Cone

section RationalFunction

variable (R : Type*) [CommRing R] [IsDomain R] [PartialOrder P] [Fintype P]

open Classical in
/-- The **generating function of the P-partitions as a rational function**: the sum `∑_w N_w / D_w`
over the linear extensions `w` of a finite poset `P` labelled by `γ`, in the field of rational
functions in variables indexed by `P`. For an injective labelling it is the value of the power
series `TauCeti.pPartitionMvGenFun R γ` (`TauCeti.pPartitionRatFun_eq_div_iff`). -/
noncomputable def pPartitionRatFun [LT L] [DecidableLT L] (γ : P → L) :
    FractionRing (MvPolynomial P R) :=
  ∑ w : LinExt P (Fintype.card P),
    algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R)) (pPartitionConeNum R γ w.val) /
      algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R)) (pPartitionConeDenom R w.val)

open Classical in
/-- `pPartitionRatFun R γ` is the sum of the fractions `N_w / D_w` over the linear extensions `w`
of `P`. -/
theorem pPartitionRatFun_def [LT L] [DecidableLT L] (γ : P → L) :
    pPartitionRatFun R γ = ∑ w : LinExt P (Fintype.card P),
      algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R))
          (pPartitionConeNum R γ w.val) /
        algebraMap (MvPolynomial P R) (FractionRing (MvPolynomial P R))
          (pPartitionConeDenom R w.val) := by
  rw [pPartitionRatFun]

variable [LinearOrder L] {γ : P → L}

/-- The complementary labelling and the labelling with the order of the labels reversed have the
same rational function. -/
@[simp]
theorem pPartitionRatFun_complLabel :
    pPartitionRatFun R (complLabel γ) = pPartitionRatFun R (OrderDual.toDual ∘ γ) := by
  have h (w : LinExt P (Fintype.card P)) :
      descentSet (complLabel γ ∘ w.val) = descentSet (OrderDual.toDual ∘ γ ∘ w.val) := by
    ext i
    simp [mem_descentSet]
  simp only [pPartitionRatFun_def, pPartitionConeNum_def, h, Function.comp_assoc]

/-- **The generating function of the P-partitions is rational**, for an injective labelling: there
are polynomials `A` and `B` with `F_(P,γ) B = A` as power series and `B` of constant coefficient
`1`, and `pPartitionRatFun R γ` is the quotient `A / B`. -/
theorem exists_pPartitionRatFun_eq_div (hγ : Injective γ) :
    ∃ A B : MvPolynomial P R, MvPolynomial.constantCoeff B = 1 ∧
      pPartitionMvGenFun R γ * (B : MvPowerSeries P R) = A ∧
      pPartitionRatFun R γ = algebraMap _ _ A / algebraMap _ _ B := by
  classical
  refine ⟨∑ w : LinExt P (Fintype.card P), pPartitionConeNum R γ w.val *
      ∏ w' ∈ univ.erase w, pPartitionConeDenom R w'.val,
    ∏ w : LinExt P (Fintype.card P), pPartitionConeDenom R w.val, by simp [map_prod], ?_, ?_⟩
  · simpa only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, map_mul, map_prod] using
      pPartitionMvGenFun_mul_prod_pPartitionConeDenom R hγ rfl
  · have hD (w : LinExt P (Fintype.card P)) :=
      (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial P R)
        (FractionRing (MvPolynomial P R)))).mpr (pPartitionConeDenom_ne_zero R w.val)
    rw [eq_div_iff (by rw [map_prod]; exact prod_ne_zero_iff.mpr fun w _ => hD w),
      pPartitionRatFun_def, sum_mul, map_sum, map_prod]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ w), ← mul_assoc, div_mul_cancel₀ _ (hD w), map_mul,
      map_prod]

/-- **`pPartitionRatFun R γ` is the value of the generating function of the P-partitions**, for an
injective labelling: for polynomials `A` and `B ≠ 0`, it is the quotient `A / B` if and only if
`F_(P,γ) B = A` as power series. -/
theorem pPartitionRatFun_eq_div_iff (hγ : Injective γ) {A B : MvPolynomial P R} (hB : B ≠ 0) :
    pPartitionRatFun R γ = algebraMap _ _ A / algebraMap _ _ B ↔
      pPartitionMvGenFun R γ * (B : MvPowerSeries P R) = A := by
  obtain ⟨N, D, hD, hF, h⟩ := exists_pPartitionRatFun_eq_div R hγ
  have hD0 : D ≠ 0 := fun h => by simp [h] at hD
  have hinj := IsFractionRing.injective (MvPolynomial P R) (FractionRing (MvPolynomial P R))
  rw [h, div_eq_div_iff ((map_ne_zero_iff _ hinj).mpr hD0) ((map_ne_zero_iff _ hinj).mpr hB),
    ← map_mul, ← map_mul, hinj.eq_iff, ← MvPolynomial.coe_inj, MvPolynomial.coe_mul,
    MvPolynomial.coe_mul, ← hF, mul_right_comm]
  exact mul_left_inj' (MvPolynomial.coe_eq_zero_iff.not.mpr hD0)

/-- **The rational function depends on the labelling only through its descents along covering
pairs**: if two injective labellings label the same covering pairs `s ⋖ t` decreasingly, then they
have the same rational function. -/
theorem pPartitionRatFun_congr_label {L' : Type*} [LinearOrder L'] {γ' : P → L'}
    (hγ : Injective γ) (hγ' : Injective γ') (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    pPartitionRatFun R γ = pPartitionRatFun R γ' := by
  classical
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  obtain ⟨A, B, hB, hF, hR⟩ := exists_pPartitionRatFun_eq_div R hγ'
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  rw [hR, pPartitionRatFun_eq_div_iff R hγ hB0, pPartitionMvGenFun_congr_label R h, hF]

/-- **Stanley's reciprocity theorem for P-partitions** [Stanley, Theorem 3.15.10]: for an injective
labelling `γ` of a poset with `p` elements, `F_(P,γ)(1/x) = (-1)^p x_P F_(P,γ')(x)`, where `γ'` is
`γ` with the order of the labels reversed and `x_P = ∏_t x_t`. -/
theorem invVars_pPartitionRatFun (hγ : Injective γ) :
    MvPolynomial.invVars (pPartitionRatFun R γ) = (-1) ^ Fintype.card P *
      (algebraMap (MvPolynomial P R) _ (∏ t, MvPolynomial.X t) *
        pPartitionRatFun R (OrderDual.toDual ∘ γ)) := by
  classical
  rw [pPartitionRatFun_def, pPartitionRatFun_def, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [invVars_pPartitionConeNum_div_pPartitionConeDenom R (hγ.comp w.val.injective),
    suffixMonomial_zero]

/-- **Stanley's reciprocity theorem for P-partitions**, for the complementary labelling: for an
injective labelling `γ` of a poset with `p` elements,
`x_P F_(P,complLabel γ)(x) = (-1)^p F_(P,γ)(1/x)`, where `x_P = ∏_t x_t`. -/
theorem prod_X_mul_pPartitionRatFun_complLabel (hγ : Injective γ) :
    algebraMap (MvPolynomial P R) _ (∏ t, MvPolynomial.X t) * pPartitionRatFun R (complLabel γ) =
      (-1) ^ Fintype.card P * MvPolynomial.invVars (pPartitionRatFun R γ) := by
  rw [invVars_pPartitionRatFun R hγ, pPartitionRatFun_complLabel, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

end RationalFunction

end TauCeti
