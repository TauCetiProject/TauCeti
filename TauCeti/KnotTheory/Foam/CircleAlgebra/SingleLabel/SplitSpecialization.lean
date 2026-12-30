/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.SingleLabel.Specialization
public import TauCeti.KnotTheory.Foam.CircleAlgebra.SplitSeparable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.LinearAlgebra.Vandermonde

/-!
# The split specialization of the equivariant coefficient ring

Let `r = (r₁, …, r_N)` be an ordered tuple of elements of a commutative ring `R`, and let
`Δ = det (vandermonde r) = ∏_{i<j} (r_j − r_i)` be its Vandermonde determinant. The *split
specialization* of the equivariant coefficient ring `R[e₁, …, e_N]` is the coefficient system

`splitSpecialization r : R[e₁, …, e_N] →ₐ[R] R[1/Δ]`, `e_k ↦ e_k(r₁, …, r_N)`,

the coefficient specialization (`TauCeti.CircleAlgebra.coefficientSpecialization`) along the split
polynomial `P_r = ∏ᵢ (x − rᵢ)` over `R[1/Δ] = Localization.Away Δ`. It carries the one-labelled
circle polynomial `P_N` to `P_r`, and over `R[1/Δ]` the differences `rᵢ − rⱼ` of distinct roots
are units, so `P_r` is split separable (`TauCeti.IsSplitSeparable`): by
`TauCeti.IsSplitSeparable.equivPi` the specialized one-labelled circle algebra `R[1/Δ][x]/(P_r)` is
the product of `N` copies of `R[1/Δ]`, with an idempotent for each root.

The main case is `R = ℤ` with `r` a tuple of distinct integers. Then `Δ ≠ 0` and the scalar change
`ℤ → ℤ[1/Δ]` is injective (`IsLocalization.injective`), so an equality of integers
can be detected after the split specialization. The product `∏_{i<j} (rᵢ − r_j)` differs from `Δ`
by the sign `(−1)^(N(N−1)/2)`, a unit, so inverting either gives canonically isomorphic rings; we
invert Mathlib's Vandermonde determinant. The target carries no grading. For `N = 2` and the roots
`(1, −1)` it sends `e₁ ↦ 0` and `e₂ ↦ −1`, and the circle polynomial becomes `x² − 1` over
`ℤ[1/2]`
(`TauCeti.CircleAlgebra.map_singleLabelPolynomial_splitSpecialization_one_neg_one`).

This rank-two split specialization is a member of the *`T`-family*
`tFamilySpecialization : R[e₁, e₂] → R[T]`, `e₁ ↦ 0`, `e₂ ↦ -T`, with circle polynomial `x² - T`.
At `T = 0` the family is the coefficient system `e₁, e₂ ↦ 0` of Khovanov homology, with polynomial
`x²`. At `T = 1` it is Lee's deformation `x² - 1`, which becomes the split specialization at the
roots `(1, -1)` when `2` is inverted.

## Main definitions

* `TauCeti.CircleAlgebra.splitSpecialization r`: the coefficient system
  `R[e₁, …, e_N] →ₐ[R] Localization.Away (vandermonde r).det` of the split polynomial
  `∏ᵢ (x − rᵢ)`.
* `TauCeti.CircleAlgebra.tFamilySpecialization`: the coefficient system `e₁ ↦ 0`, `e₂ ↦ -T`.

## Main statements

* `TauCeti.CircleAlgebra.isSplitSeparable_coefficientSpecialization_prod_X_sub_C`: over any
  `R`-algebra, the specialization of the circle polynomial along `∏ᵢ (x − rᵢ)` is split separable
  when the differences of distinct roots are units.
* `TauCeti.CircleAlgebra.splitSpecialization_eq_comp`: the split specialization is the
  specialization `R[e₁, …, e_N] → R` at the roots, `e_k ↦ e_k(r)`, followed by `R → R[1/Δ]`.
* `TauCeti.CircleAlgebra.splitSpecialization_X`: `e_(k+1) ↦ e_(k+1)(r₁, …, r_N)`.
* `TauCeti.CircleAlgebra.map_singleLabelPolynomial_splitSpecialization`: the circle polynomial
  specializes to `∏ᵢ (x − rᵢ)`.
* `TauCeti.CircleAlgebra.isSplitSeparable_splitSpecialization`: the specialized circle
  polynomial is split separable with roots `rᵢ`.
* `TauCeti.CircleAlgebra.aeval_zero_comp_tFamilySpecialization`,
  `TauCeti.CircleAlgebra.aeval_one_comp_tFamilySpecialization`: the `T`-family at `T = 0` is the
  specialization `e₁, e₂ ↦ 0`, and at `T = 1` the split specialization at the roots `(1, −1)`.

## References

* M. Ehrig, D. Tubbenhauer, P. Wedrich, *Functoriality of colored link homologies*, Proc. Lond.
  Math. Soc. 117 (2018), 996-1040, cited in the numbering of arXiv:1703.06691v2: Lemma 2.28 and
  the remark following its statement, the specialization of the equivariant parameters at
  distinct roots, for which rational roots suffice.
* E. S. Lee, *An endomorphism of the Khovanov invariant*, Adv. Math. 197 (2005), 554-586, for the
  deformation `x² - 1`.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.CircleAlgebra

/-- The specialization of the circle polynomial along a split polynomial `∏ᵢ (x − rᵢ)` over an
`R`-algebra `S` is split separable with roots `rᵢ` when the differences of distinct roots are
units of `S`. -/
theorem isSplitSeparable_coefficientSpecialization_prod_X_sub_C {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {N : ℕ} {r : Fin N → S}
    (h : Pairwise fun i j ↦ IsUnit (r i - r j)) :
    IsSplitSeparable N
      ((singleLabelPolynomial R N).map
        (coefficientSpecialization R N (∏ i, (Polynomial.X - Polynomial.C (r i))) :
          MvPolynomial (Fin N) R →+* S)) r where
  eq_prod := map_singleLabelPolynomial_coefficientSpecialization_prod_X_sub_C R N r
  isUnit_sub _ _ := @h _ _

variable {R : Type*} [CommRing R] {N : ℕ} (r : Fin N → R)

/-- **The split specialization** of the equivariant coefficient ring `R[e₁, …, e_N]` at the
ordered roots `r = (r₁, …, r_N)`: the coefficient system `e_k ↦ e_k(r₁, …, r_N)` with values in
the localization `R[1/Δ]` away from the Vandermonde determinant `Δ` of `r`, that is, the
coefficient specialization along the split polynomial `∏ᵢ (x − rᵢ)`. Over `R[1/Δ]` the
differences of distinct roots are units, so this polynomial is split separable
(`isSplitSeparable_splitSpecialization`). -/
def splitSpecialization :
    MvPolynomial (Fin N) R →ₐ[R] Localization.Away (Matrix.vandermonde r).det :=
  coefficientSpecialization R N
    (∏ i, (Polynomial.X - Polynomial.C (algebraMap R (Localization.Away (Matrix.vandermonde r).det)
      (r i))))

/-- The split specialization is the specialization of `R[e₁, …, e_N]` to `R` at the roots,
`e_k ↦ e_k(r)`, followed by the localization map `R → R[1/Δ]`. -/
theorem splitSpecialization_eq_comp :
    splitSpecialization r =
      (Algebra.ofId R (Localization.Away (Matrix.vandermonde r).det)).comp
        (coefficientSpecialization R N (∏ i, (Polynomial.X - Polynomial.C (r i)))) := by
  rw [← coefficientSpecialization_map, splitSpecialization, Polynomial.map_prod]
  simp

/-- The split specialization of `p` is the image in `R[1/Δ]` of the specialization of `p` at the
roots. -/
theorem splitSpecialization_apply (p : MvPolynomial (Fin N) R) :
    splitSpecialization r p =
      algebraMap R _
        (coefficientSpecialization R N (∏ i, (Polynomial.X - Polynomial.C (r i))) p) := by
  rw [splitSpecialization_eq_comp, AlgHom.comp_apply, Algebra.ofId_apply]

/-- The split specialization sends `e_(k+1)` to the elementary symmetric function
`e_(k+1)(r₁, …, r_N)` of the roots. -/
@[simp] theorem splitSpecialization_X (k : Fin N) :
    splitSpecialization r (X k) = algebraMap R _ (aeval r (esymm (Fin N) R (k.val + 1))) := by
  rw [splitSpecialization_apply, coefficientSpecialization_prod_X_sub_C, aeval_X]

/-- **The split specialization of the circle polynomial** is the split polynomial
`∏ᵢ (x − rᵢ)` over `R[1/Δ]`. -/
theorem map_singleLabelPolynomial_splitSpecialization :
    (singleLabelPolynomial R N).map
        (splitSpecialization r :
          MvPolynomial (Fin N) R →+* Localization.Away (Matrix.vandermonde r).det) =
      ∏ i, (Polynomial.X - Polynomial.C (algebraMap R _ (r i))) :=
  map_singleLabelPolynomial_coefficientSpecialization_prod_X_sub_C R N _

/-- **The split specialization is split separable**: the circle polynomial specializes to
`∏ᵢ (x − rᵢ)` over `R[1/Δ]`, whose roots have unit differences. -/
theorem isSplitSeparable_splitSpecialization :
    IsSplitSeparable N
      ((singleLabelPolynomial R N).map (splitSpecialization r :
        MvPolynomial (Fin N) R →+* Localization.Away (Matrix.vandermonde r).det))
      fun i ↦ algebraMap R _ (r i) :=
  isSplitSeparable_coefficientSpecialization_prod_X_sub_C fun _ _ hij ↦ by
    simpa using RingHom.isUnit_map_sub_of_isUnit_map_det_vandermonde (algebraMap R _)
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Matrix.vandermonde r).det)
        (Matrix.vandermonde r).det) hij

/-! ### Rank two -/

/-- At rank two with the roots `(1, −1)`, the split specialization sends `e₁` to `0`. -/
theorem splitSpecialization_one_neg_one_X_zero :
    splitSpecialization ![(1 : ℤ), -1] (X 0) = 0 := by
  simp [esymm_one, Fin.sum_univ_two]

/-- At rank two with the roots `(1, −1)`, the split specialization sends `e₂` to `−1`. -/
theorem splitSpecialization_one_neg_one_X_one :
    splitSpecialization ![(1 : ℤ), -1] (X 1) = -1 := by
  rw [splitSpecialization_X]
  have : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} :=
    Finset.powersetCard_self _
  simp [esymm, this]

/-- At rank two with the roots `(1, −1)`, whose Vandermonde determinant is `−2`, the circle
polynomial `x² − e₁x + e₂` specializes to `x² − 1 = (x − 1)(x + 1)` over `ℤ[1/2]`. -/
theorem map_singleLabelPolynomial_splitSpecialization_one_neg_one :
    (singleLabelPolynomial ℤ 2).map
        (splitSpecialization ![(1 : ℤ), -1] :
          MvPolynomial (Fin 2) ℤ →+* Localization.Away (Matrix.vandermonde ![(1 : ℤ), -1]).det) =
      Polynomial.X ^ 2 - 1 := by
  rw [map_singleLabelPolynomial_splitSpecialization, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, sub_neg_eq_add]
  ring

/-! ### The `T`-family -/

variable (R)

/-- The **`T`-family** of rank-two coefficient systems: the specialization `R[e₁, e₂] → R[T]`
along `x² - T`, that is `e₁ ↦ 0` and `e₂ ↦ -T`. Its value at `T = 0` is the coefficient system
`x²` of Khovanov homology and its value at `T = 1` is Lee's deformation `x² - 1`. -/
def tFamilySpecialization : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  coefficientSpecialization R 2 (Polynomial.X ^ 2 - Polynomial.C Polynomial.X)

theorem tFamilySpecialization_def :
    tFamilySpecialization R =
      coefficientSpecialization R 2 (Polynomial.X ^ 2 - Polynomial.C Polynomial.X) := (rfl)

/-- The `T`-family sends `e₁` to `0`. -/
@[simp] theorem tFamilySpecialization_X_zero : tFamilySpecialization R (X 0) = 0 := by
  simp [tFamilySpecialization, Polynomial.coeff_X_pow]

/-- The `T`-family sends `e₂` to `-T`. -/
@[simp] theorem tFamilySpecialization_X_one :
    tFamilySpecialization R (X 1) = -Polynomial.X := by
  simp [tFamilySpecialization, Polynomial.coeff_X_pow]

/-- The circle polynomial of the `T`-family is `x² - T`. -/
theorem map_singleLabelPolynomial_tFamilySpecialization :
    (singleLabelPolynomial R 2).map
        (tFamilySpecialization R : MvPolynomial (Fin 2) R →+* Polynomial R) =
      Polynomial.X ^ 2 - Polynomial.C Polynomial.X := by
  simp [singleLabelPolynomial_two, sub_eq_add_neg]

/-- Evaluating the `T`-family at `T = t` gives the coefficient system `x² - t`. -/
theorem aeval_comp_tFamilySpecialization {S : Type*} [CommRing S] [Algebra R S] (t : S) :
    (Polynomial.aeval t).comp (tFamilySpecialization R) =
      coefficientSpecialization R 2 (Polynomial.X ^ 2 - Polynomial.C t) := by
  rw [tFamilySpecialization, ← coefficientSpecialization_map]
  simp

/-- At `T = 0` the `T`-family is the specialization `e₁, e₂ ↦ 0` of Khovanov homology. -/
theorem aeval_zero_comp_tFamilySpecialization {S : Type*} [CommRing S] [Algebra R S] :
    (Polynomial.aeval (0 : S)).comp (tFamilySpecialization R) = aeval 0 := by
  ext i
  fin_cases i <;> simp

/-- At `T = 1`, after inverting the Vandermonde determinant `-2` of `(1, -1)`, the `T`-family is
the split specialization at the roots `(1, -1)`. -/
theorem aeval_one_comp_tFamilySpecialization :
    (Polynomial.aeval 1).comp (tFamilySpecialization R) = splitSpecialization ![(1 : R), -1] := by
  rw [aeval_comp_tFamilySpecialization, splitSpecialization_eq_comp,
    ← coefficientSpecialization_map]
  congr 1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_X]
  ring

end TauCeti.CircleAlgebra
