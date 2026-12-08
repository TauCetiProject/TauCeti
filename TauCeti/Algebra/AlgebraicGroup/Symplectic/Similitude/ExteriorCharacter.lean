/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.PositiveSubring
public import TauCeti.RepresentationTheory.ClassicalGroups.ExteriorPower
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# The exterior characters of `GSp₂g`

The standard representation of `GSp₂g` has, on the symplectic basis `e₁, …, e_g, f₁, …, f_g`,
the torus weights `eᵢ` and `e_t - eᵢ`: the diagonal torus element
`diag(z₁, …, z_g, t/z₁, …, t/z_g)` acts on `eᵢ` by `zᵢ` and on `fᵢ` by `t/zᵢ`. These `2g`
weights are `TauCeti.SymplecticSimilitude.letterWeight`, and their monomials are the `2g` Laurent
letters `zᵢ` and `t/zᵢ` of the character algebra `L_g`.

This file defines the characters built from these letters:

* the pair sums `xᵢ = zᵢ + t/zᵢ` (`TauCeti.SymplecticSimilitude.pairSum`), the character of the
  `i`-th hyperbolic plane;
* the exterior characters `E_k` (`TauCeti.SymplecticSimilitude.exteriorCharacter`), the
  elementary symmetric polynomial of degree `k` in the `2g` letters. The degree `k` is an integer
  and `E_k = 0` outside `0 ≤ k ≤ 2g`. Its value at a torus point is the trace of that point on
  `Λᵏ` of the standard representation;
* the fundamental characters `F_k = E_k - t E_{k-2}` for `1 ≤ k ≤ g`
  (`TauCeti.SymplecticSimilitude.fundamentalCharacter`), the polynomials that the primitive parts
  of the exterior powers (the kernels of contraction with the symplectic form) have as
  characters. The integer indexing is what makes `F₁ = E₁`: the correction `t E_{-1}`
  vanishes, which truncated natural subtraction would get wrong.

Since `zᵢ · (t/zᵢ) = t`, the two letters of a pair contribute `(1 + zᵢU)(1 + (t/zᵢ)U) =
1 + xᵢU + tU²` to the generating function, which gives `∑ₖ E_k Uᵏ = ∏ᵢ (1 + xᵢ U + t U²)`
(`TauCeti.SymplecticSimilitude.mk_exteriorCharacter_eq_prod`). Every Weyl element fixes `t` and
permutes the factors of this product, so all `E_k` and `F_k` are Weyl invariant. In Yu's Remark
7.1.1, `t^{±1}` and `F₁, …, F_g` are polynomial generators of the Weyl-invariant Laurent
polynomials. Writing each factor as `(1 + tU²) + xᵢU` expands the product as
`∑ᵣ eᵣ(x) Uʳ (1 + tU²)^{g-r}`, in the elementary symmetric functions `eᵣ(x)` of the pair sums, so
every `E_k` and `F_k` is a combination of the `eᵣ(x)` with coefficients polynomial in `t`.

## Main declarations

* `TauCeti.SymplecticSimilitude.pairSum`, `TauCeti.SymplecticSimilitude.exteriorCharacter` and
  `TauCeti.SymplecticSimilitude.fundamentalCharacter`.
* `TauCeti.SymplecticSimilitude.mk_exteriorCharacter_eq_prod`: the generating function
  `∑ₖ E_k Uᵏ = ∏ᵢ (1 + xᵢ U + t U²)`.
* `TauCeti.SymplecticSimilitude.exteriorCharacter_natCast_eq_coeff_prod` and
  `TauCeti.SymplecticSimilitude.fundamentalCharacter_eq_coeff`: `E_k` and `F_k` as coefficients
  of `Uᵏ` in the polynomials `∏ᵢ (1 + xᵢ U + t U²)` and `(1 - t U²) ∏ᵢ (1 + xᵢ U + t U²)`.
* `TauCeti.SymplecticSimilitude.prod_one_add_pairSum_eq_sum_esymm`: the expansion
  `∏ᵢ (1 + xᵢ U + t U²) = ∑ᵣ eᵣ(x) Uʳ (1 + t U²)^{g-r}` in the elementary symmetric functions
  of the pair sums.
* `TauCeti.SymplecticSimilitude.exteriorCharacter_mem_invariantSubring` and
  `TauCeti.SymplecticSimilitude.fundamentalCharacter_mem_invariantSubring`: Weyl invariance.
* `TauCeti.SymplecticSimilitude.exteriorCharacter_mem_positiveInvariantSubring` and
  `TauCeti.SymplecticSimilitude.fundamentalCharacter_mem_positiveInvariantSubring`: the `E_k` and
  `F_k` are Weyl-invariant polynomials in the letters, so they lie in the positive invariant
  subring `B_g^W`.
* `TauCeti.SymplecticSimilitude.exteriorCharacter_zero`, `exteriorCharacter_one`,
  `exteriorCharacter_two_mul` and `exteriorCharacter_of_two_mul_lt`: `E₀ = 1`, `E₁ = ∑ᵢ xᵢ`,
  `E_{2g} = t^g` and `E_k = 0` for `k > 2g`.
* `TauCeti.SymplecticSimilitude.character_extPowerRep_diagGL_letterWeight`: at every
  field-valued point `χ` of the torus, the value of `E_d` is the trace of the torus element on
  the `d`-th exterior power of the standard representation.

## References

* H. Yu, *Number of irreducible ℓ-adic local systems on a curve*, arXiv:1807.04659v5, §7.1,
  equation (7.1.1) and Remark 7.1.1.
* S. Sternberg, *Lie Algebras*, §7.9.
-/

public section

noncomputable section

namespace TauCeti.SymplecticSimilitude

variable {g : ℕ}

/-! ### The pair sums -/

/-- **The pair sum** `xᵢ = zᵢ + t/zᵢ`: the character of the `i`-th hyperbolic plane
`span(eᵢ, fᵢ)`. -/
def pairSum (i : Fin g) : Laurent g :=
  monomial (standardWeight i) + monomial (pairedWeight i)

theorem pairSum_def (i : Fin g) :
    pairSum i = monomial (standardWeight i) + monomial (pairedWeight i) :=
  (rfl)

/-- The two letters of a pair multiply to the multiplier: `zᵢ · (t/zᵢ) = t`. -/
theorem monomial_standardWeight_mul_monomial_pairedWeight (i : Fin g) :
    monomial (standardWeight i) * monomial (pairedWeight i) = monomial (multiplierWeight g) := by
  rw [← monomial_add, standardWeight_add_pairedWeight]

/-- A permutation of the pairs moves `xᵢ` to `x_{σ i}`. -/
@[simp]
theorem permLaurent_pairSum (σ : Equiv.Perm (Fin g)) (i : Fin g) :
    permLaurent σ (pairSum i) = pairSum (σ i) := by
  simp [pairSum]

/-- Every pair flip fixes every pair sum: the flip of pair `i` exchanges the two summands of `xᵢ`
and fixes the other `xⱼ`. -/
@[simp]
theorem flipLaurent_pairSum (i j : Fin g) : flipLaurent i (pairSum j) = pairSum j := by
  by_cases h : j = i
  · subst h
    simp [pairSum, add_comm]
  · simp [pairSum, h]

/-! ### The exterior characters -/

variable (g) in
/-- **The exterior character** `E_k`: the elementary symmetric polynomial of degree `k` in the
`2g` letters `zᵢ` and `t/zᵢ`. Its value at a torus point is the trace of that point on the `k`-th
exterior power of the standard representation (`character_extPowerRep_diagGL_letterWeight`).
The degree is an integer, and `E_k = 0` for `k < 0` (and, since there are only
`2g` letters, for `k > 2g`). -/
def exteriorCharacter (k : ℤ) : Laurent g :=
  MvPolynomial.aeval (fun a ↦ monomial (letterWeight a)) (esymmInt (Fin g ⊕ Fin g) ℤ k)

/-- In a natural-number degree, `E_k` is `MvPolynomial.esymm` evaluated at the letters. -/
theorem exteriorCharacter_natCast (k : ℕ) :
    exteriorCharacter g k =
      MvPolynomial.aeval (fun a ↦ monomial (letterWeight a))
        (MvPolynomial.esymm (Fin g ⊕ Fin g) ℤ k) := by
  rw [exteriorCharacter, esymmInt_natCast]

/-- In a natural-number degree, `E_k` is the elementary symmetric function of the multiset of
the `2g` letters. -/
theorem exteriorCharacter_natCast_eq_esymm (k : ℕ) :
    exteriorCharacter g k =
      (Finset.univ.val.map fun a : Fin g ⊕ Fin g ↦ monomial (letterWeight a)).esymm k := by
  rw [exteriorCharacter_natCast, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- In a negative degree, `E_k` vanishes. -/
@[simp]
theorem exteriorCharacter_of_neg {k : ℤ} (hk : k < 0) : exteriorCharacter g k = 0 := by
  rw [exteriorCharacter, esymmInt_of_neg hk, map_zero]

/-- `E_k` vanishes beyond the top degree `2g`. -/
theorem exteriorCharacter_of_two_mul_lt {k : ℤ} (hk : 2 * (g : ℤ) < k) :
    exteriorCharacter g k = 0 := by
  lift k to ℕ using by omega
  rw [exteriorCharacter_natCast, MvPolynomial.esymm_eq_zero_of_card_lt, map_zero]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

@[simp]
theorem exteriorCharacter_zero : exteriorCharacter g 0 = 1 := by
  rw [exteriorCharacter, esymmInt_zero, map_one]

/-- `E₁ = ∑ᵢ xᵢ`: the character of the standard representation. -/
@[simp]
theorem exteriorCharacter_one : exteriorCharacter g 1 = ∑ i, pairSum i := by
  rw [← Nat.cast_one, exteriorCharacter_natCast, MvPolynomial.esymm_one, map_sum,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp [pairSum]

/-- `E_{2g} = t^g`: the top exterior power of the standard representation is the `g`-th power of
the multiplier, since the letters of each pair multiply to `t`. -/
theorem exteriorCharacter_two_mul :
    exteriorCharacter g (2 * g) = monomial (multiplierWeight g) ^ g := by
  have hcard : Fintype.card (Fin g ⊕ Fin g) = 2 * g := by simp [two_mul]
  rw [show (2 * g : ℤ) = ((2 * g : ℕ) : ℤ) by push_cast; ring, exteriorCharacter_natCast, ← hcard,
    MvPolynomial.esymm_card, map_prod, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp [monomial_standardWeight_mul_monomial_pairedWeight]

/-- **The generating function of the exterior characters**:
`∑ₖ E_k Uᵏ = ∏ᵢ (1 + xᵢ U + t U²)`. -/
theorem mk_exteriorCharacter_eq_prod :
    PowerSeries.mk (fun k : ℕ ↦ exteriorCharacter g k) =
      ∏ i, (1 + PowerSeries.C (pairSum i) * PowerSeries.X +
        PowerSeries.C (monomial (multiplierWeight g)) * PowerSeries.X ^ 2) := by
  simp_rw [exteriorCharacter_natCast_eq_esymm]
  rw [mk_multiset_esymm_eq_prod_one_add_X, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [letterWeight_inl, letterWeight_inr, pairSum, map_add,
    ← monomial_standardWeight_mul_monomial_pairedWeight, map_mul]
  ring

section Expansion

open Polynomial

/-- The generating function in polynomial form: `E_k` is the coefficient of `Uᵏ` in the
polynomial `∏ᵢ (1 + xᵢ U + t U²)`. -/
theorem exteriorCharacter_natCast_eq_coeff_prod (k : ℕ) :
    exteriorCharacter g k =
      (∏ i, (1 + C (pairSum i) * X + C (monomial (multiplierWeight g)) * X ^ 2)).coeff k := by
  have h := congrArg (PowerSeries.coeff k) (mk_exteriorCharacter_eq_prod (g := g))
  rw [PowerSeries.coeff_mk] at h
  rw [h, ← Polynomial.coeff_coe]
  congr 1
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp

/-- **The generating function in the pair sums**: with `eᵣ(x)` the elementary symmetric functions
of `x₁, …, x_g`, `∏ᵢ (1 + xᵢ U + t U²) = ∑_{r ≤ g} eᵣ(x) Uʳ (1 + t U²)^{g-r}`. Each factor is
`(1 + t U²) + xᵢ U`. -/
theorem prod_one_add_pairSum_eq_sum_esymm :
    ∏ i, (1 + C (pairSum i) * X + C (monomial (multiplierWeight g)) * X ^ 2) =
      ∑ r ∈ Finset.range (g + 1), C ((Finset.univ.val.map (pairSum (g := g))).esymm r) * X ^ r *
        (1 + C (monomial (multiplierWeight g)) * X ^ 2) ^ (g - r) := by
  have h := prod_add_mul_eq_sum_esymm (fun i ↦ C (pairSum (g := g) i))
    (1 + C (monomial (multiplierWeight g)) * X ^ 2) X
  rw [Fintype.card_fin] at h
  rw [Finset.prod_congr rfl (g := fun i ↦ 1 + C (monomial (multiplierWeight g)) * X ^ 2 +
    X * C (pairSum i)) fun _ _ ↦ by ring, h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← Multiset.esymm_map, Multiset.map_map,
    ← Multiset.esymm_map, Multiset.map_map]
  congr 4
  funext i
  simp

end Expansion

/-- A ring endomorphism of `L_g` fixing `t` and permuting the pair sums fixes every `E_k`. -/
private theorem map_exteriorCharacter_of_pairSum {f : Laurent g →+* Laurent g}
    (ht : f (monomial (multiplierWeight g)) = monomial (multiplierWeight g))
    (σ : Equiv.Perm (Fin g)) (hx : ∀ i, f (pairSum i) = pairSum (σ i)) (k : ℤ) :
    f (exteriorCharacter g k) = exteriorCharacter g k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [exteriorCharacter_of_neg hk, map_zero]
  lift k to ℕ using hk
  have h := congrArg (PowerSeries.map f) (mk_exteriorCharacter_eq_prod (g := g))
  simp only [map_prod, map_add, map_mul, map_one, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    ht, hx] at h
  rw [Equiv.prod_comp σ (fun i ↦ 1 + PowerSeries.C (pairSum i) * PowerSeries.X +
    PowerSeries.C (monomial (multiplierWeight g)) * PowerSeries.X ^ 2),
    ← mk_exteriorCharacter_eq_prod] at h
  simpa using congrArg (PowerSeries.coeff k) h

/-- **The exterior characters are Weyl invariant.** -/
theorem exteriorCharacter_mem_invariantSubring (k : ℤ) :
    exteriorCharacter g k ∈ invariantSubring g :=
  mem_invariantSubring_iff.mpr
    ⟨fun σ ↦ map_exteriorCharacter_of_pairSum (f := (permLaurent σ : Laurent g →+* Laurent g))
        (by simp) σ (by simp) k,
      fun i ↦ map_exteriorCharacter_of_pairSum (f := (flipLaurent i : Laurent g →+* Laurent g))
        (by simp) (Equiv.refl _) (by simp) k⟩

/-! ### The fundamental characters -/

/-- **The fundamental character** `F_k = E_k - t E_{k-2}` for `k = i + 1` with `i : Fin g`, so
`1 ≤ k ≤ g`. In representation-theoretic terms it is the character of the primitive part of the
`k`-th exterior power of the standard representation, the kernel of contraction with the
symplectic form; here it is an explicit Laurent polynomial. For `k = 1` the correction
`t E_{-1}` vanishes, so `F₁ = E₁`. -/
def fundamentalCharacter (i : Fin g) : Laurent g :=
  exteriorCharacter g ((i : ℤ) + 1) -
    monomial (multiplierWeight g) * exteriorCharacter g ((i : ℤ) - 1)

theorem fundamentalCharacter_def (i : Fin g) :
    fundamentalCharacter i = exteriorCharacter g ((i : ℤ) + 1) -
      monomial (multiplierWeight g) * exteriorCharacter g ((i : ℤ) - 1) :=
  (rfl)

/-- `F₁ = E₁ = ∑ᵢ xᵢ`: the first fundamental character carries no multiplier correction. -/
theorem fundamentalCharacter_zero [NeZero g] :
    fundamentalCharacter (0 : Fin g) = ∑ i, pairSum i := by
  simp [fundamentalCharacter]

/-- **The fundamental characters are Weyl invariant.** -/
theorem fundamentalCharacter_mem_invariantSubring (i : Fin g) :
    fundamentalCharacter i ∈ invariantSubring g :=
  sub_mem (exteriorCharacter_mem_invariantSubring _)
    (mul_mem monomial_multiplierWeight_mem_invariantSubring
      (exteriorCharacter_mem_invariantSubring _))

/-- `F_k` is the coefficient of `Uᵏ` in `(1 - t U²) ∏ᵢ (1 + xᵢ U + t U²)`, for `k = i + 1`. At
`k = 1` the correction `t E_{-1}` vanishes, matching the vanishing of the coefficient of `U¹` in
`t U² ∏ᵢ (1 + xᵢ U + t U²)`. -/
theorem fundamentalCharacter_eq_coeff (i : Fin g) :
    fundamentalCharacter i =
      ((1 - Polynomial.C (monomial (multiplierWeight g)) * Polynomial.X ^ 2) *
        ∏ j, (1 + Polynomial.C (pairSum j) * Polynomial.X +
          Polynomial.C (monomial (multiplierWeight g)) * Polynomial.X ^ 2)).coeff (i + 1) := by
  rw [fundamentalCharacter_def, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
    exteriorCharacter_natCast_eq_coeff_prod]
  split_ifs with h
  · rw [show ((i : ℤ) - 1) = ((i + 1 - 2 : ℕ) : ℤ) by omega,
      exteriorCharacter_natCast_eq_coeff_prod]
  · rw [exteriorCharacter_of_neg (by omega), mul_zero]

/-! ### Membership in the positive subrings -/

/-- The pair sum `xᵢ = zᵢ + t/zᵢ` lies in `B_g`. -/
@[simp]
theorem pairSum_mem_positiveSubring (i : Fin g) : pairSum i ∈ positiveSubring g := by
  rw [pairSum_def]
  exact add_mem (monomial_standardWeight_mem_positiveSubring i)
    (monomial_pairedWeight_mem_positiveSubring i)

/-- Every exterior character `E_k`, a polynomial in the letters, lies in `B_g`. -/
@[simp]
theorem exteriorCharacter_mem_positiveSubring (k : ℤ) :
    exteriorCharacter g k ∈ positiveSubring g := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [exteriorCharacter_of_neg hk]
    exact zero_mem _
  lift k to ℕ using hk
  rw [mem_positiveSubring_iff_mem_adjoin, Algebra.adjoin_range_eq_range_aeval,
    exteriorCharacter_natCast]
  exact AlgHom.mem_range_self _ _

/-- Every fundamental character `F_k = E_k - t E_{k-2}` lies in `B_g`. -/
@[simp]
theorem fundamentalCharacter_mem_positiveSubring (i : Fin g) :
    fundamentalCharacter i ∈ positiveSubring g := by
  rw [fundamentalCharacter_def]
  exact sub_mem (exteriorCharacter_mem_positiveSubring _)
    (mul_mem (monomial_multiplierWeight_mem_positiveSubring i.pos)
      (exteriorCharacter_mem_positiveSubring _))

/-- Every exterior character `E_k` lies in `B_g^W`. -/
theorem exteriorCharacter_mem_positiveInvariantSubring (k : ℤ) :
    exteriorCharacter g k ∈ positiveInvariantSubring g :=
  mem_positiveInvariantSubring.mpr ⟨exteriorCharacter_mem_positiveSubring k,
    exteriorCharacter_mem_invariantSubring k⟩

/-- Every fundamental character `F_k` lies in `B_g^W`. -/
theorem fundamentalCharacter_mem_positiveInvariantSubring (i : Fin g) :
    fundamentalCharacter i ∈ positiveInvariantSubring g :=
  mem_positiveInvariantSubring.mpr ⟨fundamentalCharacter_mem_positiveSubring i,
    fundamentalCharacter_mem_invariantSubring i⟩

/-! ### Exterior characters as traces -/

/-- **`E_d` is the trace of a torus element on `Λᵈ` of the standard representation.** Let `χ` be
a point of the diagonal torus of `GSp₂g` with values in a field `K`, and order the symplectic
basis as `e₁, …, e_g, f₁, …, f_g` (through `finSumFinEquiv`), so that `χ` acts by the diagonal
matrix `diag(χ(z₁), …, χ(z_g), χ(t/z₁), …, χ(t/z_g))`. Then the character of the `d`-th exterior
power of the standard representation at this matrix is the value of `E_d` at `χ`. -/
theorem character_extPowerRep_diagGL_letterWeight {K : Type*} [Field K]
    (χ : Multiplicative (Weight g) →* Kˣ) (d : ℕ) :
    (extPowerRep K (g + g) d).character
        (diagGL fun a ↦ χ (.ofAdd (letterWeight (finSumFinEquiv.symm a)))) =
      MonoidAlgebra.lift ℤ K (Multiplicative (Weight g)) ((Units.coeHom K).comp χ)
        (exteriorCharacter g d) := by
  rw [char_extPowerRep_diagonal, exteriorCharacter_natCast_eq_esymm, ← MvPolynomial.aeval_eq_eval,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, ← Multiset.esymm_map, Multiset.map_map,
    ← Multiset.map_univ_val_equiv finSumFinEquiv, Multiset.map_map]
  congr 2
  funext a
  simp [monomial_eq_single]

end TauCeti.SymplecticSimilitude

end
