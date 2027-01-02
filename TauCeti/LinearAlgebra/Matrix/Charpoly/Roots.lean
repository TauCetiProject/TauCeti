/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Characteristic roots of matrices

Over any field, if `p(A)` is invertible then `p` does not vanish at any characteristic root of `A`.

Over an algebraically closed field, the characteristic polynomial of a square matrix of positive
size has a root. This file records that fact as a `Nonempty` instance on the root multiset, so that
families indexed by the characteristic roots, counted with algebraic multiplicity, have a nonempty
index type.

It also records the determinant form of the spectral mapping theorem: for a polynomial `p`, the
determinant of `p(A)` is the product of `p(λ)` over the characteristic roots `λ` of `A`, counted
with algebraic multiplicity. Mathlib's `Matrix.det_eq_prod_roots_charpoly` is the case `p = X`.

More generally, over an integral domain, when the characteristic polynomial of `A` splits, the
characteristic roots of `p(A)` are the values `p(λ)` at the characteristic roots `λ` of `A`,
counted with algebraic multiplicity. So the determinant of `p(A)` is the product of the `p(λ)`
and its trace is their sum; Mathlib's `Matrix.det_eq_prod_roots_charpoly_of_splits` and
`Matrix.trace_eq_sum_roots_charpoly_of_splits` are the case `p = X`. These are proved by
evaluating the resultant formulas `Matrix.det_aeval_eq_resultant` and
`Matrix.charpoly_aeval_eq_resultant` over the split characteristic polynomial. In particular
`det (1 - X A)`, the reverse of `χ_A = ∏ (X - λ)`, factors as `∏ (1 - λ X)`.

Over a field, the characteristic roots of an invertible matrix `A⁻¹` are the inverses of those of
`A`, counted with algebraic multiplicity. The same holds for `g : GL n R` over any commutative
ring `R`, reading the characteristic roots in a field `Ω` that is an `R`-algebra.

In any algebraically closed field `E`, the characteristic roots of a square matrix can be listed
with multiplicity by the index type of the matrix, which factors its characteristic polynomial
over `E` into linear factors.

## Main results

* `Matrix.eval_ne_zero_of_det_aeval_ne_zero`: if `det (p(A)) ≠ 0`, then `p(λ) ≠ 0` for every
  characteristic root `λ` of `A`.
* `Matrix.ncard_setOf_eval_charpoly_eq_zero_le`: a square matrix over an integral domain has at
  most `Fintype.card n` distinct characteristic roots.
* `Matrix.roots_charpoly_map_eq_aroots`: the roots of the characteristic polynomial of the image
  of `A` in a domain `K` are the characteristic roots `A.charpoly.aroots K`.
* `Matrix.aroots_charpoly_map` and `Matrix.aroots_charpoly_map_intCast`: the characteristic roots
  of the image of `A` in an intermediate algebra, in particular of the real image of an integer
  matrix, are those of `A`.
* `Matrix.card_roots_charpoly_of_isAlgClosed` — over an algebraically closed field the
  characteristic polynomial has `Fintype.card n` roots counted with multiplicity.
* `Matrix.nonempty_roots_charpoly` — a square matrix of positive size over an algebraically closed
  field has a characteristic root.
* `Matrix.charpoly_roots_filter_ne_zero_mul_eq` — the nonzero characteristic roots of rectangular
  products `A * B` and `B * A` agree, counted with multiplicity.
* `Matrix.det_aeval_eq_prod_roots_charpoly`: `det (p(A)) = ∏ p(λ)` over the characteristic roots
  `λ` of `A`.
* `Matrix.det_aeval_eq_prod_roots_charpoly_of_splits`: the same when the characteristic
  polynomial of `A` splits.
* `Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits`: the characteristic polynomial of
  `p(A)` is `∏ (X - p(λ))`.
* `Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits`: `tr (p(A)) = ∑ p(λ)`; for `p = X ^ k` the
  trace of `A ^ k` is the `k`-th power sum of the characteristic roots.
* `Matrix.charpolyRev_eq_prod_roots_charpoly_of_splits`: `det (1 - X A) = ∏ (1 - λ X)`.
* `Matrix.charpoly_smul_eq_prod_X_sub_C`: if `χ_A = ∏ (X - αᵢ)`, then
  `χ_{c • A} = ∏ (X - c αᵢ)`.
* `Matrix.charpoly_inv_eq_prod_X_sub_C`: if `χ_A = ∏ (X - αᵢ)` for invertible `A`, then
  `χ_{A⁻¹} = ∏ (X - αᵢ⁻¹)`.
* `Matrix.GeneralLinearGroup.aroots_charpoly_inv`: for `g : GL n R` over a commutative ring, the
  roots of `χ_{g⁻¹}` in a field are the inverses of those of `χ_g`, and
  `Matrix.GeneralLinearGroup.splits_map_charpoly_inv`: `χ_{g⁻¹}` splits there when `χ_g` does.
* `Matrix.GeneralLinearGroup.separable_charpoly_inv`: over a field, `χ_{g⁻¹}` is separable when
  `χ_g` is, and `Matrix.GeneralLinearGroup.irreducible_charpoly_inv`: over a domain, it is
  irreducible when `χ_g` is.
* `Matrix.exists_isRootEnumeration_charpoly`: the characteristic roots of `A` in an algebraically
  closed field, listed by the index type of `A`.
* `Matrix.exists_charpoly_map_eq_prod_X_sub_C`: over an algebraically closed field, `χ_A` is
  `∏ (X - βᵢ)` for some family `β` indexed by the index type of `A`.
* `Matrix.isUnit_aeval_iff_forall_eval_rootEnumeration_ne_zero`: `p(A)` is invertible if and only
  if `p` vanishes at none of the numbered characteristic roots in a field where `χ_A` splits.
* `Matrix.isUnit_aeval_of_mul_eval_pos`: `p(A)` is invertible when, in a preordered field where
  `χ_A` splits, the values of `p` at the numbered characteristic roots have prescribed signs.
* `Matrix.isRootEnumeration_rootEnumeration_charpoly_map`,
  `Matrix.injective_rootEnumeration_charpoly_map`: the chosen numbering of the roots of the image
  of `χ_A` in a field where that image splits lists them, and is injective when that image is
  separable.
* `Matrix.isRoot_charpoly_map_rootEnumeration`: those numbered roots are roots of the
  characteristic polynomial of the image of `A`.
* `Matrix.coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits`: Vieta's formula for
  `det (1 - X A)`, whose `r`-th coefficient is `(-1) ^ r` times the `r`-th elementary symmetric
  function of the characteristic roots.
-/

public section

open Polynomial

namespace Matrix

/-- The roots of a product of characteristic polynomials over a domain are the sum of the roots
of the factors. -/
theorem roots_prod_charpoly {ι R : Type*} [CommRing R] [IsDomain R] (s : Finset ι)
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (A : ∀ i, Matrix (n i) (n i) R) :
    (∏ i ∈ s, (A i).charpoly).roots = ∑ i ∈ s, (A i).charpoly.roots :=
  roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (charpoly_monic _).ne_zero)

section RectangularProducts

variable {m n K : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [CommRing K] [IsDomain K]

/-- Rectangular products `A * B` and `B * A` have the same nonzero characteristic roots,
counted with algebraic multiplicity. -/
theorem charpoly_roots_filter_ne_zero_mul_eq (A : Matrix m n K) (B : Matrix n m K) :
    letI : DecidableEq K := Classical.decEq K
    Multiset.filter (fun z : K => z ≠ 0) (A * B).charpoly.roots =
      Multiset.filter (fun z : K => z ≠ 0) (B * A).charpoly.roots := by
  classical
  have hA_ne : (A * B).charpoly ≠ (0 : Polynomial K) :=
    (Matrix.charpoly_monic _).ne_zero
  have hB_ne : (B * A).charpoly ≠ (0 : Polynomial K) :=
    (Matrix.charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' A B)
  rw [Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hA_ne),
      Polynomial.roots_mul
        (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hB_ne),
      Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hroots
  have hroots_nonzero :=
    congrArg (Multiset.filter (fun z : K => z ≠ 0)) hroots
  simpa only [Multiset.filter_add, Multiset.filter_nsmul, Multiset.filter_singleton,
    ne_eq, not_true_eq_false, ite_false, Multiset.empty_eq_zero, nsmul_zero, zero_add] using
    hroots_nonzero

end RectangularProducts
/-- If `det (p(A)) ≠ 0` for a square matrix `A` over a field, then `p` does not vanish at any
characteristic root of `A`: by spectral mapping, `p(λ)` is in the spectrum of `p(A)`. -/
theorem eval_ne_zero_of_det_aeval_ne_zero {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) (p : K[X]) (h : (aeval A p).det ≠ 0) {x : K} (hx : x ∈ A.charpoly.roots) :
    p.eval x ≠ 0 := by
  intro hx0
  have hmem : p.eval x ∈ spectrum K (aeval A p) := spectrum.subset_polynomial_aeval A p
    ⟨x, mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hx), rfl⟩
  rw [hx0, spectrum.zero_mem_iff, isUnit_iff_isUnit_det] at hmem
  exact hmem (isUnit_iff_ne_zero.2 h)

/-- A square matrix over an integral domain has at most `Fintype.card n` distinct characteristic
roots: they are the roots of its characteristic polynomial, which is monic of degree
`Fintype.card n`. -/
theorem ncard_setOf_eval_charpoly_eq_zero_le {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R] (A : Matrix n n R) :
    {x : R | A.charpoly.eval x = 0}.ncard ≤ Fintype.card n := by
  have hne := A.charpoly_monic.ne_zero
  calc {x : R | A.charpoly.eval x = 0}.ncard = (A.charpoly.rootSet R).ncard := by
        congr 1
        ext x
        simp [mem_rootSet, hne]
    _ ≤ A.charpoly.natDegree := ncard_rootSet_le _ _
    _ = Fintype.card n := A.charpoly_natDegree_eq_dim

/-- The roots in a domain `K` of the characteristic polynomial of the image of `A` in `K` are the
characteristic roots of `A` in `K`, counted with algebraic multiplicity. -/
theorem roots_charpoly_map_eq_aroots {n R K : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [CommRing K] [IsDomain K] [Algebra R K] (A : Matrix n n R) :
    (A.map (algebraMap R K)).charpoly.roots = A.charpoly.aroots K := by
  rw [charpoly_map, aroots_def]

/-- The characteristic roots in `K` of the image of `A` in an intermediate `R`-algebra `S` are
those of `A`, counted with algebraic multiplicity. -/
@[simp]
theorem aroots_charpoly_map {n R S K : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [CommRing S] [CommRing K] [IsDomain K] [Algebra R S] [Algebra S K] [Algebra R K]
    [IsScalarTower R S K] (A : Matrix n n R) :
    (A.map (algebraMap R S)).charpoly.aroots K = A.charpoly.aroots K := by
  rw [charpoly_map, aroots_map]

/-- The characteristic roots in `K` of the entrywise cast of an integer matrix `A` to a ring `S`
are those of `A`, counted with algebraic multiplicity. -/
@[simp]
theorem aroots_charpoly_map_intCast {n S K : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    [CommRing K] [IsDomain K] [Algebra S K] (A : Matrix n n ℤ) :
    (A.map (Int.cast : ℤ → S)).charpoly.aroots K = A.charpoly.aroots K := by
  rw [← Int.coe_castRingHom, ← algebraMap_int_eq, aroots_charpoly_map]

section Splits

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K] [IsDomain K] {A : Matrix n n K}

/-- **Spectral mapping for determinants.** If the characteristic polynomial of `A` splits, the
determinant of `p(A)` is the product of `p(λ)` over the characteristic roots `λ` of `A`, counted
with algebraic multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly_of_splits (hA : A.charpoly.Splits) (p : K[X]) :
    (aeval A p).det = (A.charpoly.roots.map p.eval).prod := by
  -- `det p(A) = Res(χ_A, p)`, which is `∏ p(λ)` as `χ_A` is monic and splits.
  rw [det_aeval_eq_resultant A p le_rfl, ← charpoly_natDegree_eq_dim A,
    resultant_eq_prod_eval _ _ _ le_rfl hA, (charpoly_monic A).leadingCoeff, one_pow, one_mul]

/-- **Spectral mapping for characteristic polynomials.** If the characteristic polynomial of `A`
splits, the characteristic polynomial of `p(A)` is `∏ (X - p(λ))` over the characteristic roots
`λ` of `A`, counted with algebraic multiplicity. -/
theorem charpoly_aeval_eq_prod_roots_charpoly_of_splits (hA : A.charpoly.Splits) (p : K[X]) :
    (aeval A p).charpoly = (A.charpoly.roots.map fun μ ↦ X - C (p.eval μ)).prod := by
  -- `χ_{p(A)}(T) = Res_X(χ_A(X), T - p(X))`, which is `∏ (T - p(λ))` as `χ_A` splits.
  have hm := (charpoly_monic A).map (C : K →+* K[X])
  have hdeg : (C X - p.map C).natDegree ≤ p.natDegree :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_map_le)
  rw [charpoly_aeval_eq_resultant A p le_rfl, ← charpoly_natDegree_eq_dim A,
    ← (charpoly_monic A).natDegree_map C, resultant_eq_prod_eval _ _ _ hdeg (hA.map C),
    hm.leadingCoeff, one_pow, one_mul, hA.roots_map_of_injective C_injective]
  simp [Multiset.map_map, eval_map]

/-- **Spectral mapping for traces.** If the characteristic polynomial of `A` splits, the trace of
`p(A)` is the sum of `p(λ)` over the characteristic roots `λ` of `A`, counted with algebraic
multiplicity. -/
theorem trace_aeval_eq_sum_roots_charpoly_of_splits (hA : A.charpoly.Splits) (p : K[X]) :
    (aeval A p).trace = (A.charpoly.roots.map p.eval).sum := by
  have hp := charpoly_aeval_eq_prod_roots_charpoly_of_splits hA p
  have hs : (aeval A p).charpoly.Splits := hp ▸ Splits.multisetProd fun f hf ↦ by
    obtain ⟨μ, -, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.X_sub_C _
  rw [trace_eq_sum_roots_charpoly_of_splits hs, hp]
  simpa [Multiset.map_map, Function.comp_def] using
    congrArg Multiset.sum (roots_multiset_prod_X_sub_C (A.charpoly.roots.map p.eval))

/-- If the characteristic polynomial of `A` splits, `det (1 - X A)` is the product of the linear
factors `1 - λ X` over the characteristic roots `λ` of `A`, counted with algebraic
multiplicity. -/
theorem charpolyRev_eq_prod_roots_charpoly_of_splits (hA : A.charpoly.Splits) :
    A.charpolyRev = (A.charpoly.roots.map fun μ ↦ 1 - C μ * X).prod := by
  rw [← reverse_charpoly, hA.reverse_eq_C_mul_prod_roots, A.charpoly_monic.leadingCoeff, C_1,
    one_mul]

/-- **Vieta's formula for `det (1 - X A)`.** If the characteristic polynomial of `A` splits, the
`r`-th coefficient of `det (1 - X A)` is `(-1) ^ r` times the `r`-th elementary symmetric function
of the characteristic roots of `A`, counted with algebraic multiplicity. -/
theorem coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits (hA : A.charpoly.Splits) (r : ℕ) :
    A.charpolyRev.coeff r = (-1) ^ r * A.charpoly.roots.esymm r := by
  have hcard : Multiset.card A.charpoly.roots = Fintype.card n := by
    rw [← hA.natDegree_eq_card_roots, charpoly_natDegree_eq_dim]
  rcases le_or_gt r (Fintype.card n) with hr | hr
  · -- Vieta's formula for the coefficient of `X ^ (d - r)` in the monic `χ_A` of degree `d`.
    have hvieta := coeff_eq_esymm_roots_of_card (hcard.trans (charpoly_natDegree_eq_dim A).symm)
      (k := Fintype.card n - r) (by rw [charpoly_natDegree_eq_dim]; omega)
    rw [charpolyRev_eq_reflect, coeff_reflect, revAt_le hr, hvieta]
    simp [charpoly_natDegree_eq_dim, Nat.sub_sub_self hr, A.charpoly_monic.leadingCoeff]
  · rw [coeff_charpolyRev_eq_zero A hr, Multiset.esymm_of_card_lt (hcard ▸ hr), mul_zero]

/-- **Characteristic roots of a scalar multiple.** If the characteristic polynomial of `A` is
`∏ (X - αᵢ)`, then that of `c • A` is `∏ (X - c αᵢ)`. -/
theorem charpoly_smul_eq_prod_X_sub_C {α : n → K} (h : A.charpoly = ∏ i, (X - C (α i)))
    (c : K) : (c • A).charpoly = ∏ i, (X - C (c * α i)) := by
  have hs : A.charpoly.Splits := h ▸ Splits.prod fun i _ ↦ Splits.X_sub_C (α i)
  -- `c • A` is `p(A)` for `p = c X`, so spectral mapping multiplies the roots by `c`.
  have hp : c • A = aeval A (C c * X) := by simp [Algebra.smul_def]
  rw [hp, charpoly_aeval_eq_prod_roots_charpoly_of_splits hs, h, roots_prod_X_sub_C_map]
  simp [Multiset.map_map]

end Splits

section Inverse

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **Characteristic roots of the inverse.** If the characteristic polynomial of an invertible
matrix `A` is `∏ (X - αᵢ)`, then that of `A⁻¹` is `∏ (X - αᵢ⁻¹)`. -/
theorem charpoly_inv_eq_prod_X_sub_C {A : Matrix n n K} (hA : IsUnit A) {α : n → K}
    (h : A.charpoly = ∏ i, (X - C (α i))) : A⁻¹.charpoly = ∏ i, (X - C (α i)⁻¹) := by
  have hdet : A.det = ∏ i, α i := by
    have hs : A.charpoly.Splits := h ▸ Splits.prod fun i _ ↦ Splits.X_sub_C (α i)
    rw [det_eq_prod_roots_charpoly_of_splits hs, h, roots_prod_X_sub_C_map,
      Finset.prod_eq_multiset_prod]
  have hx : ∏ i, α i ≠ 0 := hdet ▸ ((isUnit_iff_isUnit_det A).1 hA).ne_zero
  -- `A⁻¹` has characteristic polynomial `(-1)ⁿ det(A)⁻¹ · det(1 - X A)`, and `det(1 - X A)` is
  -- the reverse `∏ (1 - αᵢ X) = (∏ -αᵢ) ∏ (X - αᵢ⁻¹)` of `∏ (X - αᵢ)`.
  have hrev := reverse_C_mul_prod_X_sub_C Finset.univ α 1 fun i _ ↦
    (Finset.prod_ne_zero_iff.1 hx) i (Finset.mem_univ i)
  have hc : ((-1) ^ Fintype.card n : K) * (∏ i, α i)⁻¹ * ((-1) ^ Fintype.card n * ∏ i, α i) =
      1 := by
    simp [mul_mul_mul_comm _ (∏ i, α i)⁻¹, ← mul_pow, hx]
  rw [C_1, one_mul, one_mul, Finset.prod_neg, Finset.card_univ] at hrev
  rw [charpoly_inv A hA, ← reverse_charpoly, h, hrev, hdet, Ring.inverse_eq_inv', ← mul_assoc]
  simp only [← map_neg, ← map_one C, ← map_pow, ← map_mul]
  rw [hc, C_1, one_mul]

end Inverse

namespace GeneralLinearGroup

variable {n R Ω : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Field Ω] [Algebra R Ω]

/-- **The characteristic roots of an inverse matrix.** The roots in a field `Ω` of the
characteristic polynomial of `g⁻¹` are the inverses of those of `g`, counted with multiplicity. -/
theorem aroots_charpoly_inv (g : GL n R) :
    (↑g⁻¹ : Matrix n n R).charpoly.aroots Ω = ((g : Matrix n n R).charpoly.aroots Ω).map (·⁻¹) := by
  rw [← charpoly_mulVecLin, ← charpoly_mulVecLin (g : Matrix n n R),
    LinearMap.aroots_charpoly_of_mul_eq_one]
  rw [Module.End.mul_eq_comp, ← mulVecLin_mul, Units.inv_mul, mulVecLin_one, Module.End.one_eq_id]

/-- If the characteristic polynomial of `g` splits after mapping to a field `Ω`, then so does that
of `g⁻¹`. -/
theorem splits_map_charpoly_inv (g : GL n R)
    (hg : ((g : Matrix n n R).charpoly.map (algebraMap R Ω)).Splits) :
    ((↑g⁻¹ : Matrix n n R).charpoly.map (algebraMap R Ω)).Splits := by
  have := (algebraMap R Ω).domain_nontrivial
  rw [splits_iff_card_roots, ← aroots_def, aroots_charpoly_inv, Multiset.card_map, aroots_def,
    splits_iff_card_roots.mp hg]
  simp [(charpoly_monic _).natDegree_map, charpoly_natDegree_eq_dim]

/-- If the characteristic polynomial of `g` over a field is separable, then so is that of `g⁻¹`. -/
theorem separable_charpoly_inv {F : Type*} [Field F] {g : GL n F}
    (hg : (g : Matrix n n F).charpoly.Separable) : (↑g⁻¹ : Matrix n n F).charpoly.Separable := by
  have h (x : GL n F) := nodup_aroots_iff_of_splits (K := AlgebraicClosure F)
    (charpoly_monic (x : Matrix n n F)).ne_zero (IsAlgClosed.splits _)
  rw [← h, aroots_charpoly_inv]
  exact ((h g).2 hg).map inv_injective

/-- If the characteristic polynomial of `g` over a domain is irreducible, then so is that of
`g⁻¹`. -/
theorem irreducible_charpoly_inv [IsDomain R] {g : GL n R}
    (hg : Irreducible (g : Matrix n n R).charpoly) :
    Irreducible (↑g⁻¹ : Matrix n n R).charpoly := by
  -- Up to a unit, `χ_g` is the reverse of `χ_{g⁻¹}`, whose constant coefficient is not zero.
  have hdet : IsUnit (↑g⁻¹ : Matrix n n R).det := (isUnit_iff_isUnit_det _).1 g⁻¹.isUnit
  have hrev : Irreducible (↑g⁻¹ : Matrix n n R).charpoly.reverse := by
    have h := charpoly_inv (↑g⁻¹ : Matrix n n R) g⁻¹.isUnit
    rw [← coe_units_inv, inv_inv, ← reverse_charpoly] at h
    rwa [h, irreducible_isUnit_mul ((isUnit_one.neg.pow _).mul (hdet.ringInverse.map C))] at hg
  have h0 : (↑g⁻¹ : Matrix n n R).charpoly.coeff 0 ≠ 0 := fun h ↦
    hdet.ne_zero (by rw [det_eq_sign_charpoly_coeff, h, mul_zero])
  have key {a : R[X]} (ha0 : a.coeff 0 ≠ 0) (ha : IsUnit a.reverse) : IsUnit a := by
    have hd := a.natDegree_eq_reverse_natDegree_add_natTrailingDegree
    rw [natDegree_eq_zero_of_isUnit ha, natTrailingDegree_eq_zero.2 (.inr ha0)] at hd
    rw [eq_C_of_natDegree_eq_zero hd] at ha ⊢
    rwa [reverse_C] at ha
  refine ⟨fun h ↦ hrev.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [(charpoly_monic _).eq_one_of_isUnit h, ← C_1, reverse_C, C_1]
    exact isUnit_one
  · rw [hab, mul_coeff_zero] at h0
    rw [hab, reverse_mul_of_domain] at hrev
    exact (hrev.isUnit_or_isUnit rfl).imp (key (left_ne_zero_of_mul h0))
      (key (right_ne_zero_of_mul h0))

end GeneralLinearGroup

section RootEnumeration

variable {n R E : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Nontrivial R] [Field E]
  [IsAlgClosed E] [Algebra R E]

/-- The characteristic roots of a square matrix in an algebraically closed field `E` can be listed
with multiplicity by the index type of the matrix. -/
theorem exists_isRootEnumeration_charpoly (A : Matrix n n R) :
    ∃ β : n → E, A.charpoly.IsRootEnumeration β :=
  (charpoly_monic A).exists_isRootEnumeration (charpoly_natDegree_eq_dim A)

/-- Over an algebraically closed field `E`, the characteristic polynomial of a square matrix
factors as `∏ (X - βᵢ)` for a family `β` indexed by the index type of the matrix. -/
theorem exists_charpoly_map_eq_prod_X_sub_C (A : Matrix n n R) :
    ∃ β : n → E, (A.map (algebraMap R E)).charpoly = ∏ i, (X - C (β i)) := by
  obtain ⟨β, hβ⟩ := exists_isRootEnumeration_charpoly (E := E) A
  refine ⟨β, ?_⟩
  simpa [charpoly_map, ((charpoly_monic A).map _).leadingCoeff] using
    hβ.eq_C_mul_prod_X_sub_C (by rw [(charpoly_monic A).natDegree_map, charpoly_natDegree_eq_dim])

end RootEnumeration

section IsAlgClosed

variable {n K : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Field K] [IsAlgClosed K]
  [DecidableEq K]

omit [Nonempty n] [DecidableEq K] in
/-- Over an algebraically closed field a matrix has one characteristic root
per dimension, counted with multiplicity. -/
@[simp] theorem card_roots_charpoly_of_isAlgClosed (A : Matrix n n K) :
    A.charpoly.roots.card = Fintype.card n := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

/-- A square matrix of positive size over an algebraically closed field has a characteristic
root. -/
instance nonempty_roots_charpoly (A : Matrix n n K) : Nonempty A.charpoly.roots := by
  rw [← Fintype.card_pos_iff, Multiset.card_coe, card_roots_charpoly_of_isAlgClosed]
  exact Fintype.card_pos

omit [Nonempty n] [DecidableEq K] in
/-- **Spectral mapping for determinants.** Over an algebraically closed field, the determinant of
`p(A)` is the product of `p(λ)` over the characteristic roots `λ` of `A`, counted with algebraic
multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly (A : Matrix n n K) (p : K[X]) :
    (aeval A p).det = (A.charpoly.roots.map p.eval).prod :=
  det_aeval_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _) p

end IsAlgClosed

section RootNumbering

variable {n R F K : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Field F] [Field K]

/-- The chosen numbering `Polynomial.rootEnumeration` lists, with multiplicity, the roots of the
image of the characteristic polynomial of `A` under a ring homomorphism `φ` to a field in which
that image splits. -/
theorem isRootEnumeration_rootEnumeration_charpoly_map {φ : R →+* K} {A : Matrix n n R}
    (hs : (A.charpoly.map φ).Splits) :
    (A.charpoly.map φ).IsRootEnumeration ((A.charpoly.map φ).rootEnumeration K n) :=
  have := φ.domain_nontrivial
  isRootEnumeration_rootEnumeration_of_splits (by rwa [Algebra.algebraMap_self, Polynomial.map_id])
    (by
      rw [Algebra.algebraMap_self, Polynomial.map_id, (charpoly_monic A).natDegree_map,
        charpoly_natDegree_eq_dim])

/-- If the image of the characteristic polynomial of `A` under `φ` is separable and splits, the
numbered roots `Polynomial.rootEnumeration` of that image are distinct. -/
theorem injective_rootEnumeration_charpoly_map {φ : R →+* K} {A : Matrix n n R}
    (hs : (A.charpoly.map φ).Splits) (hA : (A.charpoly.map φ).Separable) :
    Function.Injective ((A.charpoly.map φ).rootEnumeration K n) :=
  (isRootEnumeration_rootEnumeration_charpoly_map hs).injective_iff_nodup_roots.2
    (by simpa using nodup_roots hA)

/-- The numbered roots `Polynomial.rootEnumeration` of the image under `φ` of the characteristic
polynomial of `A` are roots of the characteristic polynomial of `A.map φ`, when that image
splits. -/
theorem isRoot_charpoly_map_rootEnumeration {φ : R →+* K} {A : Matrix n n R}
    (hs : (A.charpoly.map φ).Splits) (i : n) :
    (A.map φ).charpoly.IsRoot ((A.charpoly.map φ).rootEnumeration K n i) := by
  have h := (isRootEnumeration_rootEnumeration_charpoly_map hs).aeval_eq_zero i
  rw [charpoly_map]
  simpa [Polynomial.aeval_def] using h

/-- When the image under `φ` of the characteristic polynomial of `A` splits, the numbered roots
`Polynomial.rootEnumeration` of that image are exactly the roots of the characteristic polynomial of
`A.map φ`. -/
theorem mem_range_rootEnumeration_charpoly_map_iff {φ : R →+* K} {A : Matrix n n R}
    (hs : (A.charpoly.map φ).Splits) {r : K} :
    r ∈ Set.range ((A.charpoly.map φ).rootEnumeration K n) ↔ (A.map φ).charpoly.IsRoot r := by
  rw [(isRootEnumeration_rootEnumeration_charpoly_map hs).range_eq_rootSet,
    mem_rootSet_of_ne ((charpoly_monic A).map φ).ne_zero, coe_aeval_eq_eval, charpoly_map,
    IsRoot.def]

/-- **Invertibility of `p(A)`, read on the roots.** For a ring homomorphism `φ` from a field to a
field in which the image under `φ` of the characteristic polynomial of `A` splits, `p(A)` is
invertible if and only if `p^φ` vanishes at none of the numbered roots
`Polynomial.rootEnumeration` of that image. -/
theorem isUnit_aeval_iff_forall_eval_rootEnumeration_ne_zero {φ : F →+* K} {A : Matrix n n F}
    (hs : (A.charpoly.map φ).Splits) (p : F[X]) :
    IsUnit (aeval A p) ↔ ∀ i, (p.map φ).eval ((A.charpoly.map φ).rootEnumeration K n i) ≠ 0 := by
  have hroots : (A.map φ).charpoly.roots =
      Finset.univ.val.map ((A.charpoly.map φ).rootEnumeration K n) := by
    rw [charpoly_map,
      ← isRootEnumeration_iff.mp (isRootEnumeration_rootEnumeration_charpoly_map hs),
      Algebra.algebraMap_self, Polynomial.map_id]
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← map_ne_zero φ, RingHom.map_det,
    RingHom.mapMatrix_apply, ← aeval_map, det_aeval_eq_prod_roots_charpoly_of_splits
      (by rwa [charpoly_map]), hroots,
    Multiset.map_map, ← Finset.prod_eq_multiset_prod, Finset.prod_ne_zero_iff]
  simp

/-- If `0 < a i * p^φ(rᵢ)` in a preordered field for some scalars `a i` at the numbered roots
`rᵢ = Polynomial.rootEnumeration` of the image under `φ` of the characteristic polynomial of `A`
(for instance, `p^φ` has prescribed signs `a i` there), then `p(A)` is invertible. -/
theorem isUnit_aeval_of_mul_eval_pos [Preorder K] {φ : F →+* K} {A : Matrix n n F}
    (hs : (A.charpoly.map φ).Splits) {a : n → K} {p : F[X]}
    (hη : ∀ i, 0 < a i * (p.map φ).eval ((A.charpoly.map φ).rootEnumeration K n i)) :
    IsUnit (aeval A p) :=
  (isUnit_aeval_iff_forall_eval_rootEnumeration_ne_zero hs p).2 fun i h0 ↦
    lt_irrefl (0 : K) (by simpa only [h0, mul_zero] using hη i)

end RootNumbering

end Matrix
