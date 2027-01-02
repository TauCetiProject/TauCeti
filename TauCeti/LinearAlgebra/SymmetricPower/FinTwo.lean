/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Shift
public import TauCeti.LinearAlgebra.SymmetricPower.Derivation
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# The monomial basis of `Sym^m (R²)`

Write `e₀, e₁` for the standard basis of `R²` over a commutative semiring `R`. The monomials
`e₀ ^ (m - j) e₁ ^ j` (`TauCeti.symFinTwoMonomial`) for `j = 0, …, m` are the basis of
`Sym^m (R²)` induced by the standard basis (`TauCeti.symFinTwoMonomial_eq_symmetricPower`), so
they form a basis indexed by `Fin (m + 1)` (`TauCeti.symFinTwoBasis`), they are nonzero over a
nontrivial semiring (`TauCeti.symFinTwoMonomial_ne_zero`), and their
images in the symmetric algebra are the products `x ^ (m - j) * y ^ j`
(`TauCeti.toSymmetricAlgebra_symFinTwoMonomial`).

Over a commutative ring, the differential of the shift `e₀ ↦ e₁ ↦ 0` (`TauCeti.finShift R 2`)
sends the `j`-th monomial to `(m - j)` times the `(j + 1)`-st
(`TauCeti.differential_finShift_symFinTwoMonomial`), by the Leibniz rule in the symmetric algebra,
and kills the top monomial `e₁ ^ m` (`TauCeti.differential_finShift_symFinTwoMonomial_self`).

Over a field of characteristic zero the factors `m - j` are nonzero for `j < m`, so this
differential maps onto the span of the monomials other than `e₀ ^ m` and its kernel is the line
of `e₁ ^ m`. Since every nonzero nilpotent endomorphism `N` of a two-dimensional space is the shift
in a suitable basis (`TauCeti.exists_linearEquiv_comp_finShift_eq_comp`), the same holds for
`d Symᵐ(N)`: its kernel and its cokernel are one-dimensional
(`TauCeti.finrank_ker_differential_eq_one`,
`TauCeti.finrank_quotient_range_differential_eq_one`), for every `m`, including `m = 0`, where
`d Sym⁰(N) = 0` on the line `Sym⁰ M`. In characteristic `p` this fails for `m = p`, where `e₀ ^ p`
is also killed.

## Main definitions

* `TauCeti.symFinTwoMonomial`: the monomial `e₀ ^ (m - j) e₁ ^ j` in `Sym^m (R²)`.
* `TauCeti.symFinTwoBasis`: the basis of `Sym^m (R²)` formed by these monomials, the `j`-th vector
  being `e₀ ^ (m - j) e₁ ^ j`.
* `TauCeti.symFinTwoEquivDegreeLE` and `TauCeti.symFinTwoToPolynomial`: the polynomial model
  sending the monomial basis of `Sym^k (E²)` to `X^j` in `E[X]`.

## Main results

* `TauCeti.differential_finShift_symFinTwoMonomial`: the Leibniz rule on the monomials.
* `TauCeti.finrank_ker_differential_eq_one`,
  `TauCeti.finrank_quotient_range_differential_eq_one`: in characteristic zero, `d Symᵐ(N)` has a
  one-dimensional kernel and a one-dimensional cokernel for every nonzero nilpotent `N` on a
  two-dimensional space.
* `TauCeti.coeff_symFinTwoToPolynomial`, `TauCeti.symFinTwoToPolynomial_symFinTwoMonomial`,
  `TauCeti.natDegree_symFinTwoToPolynomial_le`,
  `TauCeti.symFinTwoToPolynomial_injective` and
  `TauCeti.range_symFinTwoToPolynomial`: coordinate extraction, basis values, degree bound,
  injectivity and range of the polynomial model.
-/

public section

noncomputable section

namespace TauCeti

open Module SymmetricPower Finset TensorProduct LinearMap

/-- The factor pattern of the monomial `e₀ ^ (m - j) e₁ ^ j`: the `i`-th factor is `e₀` for
`i < m - j` and `e₁` otherwise. -/
private def symFinTwoIndex (m j : ℕ) (i : Fin m) : Fin 2 :=
  if (i : ℕ) < m - j then 0 else 1

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (R) in
/-- The monomial `e₀ ^ (m - j) e₁ ^ j` in the symmetric power `Sym^m (R²)`. -/
def symFinTwoMonomial (m j : ℕ) : Sym[R]^m (Fin 2 → R) :=
  ⨂ₛ[R] i, (Pi.single (symFinTwoIndex m j i) 1 : Fin 2 → R)

/-- The monomial `e₀ ^ (m - j) e₁ ^ j` as a pure symmetric tensor: its `i`-th factor is the
first standard basis vector when `i < m - j` and the second otherwise. -/
theorem symFinTwoMonomial_eq_tprod (m j : ℕ) :
    symFinTwoMonomial R m j =
      ⨂ₛ[R] i : Fin m,
        (Pi.single (if (i : ℕ) < m - j then (0 : Fin 2) else 1) (1 : R) : Fin 2 → R) := by
  simp [symFinTwoMonomial, symFinTwoIndex]

/-- The monomial `e₀ ^ (m - j) e₁ ^ j` is the vector of the basis of `Sym^m (R²)` induced by the
standard basis indexed by the unordered tuple with `m - j` entries `0`. For `j ≥ m` it is the top
monomial `e₁ ^ m`. -/
theorem symFinTwoMonomial_eq_symmetricPower (m j : ℕ) :
    symFinTwoMonomial R m j = (Pi.basisFun R (Fin 2)).symmetricPower m
      ((symFinTwoEquiv m).symm ⟨m - j, by omega⟩) := by
  rw [Basis.symmetricPower_apply, symFinTwoMonomial]
  have : Sym.ofFn (symFinTwoIndex m j) = (symFinTwoEquiv m).symm ⟨m - j, by omega⟩ := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff, coe_symFinTwoEquiv_apply, Sym.count_coe_ofFn]
    simp only [symFinTwoIndex, ite_eq_left_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      imp_false, not_not]
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.sub_le m j)]
  rw [← this, tprodOfSym_ofFn]
  simp

variable (R) in
/-- **The monomial basis of `Sym^m (R²)`**: the basis induced by the standard basis of `R²`,
indexed so that its `j`-th vector is the monomial `e₀ ^ (m - j) e₁ ^ j`
(`TauCeti.symFinTwoBasis_apply`). -/
def symFinTwoBasis (m : ℕ) : Basis (Fin (m + 1)) R (Sym[R]^m (Fin 2 → R)) :=
  ((Pi.basisFun R (Fin 2)).symmetricPower m).reindex ((symFinTwoEquiv m).trans Fin.revPerm)

/-- The `j`-th vector of the monomial basis of `Sym^m (R²)` is `e₀ ^ (m - j) e₁ ^ j`. -/
@[simp]
theorem symFinTwoBasis_apply (m : ℕ) (j : Fin (m + 1)) :
    symFinTwoBasis R m j = symFinTwoMonomial R m j := by
  have hrev : j.rev = ⟨m - j, by omega⟩ := Fin.ext (by simp only [Fin.val_rev]; omega)
  simp [symFinTwoBasis, hrev, symFinTwoMonomial_eq_symmetricPower]

/-- The monomial `e₀ ^ (m - j) e₁ ^ j` is nonzero over a nontrivial semiring: it is a basis
vector. -/
theorem symFinTwoMonomial_ne_zero [Nontrivial R] (m j : ℕ) : symFinTwoMonomial R m j ≠ 0 := by
  rw [symFinTwoMonomial_eq_symmetricPower]
  exact Basis.ne_zero _ _

/-- The image of the monomial `e₀ ^ (m - j) e₁ ^ j` in the symmetric algebra is the product
`x ^ (m - j) * y ^ j` of the images of `e₀` and `e₁`. -/
theorem toSymmetricAlgebra_symFinTwoMonomial {m j : ℕ} (hj : j ≤ m) :
    toSymmetricAlgebra R (Fin 2 → R) m (symFinTwoMonomial R m j) =
      SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single 0 1) ^ (m - j) *
        SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single 1 1) ^ j := by
  rw [symFinTwoMonomial, toSymmetricAlgebra_tprod]
  simp only [symFinTwoIndex, apply_ite (fun k : Fin 2 ↦ SymmetricAlgebra.ι R (Fin 2 → R)
    (Pi.single k 1)), prod_ite, prod_const, Fin.card_filter_val_lt, filter_not,
    card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
  congr 2 <;> omega

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The Leibniz rule on the monomials**: the differential of the shift `e₀ ↦ e₁ ↦ 0` sends
`e₀ ^ (m - j) e₁ ^ j` to `(m - j) e₀ ^ (m - j - 1) e₁ ^ (j + 1)`. -/
theorem differential_finShift_symFinTwoMonomial {m j : ℕ} (hj : j < m) :
    differential R (Fin 2 → R) m (finShift R 2) (symFinTwoMonomial R m j) =
      ((m - j : ℕ) : R) • symFinTwoMonomial R m (j + 1) := by
  apply toSymmetricAlgebra_injective m
  obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
  rw [toSymmetricAlgebra_differential, map_smul, toSymmetricAlgebra_symFinTwoMonomial hj.le,
    toSymmetricAlgebra_symFinTwoMonomial hj, hk, show m - (j + 1) = k by omega]
  simp [Derivation.leibniz, Derivation.leibniz_pow, finShift_single_eq_dite,
    Algebra.smul_def]
  ring

/-- The differential of the shift `e₀ ↦ e₁ ↦ 0` kills the top monomial `e₁ ^ m`. -/
@[simp]
theorem differential_finShift_symFinTwoMonomial_self (m : ℕ) :
    differential R (Fin 2 → R) m (finShift R 2) (symFinTwoMonomial R m m) = 0 := by
  apply toSymmetricAlgebra_injective m
  simp [toSymmetricAlgebra_differential, toSymmetricAlgebra_symFinTwoMonomial le_rfl,
    Derivation.leibniz_pow, finShift_single_eq_dite]

end CommRing

section Field

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- In characteristic zero, the differential of the shift on `Sym^m (K²)` has an `m`-dimensional
range, spanned by the monomials `e₀ ^ (m - j) e₁ ^ j` with `j ≥ 1`, and a one-dimensional
kernel, spanned by `e₁ ^ m`. -/
private theorem finrank_range_ker_differential_finShift (m : ℕ) :
    finrank K (range (differential K (Fin 2 → K) m (finShift K 2))) = m ∧
      finrank K (ker (differential K (Fin 2 → K) m (finShift K 2))) = 1 := by
  set D := differential K (Fin 2 → K) m (finShift K 2)
  have htot := D.finrank_range_add_finrank_ker
  rw [finrank_eq_card_basis (symFinTwoBasis K m), Fintype.card_fin] at htot
  -- The monomials `e₀ ^ (m - j - 1) e₁ ^ (j + 1)` are linearly independent and lie in the range.
  have hrange : m ≤ finrank K (range D) := by
    have hli : LinearIndependent K (fun j : Fin m ↦ symFinTwoBasis K m j.succ) :=
      (symFinTwoBasis K m).linearIndependent.comp _ (Fin.succ_injective _)
    have hspan := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hspan
    refine hspan.symm.le.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨j, rfl⟩
    have hj : ((m - j : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine ⟨((m - j : ℕ) : K)⁻¹ • symFinTwoMonomial K m j, ?_⟩
    rw [map_smul, differential_finShift_symFinTwoMonomial j.isLt, smul_smul, inv_mul_cancel₀ hj,
      one_smul]
    simp
  -- The top monomial `e₁ ^ m` is a nonzero vector of the kernel.
  have hker : 1 ≤ finrank K (ker D) := by
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    have hmem : symFinTwoMonomial K m m ∈ ker D := differential_finShift_symFinTwoMonomial_self m
    rw [h, Submodule.mem_bot] at hmem
    exact symFinTwoMonomial_ne_zero m m hmem
  omega

/-- The rank and nullity of `d Symᵐ(N)` for a nonzero nilpotent `N` on a two-dimensional space:
`N` is the shift in a suitable basis, and the differential is natural. -/
private theorem finrank_range_ker_differential (hM : finrank K M = 2) {N : End K M}
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (m : ℕ) :
    finrank K (range (differential K M m N)) = m ∧ finrank K (ker (differential K M m N)) = 1 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_finShift_eq_comp hM hN hN0
  have hcomm := map_comp_differential (R := K) m he
  rw [← congr_toLinearMap] at hcomm
  set E := congr (ι := Fin m) e
  obtain ⟨h1, h2⟩ := finrank_range_ker_differential_finShift (K := K) m
  constructor
  · rw [← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range E), ← hcomm,
      LinearMap.range_comp, LinearEquiv.finrank_map_eq, h1]
  · rw [← h2, ← LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker E), hcomm, LinearMap.ker_comp,
      Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- **The kernel of `d Symᵐ(N)` is a line**: over a field of characteristic zero, the differential
on `Sym^m M` of a nonzero nilpotent endomorphism `N` of a two-dimensional space `M` has a
one-dimensional kernel. In a basis `v, N v` of `M` it is spanned by `(N v) ^ m`. -/
theorem finrank_ker_differential_eq_one (hM : finrank K M = 2) {N : End K M}
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (m : ℕ) :
    finrank K (ker (differential K M m N)) = 1 :=
  (finrank_range_ker_differential hM hN hN0 m).2

/-- **The cokernel of `d Symᵐ(N)` is a line**: over a field of characteristic zero, the
differential on `Sym^m M` of a nonzero nilpotent endomorphism `N` of a two-dimensional space `M`
has a one-dimensional cokernel. In a basis `v, N v` of `M` it is spanned by the class of
`v ^ m`. -/
theorem finrank_quotient_range_differential_eq_one (hM : finrank K M = 2) {N : End K M}
    (hN : IsNilpotent N) (hN0 : N ≠ 0) (m : ℕ) :
    finrank K (Sym[K]^m M ⧸ range (differential K M m N)) = 1 := by
  have : FiniteDimensional K M := Module.finite_of_finrank_eq_succ hM
  have h := (range (differential K M m N)).finrank_quotient_add_finrank
  rw [(finrank_range_ker_differential hM hN hN0 m).1, finrank_eq_choose, hM,
    show 2 + m - 1 = m + 1 by omega, Nat.choose_succ_self_right] at h
  omega

end Field

section PolynomialModel

open Polynomial

variable {E : Type*} [CommSemiring E]

/-- The polynomial model of `Symᵏ(E²)`: the linear equivalence mapping the `m`-th monomial
basis vector `e₀^{k-m} e₁^m` to `X^m`, of degree at most `k`. -/
noncomputable def symFinTwoEquivDegreeLE (k : ℕ) :
    Sym[E]^k(Fin 2 → E) ≃ₗ[E] Polynomial.degreeLE E k :=
  ((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
      (Equiv.refl (Fin (k + 1)))).trans
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)

/-- The linear map `Symᵏ(E²) → E[X]` sending the `m`-th monomial `e₀^{k-m} e₁^m` to `X^m`. -/
noncomputable def symFinTwoToPolynomial (k : ℕ) :
    Sym[E]^k(Fin 2 → E) →ₗ[E] E[X] :=
  (Polynomial.degreeLE E k).subtype.comp (symFinTwoEquivDegreeLE k).toLinearMap

/-- `symFinTwoToPolynomial` is the coercion of `symFinTwoEquivDegreeLE` to polynomials. -/
theorem symFinTwoToPolynomial_apply (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    symFinTwoToPolynomial (E := E) k v =
      ((symFinTwoEquivDegreeLE k v : Polynomial.degreeLE E k) : E[X]) :=
  (rfl)

/-- The inverse of `symFinTwoEquivDegreeLE` is a right inverse of `symFinTwoToPolynomial`. -/
@[simp]
theorem symFinTwoToPolynomial_symFinTwoEquivDegreeLE_symm (k : ℕ)
    (P : Polynomial.degreeLE E k) :
    symFinTwoToPolynomial (E := E) k ((symFinTwoEquivDegreeLE (E := E) k).symm P) = P := by
  rw [symFinTwoToPolynomial_apply, LinearEquiv.apply_symm_apply]

/-- The range of `symFinTwoToPolynomial` is the polynomials of degree at most `k`. -/
theorem range_symFinTwoToPolynomial (k : ℕ) :
    LinearMap.range (symFinTwoToPolynomial (E := E) k) = Polynomial.degreeLE E k := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (symFinTwoEquivDegreeLE k v).property
  · intro P hP
    refine ⟨(symFinTwoEquivDegreeLE (E := E) k).symm ⟨P, hP⟩, ?_⟩
    exact symFinTwoToPolynomial_symFinTwoEquivDegreeLE_symm k ⟨P, hP⟩

/-- The coercion of `symFinTwoEquivDegreeLE k v` to a polynomial is the coercion of the underlying
bounded-degree basis coordinate map. -/
private theorem coe_symFinTwoEquivDegreeLE_apply (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    ((symFinTwoEquivDegreeLE k v : Polynomial.degreeLE E k) : E[X]) =
      (((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
        (Equiv.refl (Fin (k + 1))) v : Polynomial.degreeLT E (k + 1)) : E[X]) := by
  rw [symFinTwoEquivDegreeLE, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]

/-- `symFinTwoToPolynomial` maps the symmetric power into polynomials of degree at most `k`. -/
theorem natDegree_symFinTwoToPolynomial_le (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    (symFinTwoToPolynomial (E := E) k v).natDegree ≤ k := by
  rw [symFinTwoToPolynomial_apply]
  exact Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (symFinTwoEquivDegreeLE k v).property)

/-- Coefficient extraction on the monomial basis of `Symᵏ(E²)`. -/
theorem coeff_symFinTwoToPolynomial (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symFinTwoToPolynomial (E := E) k v).coeff m =
      if h : m ≤ k then ((symFinTwoBasis E k).repr v ⟨m, Nat.lt_succ_of_le h⟩) else 0 := by
  rw [symFinTwoToPolynomial_apply, coe_symFinTwoEquivDegreeLE_apply]
  have hrepr : ∀ w : Sym[E]^k(Fin 2 → E),
      (Polynomial.degreeLT.basis E (k + 1)).repr
        ((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
          (Equiv.refl (Fin (k + 1))) w) = (symFinTwoBasis E k).repr w := by
    intro w
    simp [Module.Basis.equiv, Module.Basis.reindex_refl]
  by_cases hm : m ≤ k
  · have hlt : m < k + 1 := Nat.lt_succ_of_le hm
    simp only [hm, ↓reduceDIte]
    rw [← Polynomial.degreeLT.basis_repr (R := E) (n := k + 1) (i := ⟨m, hlt⟩)]
    rw [hrepr]
  · simp only [hm, ↓reduceDIte]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt (natDegree_symFinTwoToPolynomial_le k v)
        (Nat.lt_of_not_le hm))

/-- On the `j`-th monomial basis vector, `symFinTwoEquivDegreeLE` is the polynomial `X ^ j`. -/
@[simp]
theorem coe_symFinTwoEquivDegreeLE_symFinTwoMonomial (k : ℕ) (j : Fin (k + 1)) :
    ((symFinTwoEquivDegreeLE (E := E) k (symFinTwoMonomial E k j) :
        Polynomial.degreeLE E k) : E[X]) = X ^ (j : ℕ) := by
  rw [← symFinTwoBasis_apply, coe_symFinTwoEquivDegreeLE_apply,
    Module.Basis.equiv_apply, Polynomial.degreeLT.basis_val]
  simp

/-- The value of `symFinTwoToPolynomial` on a monomial basis vector. -/
@[simp]
theorem symFinTwoToPolynomial_symFinTwoMonomial (k : ℕ) (j : Fin (k + 1)) :
    symFinTwoToPolynomial (E := E) k (symFinTwoMonomial E k j) = X ^ (j : ℕ) := by
  rw [symFinTwoToPolynomial_apply, coe_symFinTwoEquivDegreeLE_symFinTwoMonomial]

/-- The inverse of `symFinTwoEquivDegreeLE` sends `X ^ j` to the `j`-th monomial basis vector. -/
@[simp]
theorem symFinTwoEquivDegreeLE_symm_X_pow (k : ℕ) (j : Fin (k + 1))
    (h : X ^ (j : ℕ) ∈ Polynomial.degreeLE E k) :
    (symFinTwoEquivDegreeLE (E := E) k).symm ⟨X ^ (j : ℕ), h⟩ =
      symFinTwoMonomial E k j := by
  apply_fun (symFinTwoEquivDegreeLE (E := E) k) using
    (symFinTwoEquivDegreeLE (E := E) k).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact (coe_symFinTwoEquivDegreeLE_symFinTwoMonomial k j).symm

/-- `symFinTwoToPolynomial` is injective. -/
theorem symFinTwoToPolynomial_injective (k : ℕ) :
    Function.Injective (symFinTwoToPolynomial (E := E) k) :=
  Subtype.val_injective.comp (symFinTwoEquivDegreeLE k).injective

end PolynomialModel

end TauCeti
