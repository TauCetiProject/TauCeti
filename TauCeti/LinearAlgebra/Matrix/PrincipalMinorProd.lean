/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Products of principal minors of a given weight

Let `K` be a field, `ι` a finite index type and `w : ι → ℤ` a weight. For `t : ℤ` let
`S_t = {a | t ≤ w a}`, a superlevel set of `w`. The **product of principal minors of weight `w`**
of a square matrix `g` is

`m_w(g) = ∏_{t ∈ ℤ} det(g_{S_t}) · det(g)^{-[t ≤ 0]}`,

where `g_S` is the principal submatrix of `g` on `S` (with `det g_∅ = 1`) and `[t ≤ 0]` is `1` if
`t ≤ 0` and `0` otherwise. For invertible `g` almost all factors are `1`: for `t > max |w|` the set
`S_t` is empty, and for `t ≤ -max |w|` it is everything. The definition
`Matrix.principalMinorProd g w` takes the product over the window `-N < t ≤ N` with
`N = max_a |w a|`; any larger window gives the same value when `det g ≠ 0`
(`Matrix.principalMinorProd_eq_prod_Ioc`). For singular `g` the value is the product over this
window, which has no further meaning.

On `GL_n(ℂ)`, products of principal minors of this kind span the highest weight lines of the
polynomial representations twisted by powers of the determinant (not proved here), and for a
unitary group `U(p, q)` the integrand of Flensted-Jensen's integral formula for the coefficients of
discrete series is built from functions `m_w`. Their basic property, proved here, is equivariance
under triangular matrices. If `b` is block upper triangular for the order on the indices given by
the decreasing values of `w`, then `b` maps the coordinates of every `S_t` into themselves, so
`m_w(x b) = m_w(x) · m_w(b)` (`Matrix.BlockTriangular.principalMinorProd_mul_right`), and dually
`m_w(b x) = m_w(b) · m_w(x)` when `b` is block upper triangular for increasing `w`
(`Matrix.BlockTriangular.principalMinorProd_mul_left`). If `b` is triangular for an injective
ranking of the indices, then `m_w(b) = ∏_a b_aa ^ w_a`
(`Matrix.BlockTriangular.principalMinorProd_eq_diagChar`).

## Main definitions

* `Matrix.principalMinorProd g w`: the product of principal minors of weight `w`.
* `Matrix.diagChar w b`: the diagonal character of a weight, `∏ a, b a a ^ w a`; by
  `Matrix.BlockTriangular.principalMinorProd_eq_diagChar` it is the value of `m_w` on a matrix
  triangular for an injective ranking with nonzero diagonal entries.

## Main results

* `Matrix.principalMinorProd_eq_prod_Ioc_of_le`, `Matrix.principalMinorProd_eq_prod_Ioc`: for
  `det g ≠ 0`, the product may be taken over any interval `Ioc a b` containing `0` and all `w i`
  (in particular `-N < t ≤ N` with `N ≥ max |w|`).
* `Matrix.principalMinorProd_mul_of_principalMinor_mul`: `m_w` is multiplicative on a pair of
  matrices whose principal minors on the superlevel sets of `w` are.
* `Matrix.BlockTriangular.principalMinorProd_mul_right`,
  `Matrix.BlockTriangular.principalMinorProd_mul_left`: equivariance under block triangular
  matrices.
* `Matrix.BlockTriangular.principalMinorProd_eq_prod_toSquareBlock`: for an invertible block
  triangular matrix, `m_w` is the product of the `m_w` of the diagonal blocks.
* `Matrix.principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod`,
  `Matrix.principalMinorProd_diagonal`, `Matrix.BlockTriangular.principalMinorProd_eq_diagChar`:
  the value `∏_a d_a ^ w_a` on matrices whose principal minors are the products of the nonzero
  numbers `d_a`, such as diagonal and triangular matrices.
* `Matrix.principalMinorProd_zero`, `Matrix.principalMinorProd_one`,
  `Matrix.principalMinorProd_const`, `Matrix.principalMinorProd_const_add`,
  `Matrix.principalMinorProd_natCast_eq_prod_range`, `Matrix.principalMinorProd_smul`,
  `Matrix.principalMinorProd_transpose`, `Matrix.principalMinorProd_map`: the weight zero, the
  identity matrix, constant weights (`m_k(g) = det(g)^k`), constant shifts
  (`m_{k + w}(g) = det(g)^k * m_w(g)`), nonnegative integer weights, scalar multiples,
  transposition and field homomorphisms.
* `Matrix.principalMinorProd_ite`: for a weight with two values `α` on `p` and `β` elsewhere,
  `β ≤ α` when both occur, `m_w(g) = det(g)^β * (principal minor on p)^(α - β)`.
* `Matrix.principalMinorProd_conjTranspose`, `Matrix.principalMinorProd_inv_of_mem_unitaryGroup`,
  `Matrix.principalMinorProd_inv_of_mem_unitaryGroupOf_diagonal`,
  `Matrix.principalMinorProd_neg_of_mem_unitaryGroupOf_diagonal`,
  `Matrix.principalMinorProd_diagonal_mul_mul_diagonal`, `Matrix.principalMinorProd_neg`:
  over a field with an involution, `m_w` of the conjugate transpose, and of the inverse of a matrix
  unitary for a nondegenerate diagonal form (in particular a unitary matrix), is the conjugate of
  `m_w`; conjugation by a diagonal sign matrix preserves `m_w`; and negating the weight inverts the
  matrix (`m_{-w}(g) = m_w(g⁻¹)`).
* `Matrix.principalMinorProd_eq_one_of_eq_one_of_ne_zero`,
  `Matrix.principalMinorProd_mul_of_eq_one_of_ne_zero`: an invertible matrix equal to the
  identity on all nonzero-weight rows has `m_w(x) = 1`, and if it is also block triangular for `w`,
  left multiplication by `x` preserves `m_w`.
* `Matrix.diagChar_add`, `Matrix.BlockTriangular.diagChar_mul`,
  `Matrix.BlockTriangular.diagChar_inv`: additivity of `diagChar` in the weight and
  multiplicativity / inversion on block-triangular matrices for an injective ranking.
* `Matrix.BlockTriangular.inv_principalMinorProd_mul_right`: for injective `w`, right multiplication
  by an invertible matrix `x` that is block triangular for `-w` multiplies `m_{-w}⁻¹` by
  `diagChar w x`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the definition here follows `New.weightMinors`,
  `Matrix.diagChar` follows `New.diagChar` in `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`,
  and `Matrix.principalMinorProd_eq_one_of_eq_one_of_ne_zero` /
  `Matrix.principalMinorProd_mul_of_eq_one_of_ne_zero` are adapted from
  `New.DiscreteSeries.principalMinor_eq_ite_det` and
  `New.DiscreteSeries.weightMinors_mul_eq_of_zero_weight_block` in
  `src/New/Appendix/DiscreteSeries/Localization.lean`.
* `Matrix.principalMinorProd_inv_of_mem_unitaryGroup` is adapted from `New.weightMinors_unitary_inv`
  in `src/Lib/DiscreteSeries/FlenstedJensen/PsiKTypes.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), stated there
  for elements of a unitary group of signature `ε`.
* `Matrix.BlockTriangular.principalMinorProd_eq_prod_toSquareBlock` is adapted from
  `New.Orbital.prod_weightMinors_toSquareBlock` in
  `src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), stated there
  for elements of the maximal compact subgroup of `U(p, q)`.
* `Matrix.principalMinorProd_ite` combines `New.weightMinors_add_ite` and
  `New.DiscreteSeries.weightMinors_ite_eq_zpow` in
  `src/Lib/General/LinearAlgebra/MinorProducts.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section

open Finset OrderDual

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The **product of principal minors of weight `w`** of a square matrix `g`:
`m_w(g) = ∏_t det(g_{S_t}) · det(g)^{-[t ≤ 0]}` with `S_t = {a | t ≤ w a}`, the product taken over
the window `-N < t ≤ N` with `N = max_a |w a|`, outside of which every factor is `1` when `g` is
invertible (`Matrix.principalMinorProd_eq_prod_Ioc`). -/
def principalMinorProd (g : Matrix ι ι K) (w : ι → ℤ) : K :=
  ∏ t ∈ Ioc (-((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ))
      ((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ),
    g.principalMinor {a | t ≤ w a} / if t ≤ 0 then g.det else 1

/-- The defining formula of `Matrix.principalMinorProd`, valid for every `g`. -/
theorem principalMinorProd_def (g : Matrix ι ι K) (w : ι → ℤ) :
    g.principalMinorProd w =
      ∏ t ∈ Ioc (-((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ))
          ((univ.sup fun a ↦ (w a).natAbs : ℕ) : ℤ),
        g.principalMinor {a | t ≤ w a} / if t ≤ 0 then g.det else 1 :=
  (rfl)

omit [DecidableEq ι] in
/-- Every entry of a weight is bounded in absolute value by the window of
`Matrix.principalMinorProd`. -/
private theorem natAbs_le_sup_natAbs (w : ι → ℤ) (a : ι) :
    (w a).natAbs ≤ univ.sup fun a ↦ (w a).natAbs :=
  le_sup (f := fun a ↦ (w a).natAbs) (mem_univ a)

/-- For invertible `g`, the product of principal minors of weight `w` may be taken over any
interval `Ioc a b` containing `0` and every value `w i` (`a ≤ 0 ≤ b` and `a ≤ w i ≤ b`). -/
theorem principalMinorProd_eq_prod_Ioc_of_le {g : Matrix ι ι K} (hg : g.det ≠ 0) {w : ι → ℤ}
    {a b : ℤ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (ha : ∀ i, a ≤ w i) (hb : ∀ i, w i ≤ b) :
    g.principalMinorProd w =
      ∏ t ∈ Ioc a b, g.principalMinor {i | t ≤ w i} / if t ≤ 0 then g.det else 1 := by
  let N : ℕ := max (univ.sup fun i ↦ (w i).natAbs) (max a.natAbs b.natAbs)
  have hsub (c d : ℤ) (hc : -(N : ℤ) ≤ c) (hd : d ≤ N)
      (hc0 : c ≤ 0) (hd0 : 0 ≤ d) (hcw : ∀ i, c ≤ w i) (hdw : ∀ i, w i ≤ d) :
      ∏ t ∈ Ioc c d, g.principalMinor {i | t ≤ w i} / (if t ≤ 0 then g.det else 1) =
        ∏ t ∈ Ioc (-(N : ℤ)) N, g.principalMinor {i | t ≤ w i} / (if t ≤ 0 then g.det else 1) := by
    refine prod_subset (fun t ht ↦ by simp only [mem_Ioc] at ht ⊢; omega) fun t ht hnt ↦ ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht hnt
    rcases hnt with hnt | hnt
    · have hS : ({i | t ≤ w i} : Finset ι) = univ := eq_univ_of_forall fun i ↦ by
        have := hcw i; simp only [mem_filter, mem_univ, true_and]; omega
      rw [hS, principalMinor_univ, ite_eq_left (by omega), div_self hg]
    · have hS : ({i | t ≤ w i} : Finset ι) = ∅ := filter_false_of_mem fun i _ ↦ by
        have := hdw i; omega
      rw [hS, principalMinor_empty, ite_eq_right (by omega), div_one]
  rw [principalMinorProd_def, hsub _ _ (by omega) (by omega) (by omega) (by omega)
    (fun i ↦ by have := natAbs_le_sup_natAbs w i; omega)
    (fun i ↦ by have := natAbs_le_sup_natAbs w i; omega),
    ← hsub a b (by omega) (by omega) ha0 hb0 ha hb]

/-- For invertible `g`, the product of principal minors of weight `w` may be taken over any
window `-N < t ≤ N` with `|w a| ≤ N` for every `a`. -/
theorem principalMinorProd_eq_prod_Ioc {g : Matrix ι ι K} (hg : g.det ≠ 0) {w : ι → ℤ} {N : ℕ}
    (hN : ∀ a, (w a).natAbs ≤ N) :
    g.principalMinorProd w =
      ∏ t ∈ Ioc (-(N : ℤ)) N, g.principalMinor {a | t ≤ w a} / if t ≤ 0 then g.det else 1 :=
  principalMinorProd_eq_prod_Ioc_of_le hg (by omega) (by omega)
    (fun a ↦ by have := hN a; omega) (fun a ↦ by have := hN a; omega)

/-- The product of principal minors of weight `0` is `1`. -/
@[simp]
theorem principalMinorProd_zero (g : Matrix ι ι K) : g.principalMinorProd 0 = 1 := by
  simp [principalMinorProd_def]

/-- The product of principal minors of the identity matrix is `1`. -/
@[simp]
theorem principalMinorProd_one (w : ι → ℤ) : (1 : Matrix ι ι K).principalMinorProd w = 1 := by
  simp [principalMinorProd_def]

/-- The product of principal minors is unchanged by transposition. -/
@[simp]
theorem principalMinorProd_transpose (g : Matrix ι ι K) (w : ι → ℤ) :
    gᵀ.principalMinorProd w = g.principalMinorProd w := by
  simp [principalMinorProd_def]

/-- The product of principal minors is unchanged by a renumbering of the indices. -/
@[simp]
theorem principalMinorProd_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : Matrix ι ι K) (e : κ ≃ ι) (w : ι → ℤ) :
    (g.submatrix e e).principalMinorProd (w ∘ e) = g.principalMinorProd w := by
  have hsup : (univ.sup fun a ↦ ((w ∘ e) a).natAbs) = univ.sup fun a ↦ (w a).natAbs := by
    rw [← map_univ_equiv e, sup_map]
    rfl
  rw [principalMinorProd_def, principalMinorProd_def, hsup, det_submatrix_equiv_self]
  refine prod_congr rfl fun t _ ↦ ?_
  have hset : (univ.filter fun a ↦ t ≤ w a) =
      (univ.filter fun a ↦ t ≤ (w ∘ e) a).map e.toEmbedding := by
    ext a
    simp
  rw [hset, ← principalMinor_submatrix]
  rfl

/-- A field homomorphism carries the product of principal minors to the product of principal
minors of the mapped matrix. -/
@[simp]
theorem principalMinorProd_map {L : Type*} [Field L] (f : K →+* L) (g : Matrix ι ι K)
    (w : ι → ℤ) : (g.map f).principalMinorProd w = f (g.principalMinorProd w) := by
  simp [principalMinorProd_def, map_prod, map_div₀, apply_ite, RingHom.map_det]

/-- The product of principal minors of the conjugate transpose is the conjugate of the product of
principal minors. -/
@[simp]
theorem principalMinorProd_conjTranspose [StarRing K] (g : Matrix ι ι K) (w : ι → ℤ) :
    gᴴ.principalMinorProd w = star (g.principalMinorProd w) := by
  have h : gᴴ = (g.map (starRingEnd K))ᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply, map_apply, starRingEnd_apply]
  rw [h, principalMinorProd_transpose, principalMinorProd_map, starRingEnd_apply]

/-- The product of principal minors of the inverse of a unitary matrix is the conjugate of the
product of principal minors of the matrix. -/
theorem principalMinorProd_inv_of_mem_unitaryGroup [StarRing K] {g : Matrix ι ι K}
    (hg : g ∈ unitaryGroup ι K) (w : ι → ℤ) :
    g⁻¹.principalMinorProd w = star (g.principalMinorProd w) := by
  rw [inv_eq_left_inv (mem_unitaryGroup_iff'.1 hg), star_eq_conjTranspose,
    principalMinorProd_conjTranspose]

/-- Conjugation by a diagonal matrix of signs does not change the product of principal minors. -/
@[simp]
theorem principalMinorProd_diagonal_mul_mul_diagonal (ε : ι → ℤˣ) (g : Matrix ι ι K)
    (w : ι → ℤ) :
    (diagonal (fun i ↦ (ε i : K)) * g * diagonal (fun i ↦ (ε i : K))).principalMinorProd w =
      g.principalMinorProd w := by
  have hdet : (diagonal (fun i ↦ (ε i : K)) * g * diagonal (fun i ↦ (ε i : K))).det = g.det := by
    simpa [principalMinor_univ] using
      principalMinor_diagonal_mul_mul_diagonal ε g Finset.univ
  simp only [principalMinorProd_def, principalMinor_diagonal_mul_mul_diagonal, hdet]

/-- For singular `g` and a nonzero weight, the window of `Matrix.principalMinorProd` contains
`t = 0`, whose factor has the denominator `det g = 0`; so the product is the junk value `0`. -/
private theorem principalMinorProd_eq_zero_of_det_eq_zero {g : Matrix ι ι K} (hg : g.det = 0)
    {w : ι → ℤ} {a : ι} (ha : w a ≠ 0) : g.principalMinorProd w = 0 := by
  have := natAbs_le_sup_natAbs w a
  refine prod_eq_zero (i := 0) (mem_Ioc.mpr ⟨by omega, by omega⟩) ?_
  rw [ite_eq_left (le_refl (0 : ℤ)), hg, div_zero]

/-- Negating the weight of a product of principal minors inverts the matrix:
`m_{-w}(g) = m_w(g⁻¹)`. When `g` is singular and `w ≠ 0`, both sides vanish because the `t = 0`
factor divides by `0`; when `w = 0`, both sides are `1`. -/
theorem principalMinorProd_neg (g : Matrix ι ι K) (w : ι → ℤ) :
    g.principalMinorProd (-w) = g⁻¹.principalMinorProd w := by
  by_cases hg : g.det = 0
  · by_cases hw : w = 0
    · simp [hw]
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 hw
      have hg_inv : g⁻¹.det = 0 := by simp [det_nonsing_inv, hg]
      rw [principalMinorProd_eq_zero_of_det_eq_zero hg (a := a) (neg_ne_zero.2 ha),
        principalMinorProd_eq_zero_of_det_eq_zero hg_inv (a := a) ha]
  have hminor (s : Finset ι) : g⁻¹.principalMinor s = g.principalMinor sᶜ / g.det := by
    rw [principalMinor_compl_eq_det_mul_principalMinor_nonsing_inv g (Ne.isUnit hg) s,
      mul_div_cancel_left₀ _ hg]
  have hw := natAbs_le_sup_natAbs w
  have hnw (a : ι) : ((-w) a).natAbs ≤ univ.sup fun b ↦ (w b).natAbs := by simpa using hw a
  have hg_inv : g⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hg
  rw [principalMinorProd_eq_prod_Ioc hg hnw, principalMinorProd_eq_prod_Ioc hg_inv hw]
  refine Finset.prod_bij (fun t _ ↦ 1 - t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ ⟨1 - t, ?_, by omega⟩) (fun t _ ↦ ?_)
  · simp only [mem_Ioc] at ht ⊢; omega
  · simp only [mem_Ioc] at ht ⊢; omega
  · have hcompl : (univ.filter fun a ↦ 1 - t ≤ w a)ᶜ = univ.filter fun a ↦ t ≤ (-w) a := by
      ext a; simp only [mem_compl, mem_filter, mem_univ, true_and, Pi.neg_apply]; omega
    rw [hminor, hcompl, det_nonsing_inv, Ring.inverse_eq_inv]
    by_cases ht : t ≤ 0
    · rw [ite_eq_left ht, ite_eq_right (by omega), div_one]
    · rw [ite_eq_right ht, ite_eq_left (by omega), div_one, div_inv_eq_mul, div_mul_cancel₀ _ hg]

/-- For a matrix `g` preserving a nondegenerate diagonal sesquilinear form `diagonal d`,
the product of principal minors of `g⁻¹` is the conjugate of that of `g`. -/
theorem principalMinorProd_inv_of_mem_unitaryGroupOf_diagonal [StarRing K] {d : ι → K}
    (hd : ∀ i, d i ≠ 0) {g : GL ι K} (hg : g ∈ unitaryGroupOf (diagonal d)) (w : ι → ℤ) :
    ((g : Matrix ι ι K)⁻¹).principalMinorProd w =
      star ((g : Matrix ι ι K).principalMinorProd w) := by
  have hint := mul_val_inv_eq_star_mul_of_mem_unitaryGroupOf hg
  have hminor (s : Finset ι) :
      ((g : Matrix ι ι K)⁻¹).principalMinor s = (g : Matrix ι ι K)ᴴ.principalMinor s := by
    refine (principalMinor_eq_of_diagonal_intertwining (d := d) s
      (fun i ↦ (hd i).isUnit.isRegular) fun i j ↦ ?_).symm
    have hij := congrFun (congrFun hint i) j
    simpa only [diagonal_mul, mul_diagonal, star_eq_conjTranspose, Matrix.coe_units_inv] using
      hij.symm
  have hdet : ((g : Matrix ι ι K)⁻¹).det = (g : Matrix ι ι K)ᴴ.det := by
    simpa only [principalMinor_univ] using hminor Finset.univ
  rw [← principalMinorProd_conjTranspose, principalMinorProd_def, principalMinorProd_def]
  simp only [hminor, hdet]

/-- For a matrix `g` preserving a nondegenerate diagonal sesquilinear form `diagonal d`,
negating the weight conjugates the product of principal minors of `g`. -/
theorem principalMinorProd_neg_of_mem_unitaryGroupOf_diagonal [StarRing K] {d : ι → K}
    (hd : ∀ i, d i ≠ 0) {g : GL ι K} (hg : g ∈ unitaryGroupOf (diagonal d)) (w : ι → ℤ) :
    (g : Matrix ι ι K).principalMinorProd (-w) =
      star ((g : Matrix ι ι K).principalMinorProd w) := by
  rw [principalMinorProd_neg, principalMinorProd_inv_of_mem_unitaryGroupOf_diagonal hd hg]

/-- The product of principal minors of weight `w` is multiplicative on a pair of matrices whose
principal minors on the superlevel sets `{a | t ≤ w a}` are multiplicative. -/
theorem principalMinorProd_mul_of_principalMinor_mul (x y : Matrix ι ι K) {w : ι → ℤ}
    (h : ∀ t : ℤ, (x * y).principalMinor {a | t ≤ w a} =
      x.principalMinor {a | t ≤ w a} * y.principalMinor {a | t ≤ w a}) :
    (x * y).principalMinorProd w = x.principalMinorProd w * y.principalMinorProd w := by
  rw [principalMinorProd_def, principalMinorProd_def, principalMinorProd_def, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [h, det_mul]
  split_ifs
  · exact mul_div_mul_comm _ _ _ _
  · simp only [div_one]

/-- If `b` is block upper triangular for the decreasing values of `w` (no entry of `b` leads from
an index to one of smaller weight), then `m_w(x * b) = m_w(x) * m_w(b)`. -/
theorem BlockTriangular.principalMinorProd_mul_right {b : Matrix ι ι K} {w : ι → ℤ}
    (hb : b.BlockTriangular (toDual ∘ w)) (x : Matrix ι ι K) :
    (x * b).principalMinorProd w = x.principalMinorProd w * b.principalMinorProd w := by
  refine principalMinorProd_mul_of_principalMinor_mul x b fun t ↦
    principalMinor_mul_of_apply_eq_zero_right x b fun i hi j hj ↦ hb ?_
  simp only [mem_filter, mem_univ, true_and, not_le] at hi hj
  exact toDual_lt_toDual.mpr (hi.trans_le hj)

/-- If `b` is block upper triangular for the increasing values of `w` (no entry of `b` leads from
an index to one of larger weight), then `m_w(b * x) = m_w(b) * m_w(x)`. -/
theorem BlockTriangular.principalMinorProd_mul_left {b : Matrix ι ι K} {w : ι → ℤ}
    (hb : b.BlockTriangular w) (x : Matrix ι ι K) :
    (b * x).principalMinorProd w = b.principalMinorProd w * x.principalMinorProd w := by
  refine principalMinorProd_mul_of_principalMinor_mul b x fun t ↦
    principalMinor_mul_of_apply_eq_zero_left b x fun i hi j hj ↦ hb ?_
  simp only [mem_filter, mem_univ, true_and, not_le] at hi hj
  exact hj.trans_le hi

/-- If every principal minor of `g` is the product of the corresponding entries of a family `d`
of nonzero numbers, then `m_w(g) = ∏_a d_a ^ w_a`. -/
theorem principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod {g : Matrix ι ι K} {d : ι → K}
    (hd : ∀ a, d a ≠ 0) (h : ∀ s, g.principalMinor s = ∏ a ∈ s, d a) (w : ι → ℤ) :
    g.principalMinorProd w = ∏ a, d a ^ w a := by
  have hdet : g.det = ∏ a, d a := by rw [← principalMinor_univ, h]
  rw [principalMinorProd_def]
  -- Write each factor as a product over the indices, and exchange the two products.
  have hfactor : ∀ t : ℤ, g.principalMinor {a | t ≤ w a} / (if t ≤ 0 then g.det else 1) =
      ∏ a, (if t ≤ w a then d a else 1) / (if t ≤ 0 then d a else 1) := by
    intro t
    rw [h, prod_filter, prod_div_distrib, hdet]
    split_ifs <;> simp
  simp_rw [hfactor]
  rw [prod_comm]
  exact prod_congr rfl fun a _ ↦ prod_Ioc_ite_div_ite_eq_zpow (hd a) (natAbs_le_sup_natAbs w a)

/-- The product of principal minors of weight `w` of a diagonal matrix with nonzero entries `d` is
`∏_a d_a ^ w_a`. -/
theorem principalMinorProd_diagonal {d : ι → K} (hd : ∀ a, d a ≠ 0) (w : ι → ℤ) :
    (diagonal d).principalMinorProd w = ∏ a, d a ^ w a :=
  principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod hd (principalMinor_diagonal d) w

section DiagChar

variable {L : Type*} [DivisionCommMonoid L]

omit [DecidableEq ι] in
/-- The **diagonal character** of a weight `w : ι → ℤ` at a square matrix `b`: the
product over `i` of the diagonal entries `b i i` raised to the powers `w i`. For a general
matrix `b` this is only the product of the diagonal powers — in particular it is not
multiplicative in `b`. It becomes a transformation factor under the hypotheses of
`TauCeti.IsKDominant.principalMinorProd_mul_right`: for a `K`-dominant weight `w`, an
injective ordering `o`, and a matrix `b` block diagonal for `ε` and triangular for `o` with
nonzero diagonal entries, `m_w (x * b) = m_w x * diagChar w b`. -/
noncomputable def diagChar (w : ι → ℤ) (b : Matrix ι ι L) : L := ∏ i : ι, b i i ^ w i

omit [DecidableEq ι] in
/-- Definitional unfolding of `Matrix.diagChar`. -/
theorem diagChar_def (w : ι → ℤ) (b : Matrix ι ι L) :
    diagChar w b = ∏ i : ι, b i i ^ w i := (rfl)

omit [DecidableEq ι] in
/-- The diagonal character of the zero weight is `1`. -/
@[simp]
theorem diagChar_zero (b : Matrix ι ι L) : diagChar (0 : ι → ℤ) b = 1 := by
  simp [diagChar]

end DiagChar

section DiagCharOne

variable {L : Type*} [DivisionCommMonoid L] [Zero L]

/-- The diagonal character of the identity matrix is `1`. (The `Zero L` hypothesis is
what the identity matrix itself is built from: its off-diagonal entries are `0`.) -/
@[simp]
theorem diagChar_one (w : ι → ℤ) : diagChar w (1 : Matrix ι ι L) = 1 := by
  simp [diagChar]

end DiagCharOne

/-- The product of principal minors of weight `w` of a matrix that is triangular for an injective
ranking of the indices, with nonzero diagonal entries, is the diagonal character
`Matrix.diagChar w b`. -/
theorem BlockTriangular.principalMinorProd_eq_diagChar {α : Type*} [LinearOrder α]
    {b : Matrix ι ι K} {o : ι → α} (hb : b.BlockTriangular o) (ho : Function.Injective o)
    (hd : ∀ a, b a a ≠ 0) (w : ι → ℤ) : b.principalMinorProd w = diagChar w b :=
  principalMinorProd_eq_prod_zpow_of_principalMinor_eq_prod hd (hb.principalMinor_eq_prod_diag ho) w

/-- For an invertible block triangular matrix, the product of principal minors of weight `w` is the
product over the diagonal blocks of the products of principal minors, each for the restriction of
`w` to the block. -/
theorem BlockTriangular.principalMinorProd_eq_prod_toSquareBlock {α : Type*} [LinearOrder α]
    [Fintype α] {g : Matrix ι ι K} {b : ι → α} (hb : g.BlockTriangular b) (hg : g.det ≠ 0)
    (w : ι → ℤ) :
    g.principalMinorProd w =
      ∏ a, (g.toSquareBlock b a).principalMinorProd fun i ↦ w i := by
  have hdet : g.det = ∏ a, (g.toSquareBlock b a).det := hb.det_fintype
  have hblock (a : α) : (g.toSquareBlock b a).det ≠ 0 :=
    prod_ne_zero_iff.1 (hdet ▸ hg) a (mem_univ a)
  -- One window that contains all values of `w` serves for `g` and for every block.
  simp_rw [principalMinorProd_eq_prod_Ioc hg (natAbs_le_sup_natAbs w),
    principalMinorProd_eq_prod_Ioc (hblock _) fun i ↦ natAbs_le_sup_natAbs w i]
  rw [prod_comm]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [prod_div_distrib, hb.principalMinor_eq_prod_toSquareBlock]
  congr 1
  · simp
  · split_ifs
    · exact hdet
    · simp

/-- For a constant weight `k`, the product of principal minors is `det(g) ^ k`. -/
@[simp]
theorem principalMinorProd_const (g : Matrix ι ι K) (k : ℤ) :
    g.principalMinorProd (fun _ ↦ k) = g.det ^ k := by
  by_cases hg : g.det = 0
  · -- A singular matrix has a nonempty index type, and both sides are the junk value `0`.
    rcases eq_or_ne k 0 with rfl | hk
    · exact (principalMinorProd_zero g).trans (zpow_zero _).symm
    obtain ⟨a⟩ : Nonempty ι := not_isEmpty_iff.mp fun _ ↦ one_ne_zero (det_isEmpty.symm.trans hg)
    rw [principalMinorProd_eq_zero_of_det_eq_zero hg (a := a) hk, hg, _root_.zero_zpow k hk]
  rw [principalMinorProd_eq_prod_Ioc hg (N := k.natAbs) fun _ ↦ le_rfl,
    ← prod_Ioc_ite_div_ite_eq_zpow hg le_rfl]
  refine prod_congr rfl fun t _ ↦ ?_
  -- The superlevel set of a constant weight is everything or nothing.
  by_cases htk : t ≤ k
  · rw [filter_true_of_mem fun _ _ ↦ htk, principalMinor_univ, ite_eq_left htk]
  · rw [filter_false_of_mem fun _ _ ↦ htk, principalMinor_empty, ite_eq_right htk]

/-- Shifting every entry of a weight by a constant `k : ℤ` multiplies `principalMinorProd` of an
invertible matrix by `det(g) ^ k`. -/
theorem principalMinorProd_const_add {g : Matrix ι ι K} (hg : g.det ≠ 0) (w : ι → ℤ) (k : ℤ) :
    g.principalMinorProd (fun a ↦ k + w a) = g.det ^ k * g.principalMinorProd w := by
  set M := (univ.sup fun a ↦ (w a).natAbs) + k.natAbs
  rw [principalMinorProd_eq_prod_Ioc hg (N := M)
      (fun a ↦ by have := natAbs_le_sup_natAbs w a; omega),
    ← prod_Ioc_ite_div_ite_eq_zpow hg (N := M) (by omega : k.natAbs ≤ M),
    principalMinorProd_eq_prod_Ioc_of_le hg (a := -(M : ℤ) - k) (b := M - k)
      (by omega) (by omega)
      (fun a ↦ by have := natAbs_le_sup_natAbs w a; omega)
      (fun a ↦ by have := natAbs_le_sup_natAbs w a; omega)]
  have hshift :
      ∏ s ∈ Ioc (-(M : ℤ) - k) (M - k),
          g.principalMinor {a | s ≤ w a} / (if s ≤ 0 then g.det else 1) =
        ∏ t ∈ Ioc (-(M : ℤ)) M,
          g.principalMinor {a | t - k ≤ w a} / (if t - k ≤ 0 then g.det else 1) :=
    (Finset.prod_bij (fun t _ ↦ t - k)
      (fun t ht ↦ by simp only [mem_Ioc] at ht ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨s + k, by simp only [mem_Ioc] at hs ⊢; omega, by omega⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hshift, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun t _ ↦ ?_
  have hset : ({a | t ≤ k + w a} : Finset ι) = ({a | t - k ≤ w a} : Finset ι) := by
    ext a; simp only [mem_filter, mem_univ, true_and]; omega
  rw [hset]
  have hle : (t ≤ k) ↔ (t - k ≤ 0) := by omega
  simp only [hle]
  split_ifs <;> field_simp [hg]

/-- For an invertible matrix `g` and a nonnegative weight `w : ι → ℕ` bounded by `M`,
`g.principalMinorProd (fun a ↦ (w a : ℤ))` is the product over `0 ≤ j < M` of the principal minors
on `{a | j < w a}`. -/
theorem principalMinorProd_natCast_eq_prod_range {g : Matrix ι ι K} (hg : g.det ≠ 0)
    {w : ι → ℕ} {M : ℕ} (hM : ∀ a, w a ≤ M) :
    g.principalMinorProd (fun a ↦ (w a : ℤ)) =
      ∏ j ∈ Finset.range M, g.principalMinor {a | j < w a} := by
  rw [principalMinorProd_eq_prod_Ioc_of_le hg (a := 0) (b := M) le_rfl (Nat.cast_nonneg M)
    (fun a ↦ Nat.cast_nonneg (w a)) (fun a ↦ Nat.cast_le.mpr (hM a))]
  refine Finset.prod_bij (fun t _ ↦ (t - 1).toNat)
    (fun t ht ↦ by simp only [mem_Ioc, mem_range] at ht ⊢; omega)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [mem_Ioc] at ht₁ ht₂; omega)
    (fun j hj ↦ ⟨(j : ℤ) + 1, by simp only [mem_Ioc, mem_range] at hj ⊢; omega, by omega⟩)
    fun t ht ↦ ?_
  rw [mem_Ioc] at ht
  rw [ite_eq_right (by omega), div_one]
  congr 1; ext a; simp only [mem_filter, mem_univ, true_and]; omega

/-- For an invertible `g` and the weight equal to `α` on the indices satisfying `p` and to `β`
elsewhere, with `β ≤ α` whenever both values occur, the product of principal minors is
`det g ^ β` times the `(α - β)`-th power of the principal minor on `p`. -/
theorem principalMinorProd_ite {g : Matrix ι ι K} (hg : g.det ≠ 0) (p : ι → Prop)
    [DecidablePred p] {α β : ℤ} (h : ∀ i j, p i → ¬p j → β ≤ α) :
    g.principalMinorProd (fun i ↦ if p i then α else β) =
      g.det ^ β * g.principalMinor {i | p i} ^ (α - β) := by
  by_cases hall : ∀ i, p i
  · rw [Finset.filter_true_of_mem fun i _ ↦ hall i, principalMinor_univ, ← zpow_add₀ hg,
      add_sub_cancel]
    simp only [hall, ↓reduceIte, principalMinorProd_const]
  by_cases hnone : ∀ i, ¬p i
  · rw [Finset.filter_false_of_mem fun i _ ↦ hnone i, principalMinor_empty, _root_.one_zpow,
      mul_one]
    simp only [hnone, ↓reduceIte, principalMinorProd_const]
  simp only [not_forall, not_not] at hall hnone
  obtain ⟨j, hj⟩ := hall
  obtain ⟨i, hi⟩ := hnone
  have hβα := h i j hi hj
  obtain ⟨m, hm⟩ : ∃ m : ℕ, α - β = m := ⟨(α - β).toNat, by omega⟩
  have hw : (fun i ↦ if p i then α else β) =
      fun i ↦ β + (((if p i then m else 0 : ℕ)) : ℤ) := by
    funext i
    split_ifs <;> omega
  rw [hw, principalMinorProd_const_add hg,
    principalMinorProd_natCast_eq_prod_range hg (M := m) fun i ↦ by split_ifs <;> simp,
    hm, zpow_natCast]
  refine congrArg _ ((Finset.prod_congr rfl (g := fun _ ↦ g.principalMinor {i | p i})
    fun t ht ↦ congrArg _ ?_).trans (by rw [Finset.prod_const, Finset.card_range]))
  ext a
  rw [Finset.mem_range] at ht
  by_cases ha : p a <;> simp [ha, ht]

/-- Scaling a matrix by a nonzero `c` scales its product of principal minors of weight `w` by
`c ^ ∑_a w_a`. -/
theorem principalMinorProd_smul {c : K} (hc : c ≠ 0) (g : Matrix ι ι K) (w : ι → ℤ) :
    (c • g).principalMinorProd w = c ^ (∑ a, w a) * g.principalMinorProd w := by
  rw [smul_eq_diagonal_mul, (blockTriangular_diagonal _).principalMinorProd_mul_left,
    principalMinorProd_diagonal fun _ ↦ hc, prod_zpow_eq_zpow_sum_of_isUnit _ hc.isUnit]

/-- An invertible matrix that agrees with the identity on every row `i` with `w i ≠ 0` has
`m_w(x) = 1`: its superlevel principal minor on `{a | t ≤ w a}` is `det x` for `t ≤ 0` and `1`
for `t > 0`. -/
theorem principalMinorProd_eq_one_of_eq_one_of_ne_zero {x : Matrix ι ι K} (hx_det : x.det ≠ 0)
    {w : ι → ℤ} (hx : ∀ i j : ι, w i ≠ 0 → x i j = (1 : Matrix ι ι K) i j) :
    x.principalMinorProd w = 1 := by
  rw [principalMinorProd_def]
  refine prod_eq_one fun t _ ↦ ?_
  set s : Finset ι := univ.filter fun a ↦ t ≤ w a
  have hs : ∀ i, w i = 0 → (i ∈ s ↔ t ≤ 0) := fun i hi ↦ by simp [s, hi]
  clear_value s
  by_cases ht : t ≤ 0
  · have hcol : ∀ k ∉ Set.range (Function.Embedding.subtype (· ∈ s)), ∀ i,
        xᵀ i k = (1 : Matrix ι ι K) i k := fun k hk i ↦ by
      rw [← transpose_one, transpose_apply, transpose_apply]
      exact hx k i fun h0 ↦ hk ⟨⟨k, (hs k h0).2 ht⟩, rfl⟩
    rw [ite_eq_left ht, div_eq_one_iff_eq hx_det, ← det_transpose,
      det_eq_det_submatrix_of_col_eq_one xᵀ _ hcol, principalMinor_def, ← transpose_submatrix,
      det_transpose, Function.Embedding.coe_subtype]
  · rw [ite_eq_right ht, div_one]
    have h1 : x.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [hx i j fun h0 ↦ ht ((hs i h0).1 hi), Matrix.one_apply, Subtype.ext_iff]
    rw [principalMinor_def, h1, det_one]

/-- Left multiplication by an invertible matrix `x` that is block triangular for `w` and agrees
with the identity on all nonzero-weight rows preserves `m_w`. -/
theorem principalMinorProd_mul_of_eq_one_of_ne_zero {x : Matrix ι ι K} (hx_det : x.det ≠ 0)
    {w : ι → ℤ} (hx_tri : x.BlockTriangular w)
    (hx : ∀ i j : ι, w i ≠ 0 → x i j = (1 : Matrix ι ι K) i j) (y : Matrix ι ι K) :
    (x * y).principalMinorProd w = y.principalMinorProd w := by
  rw [hx_tri.principalMinorProd_mul_left, principalMinorProd_eq_one_of_eq_one_of_ne_zero hx_det hx,
    one_mul]

section DiagCharAdd

variable {L : Type*} [CommGroupWithZero L]

omit [DecidableEq ι] in
/-- The diagonal character is additive in the weight, at a matrix with nonzero diagonal
entries: the `ℤ`-powers of each diagonal entry multiply. (The nonvanishing is needed:
for a zero diagonal entry and weights `1, -1` the two sides are `0 ^ 0 = 1` and
`0 ^ 1 * 0 ^ (-1) = 0`.) -/
theorem diagChar_add {w w' : ι → ℤ} {b : Matrix ι ι L} (hd : ∀ i, b i i ≠ 0) :
    diagChar (w + w') b = diagChar w b * diagChar w' b := by
  simp only [diagChar_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (hd i) _ _

end DiagCharAdd

section DiagCharMul

variable {L : Type*} [Semifield L]

omit [DecidableEq ι] in
/-- The diagonal character is multiplicative on triangular products: for `b, c` block
triangular for an injective ranking `o`, the diagonal entries of `b * c` are the products
of the diagonal entries, so the transformation factors multiply. -/
theorem BlockTriangular.diagChar_mul {α : Type*} [LinearOrder α] {b c : Matrix ι ι L}
    {o : ι → α} (hb : b.BlockTriangular o) (hc : c.BlockTriangular o)
    (ho : Function.Injective o) (w : ι → ℤ) :
    diagChar w (b * c) = diagChar w b * diagChar w c := by
  simp only [diagChar_def, ← Finset.prod_mul_distrib, ← mul_zpow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiag := congrFun (hb.diag_mul ho hc) i
  simp only [Pi.mul_apply, diag_apply] at hdiag
  rw [hdiag]

end DiagCharMul

/-- The diagonal character sends the inverse of an invertible block-triangular matrix (for an
injective ranking) to the inverse of its diagonal character. -/
theorem BlockTriangular.diagChar_inv {α : Type*} [LinearOrder α] {b : Matrix ι ι K}
    {o : ι → α} (hb : b.BlockTriangular o) (ho : Function.Injective o) (hb_det : b.det ≠ 0)
    (w : ι → ℤ) :
    diagChar w b⁻¹ = (diagChar w b)⁻¹ := by
  have hunit : IsUnit b.det := isUnit_iff_ne_zero.2 hb_det
  let _ : Invertible b := invertibleOfIsUnitDet b hunit
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hb.diagChar_mul (blockTriangular_inv_of_blockTriangular hb) ho,
    mul_nonsing_inv b hunit, diagChar_one]

/-- For an injective weight `w`, right multiplication by an invertible matrix `x` that is triangular
for the order of `-w` multiplies `m_{-w}(M)⁻¹` by `x ^ w = ∏ a, x a a ^ w a`. -/
theorem BlockTriangular.inv_principalMinorProd_mul_right {w : ι → ℤ} {x : Matrix ι ι K}
    (hxw : x.BlockTriangular (toDual ∘ (-w))) (hw : w.Injective) (hx : IsUnit x.det)
    (M : Matrix ι ι K) :
    ((M * x).principalMinorProd (-w))⁻¹ = diagChar w x * (M.principalMinorProd (-w))⁻¹ := by
  have hinj : Function.Injective (toDual ∘ (-w)) := toDual.injective.comp (neg_injective.comp hw)
  have hd (a : ι) : x a a ≠ 0 := fun h0 ↦ hx.ne_zero (by
    rw [hxw.det_eq_prod_diag hinj]; exact Finset.prod_eq_zero (Finset.mem_univ a) h0)
  have hchar : diagChar w x * diagChar (-w) x = 1 := by
    rw [← diagChar_add hd, add_neg_cancel, diagChar_zero]
  rw [hxw.principalMinorProd_mul_right, hxw.principalMinorProd_eq_diagChar hinj hd, mul_inv,
    eq_inv_of_mul_eq_one_right hchar, inv_inv, mul_comm]

end Matrix
