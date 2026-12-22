/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn
import TauCeti.LinearAlgebra.Matrix.Compound

/-!
# Principal minors of a diagonal matrix in another orthonormal basis

Let `D = diag(d)` with nonnegative real entries, let `u` be a unitary matrix over `ℝ` or `ℂ`, and
let `s` be a set of indices on which `d` is small: for some `r ≥ 1`, `r * d a ≤ d c` whenever
`a ∈ s` and `c ∉ s`. By the Cauchy–Binet formula the principal minor of `uᴴ D u` on `s` is a mean of
the products of `d` over the sets `T` with `#T = #s`, the weight of `s` itself being
`‖u.principalMinor s‖ ^ 2`. Every other product is at least `r` times the product over `s`, so

`(∏ a ∈ s, d a) * (r - (r - 1) * ‖u.principalMinor s‖ ^ 2) ≤ (uᴴ D u).principalMinor s`.

Among the matrices `uᴴ D u` the minor is thus smallest at `D`. For every entry `u i j` with exactly
one of `i`, `j` in `s` it is larger by a factor of at least `1 + (r - 1) * ‖u i j‖ ^ 2`, since such
an entry satisfies `‖u.principalMinor s‖ ^ 2 + ‖u i j‖ ^ 2 ≤ 1`.

Multiplying over the level sets `{a | t ≤ w a}` of a weight `w` gives the corresponding bound for
the products of principal minors `Matrix.principalMinorProd`, in which `u i j` counts `|w i - w j|`
times. In the theory of the discrete series of `U(p, q)` such products are the denominators of
integrals over `U(n)`, and the bound makes these integrals small at `diag(d)` when the ratio `r` of
successive entries of `d` is large, away from the `u` with small entries outside the diagonal
blocks.

## Main results

All names are in the namespace `Matrix`.

* `norm_principalMinor_sq_add_norm_apply_sq_le_one_of_mem_unitaryGroup`: the bound for one entry of
  a unitary matrix outside the diagonal blocks of `s` and its complement.
* `prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup`: the lower
  bound for the principal minor of `uᴴ D u` on `s`.
* `prod_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup` and
  `prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup_of_mem_iff`:
  its consequences without the minor of `u`, and in terms of one entry of `u`.
* `prod_zpow_mul_pow_le_norm_principalMinorProd_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup`:
  the lower bound for the product of principal minors of weight `w`.

## Provenance

The last result is adapted from `New.le_norm_weightMinors_twoPowDiagConj`, and the bound for one
minor from `New.norm_principalMinor_mul_gain_le`, in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
entries of `D` are powers of `2` and the proof goes through the minors of the inverse matrix and
Fischer's inequality; here they are nonnegative reals and the proof uses the Cauchy–Binet formula.
-/

public section

open Finset
open scoped ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **An entry outside the diagonal blocks.** Let `u` be unitary and `s` a set of indices. If
exactly one of `i` and `j` lies in `s`, then `‖u.principalMinor s‖ ^ 2 + ‖u i j‖ ^ 2 ≤ 1`. -/
theorem norm_principalMinor_sq_add_norm_apply_sq_le_one_of_mem_unitaryGroup {u : Matrix n n 𝕜}
    (hu : u ∈ unitaryGroup n 𝕜) {s : Finset n} {i j : n} (hij : i ∈ s ↔ j ∉ s) :
    ‖u.principalMinor s‖ ^ 2 + ‖u i j‖ ^ 2 ≤ 1 := by
  -- The columns of `u` are the rows of its transpose, so assume that the row `i` meets the block.
  wlog hi : i ∈ s generalizing u i j
  · simpa using this (transpose_mem_unitaryGroup_iff.2 hu) (i := j) (j := i) (by tauto) (by tauto)
  have hj : j ∉ s := hij.1 hi
  have hrow (a : n) : ∑ b, ‖u a b‖ ^ 2 = 1 := by
    simpa using (mem_doublyStochastic_iff_sum.1 (of_norm_sq_mem_doublyStochastic hu)).2.1 a
  -- `q a` is the part of the squared norm of the row `a` inside the block.
  let q (a : n) : ℝ := ∑ b ∈ s, ‖u a b‖ ^ 2
  have hq0 (a : n) : 0 ≤ q a := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq1 (a : n) : q a ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hrow a)
  have hqi : q i + ‖u i j‖ ^ 2 ≤ 1 := by
    rw [add_comm, ← sum_insert (f := fun b ↦ ‖u i b‖ ^ 2) hj]
    exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hrow i)
  -- Hadamard's inequality for the Gram matrix of the rows of the block.
  have hdet : ‖u.principalMinor s‖ ^ 2 ≤ ∏ a ∈ s, q a := by
    set A : Matrix s s 𝕜 := u.submatrix Subtype.val Subtype.val with hA
    have hdiag (a : s) : ‖(A * Aᴴ) a a‖ = q a := by
      have h : (A * Aᴴ) a a = ((q a : ℝ) : 𝕜) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, hA,
          submatrix_apply, q, RCLike.ofReal_sum, RCLike.ofReal_pow]
        exact sum_coe_sort s fun b ↦ (‖u a b‖ : 𝕜) ^ 2
      rw [h, RCLike.norm_of_nonneg (hq0 a)]
    calc ‖u.principalMinor s‖ ^ 2 = ‖(A * Aᴴ).det‖ := by
          rw [det_mul, det_conjTranspose, norm_mul, norm_star, principalMinor_def, sq]
      _ ≤ ∏ a : s, ‖(A * Aᴴ) a a‖ :=
          (posSemidef_self_mul_conjTranspose A).norm_det_le_prod_norm_diag
      _ = ∏ a ∈ s, q a := by simp only [hdiag, prod_coe_sort s q]
  have hprod : ∏ a ∈ s, q a ≤ q i := by
    rw [← mul_prod_erase s q hi]
    exact mul_le_of_le_one_right (hq0 i) (prod_le_one₀ (fun a _ ↦ hq0 a) fun a _ ↦ hq1 a)
  linarith

/-- **Cauchy–Binet for `uᴴ D u`.** The principal minor of `uᴴ diag(d) u` on `s` is a combination
of the products of `d` over the sets `T` with as many elements as `s`. The coefficients do not
depend on `d` and are nonnegative, and that of `s` is `‖u.principalMinor s‖ ^ 2`. -/
private theorem exists_principalMinor_conjTranspose_mul_diagonal_mul_eq_sum (u : Matrix n n 𝕜)
    (s : Finset n) :
    ∃ c : Set.powersetCard n #s → ℝ, (∀ T, 0 ≤ c T) ∧
      c (Set.powersetCard.ofCard (s := s) rfl) = ‖u.principalMinor s‖ ^ 2 ∧
      ∀ d : n → ℝ, (uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u).principalMinor s =
        ((∑ T, (∏ a ∈ T.val, d a) * c T : ℝ) : 𝕜) := by
  -- For any linear order of the indices, principal minors are entries of the compound matrix.
  let := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  let S : Set.powersetCard n #s := Set.powersetCard.ofCard (s := s) rfl
  have hminor (M : Matrix n n 𝕜) : M.principalMinor s = M.compound #s S S := by
    rw [compound_apply, principalMinor_def]
    refine (det_submatrix_eq_of_range_eq (s := (s : Set n))
      (Set.powersetCard.ofFinEmbEquiv.symm S).injective ?_ M).symm
    ext a
    rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem, ← Set.powersetCard.mem_coe_iff,
      Set.powersetCard.val_ofCard, mem_coe]
  refine ⟨fun T ↦ ‖u.compound #s T S‖ ^ 2, fun _ ↦ sq_nonneg _, by rw [hminor], fun d ↦ ?_⟩
  have hdiag : (diagonal fun a ↦ (d a : 𝕜)).compound #s =
      diagonal fun T : Set.powersetCard n #s ↦ ∏ a ∈ T.val, (d a : 𝕜) := by
    -- `convert` identifies the two decidable equalities of `n`
    convert compound_diagonal (fun a ↦ (d a : 𝕜)) #s
  rw [hminor, compound_mul, compound_mul, compound_conjTranspose, hdiag, Matrix.mul_apply,
    RCLike.ofReal_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply, RCLike.star_def, mul_right_comm, RCLike.conj_mul]
  push_cast
  ring

section PrincipalMinor

variable {u : Matrix n n 𝕜} (hu : u ∈ unitaryGroup n 𝕜) {s : Finset n} {d : n → ℝ}
  (hd : ∀ a ∈ s, 0 ≤ d a)

include hu hd

/-- **Principal minors of `uᴴ D u`.** Let `u` be unitary, `D = diag(d)` with `d ≥ 0` on `s`, and
`r ≥ 1` with `r * d a ≤ d c` whenever `a ∈ s` and `c ∉ s`. Then the principal minor of `uᴴ D u` on
`s` is at least `∏ a ∈ s, d a`, its value at `u = 1`, times
`r - (r - 1) * ‖u.principalMinor s‖ ^ 2`. -/
theorem prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup
    {r : ℝ} (hr : 1 ≤ r) (h : ∀ a ∈ s, ∀ c ∉ s, r * d a ≤ d c) :
    (∏ a ∈ s, d a) * (r - (r - 1) * ‖u.principalMinor s‖ ^ 2) ≤
      RCLike.re ((uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u).principalMinor s) := by
  classical
  obtain ⟨c, hc0, hcs, hc⟩ := exists_principalMinor_conjTranspose_mul_diagonal_mul_eq_sum u s
  set S : Set.powersetCard n #s := Set.powersetCard.ofCard (s := s) rfl
  -- The coefficients have sum `1`, by the case `d = 1`.
  have hsum : ∑ T, c T = 1 := by
    have h1 := hc 1
    simp only [Pi.one_apply, RCLike.ofReal_one, diagonal_one, Matrix.mul_one,
      ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hu, principalMinor_one, prod_const_one,
      one_mul] at h1
    exact_mod_cast h1.symm
  rw [hc d, RCLike.ofReal_re, ← hcs]
  rw [← add_sum_erase _ _ (mem_univ S)] at hsum ⊢
  have hle : ∑ T ∈ univ.erase S, r * (∏ a ∈ s, d a) * c T ≤
      ∑ T ∈ univ.erase S, (∏ a ∈ T.val, d a) * c T :=
    sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right
      (mul_prod_le_prod_of_card_eq T.prop.symm
        (fun hsT ↦ ne_of_mem_erase hT (Subtype.ext hsT.symm)) hd hr
        fun a ha c hc ↦ h a (mem_sdiff.1 ha).1 c (mem_sdiff.1 hc).2) (hc0 T)
  rw [← mul_sum] at hle
  have hS : S.val = s := Set.powersetCard.val_ofCard _
  rw [hS]
  linear_combination hle - r * (∏ a ∈ s, d a) * hsum

/-- Let `u` be unitary and `D = diag(d)` with `d ≥ 0` on `s` and `d a ≤ d c` whenever `a ∈ s` and
`c ∉ s`. Then the principal minor of `uᴴ D u` on `s` is at least that of `D`,
`∏ a ∈ s, d a`. -/
theorem prod_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup
    (h : ∀ a ∈ s, ∀ c ∉ s, d a ≤ d c) :
    ∏ a ∈ s, d a ≤ RCLike.re ((uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u).principalMinor s) := by
  simpa using prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup
    hu hd le_rfl (by simpa using h)

/-- **Principal minors of `uᴴ D u` and one entry of `u`.** Let `u` be unitary, `D = diag(d)` with
`d ≥ 0` on `s`, and `r ≥ 1` with `r * d a ≤ d c` whenever `a ∈ s` and `c ∉ s`. If exactly one of
`i` and `j` lies in `s`, then the principal minor of `uᴴ D u` on `s` is at least that of `D`,
`∏ a ∈ s, d a`, times `1 + (r - 1) * ‖u i j‖ ^ 2`. -/
theorem
    prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup_of_mem_iff
    {r : ℝ} (hr : 1 ≤ r) (h : ∀ a ∈ s, ∀ c ∉ s, r * d a ≤ d c) {i j : n} (hij : i ∈ s ↔ j ∉ s) :
    (∏ a ∈ s, d a) * (1 + (r - 1) * ‖u i j‖ ^ 2) ≤
      RCLike.re ((uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u).principalMinor s) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg hd))
    (prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup hu hd hr h)
  linear_combination
    (r - 1) * norm_principalMinor_sq_add_norm_apply_sq_le_one_of_mem_unitaryGroup hu hij

end PrincipalMinor

/-- The bound for the principal minor of `uᴴ D u` on the level set `{a | t ≤ w a}` of a weight `w`:
there is a gain from the entry `u i j` if `t` lies between `w i` and `w j`. -/
private theorem prod_mul_ite_le_norm_principalMinor_levelSet {u : Matrix n n 𝕜}
    (hu : u ∈ unitaryGroup n 𝕜) {d : n → ℝ} (hd : ∀ a, 0 ≤ d a) {w : n → ℤ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ a c, w c < w a → r * d a ≤ d c) (i j : n) (t : ℤ) :
    (∏ a with t ≤ w a, d a) * (if t ∈ Ioc (min (w i) (w j)) (max (w i) (w j)) then
        1 + (r - 1) * ‖u i j‖ ^ 2 else 1) ≤
      ‖(uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u).principalMinor {a | t ≤ w a}‖ := by
  refine le_trans ?_ (RCLike.re_le_norm _)
  have hsep : ∀ a ∈ ({a | t ≤ w a} : Finset n), ∀ c ∉ ({a | t ≤ w a} : Finset n),
      r * d a ≤ d c := fun a ha c hc ↦ h a c <| by
    simp only [mem_filter, mem_univ, true_and] at ha hc
    omega
  split_ifs with ht
  · refine
      prod_mul_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup_of_mem_iff
        hu (fun a _ ↦ hd a) hr hsep ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_Ioc] at ht
    omega
  · rw [mul_one]
    exact prod_le_re_principalMinor_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup hu
      (fun a _ ↦ hd a) fun a ha c hc ↦ (le_mul_of_one_le_left (hd a) hr).trans (hsep a ha c hc)

/-- **Products of principal minors of `uᴴ D u`.** Let `u` be unitary, `D = diag(d)` with `d > 0`,
`w` an integer weight, and `r ≥ 1` with `r * d a ≤ d c` whenever `w c < w a`. For all `i` and `j`,
the product of principal minors of weight `w` of `uᴴ D u` has norm at least
`∏ a, d a ^ w a`, its value at `D`, times `(1 + (r - 1) * ‖u i j‖ ^ 2) ^ |w i - w j|`. -/
theorem
    prod_zpow_mul_pow_le_norm_principalMinorProd_conjTranspose_mul_diagonal_mul_of_mem_unitaryGroup
    {u : Matrix n n 𝕜} (hu : u ∈ unitaryGroup n 𝕜) {d : n → ℝ} (hd : ∀ a, 0 < d a) {w : n → ℤ}
    {r : ℝ} (hr : 1 ≤ r) (h : ∀ a c, w c < w a → r * d a ≤ d c) (i j : n) :
    (∏ a, d a ^ w a) * (1 + (r - 1) * ‖u i j‖ ^ 2) ^ (w i - w j).natAbs ≤
      ‖(uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u).principalMinorProd w‖ := by
  set M : Matrix n n 𝕜 := uᴴ * diagonal (fun a ↦ (d a : 𝕜)) * u
  set g : ℝ := 1 + (r - 1) * ‖u i j‖ ^ 2
  have hg : 0 ≤ g := add_nonneg zero_le_one (mul_nonneg (sub_nonneg.2 hr) (sq_nonneg _))
  have hP : 0 < ∏ a, d a := prod_pos fun a _ ↦ hd a
  have hdet : M.det = ((∏ a, d a : ℝ) : 𝕜) := by
    simp only [M, ← star_eq_conjTranspose]
    rw [det_conj_of_mul_eq_one (mem_unitaryGroup_iff'.1 hu) (mem_unitaryGroup_iff.1 hu),
      det_diagonal, RCLike.ofReal_prod]
  have hdet0 : M.det ≠ 0 := by
    rw [hdet]
    exact RCLike.ofReal_ne_zero.2 hP.ne'
  -- Write both sides as products over the thresholds `t` of the weight.
  let N : ℕ := univ.sup fun a ↦ (w a).natAbs
  have hN (a : n) : (w a).natAbs ≤ N := le_sup (f := fun a ↦ (w a).natAbs) (mem_univ a)
  have hD : ∏ a, d a ^ w a = ∏ t ∈ Ioc (-(N : ℤ)) N,
      (∏ a with t ≤ w a, d a) / if t ≤ 0 then ∏ a, d a else 1 := by
    rw [← principalMinorProd_diagonal (fun a ↦ (hd a).ne') w,
      principalMinorProd_eq_prod_Ioc (by rw [det_diagonal]; exact hP.ne') hN]
    simp only [principalMinor_diagonal, det_diagonal]
  have hpow : g ^ (w i - w j).natAbs = ∏ t ∈ Ioc (-(N : ℤ)) N,
      if t ∈ Ioc (min (w i) (w j)) (max (w i) (w j)) then g else 1 := by
    have hi := hN i
    have hj := hN j
    rw [prod_ite_mem, prod_const, inter_eq_right.2 (Ioc_subset_Ioc (by omega) (by omega)),
      Int.card_Ioc]
    congr 1
    omega
  rw [hD, hpow, ← prod_mul_distrib, principalMinorProd_eq_prod_Ioc hdet0 hN, norm_prod]
  have hs0 (t : ℤ) : 0 ≤ ∏ a with t ≤ w a, d a := prod_nonneg fun a _ ↦ (hd a).le
  have hden (t : ℤ) : 0 ≤ if t ≤ 0 then ∏ a, d a else 1 := by
    split_ifs
    exacts [hP.le, zero_le_one]
  refine prod_le_prod₀ (fun t _ ↦ mul_nonneg (div_nonneg (hs0 t) (hden t)) ?_) fun t _ ↦ ?_
  · split_ifs
    exacts [hg, zero_le_one]
  rw [norm_div, apply_ite norm, hdet, RCLike.norm_of_nonneg hP.le, norm_one, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (prod_mul_ite_le_norm_principalMinor_levelSet hu (fun a ↦ (hd a).le) hr h i j t) (hden t)

end Matrix
