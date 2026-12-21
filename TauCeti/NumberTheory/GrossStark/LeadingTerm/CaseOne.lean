/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.GrossStark.ArtinAlgebra.CaseOne
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.LeadingTerm

/-!
# The leading-term comparison in Case 1 of the Gross–Stark conjecture

Let `W₁ = R[π, ε_i] / (π^(s+1), ε_i², π ε_i, ∏_i ε_i − (-1)^(s+1) a π^s)` be the Artin algebra of
Case 1 (`TauCeti.GrossStark.CaseOneAlgebra`), with `r = #ι ≥ 1` and augmentation ideal `𝔪`.
In the proof of the Gross–Stark conjecture by Dasgupta, Kakde and Ventullo, where `R` is a
`p`-adic field `E`, the Galois representation attached to a Hida family produces matrices `L` and
`O` over `E`, the logarithms and the valuations of a basis of the χ-component of the `p`-units,
and a matrix `N` with entries
in `𝔪²` such that the matrix with `(i, j)` entry `L i j • π + O i j • ε_i + N i j` has determinant
zero in `W₁` (their §5.1, (81)–(86)). This file draws the algebraic consequences of that relation.

Expanding the determinant, every term containing an entry of `N` lies in `𝔪^(r+1)`, and every term
mixing a factor `π` with a factor `ε_i` vanishes since `π ε_i = 0`. So
`det L • π^r + det O • ∏_i ε_i ∈ 𝔪^(r+1)`, which holds over any commutative ring `R`.

When `r ≤ s`, a multiple `c • π^r` lies in `𝔪^(r+1)` only for `c = 0`
(`TauCeti.GrossStark.CaseOneAlgebra.smul_pi_pow_mem_pow_succ_iff`), so the relation pins down
`det L`, using the top relation `∏_i ε_i = (-1)^(s+1) a π^s`:

* if `r = s`, then `det (-L) = a * det O`; so over a field, if `det O ≠ 0`, the leading
  coefficient `a` is `det (-L) / det O`. For the logarithm and valuation matrices above, this
  quotient is the coordinate expression of Gross's regulator `R_p(χ)`, which is how
  Dasgupta–Kakde–Ventullo use it in (87); that identification is not formalized here;
* if `r < s`, then `π^s ∈ 𝔪^(r+1)` and `det L = 0`: both sides of the leading-term identity
  vanish.

## Main results

* `TauCeti.GrossStark.CaseOneAlgebra.det_smul_pi_pow_add_det_smul_prod_eps_mem`: the relation
  `det L • π^r + det O • ∏_i ε_i ∈ 𝔪^(r+1)`.
* `TauCeti.GrossStark.CaseOneAlgebra.det_neg_eq_mul_det`: if `r = s`, then `det (-L) = a * det O`,
  and `TauCeti.GrossStark.CaseOneAlgebra.eq_det_neg_div_det`: `a = det (-L) / det O` when
  `det O ≠ 0`.
* `TauCeti.GrossStark.CaseOneAlgebra.det_eq_zero_of_card_lt`: if `r < s`, then `det L = 0`.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Annals of Mathematics
  188 (2018), §5.1, (85)–(87), pp. 866–867.
-/

public section

open Matrix

namespace TauCeti.GrossStark.CaseOneAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {s : ℕ} [NeZero s]

/-- **The determinant relation in `𝔪^r / 𝔪^(r+1)`.** If the matrix with `(i, j)` entry
`L i j • π + O i j • ε_i + N i j`, with every `N i j ∈ 𝔪²`, has determinant zero in `W₁`, then
`det L • π^r + det O • ∏_i ε_i ∈ 𝔪^(r+1)`, where `r = #ι` and `𝔪` is the augmentation ideal. -/
theorem det_smul_pi_pow_add_det_smul_prod_eps_mem {R : Type*} [CommRing R] {a : R}
    (L O : Matrix ι ι R) (N : Matrix ι ι (CaseOneAlgebra R ι s a))
    (hN : ∀ i j, N i j ∈ RingHom.ker (augmentation R ι s a : CaseOneAlgebra R ι s a →+* R) ^ 2)
    (hdet : (of fun i j ↦ L i j • pi R ι s a + O i j • eps R ι s a i + N i j).det = 0) :
    L.det • pi R ι s a ^ Fintype.card ι + O.det • ∏ i, eps R ι s a i ∈
      RingHom.ker (augmentation R ι s a : CaseOneAlgebra R ι s a →+* R) ^
        (Fintype.card ι + 1) := by
  set f := algebraMap R (CaseOneAlgebra R ι s a)
  have hmat : (of fun i j ↦ L i j • pi R ι s a + O i j • eps R ι s a i + N i j) =
      pi R ι s a • L.map f + diagonal (eps R ι s a) * O.map f + N := by
    ext i j
    simp only [of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, diagonal_mul,
      smul_eq_mul]
    simp only [Algebra.smul_def, f]
    ring
  have h := det_smul_add_diagonal_mul_add_sub_mem_pow_succ (L.map f) (O.map f) N
    (z := pi R ι s a) (e := eps R ι s a) (by simp) (fun i ↦ by simp) (pi_mul_eps R ι s a) hN
  rw [← hmat, hdet, zero_sub, neg_mem_iff, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← RingHom.map_det] at h
  rwa [Algebra.smul_def, Algebra.smul_def, mul_comm (algebraMap R _ L.det),
    mul_comm (algebraMap R _ O.det)]

variable {R : Type*} [CommRing R] {a : R}

/-- **The leading-term comparison in Case 1 when `r = s`.** If the matrix with `(i, j)` entry
`L i j • π + O i j • ε_i + N i j`, with every `N i j ∈ 𝔪²`, has determinant zero in `W₁`, and
`s = r`, then `det (-L) = a * det O`. -/
theorem det_neg_eq_mul_det (hs : Fintype.card ι = s) (L O : Matrix ι ι R)
    (N : Matrix ι ι (CaseOneAlgebra R ι s a))
    (hN : ∀ i j, N i j ∈ RingHom.ker (augmentation R ι s a : CaseOneAlgebra R ι s a →+* R) ^ 2)
    (hdet : (of fun i j ↦ L i j • pi R ι s a + O i j • eps R ι s a i + N i j).det = 0) :
    (-L).det = a * O.det := by
  subst hs
  have h := det_smul_pi_pow_add_det_smul_prod_eps_mem L O N hN hdet
  rw [prod_eps, smul_smul, ← add_smul, smul_pi_pow_mem_pow_succ_iff R a le_rfl (Or.inr le_rfl)]
    at h
  have h1 : ((-1 : R) ^ Fintype.card ι) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [det_neg]
  linear_combination (-1 : R) ^ Fintype.card ι * h + O.det * a * h1

/-- **The leading coefficient in Case 1 when `r = s`.** Under the hypotheses of
`TauCeti.GrossStark.CaseOneAlgebra.det_neg_eq_mul_det` over a field, if moreover `det O ≠ 0`, then
`b = det (-L) / det O`. (When `L` and `O` are the logarithm and valuation matrices of
Dasgupta–Kakde–Ventullo §5.1, this quotient is the coordinate expression of Gross's regulator used
in their (87); that identification is not formalized here.) -/
theorem eq_det_neg_div_det {K : Type*} [Field K] {b : K} (hs : Fintype.card ι = s)
    (L O : Matrix ι ι K) (N : Matrix ι ι (CaseOneAlgebra K ι s b))
    (hN : ∀ i j, N i j ∈ RingHom.ker (augmentation K ι s b : CaseOneAlgebra K ι s b →+* K) ^ 2)
    (hdet : (of fun i j ↦ L i j • pi K ι s b + O i j • eps K ι s b i + N i j).det = 0)
    (hO : O.det ≠ 0) :
    b = (-L).det / O.det := by
  rw [det_neg_eq_mul_det hs L O N hN hdet, mul_div_cancel_right₀ _ hO]

/-- **The leading-term comparison in Case 1 when `r < s`.** If the matrix with `(i, j)` entry
`L i j • π + O i j • ε_i + N i j`, with every `N i j ∈ 𝔪²`, has determinant zero in `W₁`, and
`r < s`, then `det L = 0`. -/
theorem det_eq_zero_of_card_lt (hs : Fintype.card ι < s) (L O : Matrix ι ι R)
    (N : Matrix ι ι (CaseOneAlgebra R ι s a))
    (hN : ∀ i j, N i j ∈ RingHom.ker (augmentation R ι s a : CaseOneAlgebra R ι s a →+* R) ^ 2)
    (hdet : (of fun i j ↦ L i j • pi R ι s a + O i j • eps R ι s a i + N i j).det = 0) :
    L.det = 0 := by
  have h := det_smul_pi_pow_add_det_smul_prod_eps_mem L O N hN hdet
  -- `∏ i, ε_i` is a multiple of `π^s`, which lies in `𝔪^(r+1)` since `r < s`
  have hprod : O.det • ∏ i, eps R ι s a i ∈
      RingHom.ker (augmentation R ι s a : CaseOneAlgebra R ι s a →+* R) ^ (Fintype.card ι + 1) := by
    rw [prod_eps]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_of_tower_mem _ _
      (Ideal.pow_le_pow_right hs (Ideal.pow_mem_pow (by simp) s)))
  have hL := sub_mem h hprod
  rwa [add_sub_cancel_right, smul_pi_pow_mem_pow_succ_iff R a hs.le (Or.inr le_rfl)] at hL

end TauCeti.GrossStark.CaseOneAlgebra
