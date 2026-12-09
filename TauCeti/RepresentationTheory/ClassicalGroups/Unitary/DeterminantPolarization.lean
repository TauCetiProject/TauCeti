/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary

/-!
# Polarization of determinant products by unitary matrices

Products of determinants of rectangular pairings are finite linear combinations of products
of powers of determinants obtained from unitary frames
(`TauCeti.exists_prod_det_mul_eq_sum_unitary`). The coefficients work after evaluation in any
commutative complex algebra, so arbitrary rectangular test matrices may be replaced by unitary
translates of a single coordinate frame.

The statement is `New.exists_pairedDetProd_eq_sum_unitary` of grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `Lib/GLn/SchurModule/Polarisation.lean`.
-/

open Matrix MvPolynomial

namespace TauCeti

private abbrev Poly (Φ n p : Type*) := MvPolynomial (Φ × n × p) ℂ

private noncomputable def vars {Φ n p : Type*} (τ : Φ) : Matrix n p (Poly Φ n p) :=
  Matrix.of fun i j ↦ X (τ, i, j)

variable {Φ J n p : Type*} [Fintype J] [Fintype p] [DecidableEq p]

omit [DecidableEq p] in
/-- Enumerate a chosen set of rows by the column index type. -/
private noncomputable def minorRows [LinearOrder n] (s : Set.powersetCard n (Fintype.card p)) :
    p → n :=
  Set.powersetCard.ofFinEmbEquiv.symm s ∘ Fintype.equivFin p

/-- A product of maximal minors of the generic matrices, one at the colour of each factor. -/
private noncomputable def minorProd [LinearOrder n] (col : J → Φ)
    (s : J → Set.powersetCard n (Fintype.card p)) : Poly Φ n p :=
  ∏ j, ((vars (col j)).submatrix (minorRows (s j)) id).det

/-- Expand a product of rectangular pairings in the products of maximal minors. -/
private theorem detProd_eq_sum [DecidableEq J] [Fintype n] [LinearOrder n] (col : J → Φ)
    (A : J → Matrix p n ℂ) :
    ∏ j, (((A j).map C) * vars (col j)).det =
      ∑ s : J → Set.powersetCard n (Fintype.card p),
        (∏ j, ((A j).submatrix id (minorRows (s j))).det) • minorProd col s := by
  let e := (Fintype.equivFin p).symm
  have h (j : J) := det_submatrix_mul_eq_sum ((A j).map C) (vars (col j)) e e
  have hrows (s : Set.powersetCard n (Fintype.card p)) : minorRows s ∘ e =
      Set.powersetCard.ofFinEmbEquiv.symm s := by
    ext i
    simp [minorRows, e]
  have hleft (B : Matrix p n ℂ) (s : Set.powersetCard n (Fintype.card p)) :
      (B.submatrix e (Set.powersetCard.ofFinEmbEquiv.symm s)).det =
        (B.submatrix id (minorRows s)).det := by
    simpa only [submatrix_submatrix, Function.id_comp, hrows] using
      det_submatrix_equiv_self e (B.submatrix id (minorRows s))
  have hright (B : Matrix n p (Poly Φ n p)) (s : Set.powersetCard n (Fintype.card p)) :
      (B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) e).det =
        (B.submatrix (minorRows s) id).det := by
    simpa only [submatrix_submatrix, Function.id_comp, hrows] using
      det_submatrix_equiv_self e (B.submatrix (minorRows s) id)
  simp only [det_submatrix_equiv_self, hright, submatrix_map] at h
  simp_rw [h, ← RingHom.mapMatrix_apply C, ← RingHom.map_det, hleft]
  rw [Fintype.prod_sum]
  simp only [minorProd, Finset.prod_mul_distrib, ← map_prod, smul_eq_C_mul]

/-- Evaluation of the first factor of the Cauchy–Binet kernel in its untransposed variables. -/
private theorem eval_minorProd [LinearOrder n] (col : J → Φ)
    (s : J → Set.powersetCard n (Fintype.card p)) (A : Φ → Matrix n p ℂ) :
    eval (fun x ↦ A x.1 x.2.1 x.2.2) (minorProd col s) =
      ∏ j, ((A (col j)).transpose.submatrix id (minorRows (s j))).det := by
  rw [minorProd, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← det_transpose ((A (col j)).transpose.submatrix id _), RingHom.map_det]
  congr 1
  ext i k
  simp [vars]

/-- Products of the selected minors have real coefficients. -/
private theorem conj_minorProd [LinearOrder n] (col : J → Φ)
    (s : J → Set.powersetCard n (Fintype.card p)) :
    MvPolynomial.map (starRingEnd ℂ) (minorProd col s) = minorProd col s := by
  rw [minorProd, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [RingHom.map_det]
  congr 1
  ext i k
  simp [vars]

/-- If a linear functional kills the unitary Cauchy–Binet kernels, it kills each product of
minor polynomials in their expansion. -/
private theorem minorProd_annihilated [Fintype n] [LinearOrder n] [DecidableEq n]
    (col : J → Φ) (r : p ↪ n) (l : Poly Φ n p →ₗ[ℂ] ℂ)
    (hl : ∀ u : Φ → unitaryGroup n ℂ,
      l (∏ j, ((((u (col j) : Matrix n n ℂ).submatrix id r).transpose.map C) *
        vars (col j)).det) = 0) :
    ∀ s : J → Set.powersetCard n (Fintype.card p), l (minorProd col s) = 0 := by
  classical
  let e : Φ × n × p → Φ × n × n := fun x ↦ (x.1, x.2.1, r x.2.2)
  have he : Function.Injective e := fun ⟨τ, i, k⟩ ⟨τ', i', k'⟩ h ↦ by
    simp only [e, Prod.mk.injEq, r.injective.eq_iff] at h
    grind
  -- The slice of the generic square matrix into the columns `r` retains every variable.
  have hP : ∑ s, l (minorProd col s) • minorProd col s = 0 := by
    apply MvPolynomial.rename_injective e he
    rw [map_zero]
    refine eq_of_eval_eq_on_pi_unitaryGroup fun U hU ↦ ?_
    have heval (s : J → Set.powersetCard n (Fintype.card p)) :
        eval (fun x ↦ U x.1 x.2.1 x.2.2) (rename e (minorProd col s)) =
          ∏ j, (((U (col j)).submatrix id r).transpose.submatrix id (minorRows (s j))).det := by
      rw [eval_rename]
      exact eval_minorProd col s (fun τ ↦ (U τ).submatrix id r)
    have h := hl fun τ ↦ ⟨U τ, hU τ⟩
    rw [detProd_eq_sum, map_sum] at h
    rw [map_zero, map_sum, map_sum]
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h
    rw [map_smul, smul_eval, heval, map_smul, smul_eq_mul]
    exact mul_comm _ _
  -- Conjugate the coefficients of the zero polynomial; `l` is only `ℂ`-linear, so the constants
  -- are moved out with `C` and returned to scalar multiplication afterwards.
  have h := congrArg (fun Q ↦ l (MvPolynomial.map (starRingEnd ℂ) Q)) hP
  simp only [smul_eq_C_mul, map_zero, map_sum, map_mul, MvPolynomial.map_C, conj_minorProd] at h
  simp only [← smul_eq_C_mul, map_smul, smul_eq_mul] at h
  have hnorm : ∑ s : J → Set.powersetCard n (Fintype.card p), ‖l (minorProd col s)‖ ^ 2 = 0 := by
    have hre (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [Complex.re_sum, hre, Complex.zero_re] using congrArg Complex.re h
  exact fun s ↦ norm_eq_zero.mp <| eq_zero_of_pow_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hnorm s (Finset.mem_univ _)

public section

/-- **Unitary polarization of determinant products.** Fix an embedding `r` of the column
indices into the row indices. A product of determinants `det (A τ j * Y τ)` is a finite
linear combination of products of powers of `det (((u τ).submatrix id r)ᵀ * Y τ)`, with `u τ`
unitary. The same coefficients work over every commutative complex algebra. -/
theorem exists_prod_det_mul_eq_sum_unitary {n Φ p : Type*} [Fintype n] [DecidableEq n] [Fintype Φ]
    [Fintype p] [DecidableEq p] {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)] (r : p ↪ n)
    (A : ∀ τ, Ω τ → Matrix p n ℂ) :
    ∃ c : (Φ → unitaryGroup n ℂ) →₀ ℂ, ∀ {S : Type*} [CommRing S] [Algebra ℂ S]
      (Y : Φ → Matrix n p S),
      ∏ τ, ∏ j, (((A τ j).map (algebraMap ℂ S)) * Y τ).det =
        c.sum fun u a ↦ algebraMap ℂ S a * ∏ τ,
          (((((u τ : Matrix n n ℂ).submatrix id r).transpose).map (algebraMap ℂ S)) * Y τ).det ^
            Fintype.card (Ω τ) := by
  classical
  let : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  let K (u : Φ → unitaryGroup n ℂ) : Poly Φ n p :=
    ∏ j : Σ τ, Ω τ, ((((u j.1 : Matrix n n ℂ).submatrix id r).transpose.map C) * vars j.1).det
  let P : Poly Φ n p := ∏ j : Σ τ, Ω τ, ((A j.1 j.2).map C * vars j.1).det
  have hP : P ∈ Submodule.span ℂ (Set.range K) := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro l hl
    have hK (u : Φ → unitaryGroup n ℂ) : l (K u) = 0 :=
      (Submodule.mem_dualAnnihilator _).mp hl _ (Submodule.subset_span (Set.mem_range_self u))
    have hminor := minorProd_annihilated Sigma.fst r l hK
    simp only [P, detProd_eq_sum, map_sum, map_smul, hminor, smul_zero, Finset.sum_const_zero]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  refine ⟨c, fun {S} [_] [_] Y ↦ ?_⟩
  let ev : Poly Φ n p →ₐ[ℂ] S := aeval fun x ↦ Y x.1 x.2.1 x.2.2
  have hdet (τ : Φ) (B : Matrix p n ℂ) :
      ev ((B.map C * vars τ).det) = (B.map (algebraMap ℂ S) * Y τ).det := by
    rw [ev.map_det, AlgHom.mapMatrix_apply, Matrix.map_mul]
    congr 2 <;> ext <;> simp [ev, vars]
  have hevP : ev P = ∏ τ, ∏ j, ((A τ j).map (algebraMap ℂ S) * Y τ).det := by
    simp only [P, map_prod, hdet, Fintype.prod_sigma]
  have hevK (u : Φ → unitaryGroup n ℂ) : ev (K u) = ∏ τ, (((((u τ : Matrix n n ℂ).submatrix id
      r).transpose).map (algebraMap ℂ S)) * Y τ).det ^ Fintype.card (Ω τ) := by
    simp only [K, map_prod, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, map_pow, hdet]
  rw [← hevP, ← hc, map_finsuppSum]
  simp only [Algebra.smul_def, map_mul, AlgHom.commutes, hevK]

end

end TauCeti
