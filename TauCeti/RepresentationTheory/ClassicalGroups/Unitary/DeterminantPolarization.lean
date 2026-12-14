/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Combinatorics.Young.Rect.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Polarization of determinant products by unitary matrices

Products of determinants of rectangular pairings with place-dependent row and column index types
`n τ` and `p τ` are finite linear combinations of products of powers of determinants obtained from
unitary frames (`TauCeti.exists_prod_det_mul_eq_sum_unitary`). For each fixed universe, the same
coefficients work after evaluation in every commutative complex algebra in that universe, so
arbitrary rectangular test matrices may be
replaced by unitary translates of a single coordinate frame.

The proof deduces the identity from the polynomial-module unitary irreducibility of multi-place
dual Weyl modules (`TauCeti.DualWeylModule.span_range_prodMvPolynomialMulLeft_unitary`) after
reindexing each place via `Fintype.equivFin`.

The statement is `New.exists_pairedDetProd_eq_sum_unitary` of grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `Lib/GLn/SchurModule/Polarisation.lean`,
generalized to place-dependent finite row and column index types.
-/

open Matrix MvPolynomial TauCeti.DualWeylModule

namespace TauCeti

/-- Left-multiplying by a row-selected identity matrix selects those rows of `M`. -/
private theorem one_submatrix_id_mul {m n l R : Type*} [Fintype m] [DecidableEq m] [Semiring R]
    (e : l → m) (M : Matrix m n R) :
    (1 : Matrix m m R).submatrix e id * M = M.submatrix e id := by
  simpa only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] using
    Matrix.one_submatrix_mul e (Equiv.refl m) M

/-- Unitary polarization of determinant products for `Fin`-indexed row types. -/
private theorem exists_prod_det_mul_eq_sum_unitary_fin.{u} {Φ : Type*} [Fintype Φ]
    {N : Φ → ℕ} {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)]
    (r : ∀ τ, p τ ↪ Fin (N τ))
    (η : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :
    ∃ c : (∀ τ, unitaryGroup (Fin (N τ)) ℂ) →₀ ℂ,
      ∀ {S : Type u} [CommRing S] [Algebra ℂ S] (Y : ∀ τ, Matrix (Fin (N τ)) (p τ) S),
        ∏ τ, ∏ j, (((η τ j).map (algebraMap ℂ S)) * Y τ).det =
          c.sum fun u a ↦ a • ∏ τ,
            (((1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id *
                (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ).map (algebraMap ℂ S) *
              Y τ).det ^ Fintype.card (Ω τ) := by
  classical
  let η₀ (τ : Φ) (_ : Ω τ) : Matrix (p τ) (Fin (N τ)) ℂ := (1 : Matrix _ _ ℂ).submatrix (r τ) id
  let Xmat (τ : Φ) : Matrix (Fin (N τ)) (p τ)
      (MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ) :=
    Matrix.of fun i j ↦ X ⟨τ, i, Fintype.equivFin (p τ) j⟩
  let P (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :=
    ∏ τ : Φ, ∏ j : Ω τ, ((ξ τ j).map C * Xmat τ).det
  have hmem (ξ) : P ξ ∈ multiDualWeylModule ℂ N (fun τ s ↦
      (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).rowLen s) := by
    simpa [YoungDiagram.rowLen_rect, Fin.is_lt] using
      prod_det_mul_X_mem_multiDualWeylModule (fun τ ↦ Fintype.equivFin (p τ)) ξ
  have hP0_ne : P η₀ ≠ 0 := nonZeroDivisors.ne_zero <|
    Submonoid.prod_mem _ fun τ _ ↦ Submonoid.prod_mem _ fun j _ ↦ by
      have hminor : ((η₀ τ j).map C * Xmat τ).det =
          rename (Sigma.mk τ) (mvPolynomialMinor ℂ (r τ) (Fintype.equivFin (p τ))) := by
        rw [det_map_C_mul_of_eq_rename_mvPolynomialMulLeft (m := fun τ ↦ Fin (N τ))
            (n := fun τ ↦ Fin (Fintype.card (p τ))),
          mvPolynomialMulLeft_mvPolynomialMinor_id_eq_det, mvPolynomialMinor_eq_det_submatrix]
        congr 2
        rw [← Matrix.submatrix_map, Matrix.map_one C (map_zero C) (map_one C),
          one_submatrix_id_mul, Matrix.submatrix_submatrix]
        simp only [Function.id_comp, Function.comp_id]
      exact hminor ▸ MvPolynomial.rename_mem_nonZeroDivisors sigma_mk_injective
        (mvPolynomialMinor_mem_nonZeroDivisors (r τ).injective (Fintype.equivFin (p τ)).injective)
  have hμ : ∀ τ, (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).colLen 0 ≤
      Fintype.card (p τ) := fun τ ↦ by simp only [YoungDiagram.colLen_rect]; split_ifs <;> omega
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_prodMvPolynomialMulLeft_unitary hμ (hmem η₀) hP0_ne ▸ hmem η)
  refine ⟨c, fun {S} _ _ Y ↦ ?_⟩
  let φ : MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ →ₐ[ℂ] S :=
    aeval fun q ↦ Y q.fst q.snd.fst ((Fintype.equivFin (p q.fst)).symm q.snd.snd)
  have hφ (ξ) : φ (P ξ) = ∏ τ : Φ, ∏ j : Ω τ, ((ξ τ j).map (algebraMap ℂ S) * Y τ).det := by
    simp only [P, map_prod, AlgHom.map_det_map_C_mul]
    refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    congr 2; ext i l; simp [φ, Xmat]
  have hres := congrArg φ hc.symm
  rw [hφ η, map_finsuppSum] at hres
  refine hres.trans (Finsupp.sum_congr fun u _ ↦ ?_)
  have hsubst : prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix _ _ ℂ)ᵀ) (P η₀) =
      P fun τ j ↦ η₀ τ j * (u τ : Matrix _ _ ℂ)ᵀ := by
    simp only [P, Xmat, map_prod,
      det_map_C_mul_of_eq_rename_mvPolynomialMulLeft (m := fun τ ↦ Fin (N τ))
        (n := fun τ ↦ Fin (Fintype.card (p τ))),
      prodMvPolynomialMulLeft_rename, mvPolynomialMulLeft_mul, AlgHom.comp_apply]
  rw [map_smul, hsubst, hφ]; simp [η₀, Finset.prod_const]

public section

/-- **Unitary polarization of determinant products.** Fix place-dependent embeddings
`r τ : p τ ↪ n τ` of the column indices into the row indices. A product of determinants
`det (A τ j * Y τ)` is a finite linear combination of products of powers of
`det (((u τ).submatrix id (r τ))ᵀ * Y τ)`, with `u τ` unitary. For each fixed universe, the same
coefficients work over every commutative complex algebra in that universe. -/
theorem exists_prod_det_mul_eq_sum_unitary.{u} {Φ : Type*} [Fintype Φ]
    {n p : Φ → Type*} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)]
    (r : ∀ τ, p τ ↪ n τ)
    (A : ∀ τ, Ω τ → Matrix (p τ) (n τ) ℂ) :
    ∃ c : (∀ τ, unitaryGroup (n τ) ℂ) →₀ ℂ,
      ∀ {S : Type u} [CommRing S] [Algebra ℂ S] (Y : ∀ τ, Matrix (n τ) (p τ) S),
        ∏ τ, ∏ j, (((A τ j).map (algebraMap ℂ S)) * Y τ).det =
          c.sum fun u a ↦ a • ∏ τ,
            (((((u τ : Matrix (n τ) (n τ) ℂ).submatrix id (r τ)).transpose).map
              (algebraMap ℂ S)) * Y τ).det ^ Fintype.card (Ω τ) := by
  classical
  let eN (τ : Φ) := Fintype.equivFin (n τ)
  obtain ⟨c₀, hc₀⟩ := exists_prod_det_mul_eq_sum_unitary_fin.{u}
    (fun τ ↦ (r τ).trans (eN τ).toEmbedding) (fun τ j ↦ (A τ j).submatrix id (eN τ).symm)
  let reindexU (u : ∀ τ, unitaryGroup (Fin (Fintype.card (n τ))) ℂ) : ∀ τ, unitaryGroup (n τ) ℂ :=
    fun τ ↦ ⟨(u τ : Matrix _ _ ℂ).submatrix (eN τ) (eN τ),
      submatrix_equiv_mem_unitary.mpr (u τ).property⟩
  refine ⟨c₀.mapDomain reindexU, fun {S} _ _ Y ↦ ?_⟩
  have hres := hc₀ (fun τ ↦ (Y τ).submatrix (eN τ).symm id)
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  have hLHS : ∏ τ, ∏ j,
      ((((A τ j).submatrix id (eN τ).symm).map (algebraMap ℂ S)) *
        (Y τ).submatrix (eN τ).symm id).det =
      ∏ τ, ∏ j, (((A τ j).map (algebraMap ℂ S)) * Y τ).det := by
    refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← submatrix_map, ← submatrix_mul _ _ id (eN τ).symm id (eN τ).symm.bijective,
      submatrix_id_id]
  refine (hLHS ▸ hres).trans (Finsupp.sum_congr fun u _ ↦ ?_)
  congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_; congr 2
  have hmat : (1 : Matrix (Fin (Fintype.card (n τ))) (Fin (Fintype.card (n τ))) ℂ).submatrix
        ((r τ).trans (eN τ).toEmbedding) id * (u τ : Matrix _ _ ℂ)ᵀ =
      (((reindexU u τ : Matrix (n τ) (n τ) ℂ).submatrix id (r τ))ᵀ).submatrix id (eN τ).symm := by
    rw [one_submatrix_id_mul]
    simp [reindexU, Matrix.transpose_submatrix, Matrix.submatrix_submatrix, Equiv.self_comp_symm]
  rw [hmat, ← submatrix_map, ← submatrix_mul _ _ id (eN τ).symm id (eN τ).symm.bijective,
    submatrix_id_id]

end

end TauCeti
