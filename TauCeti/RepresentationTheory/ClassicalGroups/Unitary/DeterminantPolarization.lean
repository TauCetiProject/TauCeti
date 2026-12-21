/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MatchedPoly
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.StackedDet
import Mathlib.Algebra.MvPolynomial.Funext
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

The products of determinants `TauCeti.stackedDetProd` and `TauCeti.matchedPoly` attached to the same
matrices are combinations of their values at such unitary translates, with the same coefficients for
both (`Function.Embedding.exists_stackedDetProd_matchedPoly_eq_sum_unitary`). A linear identity
between the two products therefore holds for all matrices once it holds for the translates of one
frame.

The proof deduces the identity from the polynomial-module unitary irreducibility of multi-place
dual Weyl modules
(`TauCeti.DualWeylModule.span_range_prodMvPolynomialMulLeft_eq_multiDualWeylModule`) after
reindexing each place via `Fintype.equivFin`.

The first statement is `New.exists_pairedDetProd_eq_sum_unitary` of grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `Lib/GLn/SchurModule/Polarisation.lean`,
generalized to place-dependent finite row and column index types.

`Function.Embedding.exists_stackedDetProd_matchedPoly_eq_sum_unitary` is adapted from
`New.Rows.exists_stackedDetProd_eq_sum_unitary` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean. There the index maps are bijections and `p` is smaller than `m`.
-/

open Matrix MvPolynomial TauCeti.DualWeylModule

namespace TauCeti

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
      rw [← rename_sigmaMk_mvPolynomialMinor (m := fun τ ↦ Fin (N τ))
        (n := fun τ ↦ Fin (Fintype.card (p τ))) (r τ) (Fintype.equivFin (p τ))]
      exact MvPolynomial.rename_mem_nonZeroDivisors sigma_mk_injective
        (mvPolynomialMinor_mem_nonZeroDivisors (r τ).injective (Fintype.equivFin (p τ)).injective)
  have hμ : ∀ τ, (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).colLen 0 ≤
      Fintype.card (p τ) := fun τ ↦ by simp only [YoungDiagram.colLen_rect]; split_ifs <;> omega
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_prodMvPolynomialMulLeft_eq_multiDualWeylModule hμ (hmem η₀) hP0_ne ▸ hmem η)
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
      ← rename_sigmaMk_mvPolynomialMulLeft_mvPolynomialMinor_id (m := fun τ ↦ Fin (N τ))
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
    rw [← submatrix_map, submatrix_mul_equiv, submatrix_id_id]
  refine (hLHS ▸ hres).trans (Finsupp.sum_congr fun u _ ↦ ?_)
  congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_; congr 2
  have hmat : (1 : Matrix (Fin (Fintype.card (n τ))) (Fin (Fintype.card (n τ))) ℂ).submatrix
        ((r τ).trans (eN τ).toEmbedding) id * (u τ : Matrix _ _ ℂ)ᵀ =
      (((reindexU u τ : Matrix (n τ) (n τ) ℂ).submatrix id (r τ))ᵀ).submatrix id (eN τ).symm := by
    simpa [reindexU, Matrix.transpose_submatrix, Matrix.submatrix_submatrix,
      Equiv.self_comp_symm] using
      Matrix.one_submatrix_mul ((r τ).trans (eN τ).toEmbedding) (Equiv.refl _) (u τ).valᵀ
  rw [hmat, ← submatrix_map, submatrix_mul_equiv, submatrix_id_id]

/-- **Unitary polarization of stacked and matched determinants.** Let `r : p ↪ m`, and let `η₀` be
the `p × m` matrix whose row `k` is the standard basis vector at `r k`. For all complex `p × m`
matrices `η τ k`, the products `stackedDetProd e η` and `matchedPoly j f η` are finite linear
combinations, with the same coefficients, of the corresponding products for the unitary translates
`η₀ * (u τ)ᵀ` of `η₀`, where `u τ ∈ U(m)`. -/
theorem _root_.Function.Embedding.exists_stackedDetProd_matchedPoly_eq_sum_unitary
    {Φ N L m p a l : Type*} [Fintype Φ] [Fintype N] [Fintype m] [DecidableEq m] [Fintype p]
    [DecidableEq p] [Fintype a] [DecidableEq a] [Fintype l] [DecidableEq l]
    {ι : Φ → Type*} [∀ τ, Fintype (ι τ)] (r : p ↪ m) (e : p ⊕ a → m) (j : m ⊕ l → N)
    (f : p ⊕ l → L) (η : (τ : Φ) → ι τ → Matrix p m ℂ) :
    ∃ c : (Φ → unitaryGroup m ℂ) →₀ ℂ,
      stackedDetProd e η = (c.sum fun u z ↦ z • stackedDetProd e fun τ (_ : ι τ) ↦
        (1 : Matrix m m ℂ).submatrix r id * (u τ : Matrix m m ℂ)ᵀ) ∧
      matchedPoly j f η = c.sum fun u z ↦ z • matchedPoly j f fun τ (_ : ι τ) ↦
        (1 : Matrix m m ℂ).submatrix r id * (u τ : Matrix m m ℂ)ᵀ := by
  obtain ⟨c, hc⟩ := exists_prod_det_mul_eq_sum_unitary (fun _ : Φ ↦ r) η
  have h_frame (u : unitaryGroup m ℂ) : (1 : Matrix m m ℂ).submatrix r id * (u : Matrix m m ℂ)ᵀ =
      ((u : Matrix m m ℂ).submatrix id r)ᵀ := by
    simpa [Matrix.transpose_submatrix] using
      Matrix.one_submatrix_mul r (Equiv.refl m) (u : Matrix m m ℂ)ᵀ
  -- The polarization identity for complex matrices `Y τ`, read off over `MvPolynomial _ ℂ`.
  have h_pair (Y : Φ → Matrix m p ℂ) : ∏ τ, ∏ k, (η τ k * Y τ).det = c.sum fun u z ↦
      z * ∏ τ, (((u τ : Matrix m m ℂ).submatrix id r)ᵀ * Y τ).det ^ Fintype.card (ι τ) := by
    have h_det (A : Matrix p m ℂ) (τ : Φ) : (A.map C * (Y τ).map C).det =
        (C (A * Y τ).det : MvPolynomial (Φ × N × L) ℂ) := by
      rw [← Matrix.map_mul, RingHom.map_det, RingHom.mapMatrix_apply]
    apply C_injective (Φ × N × L) ℂ
    simpa [h_det, Finsupp.sum, smul_eq_C_mul] using
      hc (S := MvPolynomial (Φ × N × L) ℂ) fun τ ↦ (Y τ).map C
  simp only [h_frame]
  refine ⟨c, MvPolynomial.funext fun x ↦ ?_, ?_⟩
  · -- At a point `x`, both sides are the same multiple of the polarized pairing with `Y`.
    choose γ Y hY using fun τ ↦
      exists_aeval_stackedDetAt_eq_mul_det (R := ℂ) τ e fun τ i k ↦ x (τ, i, k)
    have h_eval (ξ : (τ : Φ) → ι τ → Matrix p m ℂ) : (stackedDetProd e ξ).eval x =
        (∏ τ, γ τ ^ Fintype.card (ι τ)) * ∏ τ, ∏ k, (ξ τ k * Y τ).det := by
      have h_factor (τ : Φ) (B : Matrix p m ℂ) :
          (stackedDetAt τ B e).eval x = γ τ * (B * Y τ).det := by
        simpa [aeval_eq_eval] using hY τ B
      simp [stackedDetProd_def, h_factor, Finset.prod_mul_distrib]
    simp [h_eval, h_pair Y, Finsupp.sum, Finset.mul_sum, mul_left_comm]
  · -- The matched polynomial is a fixed polynomial times the pairing with variable matrices.
    simp only [matchedPoly_def]
    have h := hc (S := MvPolynomial (Φ × N × L) ℂ) fun τ ↦
      Matrix.of fun a b ↦ X (τ, j (.inl a), f (.inl b))
    simp only [algebraMap_eq] at h
    simp [h, Finsupp.sum, Finset.mul_sum, Finset.prod_const]

end

end TauCeti
