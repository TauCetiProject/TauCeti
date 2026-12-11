/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Combinatorics.Young.Rect.Basic
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible

/-!
# Polarization of products of determinants via unitary irreducibility

This file deduces the polarization identity for products of determinants from the polynomial-module
unitary irreducibility of multi-place dual Weyl modules
(`TauCeti.DualWeylModule.mem_span_prodMvPolynomialMulLeft_unitary`):

* `TauCeti.DualWeylModule.exists_prod_det_mul_eq_sum_unitary_submatrix_one`: **polarization**.
  Given injective row selections `r τ : p τ → Fin (N τ)` and complex matrices
  `η τ k : Matrix (p τ) (Fin (N τ)) ℂ` indexed by finite sets `Ω τ`, there is a finitely supported
  function `c` on `∏ τ, U(N τ)` such that for every commutative `ℂ`-algebra `S` and all matrices
  `Y τ : Matrix (Fin (N τ)) (p τ) S`,
  `∏ τ, ∏ k, det (η τ k * Y τ) = ∑ u, c u • ∏ τ, det (E_{r τ} * (u τ)ᵀ * Y τ) ^ |Ω τ|`,
  where `E_{r τ}` is the submatrix of the identity matrix with rows `r τ`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

Adapted from `New.exists_pairedDetProd_eq_sum_unitary` in
`src/Lib/GLn/SchurModule/Polarisation.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) at revision
`72fead1`, formulated in the semistandard-tableau model `TauCeti.DualWeylModule` and allowing
place-dependent dimensions `N τ` and `p τ` with `Fintype.card (p τ) ≤ N τ`.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section Polarization

private theorem prod_det_mul_X_mem_multiDualWeylModule {R Φ : Type*} [CommRing R] [Fintype Φ]
    [DecidableEq Φ] {N : Φ → ℕ} {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)] (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) R) :
    (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) ∈
      multiDualWeylModule R N (fun τ (s : Fin (Fintype.card (p τ))) ↦
        (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).rowLen s) := by
  have hP_eq : (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) =
      ∏ τ : Φ, rename (Sigma.mk τ)
        (∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X (i, Fintype.equivFin (p τ) j) :
            MvPolynomial (Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) := by
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simp only [map_prod, Matrix.map_det_map_C_mul, algebraMap_eq]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; ext i j; simp
  rw [hP_eq]
  refine prod_rename_mem_multiDualWeylModule fun τ ↦ ?_
  have hdeg : (∑ _ : Ω τ, initialColumns (Fintype.card (p τ)) (Fintype.card (p τ))) =
      fun (s : Fin (Fintype.card (p τ))) ↦
        (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).rowLen s := by
    ext s; simp [initialColumns_apply, s.isLt]
  rw [← hdeg]
  refine SetLike.prod_mem_graded (A := dualWeylModule R (N τ))
    (fun _ : Ω τ ↦ initialColumns (Fintype.card (p τ)) (Fintype.card (p τ))) _ fun k _ ↦ ?_
  let e := Fintype.equivFin (p τ)
  have hdet : ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X (i, e j) : MvPolynomial (Fin (N τ) × Fin (Fintype.card (p τ))) R)).det =
      (((ξ τ k).submatrix e.symm id).map C *
        (mvPolynomialX (Fin (N τ)) (Fin (Fintype.card (p τ))) R).submatrix id
          (Fin.castLE le_rfl)).det := by
    rw [← det_submatrix_equiv_self e.symm]
    congr 1; ext i j; simp [Matrix.mul_apply, mvPolynomialX_apply]
  rw [hdet]
  exact det_map_mul_mvPolynomialX_mem_dualWeylModule le_rfl ((ξ τ k).submatrix e.symm id)

private theorem prod_det_submatrix_one_mul_X_ne_zero {R Φ : Type*} [CommRing R] [Nontrivial R]
    [Fintype Φ] {N : Φ → ℕ} {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)]
    {r : ∀ τ, p τ → Fin (N τ)} (hr : ∀ τ, Function.Injective (r τ)) :
    (∏ τ : Φ, ∏ _k : Ω τ, (((1 : Matrix (Fin (N τ)) (Fin (N τ)) R).submatrix (r τ) id).map C *
        Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
            MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) ≠ 0 := by
  let val : (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) → R := fun q ↦
    (1 : Matrix (Fin (N q.fst)) (Fin (N q.fst)) R) q.snd.fst
      (r q.fst ((Fintype.equivFin (p q.fst)).symm q.snd.snd))
  have heval : aeval val (∏ τ : Φ, ∏ _k : Ω τ,
      (((1 : Matrix (Fin (N τ)) (Fin (N τ)) R).submatrix (r τ) id).map C *
        Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
            MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).det) = 1 := by
    simp only [map_prod, Matrix.map_det_map_C_mul]
    refine Finset.prod_eq_one fun τ _ ↦ Finset.prod_eq_one fun _ _ ↦ ?_
    have hmul : ((1 : Matrix (Fin (N τ)) (Fin (N τ)) R).submatrix (r τ) id).map (algebraMap R R) *
        (Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
            MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) R)).map (aeval val) = 1 := by
      ext i j; simp [val, Matrix.mul_apply, Matrix.one_apply, (hr τ).eq_iff]
    rw [hmul, det_one]
  intro h
  rw [h, map_zero] at heval
  exact zero_ne_one heval

/-- **Polarization of products of determinants with place-dependent row selections.** Given finite
index types `Φ`, `p τ`, `Ω τ`, injective maps `r τ : p τ → Fin (N τ)`, and complex matrices
`η τ k : Matrix (p τ) (Fin (N τ)) ℂ`, there exists a finitely supported function
`c : (∀ τ, unitaryGroup (Fin (N τ)) ℂ) →₀ ℂ` such that for every commutative `ℂ`-algebra `S` and
all matrices `Y τ : Matrix (Fin (N τ)) (p τ) S`,
`∏ τ, ∏ k, det (η τ k * Y τ) = ∑ u, c u • ∏ τ, det (E_{r τ} * (u τ)ᵀ * Y τ) ^ |Ω τ|`,
where `E_{r τ}` is `(1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id`. -/
theorem exists_prod_det_mul_eq_sum_unitary_submatrix_one.{u} {Φ : Type*} [Fintype Φ]
    {N : Φ → ℕ} {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)]
    {r : ∀ τ, p τ → Fin (N τ)} (hr : ∀ τ, Function.Injective (r τ))
    (η : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :
    ∃ c : (∀ τ, unitaryGroup (Fin (N τ)) ℂ) →₀ ℂ,
      ∀ (S : Type u) [CommRing S] [Algebra ℂ S] (Y : ∀ τ, Matrix (Fin (N τ)) (p τ) S),
        (∏ τ : Φ, ∏ k : Ω τ, ((η τ k).map (algebraMap ℂ S) * Y τ).det) =
          c.sum fun u z ↦ z • ∏ τ : Φ,
            ((((1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id *
                (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ).map (algebraMap ℂ S) *
              Y τ).det) ^ Fintype.card (Ω τ) := by
  classical
  let Xmat (τ : Φ) : Matrix (Fin (N τ)) (p τ)
      (MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ) :=
    Matrix.of fun i j ↦ X ⟨τ, i, Fintype.equivFin (p τ) j⟩
  let P (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :
      MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ :=
    ∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Xmat τ).det
  let η₀ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ :=
    fun τ _ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id
  have hμ : ∀ τ, (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).colLen 0 ≤
      Fintype.card (p τ) := fun τ ↦ by simp only [YoungDiagram.colLen_rect]; split_ifs <;> omega
  have hspan : P η ∈ Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ) (P η₀)) :=
    mem_span_prodMvPolynomialMulLeft_unitary hμ (prod_det_mul_X_mem_multiDualWeylModule η₀)
      (prod_det_submatrix_one_mul_X_ne_zero hr) (prod_det_mul_X_mem_multiDualWeylModule η)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨c, fun S _ _ Y ↦ ?_⟩
  let φ : MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ →ₐ[ℂ] S :=
    aeval fun q ↦ Y q.fst q.snd.fst ((Fintype.equivFin (p q.fst)).symm q.snd.snd)
  have hφ (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :
      φ (P ξ) = ∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map (algebraMap ℂ S) * Y τ).det := by
    simp only [P, map_prod, Matrix.map_det_map_C_mul]
    refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; ext i j; simp [φ, Xmat]
  have hres := congrArg φ hc.symm
  rw [hφ η, map_finsuppSum] at hres
  refine hres.trans (Finsupp.sum_congr fun u _ ↦ ?_)
  have hsubst :
      prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ) (P η₀) =
        P fun τ k ↦ η₀ τ k * (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ := by
    simp only [P, map_prod, Matrix.map_det_map_C_mul]
    refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [algebraMap_eq, Matrix.map_mul, Matrix.mul_assoc]
    congr 2; ext i j; simp [Xmat, Matrix.mul_apply, prodMvPolynomialMulLeft_X]
  rw [map_smul, hsubst, hφ]
  simp [η₀, Finset.prod_const]

end Polarization

end TauCeti.DualWeylModule
