/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Combinatorics.Young.Rect.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.MulLeft
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible

/-!
# Unitary irreducibility of dual Weyl modules and polarisation of determinant products

This file establishes the polynomial-module form of unitary irreducibility for multi-place dual
Weyl modules and deduces the polarisation identity for products of determinants:

* `TauCeti.DualWeylModule.mem_span_prodMvPolynomialMulLeft_unitary`: for a finite family of places
  `Φ` and Young diagrams `μ : Φ → YoungDiagram`, the multi-place dual Weyl module
  `multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)` is irreducible under the row action
  `f ↦ prodMvPolynomialMulLeft (fun τ ↦ (u τ)ᵀ) f` of `∏ τ, U(N τ)`.
* `TauCeti.DualWeylModule.mem_span_mvPolynomialMulLeft_unitary`: the single-place specialisation.
* `TauCeti.DualWeylModule.det_map_mul_mvPolynomialX_mem_dualWeylModule`: over any commutative ring
  `R`, the determinant of a `k × N` constant matrix times the first `k` columns of the `N × n`
  matrix of variables lies in `dualWeylModule R N (initialColumns n k)`.
* `TauCeti.DualWeylModule.exists_prod_det_mul_eq_sum_unitary`: **polarisation**. Given injective
  row selections `r τ : p τ → Fin (N τ)` and complex matrices `η τ k : Matrix (p τ) (Fin (N τ)) ℂ`
  indexed by finite sets `Ω τ`, there is a finitely supported function `c` on `∏ τ, U(N τ)` such
  that for every commutative `ℂ`-algebra `S` and all matrices `Y τ : Matrix (Fin (N τ)) (p τ) S`,
  `∏ τ, ∏ k, det (η τ k * Y τ) = ∑ u, c u • ∏ τ, det (E_{r τ} * (u τ)ᵀ * Y τ) ^ |Ω τ|`,
  where `E_{r τ}` is the submatrix of the identity matrix with rows `r τ`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

Adapted from `New.mem_span_rowSubst_unitary` and `New.exists_pairedDetProd_eq_sum_unitary` in
`src/Lib/GLn/SchurModule/Polarisation.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC) at revision
`72fead1`, formulated in the semistandard-tableau model `TauCeti.DualWeylModule` and allowing
place-dependent dimensions `N τ` and `p τ` with `Fintype.card (p τ) ≤ N τ`.
-/

public section

open Matrix MvPolynomial
open scoped ComplexOrder

namespace TauCeti.DualWeylModule

section UnitaryIrreducible

/-- **Unitary irreducibility of multi-place dual Weyl modules.** For every nonzero polynomial
`f ∈ multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)`, the translates
`prodMvPolynomialMulLeft (fun τ ↦ (u τ)ᵀ) f` as `u` ranges over `∏ τ, U(N τ)` span the entire
module `multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)`. -/
theorem mem_span_prodMvPolynomialMulLeft_unitary {Φ : Type*} [Finite Φ] [DecidableEq Φ]
    {N n : Φ → ℕ} {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {f g : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) ℂ}
    (hf : f ∈ multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)) (hf_ne : f ≠ 0)
    (hg : g ∈ multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)) :
    g ∈ Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ) f) := by
  classical
  have := Fintype.ofFinite Φ
  let φ : ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) →ₗ[ℂ]
      MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) ℂ :=
    { toFun v := ∑ U, (prodGramMatrix ℂ N μ *ᵥ v) U •
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant ℂ (μ τ) (hμ τ) (ssytFilling (U τ)))
      map_add' v w := by simp only [mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' a v := by
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          RingHom.id_apply] }
  have hpos : (prodGramMatrix ℂ N μ).PosDef := posDef_prodGramMatrix μ fun x hx ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.zero_lt_real]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsurj : Function.Surjective (prodGramMatrix ℂ N μ).mulVecLin :=
    LinearMap.injective_iff_surjective.mp fun v w hvw ↦ by
      by_contra hne
      have h0 : prodGramMatrix ℂ N μ *ᵥ (v - w) = 0 := by simpa [mulVec_sub, sub_eq_zero] using hvw
      exact (hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)).ne' (by simp [h0])
  have hmem (x : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) ℂ)
      (hx : x ∈ multiDualWeylModule ℂ N (fun τ s ↦ (μ τ).rowLen s)) : ∃ v, φ v = x := by
    obtain ⟨v, hv⟩ := hsurj (fun U ↦ (multiStandardBasis ℂ N hμ).repr ⟨x, hx⟩ U)
    have hval := congrArg Subtype.val ((multiStandardBasis ℂ N hμ).sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, coe_multiStandardBasis] at hval
    exact ⟨v, by simpa [φ, ← hv] using hval⟩
  obtain ⟨v, rfl⟩ := hmem f hf
  obtain ⟨w, rfl⟩ := hmem g hg
  have hw : w ∈ Submodule.span ℂ (Set.range fun u : ∀ τ, unitaryGroup (Fin (N τ)) ℂ ↦
      kroneckerPi (fun τ ↦ schurMatrix (μ τ) (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)) *ᵥ v) := by
    have htop := span_range_kroneckerPi_schurRep_mulVec_eq_top (N := N) (μ := μ) 0
      (v := v) (fun h ↦ hf_ne (by simp [h]))
    have hw_top : w ∈ (⊤ : Submodule ℂ _) := Submodule.mem_top
    rw [← htop] at hw_top
    simpa only [Pi.zero_apply, coe_schurRep_apply, zpow_zero, Units.val_one, one_smul,
      Unitary.val_toUnits_apply] using hw_top
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span φ hw)
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨u, ?_⟩
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    prodMvPolynomialMulLeft_prod_rename_bideterminant, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [← Finset.sum_smul, mulVec_mulVec, prodGramMatrix_mul_kroneckerPi_schurMatrix, ← mulVec_mulVec]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply, prodSchurMatrix_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Unitary irreducibility of single-place dual Weyl modules.** For every nonzero polynomial
`f ∈ dualWeylModule ℂ N (fun s ↦ μ.rowLen s)`, the translates
`mvPolynomialMulLeft (u : Matrix _ _ ℂ)ᵀ f` as `u` ranges over `U(N)` span
`dualWeylModule ℂ N (fun s ↦ μ.rowLen s)`. -/
theorem mem_span_mvPolynomialMulLeft_unitary {N n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    {f g : MvPolynomial (Fin N × Fin n) ℂ}
    (hf : f ∈ dualWeylModule ℂ N (fun s ↦ μ.rowLen s)) (hf_ne : f ≠ 0)
    (hg : g ∈ dualWeylModule ℂ N (fun s ↦ μ.rowLen s)) :
    g ∈ Submodule.span ℂ (Set.range fun u : unitaryGroup (Fin N) ℂ ↦
      mvPolynomialMulLeft (u : Matrix (Fin N) (Fin N) ℂ)ᵀ f) := by
  let emb : MvPolynomial (Fin N × Fin n) ℂ →ₐ[ℂ]
      MvPolynomial (Σ _ : Unit, Fin N × Fin n) ℂ :=
    rename (Sigma.mk (β := fun _ : Unit ↦ Fin N × Fin n) ())
  let proj : MvPolynomial (Σ _ : Unit, Fin N × Fin n) ℂ →ₐ[ℂ]
      MvPolynomial (Fin N × Fin n) ℂ := rename Sigma.snd
  have hcomp : ∀ h, proj (emb h) = h := fun h ↦ by
    rw [rename_rename]
    exact AlgHom.congr_fun rename_id h
  have hspan := mem_span_prodMvPolynomialMulLeft_unitary (Φ := Unit)
    (N := fun _ ↦ N) (n := fun _ ↦ n) (μ := fun _ ↦ μ) (fun _ ↦ hμ)
    (rename_mem_multiDualWeylModule () hf)
    (fun h ↦ hf_ne (by simpa only [emb, hcomp, map_zero] using congrArg proj h))
    (rename_mem_multiDualWeylModule () hg)
  have hmem := Submodule.apply_mem_span_image_of_mem_span proj.toLinearMap hspan
  rw [AlgHom.toLinearMap_apply, hcomp] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨u (), by simp [emb, proj, prodMvPolynomialMulLeft_rename, hcomp]⟩

end UnitaryIrreducible

section Polarisation

/-- The determinant of a `k × N` matrix `c` times the first `k` columns of the `N × n` matrix of
variables lies in `dualWeylModule R N (initialColumns n k)`. -/
theorem det_map_mul_mvPolynomialX_mem_dualWeylModule {R : Type*} [CommRing R] {N n k : ℕ}
    (hk : k ≤ n) (c : Matrix (Fin k) (Fin N) R) :
    (c.map C * (mvPolynomialX (Fin N) (Fin n) R).submatrix id (Fin.castLE hk)).det ∈
      dualWeylModule R N (initialColumns n k) := by
  have hEq : mvPolynomialMulLeft c (mvPolynomialMinor R (id : Fin k → Fin k) (Fin.castLE hk)) =
      (c.map C * (mvPolynomialX (Fin N) (Fin n) R).submatrix id (Fin.castLE hk)).det := by
    rw [mvPolynomialMinor_eq_det_submatrix, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.mul_apply, mvPolynomialMulLeft_X, mvPolynomialX_apply]
  rw [← hEq]
  exact mvPolynomialMulLeft_mem_dualWeylModule c (mvPolynomialMinor_mem_dualWeylModule R hk id)

/-- Applying a `ℂ`-algebra homomorphism `φ` to a multi-place product of determinants
`∏ τ, ∏ k, det (ξ τ k * Y τ)` maps each matrix `Y τ` entrywise by `φ`. -/
theorem map_prod_det_mul {Φ : Type*} [Fintype Φ] {N : Φ → ℕ}
    {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)]
    {S S' : Type*} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']
    (φ : S →ₐ[ℂ] S') (Y : ∀ τ, Matrix (Fin (N τ)) (p τ) S)
    (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :
    φ (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map (algebraMap ℂ S) * Y τ).det) =
      ∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map (algebraMap ℂ S') * (Y τ).map φ).det := by
  simp only [map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
    Matrix.map_map]
  congr 2
  ext i j
  simp [AlgHom.commutes]

/-- The product of determinants `∏ τ, ∏ k, det (ξ τ k * X_τ)` on the variable matrices lies in the
multi-place dual Weyl module of the rectangular diagrams `YoungDiagram.rect |p τ| |Ω τ|`. -/
theorem prod_det_mul_X_mem_multiDualWeylModule {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N : Φ → ℕ} {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)] (ξ : ∀ τ, Ω τ → Matrix (p τ) (Fin (N τ)) ℂ) :
    (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).det) ∈
      multiDualWeylModule ℂ N (fun τ (s : Fin (Fintype.card (p τ))) ↦
        (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).rowLen s) := by
  have hP_eq : (∏ τ : Φ, ∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).det) =
      ∏ τ : Φ, rename (Sigma.mk τ)
        (∏ k : Ω τ, ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X (i, Fintype.equivFin (p τ) j) :
            MvPolynomial (Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).det) := by
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    simp only [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
      Matrix.map_map]
    congr 2 <;> (ext i j; simp)
  rw [hP_eq]
  refine prod_rename_mem_multiDualWeylModule fun τ ↦ ?_
  have hdeg : (∑ _ : Ω τ, initialColumns (Fintype.card (p τ)) (Fintype.card (p τ))) =
      fun (s : Fin (Fintype.card (p τ))) ↦
        (YoungDiagram.rect (Fintype.card (p τ)) (Fintype.card (Ω τ))).rowLen s := by
    ext s; simp [initialColumns_apply, s.isLt]
  rw [← hdeg]
  refine SetLike.prod_mem_graded (A := dualWeylModule ℂ (N τ))
    (fun _ : Ω τ ↦ initialColumns (Fintype.card (p τ)) (Fintype.card (p τ))) _ fun k _ ↦ ?_
  let e := Fintype.equivFin (p τ)
  have hdet : ((ξ τ k).map C * Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X (i, e j) : MvPolynomial (Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).det =
      (((ξ τ k).submatrix e.symm id).map C *
        (mvPolynomialX (Fin (N τ)) (Fin (Fintype.card (p τ))) ℂ).submatrix id
          (Fin.castLE le_rfl)).det := by
    rw [← det_submatrix_equiv_self e.symm]
    congr 1; ext i j; simp [Matrix.mul_apply, mvPolynomialX_apply]
  rw [hdet]
  exact det_map_mul_mvPolynomialX_mem_dualWeylModule le_rfl ((ξ τ k).submatrix e.symm id)

/-- For injective `r τ : p τ → Fin (N τ)`, the product of determinants on the variable matrices
evaluated at the standard-basis selection matrices `(1 : Matrix _ _ ℂ).submatrix (r τ) id` is
nonzero. -/
theorem prod_det_submatrix_one_mul_X_ne_zero {Φ : Type*} [Fintype Φ] {N : Φ → ℕ}
    {p : Φ → Type*} [∀ τ, Fintype (p τ)] [∀ τ, DecidableEq (p τ)]
    {Ω : Φ → Type*} [∀ τ, Fintype (Ω τ)]
    {r : ∀ τ, p τ → Fin (N τ)} (hr : ∀ τ, Function.Injective (r τ)) :
    (∏ τ : Φ, ∏ _k : Ω τ, (((1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id).map C *
        Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
            MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).det) ≠ 0 := by
  let val : (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) → ℂ := fun q ↦
    (1 : Matrix (Fin (N q.fst)) (Fin (N q.fst)) ℂ) q.snd.fst
      (r q.fst ((Fintype.equivFin (p q.fst)).symm q.snd.snd))
  have heval : aeval val (∏ τ : Φ, ∏ _k : Ω τ,
      (((1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id).map C *
        Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
            MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).det) = 1 := by
    have h1 := map_prod_det_mul (aeval val)
      (fun τ ↦ Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
        (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
          MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ))
      (fun τ (_ : Ω τ) ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id)
    simp only [algebraMap_eq] at h1
    rw [h1]
    refine Finset.prod_eq_one fun τ _ ↦ Finset.prod_eq_one fun _ _ ↦ ?_
    have hmul : ((1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id).map (algebraMap ℂ ℂ) *
        (Matrix.of fun (i : Fin (N τ)) (j : p τ) ↦
          (X ⟨τ, i, Fintype.equivFin (p τ) j⟩ :
            MvPolynomial (Σ τ, Fin (N τ) × Fin (Fintype.card (p τ))) ℂ)).map (aeval val) = 1 := by
      ext i j; simp [val, Matrix.mul_apply, Matrix.one_apply, (hr τ).eq_iff]
    rw [hmul, det_one]
  intro h
  rw [h, map_zero] at heval
  exact zero_ne_one heval

/-- **Polarisation of products of determinants.** Given finite index types `Φ`, `p τ`, `Ω τ`,
injective maps `r τ : p τ → Fin (N τ)`, and complex matrices `η τ k : Matrix (p τ) (Fin (N τ)) ℂ`,
there exists a finitely supported function `c : (∀ τ, unitaryGroup (Fin (N τ)) ℂ) →₀ ℂ` such that
for every commutative `ℂ`-algebra `S` and all matrices `Y τ : Matrix (Fin (N τ)) (p τ) S`,
`∏ τ, ∏ k, det (η τ k * Y τ) = ∑ u, c u • ∏ τ, det (E_{r τ} * (u τ)ᵀ * Y τ) ^ |Ω τ|`,
where `E_{r τ}` is `(1 : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).submatrix (r τ) id`. -/
theorem exists_prod_det_mul_eq_sum_unitary.{u} {Φ : Type*} [Fintype Φ]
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
    have h1 := map_prod_det_mul φ Xmat ξ
    simp only [algebraMap_eq] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; ext i j; simp [φ, Xmat]
  have hres := congrArg φ hc.symm
  rw [hφ η, map_finsuppSum] at hres
  refine hres.trans (Finsupp.sum_congr fun u _ ↦ ?_)
  have hsubst :
      prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ) (P η₀) =
        P fun τ k ↦ η₀ τ k * (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ := by
    have h1 := map_prod_det_mul
      (prodMvPolynomialMulLeft (fun τ ↦ (u τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ)ᵀ)) Xmat η₀
    simp only [algebraMap_eq] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    congr 2; ext i j; simp [Xmat, Matrix.mul_apply, prodMvPolynomialMulLeft_X]
  rw [map_smul, hsubst, hφ]
  simp [η₀, Finset.prod_const]

end Polarisation

end TauCeti.DualWeylModule
