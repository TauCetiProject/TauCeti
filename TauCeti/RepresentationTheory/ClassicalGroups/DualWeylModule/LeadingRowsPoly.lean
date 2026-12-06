/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LeadingRows
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Polynomial lifting of leading-row fillings via Schur complements

For a Young diagram `μ` and a row cutoff `q`, `ColumnStrictFilling.leadingWedge q` lifts a
column-strict filling `T₀` of `μ.dropRows q` in `M` letters to a column-strict filling of `μ` in
`q + M` letters. At any `(q + M) × (q + n)` block matrix `fromBlocks A B C D` whose leading
`q × q` block `A` is invertible, the block determinant formula (`Matrix.det_fromBlocks₁₁`) expresses
the bideterminant of `leadingWedge q T₀` as the bideterminant of `T₀` evaluated at the Schur
complement `D - C * ⅟A * B`, multiplied by a product of leading minors of `A` that is independent
of `T₀` (`TauCeti.DualWeylModule.eval_bideterminant_fromBlocks_leadingWedge`).

Applying this evaluation identity in the localization of the polynomial ring away from the leading
`q × q` minor (a non-zero-divisor by `Matrix.mvPolynomialMinor_mem_nonZeroDivisors`) shows that
every `R`-linear identity among bideterminants of `μ.dropRows q` lifts to the same identity among
the lifted bideterminants `leadingWedge q T₀`
(`TauCeti.DualWeylModule.sum_smul_bideterminant_leadingWedge_eq`). Combining this with tensor-image
preservation (`TauCeti.DualWeylModule.exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix`) and a
cleared Gram inverse `gramMatrix R M (μ.dropRows q) * F = c • 1` yields a Weyl coordinate vector
`η` whose Gram polynomial equals `c • bideterminant R μ hμ (leadingWedge q T₀).filling`, both at a
single place and for a finite family of places `Φ`.

## Main results

* `TauCeti.DualWeylModule.eval_columnMinor_fromBlocks_leadingWedge` and
  `TauCeti.DualWeylModule.eval_bideterminant_fromBlocks_leadingWedge`: Schur-complement evaluation
  of column minors and bideterminants of `leadingWedge q T₀` at `fromBlocks A B C D`.
* `TauCeti.DualWeylModule.sum_smul_bideterminant_leadingWedge_eq`: any `R`-linear polynomial
  identity among column-strict bideterminants of `μ.dropRows q` lifts to `leadingWedge q`.
* `TauCeti.DualWeylModule.exists_gramPoly_eq_smul_bideterminant_leadingWedge`: given a cleared Gram
  inverse `gramMatrix R M (μ.dropRows q) * F = c • 1`, every `c • Π_{T₀⁺}` lies in the image of
  `gramPoly R (q + M) μ hμ`.
* `exists_kroneckerPi_gramMatrix_mulVec_smul_prod_bideterminant_leadingWedge` (in
  `TauCeti.DualWeylModule`): multi-place version over any finite family of places `Φ`.

## Provenance

Adapted and generalized from `New.exists_toPoly_eq_hookNumber_smul_leadingWedge` in
`src/Lib/GLn/SchurModule/LeadingRows.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead1`,
where it was stated over `ℤ` for multi-colour Borel semi-invariants with the hook number
denominator; here it is proved over every commutative ring `R` for any cleared Gram inverse.
-/

public section

namespace TauCeti.DualWeylModule

open MvPolynomial Matrix Finset ColumnStrictFilling

section SinglePlace

variable {R : Type*} [CommRing R] {q M n : ℕ} {μ : YoungDiagram}

/-- **Per-column Schur-complement evaluation of `leadingWedge q T₀`.** At a block matrix
`X = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm` with `[Invertible A]`,
the `j`-th column minor of `leadingWedge q T₀` evaluates to the leading minor of `A` (when
`μ.colLen j ≤ q`) or `A.det` times the `j`-th column minor of `T₀` at `D - C * ⅟A * B`. -/
theorem eval_columnMinor_fromBlocks_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (A : Matrix (Fin q) (Fin q) R) [Invertible A] (B : Matrix (Fin q) (Fin n) R)
    (C : Matrix (Fin M) (Fin q) R) (D : Matrix (Fin M) (Fin n) R)
    (T₀ : ColumnStrictFilling M (μ.dropRows q)) (j : ℕ) :
    eval (fun p ↦ (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
          p.fst p.snd)
        (columnMinor R μ hμ (leadingWedge q T₀).filling j) =
      (if h : μ.colLen j ≤ q then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else A.det) *
      eval (fun p ↦ (D - C * ⅟A * B) p.fst p.snd)
        (columnMinor R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling j) := by
  let X := (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hμq := YoungDiagram.colLen_dropRows_le hμ
  by_cases hqj : μ.colLen j ≤ q
  · simp only [hqj, ↓reduceDIte, eval_columnMinor]
    have h0 : (μ.dropRows q).colLen j = 0 := by rw [YoungDiagram.colLen_dropRows]; omega
    rw [@Matrix.det_isEmpty (Fin ((μ.dropRows q).colLen j)) _ _ _ _
      ⟨fun i ↦ by have := i.isLt; omega⟩ _, mul_one]
    congr 1; ext a b
    have hcol : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) b =
        Fin.castAdd n (Fin.castLE hqj b) := Fin.ext rfl
    have hrow : (⟨(a : ℕ), lt_of_lt_of_le (lt_of_lt_of_le a.isLt hqj) (Nat.le_add_right q M)⟩ :
        Fin (q + M)) = Fin.castAdd M (Fin.castLE hqj a) := Fin.ext rfl
    simp [filling_leadingWedge_of_lt _ _ (lt_of_lt_of_le a.isLt hqj), hcol, hrow]
  · simp only [hqj, ↓reduceDIte, eval_columnMinor]
    let e : Fin (μ.colLen j) ≃ Fin q ⊕ Fin ((μ.dropRows q).colLen j) :=
      (finCongr (by rw [YoungDiagram.colLen_dropRows]; omega)).trans finSumFinEquiv.symm
    rw [← Matrix.det_reindex_self e]
    let r : Fin ((μ.dropRows q).colLen j) → Fin M :=
      fun i ↦ T₀.filling i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    let c : Fin ((μ.dropRows q).colLen j) → Fin n :=
      Fin.castLE (((μ.dropRows q).colLen_anti 0 j (Nat.zero_le j)).trans hμq)
    have hblk : Matrix.reindex e e (X.submatrix
        (fun i : Fin (μ.colLen j) ↦ (leadingWedge q T₀).filling i j
          (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))) =
        Matrix.fromBlocks A (B.submatrix id c) (C.submatrix r id) (D.submatrix r c) := by
      have hinl (a : Fin q) : (⟨(e.symm (Sum.inl a)).val, by simp [e]⟩ : Fin q) = a :=
        Fin.ext (by simp [e])
      have hinr (a : Fin ((μ.dropRows q).colLen j)) : (e.symm (Sum.inr a)).val = q + a.val := by
        simp [e]
      have hc_inl (b : Fin q) : Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)
          (e.symm (Sum.inl b)) = Fin.castAdd n b := Fin.ext (by simp [e])
      have hc_inr (b : Fin ((μ.dropRows q).colLen j)) :
          Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ) (e.symm (Sum.inr b)) =
            Fin.natAdd q (c b) := Fin.ext (by simp [e, c])
      ext (a | a) (b | b)
      · simp [X, filling_leadingWedge_of_lt _ _ (by simp [e] : (e.symm (Sum.inl a)).val < q),
          hinl, hc_inl]
      · simp [X, filling_leadingWedge_of_lt _ _ (by simp [e] : (e.symm (Sum.inl a)).val < q),
          hinl, hc_inr]
      · simp [X, hinr, filling_leadingWedge_add T₀ (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt),
          hc_inl, r]
      · simp [X, hinr, filling_leadingWedge_add T₀ (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt),
          hc_inr, r]
    rw [hblk, Matrix.det_fromBlocks₁₁]; congr 2

/-- **Schur-complement evaluation of `leadingWedge q T₀`.** At a block matrix
`X = (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm` with `[Invertible A]`,
evaluating `bideterminant R μ hμ (leadingWedge q T₀).filling` yields the bideterminant of `T₀` at
the Schur complement `D - C * ⅟A * B`, multiplied by a product of leading minors of `A` independent
of `T₀`. -/
theorem eval_bideterminant_fromBlocks_leadingWedge (hμ : μ.colLen 0 ≤ q + n)
    (A : Matrix (Fin q) (Fin q) R) [Invertible A] (B : Matrix (Fin q) (Fin n) R)
    (C : Matrix (Fin M) (Fin q) R) (D : Matrix (Fin M) (Fin n) R)
    (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    eval (fun p ↦ (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
          p.fst p.snd)
        (bideterminant R μ hμ (leadingWedge q T₀).filling) =
      (∏ j ∈ range (μ.rowLen 0),
        if h : μ.colLen j ≤ q then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else A.det) *
      eval (fun p ↦ (D - C * ⅟A * B) p.fst p.snd)
        (bideterminant R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) T₀.filling) := by
  have hle : (μ.dropRows q).rowLen 0 ≤ μ.rowLen 0 := by
    rw [YoungDiagram.rowLen_dropRows]; exact μ.rowLen_anti 0 q (Nat.zero_le q)
  rw [bideterminant_eq_prod_range R μ hμ _ le_rfl,
    bideterminant_eq_prod_range R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ) _ hle,
    map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦
    eval_columnMinor_fromBlocks_leadingWedge hμ A B C D T₀ j

/-- **Polynomial lifting along `leadingWedge q`.** Over every commutative ring `R`, any `R`-linear
identity among column-strict bideterminants of `μ.dropRows q` lifts to the corresponding identity
among the lifted bideterminants `leadingWedge q T₀` of `μ`. -/
theorem sum_smul_bideterminant_leadingWedge_eq (hμ : μ.colLen 0 ≤ q + n)
    {a b : ColumnStrictFilling M (μ.dropRows q) → R}
    (hab : ∑ T₀, a T₀ • bideterminant R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ)
          T₀.filling =
        ∑ T₀, b T₀ • bideterminant R (μ.dropRows q) (YoungDiagram.colLen_dropRows_le hμ)
          T₀.filling) :
    ∑ T₀, a T₀ • bideterminant R μ hμ (leadingWedge q T₀).filling =
      ∑ T₀, b T₀ • bideterminant R μ hμ (leadingWedge q T₀).filling := by
  classical
  let Δ : MvPolynomial (Fin (q + M) × Fin (q + n)) R :=
    mvPolynomialMinor R (Fin.castAdd M) (Fin.castAdd n)
  have hΔ_nzd : Δ ∈ nonZeroDivisors (MvPolynomial (Fin (q + M) × Fin (q + n)) R) :=
    mvPolynomialMinor_mem_nonZeroDivisors (Fin.castAdd_injective q M) (Fin.castAdd_injective q n)
  let φ : MvPolynomial (Fin (q + M) × Fin (q + n)) R →+* Localization.Away Δ :=
    algebraMap _ (Localization.Away Δ)
  let X_L : Matrix (Fin (q + M)) (Fin (q + n)) (Localization.Away Δ) :=
    Matrix.of fun i j ↦ φ (X (i, j))
  let A := X_L.submatrix (Fin.castAdd M) (Fin.castAdd n)
  let B := X_L.submatrix (Fin.castAdd M) (Fin.natAdd q)
  let C := X_L.submatrix (Fin.natAdd q) (Fin.castAdd n)
  let D := X_L.submatrix (Fin.natAdd q) (Fin.natAdd q)
  have hAdet : A.det = φ Δ :=
    ((RingHom.map_det φ _).symm).trans (congrArg φ (mvPolynomialMinor_eq_det_submatrix _ _).symm)
  let : Invertible A := Matrix.invertibleOfIsUnitDet A
    (hAdet ▸ IsLocalization.Away.algebraMap_isUnit Δ)
  have hX_eq : (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = X_L := by
    ext i j
    rcases finSumFinEquiv.surjective i with ⟨i' | i', rfl⟩ <;>
      rcases finSumFinEquiv.surjective j with ⟨j' | j', rfl⟩ <;> simp [A, B, C, D, X_L]
  have hφ_eval : φ = (eval (fun p ↦ φ (X p))).comp
      (MvPolynomial.map (algebraMap R (Localization.Away Δ))) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext fun r ↦ ?_) (fun p ↦ by simp)
    simp only [RingHom.comp_apply, MvPolynomial.map_C, eval_C, φ]
    exact (IsScalarTower.algebraMap_apply R _ (Localization.Away Δ) r).symm
  have hsum (f : ColumnStrictFilling M (μ.dropRows q) → R) :
      φ (∑ T₀, f T₀ • bideterminant R μ hμ (leadingWedge q T₀).filling) =
        (∏ j ∈ range (μ.rowLen 0),
          if h : μ.colLen j ≤ q then (A.submatrix (Fin.castLE h) (Fin.castLE h)).det else A.det) *
        eval (fun p ↦ (D - C * ⅟A * B) p.fst p.snd)
          (MvPolynomial.map (algebraMap R (Localization.Away Δ))
            (∑ T₀, f T₀ • bideterminant R (μ.dropRows q)
              (YoungDiagram.colLen_dropRows_le hμ) T₀.filling)) := by
    rw [hφ_eval]
    simp only [RingHom.comp_apply, map_sum, smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      map_bideterminant, eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₀ _ ↦ ?_
    have hfun : (fun p : Fin (q + M) × Fin (q + n) ↦ φ (X p)) =
        (fun p ↦ (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
          p.fst p.snd) := funext fun p ↦ by rw [hX_eq]; rfl
    rw [hfun, eval_bideterminant_fromBlocks_leadingWedge hμ A B C D T₀, mul_left_comm]
  exact IsLocalization.injective (Localization.Away Δ) (Submonoid.powers_le.mpr hΔ_nzd)
    ((hsum a).trans (by rw [hab, ← hsum b]))

/-- **Leading-row Gram polynomial lift (`§3.3(c)`, single place).** Given a cleared Gram inverse
`gramMatrix R M (μ.dropRows q) * F = c • 1` over any commutative ring `R`, for every column-strict
filling `T₀` of `μ.dropRows q` in `M` letters there exists `η : BoundedSSYT (q + M) μ → R` such that
`gramPoly R (q + M) μ hμ η = c • bideterminant R μ hμ (leadingWedge q T₀).filling`. -/
theorem exists_gramPoly_eq_smul_bideterminant_leadingWedge
    [DecidableEq (BoundedSSYT M (μ.dropRows q))]
    {c : R} {F : Matrix (BoundedSSYT M (μ.dropRows q)) (BoundedSSYT M (μ.dropRows q)) R}
    (hGF : gramMatrix R M (μ.dropRows q) * F = c • 1)
    (hμ : μ.colLen 0 ≤ q + n) (T₀ : ColumnStrictFilling M (μ.dropRows q)) :
    ∃ η : BoundedSSYT (q + M) μ → R,
      gramPoly R (q + M) μ hμ η = c • bideterminant R μ hμ (leadingWedge q T₀).filling := by
  classical
  have hμq := YoungDiagram.colLen_dropRows_le hμ
  have hmem : bideterminant R (μ.dropRows q) hμq T₀.filling ∈
      dualWeylModule R M (fun s : Fin n ↦ (μ.dropRows q).rowLen s) := by
    rw [← span_bideterminant_ssytFilling_eq R M hμq, bideterminant_filling_eq_sum]
    exact Submodule.sum_mem _ fun U _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, rfl⟩)
  obtain ⟨ζ, hζ⟩ := exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul hGF hμq hmem
  obtain ⟨η, hη⟩ := exists_tensorEmbedding_mulVec_eq_leadingWedgeMatrix (R := R) (q := q) (M := M)
    (μ := μ) ζ
  refine ⟨η, ?_⟩
  have hζ_sum : ∑ S : ColumnStrictFilling M (μ.dropRows q),
      (tensorEmbedding R M (μ.dropRows q) *ᵥ ζ) S • bideterminant R (μ.dropRows q) hμq S.filling =
      ∑ S : ColumnStrictFilling M (μ.dropRows q),
        (Pi.single T₀ c : ColumnStrictFilling M (μ.dropRows q) → R) S •
          bideterminant R (μ.dropRows q) hμq S.filling := by
    rw [← gramPoly_eq_sum_tensorEmbedding_mulVec, gramPoly_apply, hζ, Finset.sum_eq_single T₀]
    · simp
    · intro S _ hS; simp [Pi.single_eq_of_ne hS]
    · simp
  rw [gramPoly_eq_sum_tensorEmbedding_mulVec, hη]
  calc ∑ S : ColumnStrictFilling (q + M) μ,
        (leadingWedgeMatrix R q M μ *ᵥ (tensorEmbedding R M (μ.dropRows q) *ᵥ ζ)) S •
          bideterminant R μ hμ S.filling
      = ∑ S : ColumnStrictFilling M (μ.dropRows q),
          (tensorEmbedding R M (μ.dropRows q) *ᵥ ζ) S •
            bideterminant R μ hμ (leadingWedge q S).filling := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (leadingWedge q)))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ leadingWedge_injective h)]
          exact Finset.sum_congr rfl fun S _ ↦ by rw [leadingWedgeMatrix_mulVec_leadingWedge]
        · intro S _ hS
          have hnot : S ∉ Set.range (leadingWedge (M := M) (μ := μ) q) := by
            rintro ⟨U, rfl⟩; exact hS (Finset.mem_image_of_mem _ (Finset.mem_univ U))
          rw [leadingWedgeMatrix_mulVec_of_notMem_range _ hnot, zero_smul]
    _ = ∑ S : ColumnStrictFilling M (μ.dropRows q),
          (Pi.single T₀ c : ColumnStrictFilling M (μ.dropRows q) → R) S •
            bideterminant R μ hμ (leadingWedge q S).filling :=
        sum_smul_bideterminant_leadingWedge_eq hμ hζ_sum
    _ = c • bideterminant R μ hμ (leadingWedge q T₀).filling := by
        rw [Finset.sum_eq_single T₀]
        · simp
        · intro S _ hS; simp [Pi.single_eq_of_ne hS]
        · simp

end SinglePlace

section MultiPlace

/-- **Multi-place leading-row Gram polynomial lift (`§3.3(c)`).** Given per-place cleared Gram
inverses `gramMatrix R (M τ) ((μ τ).dropRows (q τ)) * F τ = c τ • 1` for a finite family of places
`Φ`, every lifted filling tuple `leadingWedgePi q T₀` has `η` whose multi-place Gram polynomial
equals `(∏ τ, c τ)` times the product of the lifted bideterminants. -/
theorem exists_kroneckerPi_gramMatrix_mulVec_smul_prod_bideterminant_leadingWedge
    {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {q M n : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (M τ) ((μ τ).dropRows (q τ)))]
    {c : Φ → R}
    {F : ∀ τ, Matrix (BoundedSSYT (M τ) ((μ τ).dropRows (q τ)))
      (BoundedSSYT (M τ) ((μ τ).dropRows (q τ))) R}
    (hGF : ∀ τ, gramMatrix R (M τ) ((μ τ).dropRows (q τ)) * F τ = c τ • 1)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ q τ + n τ)
    (T₀ : ∀ τ, ColumnStrictFilling (M τ) ((μ τ).dropRows (q τ))) :
    ∃ η : (∀ τ, BoundedSSYT (q τ + M τ) (μ τ)) → R,
      ∑ U : ∀ τ, BoundedSSYT (q τ + M τ) (μ τ),
          (kroneckerPi (fun τ ↦ gramMatrix R (q τ + M τ) (μ τ)) *ᵥ η) U •
            ∏ τ, MvPolynomial.rename (Sigma.mk τ)
              (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ))) =
        (∏ τ, c τ) • ∏ τ, MvPolynomial.rename (Sigma.mk τ)
          (bideterminant R (μ τ) (hμ τ) (leadingWedge (q τ) (T₀ τ)).filling) := by
  choose η hη using fun τ ↦
    exists_gramPoly_eq_smul_bideterminant_leadingWedge (hGF τ) (hμ τ) (T₀ τ)
  refine ⟨fun U ↦ ∏ τ, η τ (U τ), ?_⟩
  rw [Matrix.kroneckerPi_mulVec_prod]
  have hprod : ∏ τ : Φ, MvPolynomial.rename (Sigma.mk τ)
      (gramPoly R (q τ + M τ) (μ τ) (hμ τ) (η τ)) =
      (∏ τ, c τ) • ∏ τ, MvPolynomial.rename (Sigma.mk τ)
        (bideterminant R (μ τ) (hμ τ) (leadingWedge (q τ) (T₀ τ)).filling) := by
    simp only [hη, map_mul, smul_eq_C_mul, rename_C, Finset.prod_mul_distrib, map_prod]
  rw [← hprod]
  simp_rw [gramPoly_apply, map_sum, map_smul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp only [smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]

end MultiPlace

end TauCeti.DualWeylModule
