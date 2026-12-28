/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic

/-!
# Gram determinants of integral lattices

This file attaches an integral Gram matrix to every basis of an integral lattice. Its determinant
is independent of the carrier basis: an integral change-of-basis matrix has determinant `1` or
`-1`, and the Gram matrix changes by multiplication by that matrix and its transpose. The resulting
basis-free signed determinant and its absolute value are the determinant and discriminant of the
lattice. An integral-lattice isometry carries every carrier basis to one with the same Gram matrix,
so it preserves both basis-free invariants.

The rational scalar extension of a Gram matrix is the matrix of the ambient rational bilinear form
in the extended basis. Consequently the signed determinant is nonzero exactly when that form is
nondegenerate. This is the determinant criterion needed before constructing the finite
discriminant group.

## Main definitions

* `TauCeti.IntegralLattice.gramMatrix`: the integral matrix of the restricted form in a carrier
  basis.
* `TauCeti.IntegralLattice.gramDet`: its signed determinant, the Gram determinant
  `LinearMap.BilinForm.gramDet` of the basis for the integral form.
* `TauCeti.IntegralLattice.determinant`: the basis-independent signed determinant.
* `TauCeti.IntegralLattice.discriminant`: the nonnegative absolute determinant.
* `TauCeti.IntegralLattice.determinantUnit`: the signed determinant of a nondegenerate lattice as a
  nonzero rational number.

## Main results

* `TauCeti.IntegralLattice.intCast_gramDet_eq_form_gramDet`: the Gram determinant of a carrier basis
  is, in `ℚ`, its Gram determinant `LinearMap.BilinForm.gramDet` for the ambient form.
* `TauCeti.IntegralLattice.gramDet_eq_gramDet`: Gram determinants agree in any two bases.
* `TauCeti.IntegralLattice.gramDet_ne_zero_iff`: a Gram determinant is nonzero exactly when the
  ambient form is nondegenerate.
* `TauCeti.IntegralLattice.nondegenerate_integralForm_iff`: the integral form on the carrier is
  nondegenerate exactly when the ambient form is.
* `TauCeti.IntegralLattice.gramMatrix_ofGramMatrix`: the Gram matrix of `ofGramMatrix` in its
  canonical basis is `G`.
* `TauCeti.IntegralLattice.determinant_ofGramMatrix`: the signed determinant of `ofGramMatrix` is
  the determinant of `G`.
* `TauCeti.IntegralLattice.isNondegenerate_ofGramMatrix`: a nonsingular Gram matrix produces a
  nondegenerate integral lattice.
* `TauCeti.IntegralLattice.discriminant_ofGramMatrix`: the discriminant of `ofGramMatrix` is the
  absolute determinant of `G`.
* `TauCeti.IntegralLattice.Isometry.determinant_eq` and `Isometry.discriminant_eq`: isometry
  invariance of the basis-free invariants.
* `TauCeti.IntegralLattice.Isometry.ofGramMatrixEq`: lattices with bases of equal Gram matrices
  are isometric.
* `TauCeti.IntegralLattice.nonempty_isometry_of_finrank_le_one`: lattices of equal rank at most
  one and equal determinant are isometric.

## References

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module Matrix

namespace TauCeti.IntegralLattice

universe u v w

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type w} [AddCommGroup W] [Module ℚ W]

section GramMatrix

variable (L : IntegralLattice V)

/-- The integral Gram matrix of a carrier basis. -/
noncomputable def gramMatrix {ι : Type v} (e : Basis ι ℤ L) : Matrix ι ι ℤ :=
  LinearMap.BilinForm.toMatrixAux e L.integralForm

/-- A Gram-matrix entry is the value of the integral form on the corresponding basis vectors. -/
@[simp]
theorem gramMatrix_apply {ι : Type v} (e : Basis ι ℤ L) (i j : ι) :
    L.gramMatrix e i j = L.integralForm (e i) (e j) :=
  LinearMap.BilinForm.toMatrixAux_apply L.integralForm e i j

/-- The Gram matrix is Mathlib's matrix of the restricted integral bilinear form. -/
theorem gramMatrix_eq_toMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramMatrix e = LinearMap.BilinForm.toMatrix e L.integralForm :=
  LinearMap.BilinForm.toMatrixAux_eq e L.integralForm

/-- A linear map preserving integral pairings transforms Gram matrices by its matrix and
transpose. The map need not be injective, and the ambient spaces may differ. -/
theorem gramMatrix_eq_transpose_mul_gramMatrix_mul {M : IntegralLattice W}
    (f : L →ₗ[ℤ] M)
    (hf : ∀ x y, L.integralForm x y = M.integralForm (f x) (f y))
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (bL : Basis ι ℤ L) (bM : Basis κ ℤ M) :
    L.gramMatrix bL = (LinearMap.toMatrix bL bM f)ᵀ *
      M.gramMatrix bM * LinearMap.toMatrix bL bM f := by
  classical
  have h : L.integralForm = M.integralForm.comp f f := by
    ext x y
    exact hf x y
  rw [L.gramMatrix_eq_toMatrix, M.gramMatrix_eq_toMatrix, h,
    LinearMap.BilinForm.toMatrix_comp bM bL]

/-- The Gram matrix of a sublattice is obtained by multiplying the larger Gram matrix by
the inclusion matrix and its transpose. -/
theorem gramMatrix_eq_of_form_eq_of_le (M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (bL : Basis ι ℤ L) (bM : Basis κ ℤ M) :
    L.gramMatrix bL = (LinearMap.toMatrix bL bM (Submodule.inclusion hle))ᵀ *
      M.gramMatrix bM * LinearMap.toMatrix bL bM (Submodule.inclusion hle) :=
  L.gramMatrix_eq_transpose_mul_gramMatrix_mul (Submodule.inclusion hle)
    (fun x y ↦ (L.integralForm_inclusion M hform hle x y).symm) bL bM

/-- Casting a Gram-matrix entry to `ℚ` recovers the ambient rational form. -/
theorem intCast_gramMatrix_apply {ι : Type v} (e : Basis ι ℤ L) (i j : ι) :
    (L.gramMatrix e i j : ℚ) = L.form (e i : V) (e j : V) := by
  rw [gramMatrix_apply, integralForm_cast]

/-- The Gram matrix of a symmetric integral lattice is symmetric. -/
theorem isSymm_gramMatrix {ι : Type v} (e : Basis ι ℤ L) :
    (L.gramMatrix e).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, gramMatrix_apply, gramMatrix_apply, L.isSymm_integralForm.eq]

/-- Extending the carrier basis and the entries of its Gram matrix to `ℚ` gives the matrix of the
ambient rational form. -/
theorem map_gramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι] (e : Basis ι ℤ L) :
    (L.gramMatrix e).map (algebraMap ℤ ℚ) =
      LinearMap.BilinForm.toMatrix (e.extendOfIsFullLattice ℚ) L.form := by
  ext i j
  simp only [Matrix.map_apply]
  -- `Matrix.map` displays the integer cast as `algebraMap`; the entry lemma uses cast notation.
  change (L.gramMatrix e i j : ℚ) =
    LinearMap.BilinForm.toMatrix (e.extendOfIsFullLattice ℚ) L.form i j
  rw [intCast_gramMatrix_apply,
    LinearMap.BilinForm.toMatrix_apply, Basis.extendOfIsFullLattice_apply,
    Basis.extendOfIsFullLattice_apply]

/-- The signed Gram determinant of a carrier basis: its Gram determinant for the integral form, the
determinant of its Gram matrix (`gramDet_def`). -/
noncomputable def gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) : ℤ :=
  L.integralForm.gramDet e

/-- The signed Gram determinant is the Gram determinant for the integral form. -/
theorem gramDet_eq_integralForm_gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramDet e = L.integralForm.gramDet e :=
  (rfl)

/-- The signed Gram determinant is the determinant of the Gram matrix. -/
theorem gramDet_def {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramDet e = Matrix.det (L.gramMatrix e) := by
  rw [gramDet_eq_integralForm_gramDet, LinearMap.BilinForm.gramDet_eq_det_toMatrix,
    gramMatrix_eq_toMatrix]

/-- Casting the signed Gram determinant to `ℚ` gives the determinant of the ambient rational form
in the extended basis. -/
theorem intCast_gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    (L.gramDet e : ℚ) =
      Matrix.det (LinearMap.BilinForm.toMatrix (e.extendOfIsFullLattice ℚ) L.form) := by
  rw [gramDet_def, Int.cast_det]
  exact congrArg Matrix.det (map_gramMatrix L e)

/-- Casting the signed Gram determinant to `ℚ` gives the Gram determinant for the ambient rational
form of the vectors of the carrier basis. -/
theorem intCast_gramDet_eq_form_gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    (L.gramDet e : ℚ) = L.form.gramDet fun i ↦ (e i : V) := by
  rw [gramDet_def, Int.cast_det, LinearMap.BilinForm.gramDet_def]
  congr 1
  ext i j
  simpa only [Matrix.map_apply, Matrix.of_apply] using L.intCast_gramMatrix_apply e i j

/-- Reindexing a carrier basis simultaneously reindexes the rows and columns of its Gram matrix. -/
theorem gramMatrix_reindex {ι : Type v} {κ : Type w}
    (e : Basis ι ℤ L) (σ : ι ≃ κ) :
    L.gramMatrix (e.reindex σ) = (L.gramMatrix e).submatrix σ.symm σ.symm := by
  ext i j
  simp only [gramMatrix_apply, Basis.reindex_apply, Matrix.submatrix_apply]

/-- Reindexing a carrier basis does not change its signed Gram determinant. -/
theorem gramDet_reindex {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : Basis ι ℤ L) (σ : ι ≃ κ) :
    L.gramDet (e.reindex σ) = L.gramDet e := by
  rw [gramDet_eq_integralForm_gramDet, gramDet_eq_integralForm_gramDet, Basis.coe_reindex,
    LinearMap.BilinForm.gramDet_comp_equiv]

/-- **The signed Gram determinant is independent of the carrier basis.** This permits both the
index type and the basis to change. -/
theorem gramDet_eq_gramDet {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : Basis ι ℤ L) (f : Basis κ ℤ L) :
    L.gramDet e = L.gramDet f := by
  simpa only [gramDet_eq_integralForm_gramDet, LinearMap.id_coe, Function.id_comp] using
    L.integralForm.gramDet_comp_eq_gramDet_comp LinearMap.id e f

/-- A Gram determinant is nonzero exactly when the ambient rational form is nondegenerate. -/
@[simp]
theorem gramDet_ne_zero_iff {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.gramDet e ≠ 0 ↔ L.form.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (e.extendOfIsFullLattice ℚ),
    ← intCast_gramDet]
  exact (Int.cast_ne_zero (α := ℚ) (n := L.gramDet e)).symm

/-- The Gram matrix of `ofGramMatrix b G hG` in its canonical carrier basis is `G`. -/
@[simp]
theorem gramMatrix_ofGramMatrix {ι : Type v} [Fintype ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).gramMatrix (ofGramMatrix.basis b G hG) = G := by
  ext i j
  rw [gramMatrix_apply, integralForm_ofGramMatrix_apply]

/-- The signed Gram determinant of `ofGramMatrix b G hG` in its canonical carrier basis is the
determinant of `G`. -/
@[simp]
theorem gramDet_ofGramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).gramDet (ofGramMatrix.basis b G hG) = G.det := by
  rw [gramDet_def, gramMatrix_ofGramMatrix]

end GramMatrix

section Invariants

/-- The basis-independent signed determinant of an integral lattice. -/
noncomputable def determinant (L : IntegralLattice V) : ℤ :=
  L.gramDet (Module.Free.chooseBasis ℤ L)

/-- The signed determinant agrees with the determinant of the Gram matrix in every carrier basis. -/
theorem determinant_eq_gramDet (L : IntegralLattice V) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℤ L) :
    L.determinant = L.gramDet e := by
  classical
  exact L.gramDet_eq_gramDet _ _

/-- The basis-independent signed determinant of `ofGramMatrix b G hG` is the determinant of `G`. -/
@[simp]
theorem determinant_ofGramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).determinant = G.det := by
  rw [determinant_eq_gramDet _ (ofGramMatrix.basis b G hG), gramDet_ofGramMatrix]

/-- The basis-independent determinant is nonzero exactly when the ambient rational form is
nondegenerate. -/
@[simp]
theorem determinant_ne_zero_iff (L : IntegralLattice V) :
    L.determinant ≠ 0 ↔ L.form.Nondegenerate := by
  classical
  rw [determinant, gramDet_ne_zero_iff]

/-- The signed Gram determinant of a nondegenerate integral lattice, regarded as a nonzero
rational number. -/
noncomputable def determinantUnit (L : IntegralLattice V) [L.IsNondegenerate] : ℚˣ :=
  Units.mk0 (L.determinant : ℚ) <| by
    exact_mod_cast (L.determinant_ne_zero_iff.mpr L.form_nondegenerate)

/-- The value underlying `determinantUnit` is the integral Gram determinant cast to `ℚ`. -/
@[simp]
theorem coe_determinantUnit (L : IntegralLattice V) [L.IsNondegenerate] :
    (L.determinantUnit : ℚ) = L.determinant :=
  (rfl)

/-- The integral form on the carrier is nondegenerate exactly when the ambient rational form is. -/
theorem nondegenerate_integralForm_iff (L : IntegralLattice V) :
    L.integralForm.Nondegenerate ↔ L.form.Nondegenerate := by
  classical
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.Free.chooseBasis ℤ L),
    ← gramMatrix_eq_toMatrix, ← gramDet_def, gramDet_ne_zero_iff]

/-- A nondegenerate lattice embeds into its dual by the integral pairing. -/
theorem integralForm_injective (L : IntegralLattice V) [L.IsNondegenerate] :
    Function.Injective L.integralForm :=
  LinearMap.separatingLeft_iff_injective.mp
    ((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1

open Classical in
/-- An integral lattice constructed from a nonsingular Gram matrix is nondegenerate. -/
theorem isNondegenerate_ofGramMatrix {ι : Type v} [Fintype ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) (hdet : G.det ≠ 0) :
    (ofGramMatrix b G hG).IsNondegenerate :=
  ⟨(determinant_ne_zero_iff _).mp (by
    rw [determinant_ofGramMatrix]
    exact hdet)⟩

/-- The nonnegative discriminant of an integral lattice is the absolute value of its signed
determinant. -/
noncomputable def discriminant (L : IntegralLattice V) : ℕ :=
  L.determinant.natAbs

/-- Unfolding the discriminant to the absolute value of the signed determinant. -/
theorem discriminant_def (L : IntegralLattice V) :
    L.discriminant = L.determinant.natAbs :=
  (rfl)

/-- The discriminant is the absolute value of the Gram determinant in every carrier basis. -/
theorem discriminant_eq_natAbs_gramDet (L : IntegralLattice V) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℤ L) :
    L.discriminant = (L.gramDet e).natAbs := by
  classical
  rw [discriminant_def, L.determinant_eq_gramDet e]

/-- The discriminant of `ofGramMatrix b G hG` is the absolute value of the determinant of `G`. -/
@[simp]
theorem discriminant_ofGramMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ V) (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).discriminant = G.det.natAbs := by
  rw [discriminant_def, determinant_ofGramMatrix]

/-- The discriminant is positive exactly when the ambient rational form is nondegenerate. -/
@[simp]
theorem discriminant_pos_iff (L : IntegralLattice V) :
    0 < L.discriminant ↔ L.form.Nondegenerate := by
  classical
  rw [discriminant_def, Int.natAbs_pos, determinant_ne_zero_iff]

/-- The discriminant is zero exactly when the ambient rational form is degenerate. -/
@[simp]
theorem discriminant_eq_zero_iff (L : IntegralLattice V) :
    L.discriminant = 0 ↔ ¬ L.form.Nondegenerate := by
  rw [← discriminant_pos_iff]
  omega

end Invariants

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}

-- The two transport lemmas below are not registered with `simp`: `carrierBasisEquiv_apply` is
-- itself a `simp` lemma, so their left-hand sides are not in simp-normal form.

/-- Transporting a carrier basis along an isometry preserves its Gram matrix entrywise. -/
theorem gramMatrix_carrierBasisEquiv (e : Isometry L M) {ι : Type v} (b : Basis ι ℤ L) :
    M.gramMatrix (e.carrierBasisEquiv ι b) = L.gramMatrix b := by
  ext i j
  rw [M.gramMatrix_apply, L.gramMatrix_apply, e.carrierBasisEquiv_apply,
    Basis.map_apply, Basis.map_apply, e.carrierEquiv_map_integralForm]

/-- Transporting a carrier basis along an isometry preserves its signed Gram determinant. -/
theorem gramDet_carrierBasisEquiv (e : Isometry L M) {ι : Type v} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) :
    M.gramDet (e.carrierBasisEquiv ι b) = L.gramDet b := by
  rw [M.gramDet_def, L.gramDet_def, e.gramMatrix_carrierBasisEquiv]

/-- The basis-independent signed determinant is invariant under integral-lattice isometry. -/
theorem determinant_eq (e : Isometry L M) : L.determinant = M.determinant := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  calc
    L.determinant = L.gramDet b := L.determinant_eq_gramDet b
    _ = M.gramDet (e.carrierBasisEquiv _ b) := (e.gramDet_carrierBasisEquiv b).symm
    _ = M.determinant := (M.determinant_eq_gramDet (e.carrierBasisEquiv _ b)).symm

/-- The nonnegative discriminant is invariant under integral-lattice isometry. -/
theorem discriminant_eq (e : Isometry L M) : L.discriminant = M.discriminant := by
  rw [L.discriminant_def, M.discriminant_def, e.determinant_eq]

/-- The equivalence matching two bases with equal Gram matrices preserves the integral forms. -/
private theorem integralForm_basisEquiv {ι : Type v} (b : Basis ι ℤ L) (b' : Basis ι ℤ M)
    (h : L.gramMatrix b = M.gramMatrix b') (x y : L) :
    M.integralForm (b.equiv b' (Equiv.refl ι) x) (b.equiv b' (Equiv.refl ι) y) =
      L.integralForm x y := by
  have hforms : M.integralForm.compl₁₂ (b.equiv b' (Equiv.refl ι)).toLinearMap
      (b.equiv b' (Equiv.refl ι)).toLinearMap = L.integralForm :=
    LinearMap.BilinForm.ext_basis b fun i j ↦ by
      simpa [gramMatrix_apply] using (congrFun (congrFun h i) j).symm
  simpa using LinearMap.congr_fun₂ hforms x y

/-- **Lattices with bases of equal Gram matrices are isometric.** The isometry carries the `i`-th
vector of the first basis to the `i`-th vector of the second; this is the converse of
`TauCeti.IntegralLattice.Isometry.gramMatrix_carrierBasisEquiv`. -/
noncomputable def ofGramMatrixEq {ι : Type v} (b : Basis ι ℤ L) (b' : Basis ι ℤ M)
    (h : L.gramMatrix b = M.gramMatrix b') : Isometry L M :=
  ofCarrierEquiv (b.equiv b' (Equiv.refl ι)) (integralForm_basisEquiv b b' h)

/-- The isometry `ofGramMatrixEq b b' h` carries each vector of `b` to the corresponding vector
of `b'`. -/
@[simp]
theorem ofGramMatrixEq_apply_basis {ι : Type v} (b : Basis ι ℤ L) (b' : Basis ι ℤ M)
    (h : L.gramMatrix b = M.gramMatrix b') (i : ι) :
    ofGramMatrixEq b b' h (b i) = b' i := by
  rw [ofGramMatrixEq, ofCarrierEquiv_apply, LinearEquiv.extendOfIsFullLattice_apply,
    Basis.equiv_apply, Equiv.refl_apply]

end Isometry

/-- **Lattices of rank at most one are classified by their determinant.** Two integral lattices of
equal rank at most one and equal determinant are isometric: in rank one the Gram matrix of any
basis is the `1 × 1` matrix of the determinant. -/
theorem nonempty_isometry_of_finrank_le_one {L : IntegralLattice V} {M : IntegralLattice W}
    (hrank : finrank ℤ L = finrank ℤ M) (hle : finrank ℤ L ≤ 1)
    (hdet : L.determinant = M.determinant) : Nonempty (Isometry L M) := by
  classical
  let b := finBasisOfFinrankEq ℤ L rfl
  let b' := finBasisOfFinrankEq ℤ M hrank.symm
  refine ⟨Isometry.ofGramMatrixEq b b' (Matrix.ext fun i j ↦ ?_)⟩
  let _ : Unique (Fin (finrank ℤ L)) := ⟨⟨i⟩, fun k ↦ Fin.ext (by omega)⟩
  obtain rfl : i = j := Subsingleton.elim i j
  have hL := L.determinant_eq_gramDet b
  have hM := M.determinant_eq_gramDet b'
  rw [gramDet_def, Matrix.det_unique] at hL hM
  exact hL.symm.trans (hdet.trans hM)

end TauCeti.IntegralLattice
