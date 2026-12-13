/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.MatrixBaseChange
public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Periodic.Basic
import TauCeti.Algebra.Homology.ModuleCat.Finrank
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# The torsion of the coordinate base change of a based complex

Let `C` be a `ℤ`-graded chain complex of modules over a commutative ring `A`, with an ordered
basis `c i : Basis (Fin (n i)) A (C.X i)` in each degree, and let `φ : A →+* K` be a ring
homomorphism into a field. The torsion of the coordinate base change
`HomologicalComplex.matrixBaseChange c φ` is natural in `φ`: a homomorphism of fields
`ψ : K →+* L` sends the torsion of the base change along `φ` to the torsion of the base change
along `ψ ∘ φ` (`HomologicalComplex.map_reidemeisterTorsion_matrixBaseChange`). This follows from
the scalar extension theorem `HomologicalComplex.map_reidemeisterTorsion`, because the matrices of
the differentials of the coordinate base change are the images of those of `C` by construction.
The same holds for the torsion of a based two-periodic complex
(`HomologicalComplex.map_parityTorsion_matrixBaseChange`), by
`HomologicalComplex.map_parityTorsion`.

Changing the bases `c i` of `C` to `c' i` changes the torsion of the coordinate base change by the
images under `φ` of the determinants `[c'ᵢ / cᵢ]` of the new bases with respect to the old ones,
with the exponents of the basis-change formulas over a field
(`HomologicalComplex.reidemeisterTorsion_matrixBaseChange_eq_mul_finprod_det`,
`HomologicalComplex.parityTorsion_matrixBaseChange_eq_mul_det`). The coordinate base changes of
`(C, c)` and `(C, c')` are different complexes, but the first, in the basis given by the columns
of the image under `φ` of the matrix of `c' i` in `c i`, has the differential matrices of the
second. In particular their differentials have images of the same dimensions
(`HomologicalComplex.finrank_range_matrixBaseChange_d_eq`).

For a periodic complex `C`, shifting and taking the coordinate base change commute, in the sense
that the coordinate base change of `C⟦k⟧` in the bases `c (i + k)` and the shift of the coordinate
base change of `C` have the same differential matrices
(`HomologicalComplex.toMatrix_matrixBaseChange_shift_d`).

## Main results

* `HomologicalComplex.map_reidemeisterTorsion_matrixBaseChange`: naturality of the torsion of the
  coordinate base change in the field.
* `HomologicalComplex.map_parityTorsion_matrixBaseChange`: naturality of the torsion of the
  coordinate base change of a two-periodic complex in the field.
* `HomologicalComplex.reidemeisterTorsion_matrixBaseChange_eq_mul_finprod_det`,
  `HomologicalComplex.parityTorsion_matrixBaseChange_eq_mul_det`: the change of the torsion of the
  coordinate base change under a change of the bases of `C`.
* `HomologicalComplex.finrank_range_matrixBaseChange_d_eq`: the ranks of the differentials of the
  coordinate base change do not depend on the bases of `C`.
* `HomologicalComplex.toMatrix_matrixBaseChange_shift_d`: the coordinate base change of a shifted
  periodic complex has the matrices of differentials of the shift of the coordinate base change.
-/

public section

open Module

namespace HomologicalComplex

variable {A : Type*} [CommRing A] {K L : Type*} [Field K] [Field L] (φ : A →+* K) (ψ : K →+* L)

/-- The torsion of the coordinate base change is natural in the field: a homomorphism of fields
`ψ : K →+* L` sends the torsion of the base change along `φ` to the torsion of the base change
along `ψ ∘ φ`. -/
theorem map_reidemeisterTorsion_matrixBaseChange {C : ChainComplex (ModuleCat A) ℤ} {n : ℤ → ℕ}
    {c : ∀ i, Basis (Fin (n i)) A (C.X i)} :
    ψ ((C.matrixBaseChange c φ).reidemeisterTorsion (C.matrixBaseChangeBasis c φ)) =
      (C.matrixBaseChange c (ψ.comp φ)).reidemeisterTorsion
        (C.matrixBaseChangeBasis c (ψ.comp φ)) :=
  map_reidemeisterTorsion ψ fun i ↦ by
    rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d, Matrix.map_map, RingHom.coe_comp]

/-- The torsion of the coordinate base change of a two-periodic complex is natural in the field: a
homomorphism of fields `ψ : K →+* L` sends the torsion of the base change along `φ` to the torsion
of the base change along `ψ ∘ φ`. -/
theorem map_parityTorsion_matrixBaseChange
    {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
    {c : ∀ i, Basis (Fin (n i)) A (C.X i)} :
    ψ ((C.matrixBaseChange c φ).parityTorsion (C.matrixBaseChangeBasis c φ)) =
      (C.matrixBaseChange c (ψ.comp φ)).parityTorsion (C.matrixBaseChangeBasis c (ψ.comp φ)) :=
  map_parityTorsion ψ fun i j ↦ by
    rw [toMatrix_matrixBaseChange_d, toMatrix_matrixBaseChange_d, Matrix.map_map, RingHom.coe_comp]

/-! ### Changing the bases of the complex -/

section BasisChange

open CategoryTheory

variable {ι : Type*} {s : ComplexShape ι} {C : HomologicalComplex (ModuleCat A) s} {n : ι → ℕ}
  (c c' : ∀ i, Basis (Fin (n i)) A (C.X i))

/-- The basis of the coordinate base change of `(C, c)` along `φ` corresponding to the basis
`c' i` of `C.X i`: the image of the standard basis of the coordinate base change of `(C, c')` under
the coordinate base change of the identity of `C`. Its vectors are the columns of the image under
`φ` of the matrix of `c' i` in `c i`. -/
private noncomputable def basisChangeBasis (i : ι) :
    Basis (Fin (n i)) K ((C.matrixBaseChange c φ).X i) :=
  (C.matrixBaseChangeBasis c' φ i).map
    (Hom.isoApp (matrixBaseChangeMapIso c φ c' (Iso.refl C)) i).toLinearEquiv

/-- In the bases `basisChangeBasis`, the matrices of the differentials of the coordinate base
change of `(C, c)` are those of the coordinate base change of `(C, c')`. -/
private theorem toMatrix_basisChangeBasis_d (i j : ι) :
    LinearMap.toMatrix (basisChangeBasis φ c c' i) (basisChangeBasis φ c c' j)
        ((C.matrixBaseChange c φ).d i j).hom =
      (LinearMap.toMatrix (c' i) (c' j) (C.d i j).hom).map φ := by
  -- The coordinate base change of the identity is a chain isomorphism, so it conjugates the
  -- differentials of the base change of `(C, c)` to those of the base change of `(C, c')`.
  set E := matrixBaseChangeMapIso c φ c' (Iso.refl C)
  rw [basisChangeBasis, basisChangeBasis, LinearMap.toMatrix_map_left,
    LinearMap.toMatrix_map_right, ← toMatrix_matrixBaseChange_d]
  refine congrArg _ (LinearMap.ext fun x ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_eq]
  exact congr($(E.hom.comm i j).hom x)

/-- The determinant of `basisChangeBasis` with respect to the standard basis is the image under
`φ` of the determinant of `c' i` with respect to `c i`. -/
private theorem det_basisChangeBasis (i : ι) :
    (C.matrixBaseChangeBasis c φ i).det (basisChangeBasis φ c c' i) =
      φ ((c i).det (c' i)) := by
  have hE : ((Hom.isoApp (matrixBaseChangeMapIso c φ c' (Iso.refl C)) i).toLinearEquiv :
      _ →ₗ[K] _) = ((matrixBaseChangeMap c φ c' (𝟙 C)).f i).hom := by
    simp
  rw [basisChangeBasis, Basis.det_map_eq_det_toMatrix, hE, det_toMatrix_matrixBaseChangeMap_id]

/-- The differentials of the coordinate base changes of `(C, c)` and of `(C, c')` along `φ` have
images of the same dimension: in suitable bases they have the same matrices. -/
theorem finrank_range_matrixBaseChange_d_eq (i j : ι) :
    Module.finrank K (LinearMap.range ((C.matrixBaseChange c' φ).d i j).hom) =
      Module.finrank K (LinearMap.range ((C.matrixBaseChange c φ).d i j).hom) :=
  (finrank_range_d_eq_of_toMatrix_eq (RingHom.id K) (c := C.matrixBaseChangeBasis c' φ)
    (e := basisChangeBasis φ c c') (by
      rw [toMatrix_basisChangeBasis_d, toMatrix_matrixBaseChange_d, RingHom.coe_id,
        Matrix.map_id])).symm

/-- The basis-change formula for the torsion of a coordinate base change: replacing the bases
`c i` of a based two-periodic complex `C` over a commutative ring `A` by `c' i` multiplies the
torsion of its coordinate base change along `φ : A →+* K` by
`φ [c'₀ / c₀] · φ [c₁ / c'₁]`, where `[c'ᵢ / cᵢ]` is the determinant of `c' i` with respect to
`c i`. -/
theorem parityTorsion_matrixBaseChange_eq_mul_det
    {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod 2))} {n : ZMod 2 → ℕ}
    (c c' : ∀ i, Basis (Fin (n i)) A (C.X i)) :
    (C.matrixBaseChange c' φ).parityTorsion (C.matrixBaseChangeBasis c' φ) =
      (C.matrixBaseChange c φ).parityTorsion (C.matrixBaseChangeBasis c φ) *
        (φ ((c 0).det (c' 0)) * φ ((c' 1).det (c 1))) := by
  rw [← map_parityTorsion (RingHom.id K) (c := basisChangeBasis φ c c') fun i j ↦ by
      rw [toMatrix_matrixBaseChange_d, toMatrix_basisChangeBasis_d, RingHom.coe_id, Matrix.map_id],
    RingHom.id_apply, parityTorsion_eq_mul_det (C.matrixBaseChangeBasis c φ),
    det_basisChangeBasis, det_basisChangeBasis]
  rw [← (c 1).det_inv (c' 1), map_units_inv, IsUnit.unit_spec]

/-- The basis-change formula for the torsion of a coordinate base change: replacing the bases
`c i` of a based complex `C` over a commutative ring `A` by `c' i` multiplies the torsion of its
coordinate base change along `φ : A →+* K` by `∏ᵢ φ [c'ᵢ / cᵢ] ^ ((-1) ^ i)`, where `[c'ᵢ / cᵢ]`
is the determinant of `c' i` with respect to `c i`. -/
theorem reidemeisterTorsion_matrixBaseChange_eq_mul_finprod_det
    {C : ChainComplex (ModuleCat A) ℤ} {n : ℤ → ℕ} (c c' : ∀ i, Basis (Fin (n i)) A (C.X i)) :
    (C.matrixBaseChange c' φ).reidemeisterTorsion (C.matrixBaseChangeBasis c' φ) =
      (C.matrixBaseChange c φ).reidemeisterTorsion (C.matrixBaseChangeBasis c φ) *
        ∏ᶠ i : ℤ, φ ((c i).det (c' i)) ^ (i.negOnePow : ℤ) := by
  rw [← map_reidemeisterTorsion (RingHom.id K) (c := basisChangeBasis φ c c') fun i ↦ by
      rw [toMatrix_matrixBaseChange_d, toMatrix_basisChangeBasis_d, RingHom.coe_id, Matrix.map_id],
    RingHom.id_apply, reidemeisterTorsion_eq_mul_finprod_det _ (C.matrixBaseChangeBasis c φ)]
  simp_rw [det_basisChangeBasis]

end BasisChange

section Shift

open CategoryTheory

/-- The coordinate base change of the shift `C⟦k⟧` of a periodic complex, in the bases `c (i + k)`
of its terms, and the shift of the coordinate base change of `C` have the same matrices of
differentials: those of `C` multiplied by `(-1) ^ k`, with `φ` applied to every entry. -/
theorem toMatrix_matrixBaseChange_shift_d {B : Type*} [CommRing B] (φ : A →+* B) {p : ℕ}
    {C : HomologicalComplex (ModuleCat A) (ComplexShape.up (ZMod p))} {n : ZMod p → ℕ}
    (c : ∀ i, Basis (Fin (n i)) A (C.X i)) (k : ℤ) (i j : ZMod p) :
    LinearMap.toMatrix ((C⟦k⟧).matrixBaseChangeBasis (fun i ↦ c (i + k)) φ i)
        ((C⟦k⟧).matrixBaseChangeBasis (fun i ↦ c (i + k)) φ j)
        (((C⟦k⟧).matrixBaseChange (fun i ↦ c (i + k)) φ).d i j).hom =
      LinearMap.toMatrix (C.matrixBaseChangeBasis c φ (i + k)) (C.matrixBaseChangeBasis c φ (j + k))
        (((C.matrixBaseChange c φ)⟦k⟧).d i j).hom := by
  rw [toMatrix_matrixBaseChange_d, toMatrix_shift_d, toMatrix_shift_d,
    toMatrix_matrixBaseChange_d, Matrix.map_smul _ _ fun a ↦ map_zsmul φ _ a]

end Shift

end HomologicalComplex
