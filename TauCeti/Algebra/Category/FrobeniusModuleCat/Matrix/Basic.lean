/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Matrix presentations of linearized Frobenius modules

For a finite free module with linearization `L : σ*M ≅ M`, use a basis of `M` and its
scalar extension as a basis of `σ*M`. The system matrix `A` represents `L⁻¹`, so that
the Frobenius acts on column vectors by `v ↦ A⁻¹ σ(v)`. A rectangular matrix `H`
represents a horizontal map to a system `A′` precisely when `σ(H) A = A′ H`.
The system matrix is determined by the Frobenius of the basis vectors, and changing the basis by
the change-of-basis matrix `G` replaces `A` by `σ(G) A G⁻¹`, with the determinant rule
`det A′ * det G = σ (det G) * det A`.

A module that is only a direct summand of `Rⁿ` has no system matrix, but its Frobenius and the
inverse of its linearization are still given by matrices in the coordinates of `Rⁿ`
(`TauCeti.FrobeniusModuleCat.exists_mulVec_of_comp_eq_id`).

We follow the matrix convention of J. Sauloy, *Galois theory of fuchsian q-difference
equations*, §1.1.2. The coordinate computations use `Module.Basis.baseChange` and
`LinearMap.toMatrix`.
-/

public section

noncomputable section

open CategoryTheory Module Matrix

universe u

namespace TauCeti.FrobeniusModuleCat

variable {R : Type u} [CommRing R] {σ : R →+* R}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (M : FrobeniusModuleCat σ) (b : Basis ι R M.carrier)

/-- The invertible system matrix in a finite basis. Its inverse represents the linearization
from the scalar-extended basis to the original basis. -/
def systemMatrix : GL ι R := by
  letI := σ.toAlgebra
  let c : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
  exact
    { val := LinearMap.toMatrix b c M.linearization.inv.hom
      inv := LinearMap.toMatrix c b M.linearization.hom.hom
      val_inv := by
        rw [← LinearMap.toMatrix_comp c b c, ← ModuleCat.hom_comp]
        simp
      inv_val := by
        rw [← LinearMap.toMatrix_comp b c b, ← ModuleCat.hom_comp]
        simp }

theorem coe_systemMatrix :
    letI := σ.toAlgebra
    let bσ : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
    (M.systemMatrix b : Matrix ι ι R) =
      LinearMap.toMatrix b bσ M.linearization.inv.hom := (rfl)

theorem coe_systemMatrix_inv :
    letI := σ.toAlgebra
    let bσ : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
    ((M.systemMatrix b)⁻¹).val =
      LinearMap.toMatrix bσ b M.linearization.hom.hom := (rfl)

/-- The coordinates of the semilinear Frobenius are obtained by applying the coefficient
endomorphism entrywise and then multiplying by the inverse system matrix. -/
theorem repr_frobenius (x : M.carrier) :
    (b.repr (M.frobenius x) : ι → R) =
      ((M.systemMatrix b)⁻¹).val *ᵥ (σ ∘ b.repr x) := by
  let := σ.toAlgebra
  let bσ : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
  -- The adjunction unit is the canonical vector 1 ⊗ x in the scalar extension along σ.
  let t : (ModuleCat.extendScalars σ).obj M.carrier :=
    (ModuleCat.extendRestrictScalarsAdj σ).unit.app M.carrier x
  have hc : (bσ.repr t : ι → R) = σ ∘ b.repr x := by
    funext i
    exact (b.baseChange_repr_tmul R 1 x i).trans (mul_one _)
  rw [coe_systemMatrix_inv, ← hc, frobenius_apply]
  exact (LinearMap.toMatrix_mulVec_repr bσ b M.linearization.hom.hom t).symm

/-- The Frobenius of the element with coordinates `v` has the coordinates `A⁻¹ σ(v)`, where `A` is
the system matrix in the chosen basis.
(Not `@[simp]`: simp rewrites the left side through `Module.Basis.equivFun_symm_apply` first.) -/
theorem frobenius_equivFun_symm (v : ι → R) :
    M.frobenius (b.equivFun.symm v) =
      b.equivFun.symm (((M.systemMatrix b)⁻¹).val *ᵥ (σ ∘ v)) := by
  have h := M.repr_frobenius b (b.equivFun.symm v)
  rw [← b.equivFun_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at h
  rw [LinearEquiv.eq_symm_apply, h]

/-- A family is fixed by Frobenius exactly when its coordinate matrix `X` satisfies
`A⁻¹ * σ(X) = X`, where `A` is the system matrix in the chosen basis. -/
theorem forall_frobenius_eq_self_iff {J : Type*} (v : J → M.carrier) :
    (∀ j, M.frobenius (v j) = v j) ↔
      ((M.systemMatrix b)⁻¹).val * (b.toMatrix v).map σ = b.toMatrix v := by
  have hcol (j : J) : (b.toMatrix v).col j = (b.repr (v j) : ι → R) :=
    funext fun i ↦ b.toMatrix_apply v i j
  have hmul (j : J) : (((M.systemMatrix b)⁻¹).val * (b.toMatrix v).map σ).col j =
      (b.repr (M.frobenius (v j)) : ι → R) := by
    rw [col_mul_eq_mulVec_col, col_map, hcol, repr_frobenius]
  constructor
  · exact fun h ↦ Matrix.ext_col fun j ↦ by rw [hmul, h, hcol]
  · intro h j
    apply b.repr.injective
    exact Finsupp.ext fun i ↦ congrFun (by rw [← hmul, h, hcol]) i

/-- The inverse system matrix is the matrix of the images of the basis under Frobenius. -/
theorem coe_systemMatrix_inv_eq_toMatrix :
    ((M.systemMatrix b)⁻¹).val = b.toMatrix (M.frobenius ∘ b) := by
  let := σ.toAlgebra
  rw [coe_systemMatrix_inv]
  let bσ : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
  refine (LinearMap.toMatrix_eq_basisToMatrix bσ b M.linearization.hom.hom).trans ?_
  apply congrArg b.toMatrix
  funext i
  rw [Function.comp_apply, Function.comp_apply, frobenius_apply]
  exact congrArg M.linearization.hom.hom (b.baseChange_apply R i)

/-- The Frobenius of a basis vector is the corresponding column of the inverse system matrix. -/
theorem frobenius_basis (i : ι) :
    M.frobenius (b i) = ∑ j, ((M.systemMatrix b)⁻¹).val j i • b j := by
  rw [coe_systemMatrix_inv_eq_toMatrix]
  exact (b.sum_repr (M.frobenius (b i))).symm

/-- The system matrix in a basis is characterized by the Frobenius of the basis vectors: it is
`A` exactly when the Frobenius of each basis vector is the corresponding column of `A⁻¹`. -/
theorem systemMatrix_eq_iff (A : GL ι R) :
    M.systemMatrix b = A ↔ ∀ i, M.frobenius (b i) = ∑ j, (A⁻¹).val j i • b j := by
  refine ⟨fun h ↦ h ▸ M.frobenius_basis b, fun h ↦ ?_⟩
  rw [← _root_.inv_inj]
  ext j i
  have hi := (M.frobenius_basis b i).symm.trans (h i)
  rw [← b.equivFun_symm_apply, ← b.equivFun_symm_apply] at hi
  exact congrFun (b.equivFun.symm.injective hi) j

section OfSystemMatrix

variable (σ) {P : ModuleCat.{u} R} (d : Basis ι R P) (A : GL ι R)

/-- Realize a matrix system on a module with a prescribed basis. The carrier is exposed
so that the same basis can be used to take its system matrix. -/
@[expose] def ofSystemMatrix : FrobeniusModuleCat σ where
  carrier := P
  linearization := by
    letI := σ.toAlgebra
    let dσ : Basis ι R ((ModuleCat.extendScalars σ).obj P) := d.baseChange R
    exact (Matrix.toLinOfInv dσ d A.inv_val A.val_inv).toModuleIso

@[simp] theorem ofSystemMatrix_carrier : (ofSystemMatrix σ d A).carrier = P := (rfl)

/-- The linearization of a matrix system is the linear map of its inverse matrix. -/
@[simp] theorem ofSystemMatrix_linearization_hom_hom :
    letI := σ.toAlgebra
    let dσ : Basis ι R ((ModuleCat.extendScalars σ).obj P) := d.baseChange R
    (ofSystemMatrix σ d A).linearization.hom.hom = ((A⁻¹).val).toLin dσ d := by
  let := σ.toAlgebra
  let dσ : Basis ι R ((ModuleCat.extendScalars σ).obj P) := d.baseChange R
  -- The carrier is P; the module isomorphism wraps the matrix equivalence's forward map.
  apply LinearMap.ext
  exact Matrix.toLinOfInv_apply dσ d A.inv_val A.val_inv

/-- The inverse linearization of a matrix system is the linear map of its system matrix. -/
@[simp] theorem ofSystemMatrix_linearization_inv_hom :
    letI := σ.toAlgebra
    let dσ : Basis ι R ((ModuleCat.extendScalars σ).obj P) := d.baseChange R
    (ofSystemMatrix σ d A).linearization.inv.hom = A.val.toLin d dσ := by
  let := σ.toAlgebra
  let dσ : Basis ι R ((ModuleCat.extendScalars σ).obj P) := d.baseChange R
  -- The carrier is P; the inverse module isomorphism wraps the inverse matrix equivalence.
  apply LinearMap.ext
  exact Matrix.toLinOfInv_symm_apply dσ d A.inv_val A.val_inv

/-- Reading the system constructed from a matrix in its prescribed basis recovers the matrix. -/
@[simp] theorem systemMatrix_ofSystemMatrix : (ofSystemMatrix σ d A).systemMatrix d = A := by
  let := σ.toAlgebra
  let dσ : Basis ι R ((ModuleCat.extendScalars σ).obj P) := d.baseChange R
  apply Units.ext
  rw [coe_systemMatrix (ofSystemMatrix σ d A) d,
    ofSystemMatrix_linearization_inv_hom σ d A]
  exact LinearMap.toMatrix_toLin d dσ A.val

/-- Every invertible matrix, over any finite index type, is the system matrix of a linearized
Frobenius module in some basis. -/
theorem exists_systemMatrix_eq (A : GL ι R) :
    ∃ (M : FrobeniusModuleCat σ) (d : Basis ι R M.carrier), M.systemMatrix d = A := by
  -- The coordinate module is indexed by `Fin`, so that it lies in the universe of `R`.
  obtain ⟨d⟩ : Nonempty (Basis ι R (ModuleCat.of R (Fin (Fintype.card ι) → R))) :=
    ⟨(Pi.basisFun R (Fin (Fintype.card ι))).reindex (Fintype.equivFin ι).symm⟩
  exact ⟨ofSystemMatrix σ d A, d, systemMatrix_ofSystemMatrix σ d A⟩

end OfSystemMatrix

/-- Reconstructing from coordinates recovers the original linearization on the same carrier. -/
@[simp] theorem ofSystemMatrix_systemMatrix : ofSystemMatrix σ b (M.systemMatrix b) = M := by
  let := σ.toAlgebra
  let bσ : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
  suffices (ofSystemMatrix σ b (M.systemMatrix b)).linearization = M.linearization by
    exact congrArg (FrobeniusModuleCat.mk M.carrier) this
  apply Iso.ext
  apply ModuleCat.hom_injective
  rw [ofSystemMatrix_linearization_hom_hom σ b (M.systemMatrix b),
    coe_systemMatrix_inv]
  exact Matrix.toLin_toMatrix bσ b M.linearization.hom.hom

variable {M} {N : FrobeniusModuleCat σ} (c : Basis κ R N.carrier)

/-- A module map is horizontal exactly when its matrix satisfies the rectangular gauge
equation between the source and target system matrices. -/
theorem map_comp_linearization_hom_iff_toMatrix (f : M.carrier ⟶ N.carrier) :
    (ModuleCat.extendScalars σ).map f ≫ N.linearization.hom = M.linearization.hom ≫ f ↔
      (LinearMap.toMatrix b c f.hom).map σ * (M.systemMatrix b : Matrix ι ι R) =
        (N.systemMatrix c : Matrix κ κ R) * LinearMap.toMatrix b c f.hom := by
  let := σ.toAlgebra
  let bσ : Basis ι R ((ModuleCat.extendScalars σ).obj M.carrier) := b.baseChange R
  let cσ : Basis κ R ((ModuleCat.extendScalars σ).obj N.carrier) := c.baseChange R
  have hmap : LinearMap.toMatrix bσ cσ
      ((ModuleCat.extendScalars σ).map f).hom = (LinearMap.toMatrix b c f.hom).map σ :=
    b.toMatrix_baseChange_baseChange c f.hom
  calc
    _ ↔ M.linearization.inv ≫ (ModuleCat.extendScalars σ).map f = f ≫ N.linearization.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    _ ↔ _ := by
      rw [← ModuleCat.hom_injective.eq_iff, ← (LinearMap.toMatrix b cσ).injective.eq_iff]
      simp only [ModuleCat.hom_comp, LinearMap.toMatrix_comp b bσ cσ,
        LinearMap.toMatrix_comp b c cσ, hmap, coe_systemMatrix, bσ, cσ]

/-- Equal system matrices in bases indexed by the same finite type determine an
isomorphism taking each source basis vector to the corresponding target basis vector. -/
def isoOfSystemMatrixEq (d : Basis ι R N.carrier)
    (h : (M.systemMatrix b).val = (N.systemMatrix d).val) : M ≅ N := by
  refine isoMk ((b.equiv d (Equiv.refl _)).toModuleIso)
    ((map_comp_linearization_hom_iff_toMatrix b d _).mpr ?_)
  rw [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, LinearMap.toMatrix_basis_equiv,
    Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.one_mul, Matrix.mul_one]
  exact h

@[simp] theorem isoOfSystemMatrixEq_hom_hom_f (d : Basis ι R N.carrier)
    (h : (M.systemMatrix b).val = (N.systemMatrix d).val) :
    (isoOfSystemMatrixEq b d h).hom.hom.f = (b.equiv d (Equiv.refl _)).toModuleIso.hom :=
  isoMk_hom_hom_f _ _

@[simp] theorem isoOfSystemMatrixEq_inv_hom_f (d : Basis ι R N.carrier)
    (h : (M.systemMatrix b).val = (N.systemMatrix d).val) :
    (isoOfSystemMatrixEq b d h).inv.hom.f = (b.equiv d (Equiv.refl _)).toModuleIso.inv :=
  isoMk_inv_hom_f _ _

/-- A horizontal map that sends basis vectors to distinct basis vectors identifies the source
system matrix with the corresponding submatrix of the target system matrix. -/
theorem systemMatrix_apply_eq_of_map_basis (φ : M ⟶ N) (e : ι ↪ κ)
    (he : ∀ i, φ.hom.f (b i) = c (e i)) (i j : ι) :
    (M.systemMatrix b).val i j = (N.systemMatrix c).val (e i) (e j) := by
  let J := (1 : Matrix κ κ R).submatrix id e
  let Jt := (1 : Matrix κ κ R).submatrix e id
  have hmat : LinearMap.toMatrix b c φ.hom.f.hom = J := by
    ext k l
    simp [J, LinearMap.toMatrix_apply, he, c.repr_self, Finsupp.single_apply, Matrix.one_apply]
  have hmap : J.map σ = J := Matrix.map_submatrix_one σ id e
  have hcomm := (map_comp_linearization_hom_iff_toMatrix b c φ.hom.f).mp
    (map_hom_f_comp_linearization_hom φ)
  rw [hmat, hmap] at hcomm
  have hsub : (M.systemMatrix b).val = (N.systemMatrix c).val.submatrix e e := calc
    _ = Jt * (J * (M.systemMatrix b).val) := by
      rw [← Matrix.mul_assoc, show Jt * J = 1 from Matrix.submatrix_one_mul_submatrix_one e,
        Matrix.one_mul]
    _ = Jt * ((N.systemMatrix c).val * J) := congrArg (Jt * ·) hcomm
    _ = _ := (Matrix.mul_assoc _ _ _).symm.trans
      (Matrix.submatrix_one_mul_mul_submatrix_one e _)
  exact congrFun (congrFun hsub i) j

/-- A coordinate projection between finite bases is horizontal exactly when the selected rows of
the source system matrix equal the target system matrix followed by coordinate selection. -/
theorem map_comp_linearization_hom_iff_systemMatrix_submatrix
    (f : M.carrier ⟶ N.carrier) (e : κ → ι)
    (he : ∀ i j, c.repr (f (b j)) i = (1 : Matrix ι ι R).submatrix e id i j) :
    (ModuleCat.extendScalars σ).map f ≫ N.linearization.hom = M.linearization.hom ≫ f ↔
      (M.systemMatrix b).val.submatrix e id =
        (N.systemMatrix c).val * (1 : Matrix ι ι R).submatrix e id := by
  have hmat : LinearMap.toMatrix b c f.hom = (1 : Matrix ι ι R).submatrix e id :=
    Matrix.ext fun i j ↦ (LinearMap.toMatrix_apply b c f.hom i j).trans (he i j)
  rw [map_comp_linearization_hom_iff_toMatrix b c f, hmat,
    Matrix.map_submatrix_one σ e id]
  have hrows := Matrix.one_submatrix_mul e (Equiv.refl ι) (M.systemMatrix b).val
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] at hrows
  rw [hrows]

/-- Reindexing a basis reindexes the rows and columns of its system matrix. -/
@[simp]
theorem systemMatrix_reindex_apply (e : ι ≃ κ) (i j : κ) :
    (M.systemMatrix (b.reindex e)).val i j = (M.systemMatrix b).val (e.symm i) (e.symm j) :=
  systemMatrix_apply_eq_of_map_basis (b.reindex e) b (𝟙 M) e.symm.toEmbedding
    (fun k ↦ by
      rw [id_hom_f, ModuleCat.id_apply, Equiv.coe_toEmbedding]
      exact Module.Basis.reindex_apply b e k) i j

/-- Changing the basis from `b` to `b'` gauges the system matrix by the change-of-basis matrix
`G = b'.toMatrix b`: the new system matrix is `σ(G) A G⁻¹`. -/
theorem basis_toMatrix_map_mul_systemMatrix_mul_basis_toMatrix {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (b' : Basis ι' R M.carrier) :
    (b'.toMatrix b).map σ * (M.systemMatrix b : Matrix ι ι R) * b.toMatrix b' =
      M.systemMatrix b' := by
  have h := (map_comp_linearization_hom_iff_toMatrix b b' (𝟙 M.carrier)).mp (by simp)
  rw [ModuleCat.hom_id, LinearMap.toMatrix_id_eq_basis_toMatrix] at h
  rw [h, Matrix.mul_assoc, b'.toMatrix_mul_toMatrix_flip b, Matrix.mul_one]

/-- If the change of basis from `b` to `b'` is the invertible matrix `G`, then the system matrix in
`b'` is the gauge transform `σ(G) A G⁻¹` of the system matrix `A` in `b`. -/
theorem systemMatrix_eq_map_mul_mul_inv (b' : Basis ι R M.carrier) {G : GL ι R}
    (hG : b'.toMatrix b = G.val) :
    M.systemMatrix b' = Matrix.GeneralLinearGroup.map σ G * M.systemMatrix b * G⁻¹ := by
  have hinv : b.toMatrix b' = (G⁻¹).val :=
    (Units.inv_eq_of_mul_eq_one_right (by rw [← hG, b'.toMatrix_mul_toMatrix_flip b])).symm
  refine Units.ext ((basis_toMatrix_map_mul_systemMatrix_mul_basis_toMatrix b b').symm.trans ?_)
  rw [hG, hinv, Units.val_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply]

/-- The determinant rule for a change of basis `G = b'.toMatrix b` over the same index type:
`det A' * det G = σ (det G) * det A`. -/
theorem det_systemMatrix_mul_det_basis_toMatrix (b' : Basis ι R M.carrier) :
    (M.systemMatrix b' : Matrix ι ι R).det * (b'.toMatrix b).det =
      σ (b'.toMatrix b).det * (M.systemMatrix b : Matrix ι ι R).det := by
  have h := congrArg det (basis_toMatrix_map_mul_systemMatrix_mul_basis_toMatrix b b')
  have hG := congrArg det (b.toMatrix_mul_toMatrix_flip b')
  simp only [det_mul, det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h hG
  rw [← h, mul_assoc, hG, mul_one]

/-- Reindexing a basis reindexes the rows and columns of its system matrix. -/
theorem systemMatrix_reindex (e : ι ≃ κ) :
    M.systemMatrix (b.reindex e) = Matrix.GeneralLinearGroup.reindex R e (M.systemMatrix b) := by
  rw [M.systemMatrix_eq_iff]
  intro k
  rw [Basis.reindex_apply, M.frobenius_basis b (e.symm k), ← map_inv]
  exact Fintype.sum_equiv e (fun j ↦ ((M.systemMatrix b)⁻¹).val j (e.symm k) • b j)
    (fun j' ↦ (Matrix.GeneralLinearGroup.reindex R e (M.systemMatrix b)⁻¹).val j' k •
      (b.reindex e) j') fun j ↦ by
      simp [Matrix.GeneralLinearGroup.reindex, Matrix.reindex_apply, Basis.reindex_apply]

/-- Reindexing a basis does not change the determinant of its system matrix. -/
@[simp] theorem det_systemMatrix_reindex (e : ι ≃ κ) :
    (M.systemMatrix (b.reindex e)).val.det = (M.systemMatrix b).val.det := by
  rw [M.systemMatrix_reindex b e]
  exact Matrix.det_reindex_self e (M.systemMatrix b).val

/-- Coordinates identify all horizontal morphisms with rectangular matrices satisfying
the horizontal equation. The source and target bases can have different cardinalities. -/
def homEquivMatrix : (M ⟶ N) ≃
    {H : Matrix κ ι R // H.map σ * (M.systemMatrix b : Matrix ι ι R) =
      (N.systemMatrix c : Matrix κ κ R) * H} where
  toFun f := ⟨LinearMap.toMatrix b c f.hom.f.hom,
    (map_comp_linearization_hom_iff_toMatrix b c f.hom.f).mp f.hom.h⟩
  invFun H := homMk (ModuleCat.ofHom (H.val.toLin b c))
    ((map_comp_linearization_hom_iff_toMatrix b c _).mpr (by simpa using H.property))
  left_inv f := by
    apply hom_ext
    simp
  right_inv H := by
    apply Subtype.ext
    simp

@[simp] theorem homEquivMatrix_apply (f : M ⟶ N) :
    (homEquivMatrix b c f).val = LinearMap.toMatrix b c f.hom.f.hom := (rfl)

@[simp] theorem homEquivMatrix_symm_apply_hom_f_hom (H) :
    ((homEquivMatrix b c).symm H).hom.f.hom = H.val.toLin b c := by simp [homEquivMatrix]

/-- The identity morphism has identity matrix in any finite basis. -/
theorem homEquivMatrix_id : (homEquivMatrix b b (𝟙 M)).val = 1 := by simp

/-- Composition of horizontal maps corresponds to multiplication in column-vector order. -/
theorem homEquivMatrix_comp {P : FrobeniusModuleCat σ} {μ : Type*}
    [Fintype μ] [DecidableEq μ] (d : Basis μ R P.carrier) (f : M ⟶ N) (g : N ⟶ P) :
    (homEquivMatrix b d (f ≫ g)).val =
      (homEquivMatrix c d g).val * (homEquivMatrix b c f).val := by
  simp [LinearMap.toMatrix_comp b c d]

/-- **The matrices of a Frobenius module that is a direct summand of `Rⁿ`.** Let `i : M → Rⁿ` be
the inclusion of a direct summand with projection `p`. The endomorphism of `Rⁿ` induced by the
Frobenius `F` of `M` is `v ↦ U σ(v)` for a matrix `U`, and there is a matrix `V`, induced by the
inverse of the linearization, with `σ(i m) = V i(F m)` for all `m` in `M`. -/
theorem exists_mulVec_of_comp_eq_id {n : Type*} [Fintype n] (M : FrobeniusModuleCat σ)
    {i : M.carrier →ₗ[R] (n → R)} {p : (n → R) →ₗ[R] M.carrier} (hp : p ∘ₗ i = .id) :
    ∃ U V : Matrix n n R, (∀ v, i (M.frobenius (p v)) = U *ᵥ (σ ∘ v)) ∧
      ∀ m, σ ∘ i m = V *ᵥ i (M.frobenius m) := by
  have hmat {τ : R →+* R} (T : (n → R) →ₛₗ[τ] (n → R)) :
      ∃ U : Matrix n n R, ∀ v, T v = U *ᵥ (τ ∘ v) :=
    ⟨_, fun v ↦ by rw [← mulVecSemilinear_apply, T.mulVecSemilinear_toMatrix_basisFun]⟩
  obtain ⟨U, hU⟩ := hmat (i ∘ₛₗ M.frobenius ∘ₛₗ p)
  -- In coordinates, the inverse of the linearization is given by the dual Frobenius.
  let G : M.carrier →ₗ[R] (n → R) := LinearMap.pi fun k ↦ M.dualFrobenius (LinearMap.proj k ∘ₗ i)
  have hG (m : M.carrier) : G (M.frobenius m) = σ ∘ i m := by
    ext k
    simp [G]
  obtain ⟨V, hV⟩ := hmat (G ∘ₗ p)
  refine ⟨U, V, hU, fun m ↦ ?_⟩
  have hpi : p (i (M.frobenius m)) = M.frobenius m := LinearMap.congr_fun hp _
  have h := hV (i (M.frobenius m))
  rwa [LinearMap.comp_apply, hpi, hG, RingHom.coe_id, Function.id_comp] at h

end TauCeti.FrobeniusModuleCat
