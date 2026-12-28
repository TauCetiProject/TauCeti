/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
public import TauCeti.LinearAlgebra.Matrix.TwistedCommutant
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Finite isocrystals and twisted conjugacy classes of matrices

Let `L` be a field with an automorphism `σ`. An invertible `n × n` matrix `b` over `L` defines the
finite isocrystal `L^n` with Frobenius `x ↦ b σ(x)`. The isomorphisms from the isocrystal of `b` to
that of `c` are the invertible matrices `g` with `g b σ(g)⁻¹ = c`, and every finite isocrystal of
rank `n` is isomorphic to the isocrystal of the matrix of its Frobenius in a basis. So the
isomorphism classes of finite isocrystals of rank `n` over `(L, σ)` are in bijection with the
`σ`-twisted conjugacy classes of `GL_n(L)`.

When `L` is the completion of the maximal unramified extension of a nonarchimedean local field and
`σ` is its Frobenius, the set of `σ`-conjugacy classes is Kottwitz's set `B(GL_n)`.

## Main definitions

* `TauCeti.FiniteIsocrystal.ofMatrix σ b`: the finite isocrystal on `ι → L` with Frobenius
  `x ↦ b σ(x)`.
* `TauCeti.FiniteIsocrystal.frobeniusMatrix`: the invertible matrix of the Frobenius of a finite
  isocrystal in a basis.
* `TauCeti.FiniteIsocrystal.isoOfMatrix`: a finite isocrystal is isomorphic to the one defined by
  the matrix of its Frobenius.
* `TauCeti.FiniteIsocrystal.isoEquivGL`: isomorphisms of finite isocrystals as invertible matrices.
* `TauCeti.FiniteIsocrystal.endAlgEquivTwistedCommutant`: the endomorphism algebra of a finite
  isocrystal as an algebra of matrices.
* `TauCeti.FiniteIsocrystal.IsoClassesOfRank σ n`: the isomorphism classes of finite isocrystals of
  rank `n`.
* `TauCeti.FiniteIsocrystal.twistedConjClassesEquiv`: the bijection between `σ`-conjugacy classes
  of invertible matrices and isomorphism classes of finite isocrystals of the given rank.

## Main results

* `TauCeti.FiniteIsocrystal.nonempty_iso_iff_mk_frobeniusMatrix_eq`: two finite isocrystals with
  bases indexed by the same type are isomorphic exactly when the matrices of their Frobenii are
  `σ`-conjugate.
* `TauCeti.FiniteIsocrystal.mk_frobeniusMatrix_eq_mk`: the `σ`-conjugacy class of the matrix of the
  Frobenius does not depend on the basis.
* `TauCeti.FiniteIsocrystal.nonempty_ofMatrix_iso_ofMatrix_iff`: `b` and `c` define isomorphic
  isocrystals exactly when they are `σ`-conjugate.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.
-/

public section

noncomputable section

open CategoryTheory Module MonoidHom
open scoped MatrixGroups

universe u v w

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {L : Type v} [CommRing E] [Field L] [Algebra E L] {ι : Type w} [Fintype ι]
  [DecidableEq ι]

section FrobeniusMatrix

variable {σ : L ≃ₐ[E] L} {D D' : FiniteIsocrystal.{u} σ}

/-- The invertible matrix of the Frobenius of a finite isocrystal in the basis `e`: its `i`-th
column holds the coordinates of `Φ (e i)`. -/
def frobeniusMatrix (D : FiniteIsocrystal.{u} σ) (e : Basis ι L D) : GL ι L :=
  D.frobeniusEquiv.toMatrixGLₛₗ e

/-- The matrix of the Frobenius is the matrix of the semilinear automorphism
`FiniteIsocrystal.frobeniusEquiv`. -/
theorem frobeniusMatrix_eq_toMatrixGLₛₗ (e : Basis ι L D) :
    D.frobeniusMatrix e = D.frobeniusEquiv.toMatrixGLₛₗ e :=
  (rfl)

@[simp]
theorem coe_frobeniusMatrix (e : Basis ι L D) :
    (D.frobeniusMatrix e : Matrix ι ι L) = e.toMatrix (D.frobenius ∘ e) := by
  rw [frobeniusMatrix, LinearEquiv.coe_toMatrixGLₛₗ]
  exact congrArg (fun f : D → D ↦ e.toMatrix (f ∘ e)) (funext D.frobeniusEquiv_apply)

open Matrix in
/-- The Frobenius acts on the coordinates in the basis `e` by applying `σ` and then multiplying by
its matrix. -/
theorem frobeniusMatrix_mulVec_repr (e : Basis ι L D) (x : D) :
    (D.frobeniusMatrix e : Matrix ι ι L) *ᵥ (σ ∘ e.repr x) = e.repr (D.frobenius x) := by
  rw [← frobeniusEquiv_apply]
  exact D.frobeniusEquiv.toMatrixGLₛₗ_mulVec_repr e x

/-- The `σ`-conjugacy class of the matrix of the Frobenius does not depend on the basis. -/
theorem mk_frobeniusMatrix_eq_mk (e e' : Basis ι L D) :
    TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (σ : L →+* L)) (D.frobeniusMatrix e) =
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (σ : L →+* L))
        (D.frobeniusMatrix e') :=
  D.frobeniusEquiv.mk_toMatrixGLₛₗ_eq_mk e e'

/-- Let `A` and `B` be the matrices of the Frobenii of `D` and `D'` in bases with the same index
type. The isomorphisms `D ≅ D'` correspond to the invertible matrices `G` with `G A σ(G)⁻¹ = B`. -/
def isoEquivGL (e : Basis ι L D) (e' : Basis ι L D') :
    (D ≅ D') ≃ {G : GL ι L // G * D.frobeniusMatrix e *
      (Matrix.GeneralLinearGroup.map (σ : L →+* L) G)⁻¹ = D'.frobeniusMatrix e'} :=
  (isoEquivLinearEquiv.trans
    (Equiv.subtypeEquivRight fun g ↦ by simp only [frobeniusEquiv_apply])).trans
    (LinearEquiv.intertwiningEquivGL D.frobeniusEquiv D'.frobeniusEquiv e e')

/-- The matrix attached to an isomorphism is the matrix of its underlying linear map. -/
@[simp]
theorem coe_isoEquivGL_apply (e : Basis ι L D) (e' : Basis ι L D') (i : D ≅ D') :
    ((isoEquivGL e e' i : GL ι L) : Matrix ι ι L) = LinearMap.toMatrix e e' i.hom.hom := by
  rw [← toLinearMap_isoEquivLinearEquiv_coe]
  -- `isoEquivGL` is by definition `isoEquivLinearEquiv` followed by `intertwiningEquivGL`.
  exact (congrArg Units.val (LinearEquiv.coe_intertwiningEquivGL_apply e e' _)).trans
    (LinearEquiv.coe_toMatrixGL e e' _)

/-- The isomorphism attached to a matrix `G` is the linear map with matrix `G`. -/
@[simp]
theorem isoEquivGL_symm_apply_hom_hom (e : Basis ι L D) (e' : Basis ι L D') (G) :
    ((isoEquivGL e e').symm G).hom.hom = Matrix.toLin e e' (G.val : Matrix ι ι L) := by
  rw [← (LinearMap.toMatrix e e').injective.eq_iff, ← coe_isoEquivGL_apply,
    Equiv.apply_symm_apply, LinearMap.toMatrix_toLin]

/-- Two finite isocrystals with bases indexed by the same type are isomorphic exactly when the
matrices of their Frobenii in these bases are `σ`-conjugate. -/
theorem nonempty_iso_iff_mk_frobeniusMatrix_eq (e : Basis ι L D) (e' : Basis ι L D') :
    Nonempty (D ≅ D') ↔
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (σ : L →+* L)) (D.frobeniusMatrix e) =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (σ : L →+* L))
          (D'.frobeniusMatrix e') := by
  rw [nonempty_iso_iff_exists_linearEquiv]
  simpa only [frobeniusEquiv_apply, frobeniusMatrix] using
    LinearEquiv.exists_forall_apply_eq_iff_mk_toMatrixGLₛₗ_eq (Φ := D.frobeniusEquiv)
      (Ψ := D'.frobeniusEquiv) e e'

/-- The matrix in the basis `e` of the linear map underlying an endomorphism of a finite isocrystal,
as a homomorphism of algebras. -/
private def endToMatrix (e : Basis ι L D) : End D →ₐ[E] Matrix ι ι L where
  __ := (LinearMap.toMatrixAlgEquiv e).toRingEquiv.toRingHom.comp D.endRingHom
  commutes' c := by
    simp [-endRingHom_apply, endRingHom_algebraMap,
      IsScalarTower.algebraMap_apply E L (Matrix ι ι L) c]

private theorem endToMatrix_apply (e : Basis ι L D) (f : End D) :
    endToMatrix e f = LinearMap.toMatrix e e (D.endRingHom f) :=
  -- `endToMatrix` is by definition the composite of `endRingHom` and `toMatrixAlgEquiv`.
  LinearMap.toMatrixAlgEquiv_eq_toMatrix e (D.endRingHom f)

private theorem endToMatrix_injective (e : Basis ι L D) : Function.Injective (endToMatrix e) := by
  intro f g h
  rw [endToMatrix_apply, endToMatrix_apply, EmbeddingLike.apply_eq_iff_eq] at h
  exact D.endRingHom_injective h

private theorem range_endToMatrix (e : Basis ι L D) :
    (endToMatrix e).range =
      Matrix.twistedCommutant (σ : L →ₐ[E] L) (D.frobeniusMatrix e : Matrix ι ι L) := by
  ext g
  obtain ⟨g, rfl⟩ := (LinearMap.toMatrix e e).surjective g
  rw [Matrix.mem_twistedCommutant_iff, coe_frobeniusMatrix]
  refine Iff.trans ?_ (LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (Φ := D.frobenius) g)
  rw [← mem_range_endRingHom]
  simp only [AlgHom.mem_range, RingHom.mem_range, endToMatrix_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Let `A` be the matrix of the Frobenius of a finite isocrystal `D` in the basis `e`. Taking
matrices in `e` identifies the endomorphism algebra of `D` with the algebra of all matrices `G` with
`G A = A σ(G)`. For the isomorphisms, see `FiniteIsocrystal.isoEquivGL`. -/
def endAlgEquivTwistedCommutant (e : Basis ι L D) {A : GL ι L} (h : D.frobeniusMatrix e = A) :
    End D ≃ₐ[E] Matrix.twistedCommutant (σ : L →ₐ[E] L) (A : Matrix ι ι L) :=
  (endToMatrix e).equivOfRangeEq (endToMatrix_injective e) (h ▸ range_endToMatrix e)

/-- The matrix attached to an endomorphism is the matrix of its underlying linear map. -/
@[simp]
theorem coe_endAlgEquivTwistedCommutant_apply (e : Basis ι L D) {A : GL ι L}
    (h : D.frobeniusMatrix e = A) (f : End D) :
    (endAlgEquivTwistedCommutant e h f : Matrix ι ι L) = LinearMap.toMatrix e e f.asHom.hom := by
  rw [endAlgEquivTwistedCommutant, AlgHom.coe_equivOfRangeEq_apply, endToMatrix_apply,
    endRingHom_apply]

/-- The endomorphism attached to a matrix `G` is the linear map with matrix `G`. -/
@[simp]
theorem endAlgEquivTwistedCommutant_symm_apply_asHom_hom (e : Basis ι L D) {A : GL ι L}
    (h : D.frobeniusMatrix e = A) (G) :
    ((endAlgEquivTwistedCommutant e h).symm G).asHom.hom =
      Matrix.toLin e e (G : Matrix ι ι L) := by
  rw [← (LinearMap.toMatrix e e).injective.eq_iff, ← coe_endAlgEquivTwistedCommutant_apply e h,
    AlgEquiv.apply_symm_apply, LinearMap.toMatrix_toLin]

end FrobeniusMatrix

section OfMatrix

variable (σ : L ≃ₐ[E] L)

/-- The finite isocrystal on `ι → L` with Frobenius `x ↦ b σ(x)`, for an invertible matrix `b`. -/
abbrev ofMatrix (b : GL ι L) : FiniteIsocrystal.{max w v} σ :=
  of σ (ι → L) ((b : Matrix ι ι L).mulVecSemilinear (σ : L →+* L)) <| by
    rw [← Matrix.GeneralLinearGroup.toLinearMap_mulVecSemilinearEquiv]
    exact LinearEquiv.bijective _

open Matrix in
/-- The Frobenius of the finite isocrystal defined by `b` is `x ↦ b σ(x)`. -/
theorem ofMatrix_frobenius_apply (b : GL ι L) (x : ι → L) :
    (ofMatrix σ b).frobenius x = (b : Matrix ι ι L) *ᵥ (σ ∘ x) :=
  Matrix.mulVecSemilinear_apply (σ : L →+* L) (b : Matrix ι ι L) x

/-- The matrix of the Frobenius of `ofMatrix σ b` in the standard basis is `b`. -/
@[simp]
theorem frobeniusMatrix_ofMatrix_basisFun (b : GL ι L) :
    (ofMatrix σ b).frobeniusMatrix (Pi.basisFun L ι) = b :=
  Units.ext <| (coe_frobeniusMatrix (D := ofMatrix σ b) (Pi.basisFun L ι)).trans <|
    Matrix.toMatrix_basisFun_mulVecSemilinear (σ : L →+* L) (b : Matrix ι ι L)

/-- The finite isocrystal defined by an `n × n` matrix has rank `n`. -/
theorem finrank_ofMatrix (b : GL ι L) : finrank L (ofMatrix σ b) = Fintype.card ι :=
  finrank_fintype_fun_eq_card L

variable {σ}

/-- Two matrices define isomorphic finite isocrystals exactly when they are `σ`-conjugate. -/
@[simp]
theorem nonempty_ofMatrix_iso_ofMatrix_iff {b c : GL ι L} :
    Nonempty (ofMatrix σ b ≅ ofMatrix σ c) ↔
      TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (σ : L →+* L)) b =
        TwistedConjClasses.mk (Matrix.GeneralLinearGroup.map (σ : L →+* L)) c := by
  rw [nonempty_iso_iff_mk_frobeniusMatrix_eq (Pi.basisFun L ι) (Pi.basisFun L ι),
    frobeniusMatrix_ofMatrix_basisFun, frobeniusMatrix_ofMatrix_basisFun]

/-- A finite isocrystal with a basis `e` is isomorphic to the one defined by the matrix of its
Frobenius in `e`, by taking coordinates. -/
def isoOfMatrix (D : FiniteIsocrystal.{max w v} σ) (e : Basis ι L D) :
    D ≅ ofMatrix σ (D.frobeniusMatrix e) :=
  isoMk e.equivFun fun x ↦ ((ofMatrix_frobenius_apply σ _ _).trans
    (frobeniusMatrix_mulVec_repr e x)).symm

@[simp]
theorem isoOfMatrix_hom_hom (D : FiniteIsocrystal.{max w v} σ) (e : Basis ι L D) :
    (D.isoOfMatrix e).hom.hom = e.equivFun.toLinearMap :=
  isoMk_hom_hom _ _

@[simp]
theorem isoOfMatrix_inv_hom (D : FiniteIsocrystal.{max w v} σ) (e : Basis ι L D) :
    (D.isoOfMatrix e).inv.hom = e.equivFun.symm.toLinearMap :=
  isoMk_inv_hom _ _

variable (σ)

/-- The isomorphism classes of finite isocrystals of rank `n` over `(L, σ)`. -/
abbrev IsoClassesOfRank (n : ℕ) : Type _ :=
  Quotient ((isIsomorphicSetoid (FiniteIsocrystal.{u} σ)).comap
    (Subtype.val : {D : FiniteIsocrystal.{u} σ // finrank L D = n} → _))

variable (ι)

/-- **Isocrystals and `σ`-conjugacy classes.** The `σ`-twisted conjugacy classes of `GL_n(L)` are
in bijection with the isomorphism classes of finite isocrystals of rank `n` over `(L, σ)`: the
class of `b` corresponds to the class of `L^n` with Frobenius `x ↦ b σ(x)`. -/
def twistedConjClassesEquiv :
    (Matrix.GeneralLinearGroup.map (n := ι) (σ : L →+* L)).TwistedConjClasses ≃
      IsoClassesOfRank.{max w v} σ (Fintype.card ι) :=
  Equiv.ofBijective
    (TwistedConjClasses.lift (fun b ↦ ⟦⟨ofMatrix σ b, finrank_ofMatrix σ b⟩⟧) fun g b ↦
      Quotient.sound (nonempty_ofMatrix_iso_ofMatrix_iff.2 (TwistedConjClasses.mk_mul_mul_inv g b)))
    ⟨fun x y h ↦ by
      obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ x
      obtain ⟨c, rfl⟩ := TwistedConjClasses.mk_surjective _ y
      rw [TwistedConjClasses.lift_mk, TwistedConjClasses.lift_mk] at h
      exact nonempty_ofMatrix_iso_ofMatrix_iff.1 (Quotient.exact h),
    fun x ↦ by
      obtain ⟨⟨D, hD⟩, rfl⟩ := Quotient.exists_rep x
      let e : Basis ι L D := (finBasisOfFinrankEq L D hD).reindex (Fintype.equivFin ι).symm
      refine ⟨TwistedConjClasses.mk _ (D.frobeniusMatrix e), ?_⟩
      rw [TwistedConjClasses.lift_mk]
      exact Quotient.sound ⟨(D.isoOfMatrix e).symm⟩⟩

@[simp]
theorem twistedConjClassesEquiv_mk (b : GL ι L) :
    twistedConjClassesEquiv ι σ (TwistedConjClasses.mk _ b) =
      ⟦⟨ofMatrix σ b, finrank_ofMatrix σ b⟩⟧ :=
  TwistedConjClasses.lift_mk _ _ b

/-- The class attached to a finite isocrystal is the class of the matrix of its Frobenius in any
basis. -/
theorem twistedConjClassesEquiv_symm_mk (D : FiniteIsocrystal.{max w v} σ)
    (hD : finrank L D = Fintype.card ι) (e : Basis ι L D) :
    (twistedConjClassesEquiv ι σ).symm ⟦⟨D, hD⟩⟧ =
      TwistedConjClasses.mk _ (D.frobeniusMatrix e) := by
  rw [Equiv.symm_apply_eq, twistedConjClassesEquiv_mk]
  exact Quotient.sound ⟨D.isoOfMatrix e⟩

end OfMatrix

end TauCeti.FiniteIsocrystal
