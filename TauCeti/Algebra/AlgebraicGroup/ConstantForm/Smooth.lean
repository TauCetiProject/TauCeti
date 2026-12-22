/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.PolynomialPresentation
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.IsometryMatrices.Basic

/-!
# Smoothness of the orthogonal group of a symmetric form

When `2` and the determinant of a symmetric matrix `C` are units, the group scheme given by
`M C Mᵀ = C` is smooth over the ground ring. Over fields of characteristic different from two,
this covers every nonsingular symmetric form.

`ConstantForm.polynomialPresentation` gives a finitely presented coordinate algebra. Its
generic matrix lifts across the square of the relation ideal by transposing and applying
`Matrix.exists_map_eq_of_mem_isometryMatrices_map`. This provides the section required by
Mathlib's `Algebra.FormallySmooth.of_split`.
-/

public section

open Matrix

namespace TauCeti.ConstantForm

variable {R : Type*} [CommRing R] {n : ℕ} {C : Matrix (Fin n) (Fin n) R}

/-- The coordinate algebra of the full orthogonal group of a symmetric form of unit
determinant is smooth when `2` is a unit. -/
theorem smooth_coordinateHopfAlgebra (h2 : IsUnit (2 : R)) (hC : C.IsSymm)
    (hdet : IsUnit C.det) : Algebra.Smooth R (coordinateHopfAlgebra R n C) := by
  let J := polynomialRelationIdeal R n C
  let p := Ideal.Quotient.mkₐ R J
  let B := MvPolynomial (Fin n × Fin n) R ⧸ RingHom.ker p.toRingHom ^ 2
  let f : B →ₐ[R] _ := p.kerSquareLift
  let Y := (mvPolynomialX (Fin n) (Fin n) R).map p
  have hf : Function.Surjective f :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker f.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  -- The presentation uses row matrices; the lifting theorem uses column matrices.
  have hY : Yᵀ ∈ isometryMatrices ((C.map (algebraMap R B)).map f.toRingHom) := by
    have hmap : (C.map (algebraMap R B)).map f.toRingHom = C.map (algebraMap R _) :=
      Matrix.map_map_algebraMap f C
    rw [hmap, mem_isometryMatrices, transpose_transpose]
    exact (polynomialRelationIdeal_le_ker_iff R n C p).mp (Ideal.Quotient.mkₐ_ker R J).ge
  have hsymm : (C.map (algebraMap R B))ᵀ = C.map (algebraMap R B) := by
    rw [← Matrix.transpose_map, hC.eq]
  have hunit : IsUnit (C.map (algebraMap R B)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet.map (algebraMap R B)
  have htwo : IsUnit (2 : B) := by
    rw [← map_ofNat (algebraMap R B) 2]
    exact h2.map (algebraMap R B)
  obtain ⟨X, hX, hXY⟩ :=
    exists_map_eq_of_mem_isometryMatrices_map hf hker htwo hsymm hunit hY
  let e : MvPolynomial (Fin n × Fin n) R →ₐ[R] B :=
    MvPolynomial.aeval fun ij : Fin n × Fin n ↦ Xᵀ ij.1 ij.2
  have he : J ≤ RingHom.ker e.toRingHom := by
    apply (polynomialRelationIdeal_le_ker_iff R n C e).mpr
    rw [← AlgHom.mapMatrix_apply, mvPolynomialX_mapMatrix_aeval]
    exact mem_isometryMatrices.mp hX
  let g := Ideal.Quotient.liftₐ J e fun _ ha ↦ RingHom.mem_ker.mp (he ha)
  have hg : f.comp g = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext
    dsimp only [g]
    rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, AlgHom.id_comp]
    apply MvPolynomial.algHom_ext
    intro ij
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) _ ↦ M ij.2 ij.1) hXY
    simpa only [e, Y, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, Matrix.map_apply, Matrix.transpose_apply, mvPolynomialX_apply,
      Prod.mk.eta] using hentry
  let _ : Algebra.FormallySmooth R (_ ⧸ J) := Algebra.FormallySmooth.of_split p g hg
  have hfg : J.FG := by
    simp only [J, polynomialRelationIdeal_def]
    exact Submodule.fg_span (Set.finite_range _)
  let _ : Algebra.Smooth R (_ ⧸ J) := ⟨inferInstance, Algebra.FinitePresentation.quotient hfg⟩
  exact Algebra.Smooth.of_equiv (A := _ ⧸ J) (polynomialPresentation R n C hdet).symm

/-- The finite-type Hopf algebra representing the full orthogonal group of a symmetric form of
unit determinant is smooth when `2` is a unit. -/
theorem smoothCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra (h2 : IsUnit (2 : R))
    (hC : C.IsSymm) (hdet : IsUnit C.det) :
    smoothCommHopfAlgProperty R (finiteTypeCoordinateHopfAlgebra R n C).obj := by
  rw [smoothCommHopfAlgProperty_iff, finiteTypeCoordinateHopfAlgebra_obj]
  exact smooth_coordinateHopfAlgebra h2 hC hdet

end TauCeti.ConstantForm
