/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Tangent.Basic

/-!
# Differential of the central isogeny `SLₙ → PGLₙ`

The differential of `SLₙ → PGLₙ` sends a trace-zero matrix to its class modulo scalar matrices. On
tangent vectors with values in `B` it is injective when `n` is not a zero divisor in `B`, and
bijective when `n` is invertible in `B`.

This file also records the effect of the differential of `SL₂ ⟶ PGL₂`
(`TauCeti.SpecialLinear.conjugationMap 2 R`) on the standard `sl₂` triple in `Lie(SL₂)`.
When `2 ≠ 0` in the base ring, the Cartan element `E₀₀ - E₁₁` maps non-trivially into
`Lie(PGL₂)`, so the standard `sl₂` triple pushes forward to an `sl₂` triple in `Lie(PGL₂)`
(`TauCeti.SpecialLinear.isSl2Triple_derivationCompLieHom_conjugationMap`).

## Main declarations

* `TauCeti.SpecialLinear.derivationComp_conjugationMap`,
  `TauCeti.SpecialLinear.derivationComp_conjugationMap_tangentLieEquivSl_symm`: the differential of
  `SLₙ → PGLₙ` in terms of matrices.
* `TauCeti.SpecialLinear.derivationComp_conjugationMap_injective`,
  `TauCeti.SpecialLinear.derivationComp_conjugationMap_bijective`: it is injective when `n` is not a
  zero divisor, and bijective when `n` is invertible.
* `TauCeti.SpecialLinear.derivationCompLieHom_conjugationMap_two_ne_zero`: the differential of
  `SL₂ ⟶ PGL₂` does not annihilate `E₀₀ - E₁₁` when `2 ≠ 0`.
* `TauCeti.SpecialLinear.isSl2Triple_derivationCompLieHom_conjugationMap`: the standard `sl₂`
  triple in `Lie(PGL₂)`, pushed forward along `SL₂ ⟶ PGL₂`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§10 and 21.
-/

public section

open CategoryTheory LieAlgebra

namespace TauCeti.SpecialLinear

universe u v

section Matrix

variable (n : ℕ) {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- The differential of `SLₙ → PGLₙ` sends a trace-zero matrix to its class modulo scalars. -/
theorem derivationComp_conjugationMap
    (d : Derivation R (coordinateHopfAlgebra R n)
      (Bialgebra.CounitAlgebra R (coordinateHopfAlgebra R n) B)) :
    derivationComp (B := B) (conjugationMap n R).hom d =
      ProjectiveGeneralLinear.tangentOfMatrix n
        (tangentLieEquivSl n d : Matrix (Fin n) (Fin n) B) := by
  rw [tangentLieEquivSl_apply, tangentMatrix_apply_coe,
    ProjectiveGeneralLinear.tangentOfMatrix_tangentMatrix, HopfIdeal.quotientLieHom_apply,
    ← CommHopfAlgCat.hom_mkQuotient, ← coordinateMap, conjugationMap_def, CommHopfAlgCat.hom_comp,
    derivationComp_comp, LinearMap.comp_apply]

/-- The connection on the trivial `SLₙ`-torsor given by a trace-zero matrix has as image the
connection on the trivial `PGLₙ`-torsor given by the same matrix. -/
@[simp]
theorem derivationComp_conjugationMap_tangentLieEquivSl_symm
    (X : LieAlgebra.SpecialLinear.sl (Fin n) B) :
    derivationComp (B := B) (conjugationMap n R).hom ((tangentLieEquivSl n).symm X) =
      ProjectiveGeneralLinear.tangentOfMatrix n (X : Matrix (Fin n) (Fin n) B) := by
  rw [derivationComp_conjugationMap, LieEquiv.apply_symm_apply]

/-- **The differential of `SLₙ → PGLₙ` is injective** on `B`-valued tangent vectors when `n` is not
a zero divisor in `B`: a scalar matrix of trace zero is then zero. -/
theorem derivationComp_conjugationMap_injective (hn : (n : B) ∈ nonZeroDivisors B) :
    Function.Injective (derivationComp (B := B) (conjugationMap n R).hom) := by
  intro d d' h
  have htr (X : LieAlgebra.SpecialLinear.sl (Fin n) B) : (X : Matrix (Fin n) (Fin n) B).trace = 0 :=
    LieAlgebra.SpecialLinear.mem_sl_iff.mp X.property
  rw [derivationComp_conjugationMap, derivationComp_conjugationMap,
    ProjectiveGeneralLinear.tangentOfMatrix_eq_iff_of_trace_eq n
      (isLeftRegular_iff_mem_nonZeroDivisorsLeft.mpr hn.1) ((htr _).trans (htr _).symm)] at h
  exact (tangentLieEquivSl n).injective (Subtype.ext h)

/-- **The differential of `SLₙ → PGLₙ` is bijective** on `B`-valued tangent vectors when `n` is
invertible in `B`: every matrix differs by a unique scalar from a matrix of trace zero. -/
theorem derivationComp_conjugationMap_bijective (hn : IsUnit (n : B)) :
    Function.Bijective (derivationComp (B := B) (conjugationMap n R).hom) := by
  refine ⟨derivationComp_conjugationMap_injective n hn.mem_nonZeroDivisors, fun d ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := ProjectiveGeneralLinear.exists_trace_eq_zero_tangentOfMatrix_eq n hn d
  exact ⟨(tangentLieEquivSl n).symm ⟨A, LieAlgebra.SpecialLinear.mem_sl_iff.mpr hA⟩,
    derivationComp_conjugationMap_tangentLieEquivSl_symm n _⟩

end Matrix

variable (R : Type u) [CommRing R] [NeZero (2 : R)]

/-- The differential of `SL₂ ⟶ PGL₂` does not annihilate the standard Cartan element
`E₀₀ - E₁₁` when `2 ≠ 0` in `R`. -/
theorem derivationCompLieHom_conjugationMap_two_ne_zero :
    derivationCompLieHom (B := R) (conjugationMap 2 R).hom ((tangentLieEquivSl (R := R)
      (B := R) 2).symm (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)) ≠ 0 := by
  intro h0
  have hd := congrArg (ProjectiveGeneralLinear.tangentEnd 2) h0
  rw [map_zero, derivationCompLieHom_apply, derivationComp_conjugationMap_tangentLieEquivSl_symm,
    ProjectiveGeneralLinear.tangentEnd_tangentOfMatrix] at hd
  have heval : (2 : R) = 0 := by
    simpa [LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mul_apply, Fin.sum_univ_two,
      sub_neg_eq_add, one_add_one_eq_two] using
      congr_fun (congr_fun (LinearMap.congr_fun hd (Matrix.single (0 : Fin 2) 1 (1 : R))) 0) 1
  exact NeZero.ne (2 : R) heval

/-- **The standard `sl₂` triple in `Lie(PGL₂)`**, pushed forward along `SL₂ ⟶ PGL₂`. -/
theorem isSl2Triple_derivationCompLieHom_conjugationMap :
    IsSl2Triple
      (derivationCompLieHom (B := R) (conjugationMap 2 R).hom
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)))
      (derivationCompLieHom (B := R) (conjugationMap 2 R).hom
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)))
      (derivationCompLieHom (B := R) (conjugationMap 2 R).hom
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1))) :=
  have : Nontrivial R := ⟨⟨2, 0, NeZero.ne (2 : R)⟩⟩
  (isSl2Triple_tangentLieEquivSl_symm_single R).map _
    (derivationCompLieHom_conjugationMap_two_ne_zero R)

end TauCeti.SpecialLinear
