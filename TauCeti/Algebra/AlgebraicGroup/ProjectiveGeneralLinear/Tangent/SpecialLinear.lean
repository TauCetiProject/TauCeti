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

The differential of `SLₙ → PGLₙ` sends a trace-zero matrix to its class modulo scalar matrices. It
is bijective on tangent vectors with values in `B` when `n` is invertible in `B`.

This file also records the effect of the differential of `SL₂ ⟶ PGL₂`
(`TauCeti.SpecialLinear.conjugationMap 2 R`) on the standard `sl₂` triple in `Lie(SL₂)`.
When `2 ≠ 0` in the base ring, the Cartan element `E₀₀ - E₁₁` maps non-trivially into
`Lie(PGL₂)`, so the standard `sl₂` triple pushes forward to an `sl₂` triple in `Lie(PGL₂)`
(`TauCeti.SpecialLinear.isSl2Triple_derivationCompLieHom_conjugationMap`).

## Main declarations

* `TauCeti.SpecialLinear.derivationComp_conjugationMap`: the differential of `SLₙ → PGLₙ` in terms
  of matrices.
* `TauCeti.SpecialLinear.derivationComp_conjugationMap_bijective`: it is bijective when `n` is
  invertible.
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

/-- **The differential of `SLₙ → PGLₙ` is bijective** on `B`-valued tangent vectors when `n` is
invertible in `B`: every matrix differs by a unique scalar from a matrix of trace zero. -/
theorem derivationComp_conjugationMap_bijective (hn : IsUnit (n : B)) :
    Function.Bijective (derivationComp (B := B) (conjugationMap n R).hom) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun d hd ↦ ?_
    rw [derivationComp_conjugationMap, ← map_zero (ProjectiveGeneralLinear.tangentOfMatrix n),
      ProjectiveGeneralLinear.tangentOfMatrix_eq_iff] at hd
    obtain ⟨c, hc⟩ := hd
    rw [zero_add] at hc
    have htr : Matrix.trace (tangentLieEquivSl n d : Matrix (Fin n) (Fin n) B) = 0 :=
      LieAlgebra.SpecialLinear.mem_sl_iff.mp (tangentLieEquivSl n d).property
    rw [hc, Matrix.scalar_apply, Matrix.trace_diagonal, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hn.mul_right_eq_zero] at htr
    exact (EmbeddingLike.map_eq_zero_iff (f := tangentLieEquivSl n)).mp <|
      Subtype.ext (by rw [hc, htr, map_zero, ZeroMemClass.coe_zero])
  · intro d
    obtain ⟨A, rfl⟩ := ProjectiveGeneralLinear.tangentOfMatrix_surjective n d
    obtain ⟨c, hc⟩ := hn.dvd (a := Matrix.trace A)
    have htr : A - Matrix.scalar (Fin n) c ∈ LieAlgebra.SpecialLinear.sl (Fin n) B := by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_sub, Matrix.scalar_apply,
        Matrix.trace_diagonal, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← hc, sub_self]
    refine ⟨(tangentLieEquivSl n).symm ⟨_, htr⟩, ?_⟩
    rw [derivationComp_conjugationMap, LieEquiv.apply_symm_apply,
      ProjectiveGeneralLinear.tangentOfMatrix_eq_iff]
    exact ⟨-c, (sub_eq_add_neg _ _).trans (congrArg _ (map_neg _ c).symm)⟩

end Matrix

variable (R : Type u) [CommRing R] [NeZero (2 : R)]

/-- The differential of `SL₂ ⟶ PGL₂` does not annihilate the standard Cartan element
`E₀₀ - E₁₁` when `2 ≠ 0` in `R`. -/
theorem derivationCompLieHom_conjugationMap_two_ne_zero :
    derivationCompLieHom (B := R) (conjugationMap 2 R).hom ((tangentLieEquivSl (R := R)
      (B := R) 2).symm (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)) ≠ 0 := by
  intro h0
  have hd := congrArg (ProjectiveGeneralLinear.tangentEnd 2) h0
  rw [map_zero, derivationCompLieHom_apply, derivationComp_conjugationMap,
    LieEquiv.apply_symm_apply, ProjectiveGeneralLinear.tangentEnd_tangentOfMatrix] at hd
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
