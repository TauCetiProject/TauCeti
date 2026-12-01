/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.LinearAlgebra.Matrix.Determinant.LeftKernel
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice

/-!
# Bounding the norm of meeting places by a pairing minor

When two Bessel frames meet modulo a finite place and the relation reaches their final
coordinates, pairing with integral test vectors that annihilate the other rows gives a
singular final-row minor at the conjugate place. Equivalently, one can conjugate the whole
pairing matrix, so the resulting singularity is at the original place. Passing from the local
singularities to the generalized index bounds the product of the meeting residue norms.

This is the determinant step of `New.Filling.meetNorm_le_genIndex_det` in
`grh/src/New/Spanning/Unfolding/Climbing.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  NumberField.FiniteAdeleRing NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

/-- The product of residue norms at places with a relation among the reduced row covectors is
bounded by the generalized index of the selected pairing determinant. Each relation must have a
nonzero coefficient on a selected row, and the tester must annihilate the other rows. -/
theorem prod_absNorm_le_genIndex_det_of_row_relations
    {ι κ j : Type*} [Fintype ι] [Fintype κ] [Fintype j] [DecidableEq j]
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (A : Matrix ι κ (integralAdeles (𝓞 E) E)) (B : Matrix κ j (integralAdeles (𝓞 E) E))
    (e : j ↪ ι) (hB : ∀ i ∉ Set.range e, ∀ k, (A * B) i k = 0)
    (hunit : IsUnit (((A * B).submatrix e id).det : 𝔸ᶠ[E]))
    (hrel : ∀ v ∈ S, ∃ x : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E v.asIdeal,
      x ᵥ* A.map (Ideal.Quotient.mk (completedIdeal E v.asIdeal)) = 0 ∧ x ∘ e ≠ 0) :
    (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℚ)) ≤
      genIndex E ((A * B).submatrix e id).det := by
  classical
  let I := ∏ v ∈ S, v.asIdeal
  have hcoprime : (S : Set (HeightOneSpectrum (𝓞 E))).Pairwise
      (Function.onFun IsCoprime HeightOneSpectrum.asIdeal) := fun v _ w _ hvw ↦
    Ideal.isCoprime_of_isMaximal (HeightOneSpectrum.asIdeal_injective.ne hvw)
  have hmem : ((A * B).submatrix e id).det ∈ completedIdeal E I := by
    rw [completedIdeal_prod_eq_iInf E hcoprime (s := S)]
    refine Ideal.mem_iInf.mpr fun v ↦ Ideal.mem_iInf.mpr fun hv ↦ ?_
    let ρ := Ideal.Quotient.mk (completedIdeal E v.asIdeal)
    let : IsDomain (integralAdeles (𝓞 E) E ⧸ completedIdeal E v.asIdeal) :=
      (quotientEquivQuotientCompletedIdeal E v.ne_bot).symm.toMulEquiv.isDomain _
    obtain ⟨x, hx, hxe⟩ := hrel v hv
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      ρ ((A * B).submatrix e id).det = ((A.map ρ * B.map ρ).submatrix e id).det := by
        rw [ρ.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, Matrix.map_mul (f := ρ)]
      _ = 0 := by
        refine det_submatrix_mul_eq_zero_of_vecMul_eq_zero e hx hxe fun i hi k ↦ ?_
        rw [← Matrix.map_mul (f := ρ), Matrix.map_apply, hB i hi k, map_zero]
  simpa only [I, map_prod, Nat.cast_prod] using
    absNorm_le_genIndex_of_mem_completedIdeal hunit hmem

/-- Over a CM field, relations on the reduced columns of a frame matrix bound the product of
residue norms by the generalized index of the selected Hermitian pairing determinant. The
relations must have a nonzero coefficient on a selected column, and the pairing must vanish on
all other frame columns. For a pair of Bessel frames, `e` selects their two final columns and
`B` is the Hermitian matrix times the matrix of test vectors. -/
theorem prod_absNorm_le_genIndex_det_conjTranspose_mul_of_column_relations [IsCMField E]
    {ι κ j : Type*} [Fintype ι] [Fintype κ] [Fintype j] [DecidableEq j]
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (F : Matrix κ ι (integralAdeles (𝓞 E) E)) (B : Matrix κ j (integralAdeles (𝓞 E) E))
    (e : j ↪ ι) (hB : ∀ i ∉ Set.range e, ∀ k, (Fᴴ * B) i k = 0)
    (hunit : IsUnit (((Fᴴ * B).submatrix e id).det : 𝔸ᶠ[E]))
    (hrel : ∀ v ∈ S, ∃ x : ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E v.asIdeal,
      F.map (Ideal.Quotient.mk (completedIdeal E v.asIdeal)) *ᵥ x = 0 ∧ x ∘ e ≠ 0) :
    (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℚ)) ≤ genIndex E ((Fᴴ * B).submatrix e id).det := by
  let σ := starRingEnd (integralAdeles (𝓞 E) E)
  have hprod : (Fᴴ * B).map σ = Fᵀ * B.map σ := by
    rw [Matrix.map_mul]
    congr 1
    exact Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, conjTranspose_apply, transpose_apply, σ,
        starRingEnd_apply, star_star]
  have hdet : ((Fᵀ * B.map σ).submatrix e id).det = star ((Fᴴ * B).submatrix e id).det := by
    rw [← hprod, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact starRingEnd_apply _
  have hunit' : IsUnit (((Fᵀ * B.map σ).submatrix e id).det : 𝔸ᶠ[E]) := by
    rwa [hdet, coe_star_integralAdeles, isUnit_star]
  have hvanish (i) (hi : i ∉ Set.range e) (k) : (Fᵀ * B.map σ) i k = 0 := by
    rw [← hprod, Matrix.map_apply, hB i hi k, map_zero]
  have hbnd := prod_absNorm_le_genIndex_det_of_row_relations S Fᵀ (B.map σ) e hvanish hunit'
    (fun v hv ↦ by
      obtain ⟨x, hx, hxe⟩ := hrel v hv
      exact ⟨x, by rwa [transpose_map, vecMul_transpose], hxe⟩)
  simpa only [hdet, coe_star_integralAdeles, genIndex_star] using hbnd

end TauCeti
