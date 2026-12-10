/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.LinearAlgebra.Matrix.Determinant.LeftKernel

/-!
# Bounding the norm of meeting places by a pairing minor

A relation among reduced row covectors with a nonzero selected coefficient gives a singular
selected pairing minor when the tester annihilates the other rows after reduction. Passing from
these local singularities to the generalized index bounds the product of the residue norms.

This is the determinant step of `New.Filling.meetNorm_le_genIndex_det` in
`grh/src/New/Spanning/Unfolding/Climbing.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E]

/-- The product of residue norms at places with a relation among the reduced row covectors is
bounded by the generalized index of the selected pairing determinant. Each relation must have a
nonzero coefficient on a selected row, and the tester must annihilate the other rows after
reduction at each place in `S`. -/
theorem prod_absNorm_le_genIndex_det_of_row_relations
    {ι κ j : Type*} [Fintype ι] [Fintype κ] [Fintype j] [DecidableEq j]
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (A : Matrix ι κ (integralAdeles (𝓞 E) E)) (B : Matrix κ j (integralAdeles (𝓞 E) E))
    (e : j ↪ ι)
    (hB : ∀ v ∈ S, ∀ i ∉ Set.range e, ∀ k, (A * B) i k ∈ completedIdeal E v.asIdeal)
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
        refine det_submatrix_eq_zero_of_vecMul_eq_zero e
          (by rw [← vecMul_vecMul, hx, zero_vecMul]) hxe fun i hi k ↦ ?_
        rw [← Matrix.map_mul (f := ρ), Matrix.map_apply,
          Ideal.Quotient.eq_zero_iff_mem.mpr (hB v hv i hi k), mul_zero]
  simpa only [I, map_prod, Nat.cast_prod] using
    absNorm_le_genIndex_of_mem_completedIdeal hunit hmem

end TauCeti
