/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PairingMinor
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice

/-!
# Bounding the norm of meeting places by a Hermitian pairing minor

When two Bessel frames meet modulo a finite place and the relation reaches their final
coordinates, conjugate the whole Hermitian pairing and reduce it at that place. If the reduced
pairing vanishes on the other rows, its final-row minor is singular. Passing from the local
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

/-- Over a CM field, relations on the reduced columns of a frame matrix bound the product of
residue norms by the generalized index of the selected Hermitian pairing determinant. The
relations must have a nonzero coefficient on a selected column, and the conjugated pairing must
vanish on the other frame columns after reduction at each place in `S`. For a pair of Bessel
frames, `e` selects their two final columns and `B` is the Hermitian matrix times the matrix of
test vectors. -/
theorem prod_absNorm_le_genIndex_det_conjTranspose_mul_of_column_relations [IsCMField E]
    {ι κ j : Type*} [Fintype ι] [Fintype κ] [Fintype j] [DecidableEq j]
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (F : Matrix κ ι (integralAdeles (𝓞 E) E)) (B : Matrix κ j (integralAdeles (𝓞 E) E))
    (e : j ↪ ι)
    (hB : ∀ v ∈ S, ∀ i ∉ Set.range e, ∀ k, star ((Fᴴ * B) i k) ∈ completedIdeal E v.asIdeal)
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
  have hvanish v (hv : v ∈ S) i (hi : i ∉ Set.range e) k :
      (Fᵀ * B.map σ) i k ∈ completedIdeal E v.asIdeal := by
    simpa only [← hprod, Matrix.map_apply, σ, starRingEnd_apply] using hB v hv i hi k
  have hbnd := prod_absNorm_le_genIndex_det_of_row_relations S Fᵀ (B.map σ) e hvanish hunit'
    (fun v hv ↦ by
      obtain ⟨x, hx, hxe⟩ := hrel v hv
      exact ⟨x, by rwa [transpose_map, vecMul_transpose], hxe⟩)
  simpa only [hdet, coe_star_integralAdeles, genIndex_star] using hbnd

end TauCeti
