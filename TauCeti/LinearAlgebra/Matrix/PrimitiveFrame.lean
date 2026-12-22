/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Primitive matrix frames over discrete valuation rings

A frame over a discrete valuation ring is split if its extension to the fraction field
reflects integrality. The key is that a nonzero kernel vector in the residue field lifts
to a vector that is nonintegral after division by a uniformizer, even though its image
remains integral.
-/

public section

namespace Matrix

open IsLocalRing

/-- Over a discrete valuation ring, a matrix that reflects integrality of vectors in the
fraction field has a left inverse over the ring. -/
theorem exists_mul_eq_one_of_reflects_integrality {R K m n : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n R)
    (hA : ∀ v : n → K, (∀ i, (A.map (algebraMap R K) *ᵥ v) i ∈ Set.range (algebraMap R K)) →
      ∀ j, v j ∈ Set.range (algebraMap R K)) :
    ∃ B : Matrix n m R, B * A = 1 := by
  let r := residue R
  let ϖ := Submodule.IsPrincipal.generator (maximalIdeal R)
  have hspan : Ideal.span {ϖ} = maximalIdeal R := Ideal.span_singleton_generator _
  have hϖ : ϖ ≠ 0 := by
    intro h
    exact IsDiscreteValuationRing.not_a_field R (by simpa [h] using hspan.symm)
  have hϖr : r ϖ = 0 := (residue_eq_zero_iff _).2 (hspan ▸ Ideal.mem_span_singleton_self _)
  have hk : ∀ v : n → ResidueField R, A.map r *ᵥ v = 0 → v = 0 := by
    intro v hv
    choose u hu using fun j ↦ residue_surjective (v j)
    have hd (i : m) : ϖ ∣ (A *ᵥ u) i := by
      rw [← Ideal.mem_span_singleton, hspan, ← residue_eq_zero_iff, RingHom.map_mulVec]
      simpa only [Function.comp_def, hu, Pi.zero_apply] using congrFun hv i
    have ha : algebraMap R K ϖ ≠ 0 := by
      simpa only [map_zero] using (IsFractionRing.injective R K).ne hϖ
    have hint := hA ((algebraMap R K ϖ)⁻¹ • (algebraMap R K ∘ u)) (fun i ↦ by
      obtain ⟨b, hb⟩ := hd i
      refine ⟨b, ?_⟩
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hb, map_mul]
      field_simp)
    ext j
    obtain ⟨z, hz⟩ := hint j
    have hzu : algebraMap R K (ϖ * z) = algebraMap R K (u j) := by
      rw [map_mul, hz, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      field_simp
    rw [← hu j, ← IsFractionRing.injective R K hzu, map_mul, hϖr, zero_mul, Pi.zero_apply]
  have hi : Function.Injective (Matrix.mulVecLin (A.map r)) :=
    (LinearMap.ker_eq_bot).mp <| LinearMap.ker_eq_bot'.mpr hk
  obtain ⟨C, hC⟩ := exists_mul_eq_one_of_linearIndependent_col (mulVec_injective_iff.mp hi)
  choose b hb using fun i j ↦ residue_surjective (C i j)
  let B : Matrix n m R := of b
  have hB' : B.map r = C := ext hb
  have hBA : (B * A).map r = 1 := by rw [Matrix.map_mul, hB', hC]
  have hdet : IsUnit (B * A).det := (residue_ne_zero_iff_isUnit _).mp (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hBA, det_one]
    exact one_ne_zero)
  exact ⟨(B * A)⁻¹ * B, by rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet]⟩

end Matrix
