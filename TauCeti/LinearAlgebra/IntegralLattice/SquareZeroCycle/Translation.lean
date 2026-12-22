/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.CyclicShift
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.WeightedPairing

/-!
# Realizing translations by isometries rotating a square-zero cycle

Choose a vector pairing to one with the null class. For each even vector of the isotropic
quotient, correct its pairings with the components by adding a vector of the cycle lattice.
The weighted pairing gives exactly the rotation for which the correction exists. A lift of
the corrected vector defines an Eichler transvection, which after the cyclic shift gives the
desired rotation without changing the prescribed translation on the cycle orthogonal.
-/

public section

open Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n]

/-- The projected components span an even sublattice, including in lengths one and two. -/
theorem isotropicQuotientCycle_le_evenSubmodule
    (C : SquareZeroCycle L n) :
    C.isotropicQuotientCycle ≤ (L.isotropicQuotient C.nullClass).evenSubmodule := by
  rw [C.isotropicQuotientCycle_eq_span, span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_evenSubmodule_iff, integralNorm_apply,
    C.integralForm_isotropicQuotientComp, C.integralForm_comp]
  have h : i = i - 1 ↔ i = i + 1 := by rw [eq_sub_iff_add_eq, eq_comm]
  simp only [h, ↓reduceIte]
  split <;> norm_num

namespace Splitting

variable {C : SquareZeroCycle L n} (S : C.Splitting)

local notation "E" => L.isotropicQuotient C.nullClass
local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)

/-- The first moment of the difference of the component coefficients and their rotation. -/
theorem sum_mul_compCoeff_sub (k : ZMod n) :
    ∑ i : ZMod n, i * ((S.compCoeff (i - k) - S.compCoeff i : ℤ) : ZMod n) = k := by
  simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun i ↦ i * (S.compCoeff (i - k) : ZMod n))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Int.cast_sum, S.sum_compCoeff, Int.cast_one, mul_one, add_sub_cancel_left]

/-- Correct a class modulo the cycle lattice so its pairings realize the required rotation. -/
theorem exists_add_mem_isotropicQuotientCycle_of_weightedPairing (w : E) :
    ∃ u ∈ C.isotropicQuotientCycle, ∀ j : ZMod n,
      (E).integralForm (C.isotropicQuotientComp j) (w + u) =
        S.compCoeff (j - C.weightedPairing w) - S.compCoeff j := by
  let v (j : ZMod n) := S.compCoeff (j - C.weightedPairing w) - S.compCoeff j -
    (E).integralForm (C.isotropicQuotientComp j) w
  have hs : ∑ j, v j = 0 := by
    simp only [v, Finset.sum_sub_distrib, ← LinearMap.sum_apply, ← map_sum,
      C.sum_isotropicQuotientComp, map_zero, LinearMap.zero_apply, sub_zero, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.subRight (C.weightedPairing w)) S.compCoeff
  have hm : ∑ j, j * (v j : ZMod n) = 0 := by
    unfold v
    simp_rw [Int.cast_sub _ ((E).integralForm _ w), mul_sub]
    rw [Finset.sum_sub_distrib, S.sum_mul_compCoeff_sub, ← C.weightedPairing_apply, sub_self]
  obtain ⟨u, hu, h⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hs hm
  exact ⟨u, hu, fun j ↦ by rw [map_add, h]; exact add_sub_cancel _ _⟩

/-- Each even class in the isotropic quotient yields a cycle rotation and a translation
on the cycle orthogonal, with parameters given by the two pairings. -/
theorem exists_eichlerTransvection_mul_cyclicShiftHom (w : E) (hw : Even ((E).integralNorm w)) :
    ∃ t : L.evenOrthogonal C.nullClass,
      let g := eichlerTransvection C.integralNorm_nullClass t *
        S.cyclicShiftHom (.ofAdd (C.weightedPairing w))
      (∀ i, g.carrierEquiv (C.comp i) = C.comp (i + C.weightedPairing w)) ∧
      ∀ x : P, (x : L) ∈ C.cycleOrthogonal →
        g.carrierEquiv x = (x : L) -
          (E).integralForm w (L.isotropicQuotientMap C.nullClass x) • C.nullClass := by
  obtain ⟨u, hu, h⟩ := S.exists_add_mem_isotropicQuotientCycle_of_weightedPairing w
  obtain ⟨v, hv⟩ := L.restrictRadicalQuotientMap_surjective P (w + u)
  have he : Even (L.integralNorm (v : L)) := by
    have hh := (E).even_integralNorm_add hw
      (((E).mem_evenSubmodule_iff u).mp (C.isotropicQuotientCycle_le_evenSubmodule hu))
    rw [← hv] at hh
    rwa [integralNorm_apply, integralForm_restrictRadicalQuotientMap, ← integralNorm_apply] at hh
  have hvδ : L.integralForm C.nullClass v = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp v.property) _ (mem_span_singleton_self _)
  let t : L.evenOrthogonal C.nullClass := ⟨v, mem_evenOrthogonal_iff.mpr ⟨hvδ, he⟩⟩
  refine ⟨t, ?_, ?_⟩
  · rw [S.eichlerTransvection_mul_cyclicShiftHom_comp_iff]
    intro j
    have hj := h j
    rw [← hv, C.isotropicQuotientComp_def, integralForm_restrictRadicalQuotientMap,
      C.coe_nullOrthogonalComp, S.comp_eq_projOrthogonal_add j,
      map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, hvδ, smul_zero, add_zero] at hj
    exact hj
  · intro x hx
    rw [Isometry.carrierEquiv_mul_apply, S.cyclicShiftHom_carrierEquiv_of_mem_cycleOrthogonal _ hx,
      eichlerTransvection_carrierEquiv_of_mem_orthogonal _ _ x.property]
    have hx' : L.isotropicQuotientMap C.nullClass x ∈ C.isotropicQuotientOrthogonal := by
      rw [C.isotropicQuotientOrthogonal_eq_map]
      exact ⟨x, hx, rfl⟩
    rw [C.isotropicQuotientOrthogonal_eq_orthogonal] at hx'
    have hzero := LinearMap.BilinForm.mem_orthogonal_iff.mp hx' _ hu
    have heq := congrArg (fun y ↦ (E).integralForm y (L.isotropicQuotientMap C.nullClass x)) hv
    simp only [isotropicQuotientMap, integralForm_restrictRadicalQuotientMap, map_add,
      LinearMap.add_apply, hzero, add_zero] at heq
    rw [← heq, L.isSymm_integralForm.eq (x : L)]

end Splitting

end TauCeti.IntegralLattice.SquareZeroCycle
