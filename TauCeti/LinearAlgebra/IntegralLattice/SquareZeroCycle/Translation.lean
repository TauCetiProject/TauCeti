/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.ZMod.Torsor
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.CyclicShift
public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.WeightedPairing

/-!
# Realizing translations by isometries rotating a square-zero cycle

Given `S : C.Splitting`, each even class `w` of the isotropic quotient gives an isometry
rotating the components by `k = C.weightedPairing w` and translating the cycle orthogonal
by the negative pairing with `w`. The isometry has the form
`eichlerTransvection t * S.cyclicShiftHom (.ofAdd k)`.

## Main statements

* `Splitting.exists_eichlerTransvection_mul_cyclicShiftHom` constructs the isometry by
  correcting a lift of `w` modulo the cycle lattice before applying a transvection.
-/

public section

open Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n]

variable (C : SquareZeroCycle L n)

local notation "E" => L.isotropicQuotient C.nullClass
local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)

/-- For any `w`, even or odd, there is a correction `u` in the projected cycle lattice with
`Dbar_j · (w + u) = d_{j-k} - d_j` for `k = C.weightedPairing w` and `∑ d = 1` modulo `n`. -/
theorem exists_mem_isotropicQuotientCycle_integralForm_add_eq
    (d : ZMod n → ℤ) (hd : ((∑ j, d j : ℤ) : ZMod n) = 1) (w : E) :
    ∃ u ∈ C.isotropicQuotientCycle, ∀ j : ZMod n,
      (E).integralForm (C.isotropicQuotientComp j) (w + u) =
        d (j - C.weightedPairing w) - d j := by
  let v (j : ZMod n) := d (j - C.weightedPairing w) - d j -
    (E).integralForm (C.isotropicQuotientComp j) w
  have hs : ∑ j, v j = 0 := by
    simp only [v, Finset.sum_sub_distrib, ← LinearMap.sum_apply, ← map_sum,
      C.sum_isotropicQuotientComp, map_zero, LinearMap.zero_apply, sub_zero, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.subRight (C.weightedPairing w)) d
  have hm : ∑ j, j * (v j : ZMod n) = 0 := by
    unfold v
    simp_rw [Int.cast_sub _ ((E).integralForm _ w), mul_sub]
    simp_rw [Int.cast_sub]
    rw [Finset.sum_sub_distrib, sum_mul_sub_shift (fun j ↦ (d j : ZMod n)), ← Int.cast_sum,
      hd, mul_one,
      ← C.weightedPairing_apply, sub_self]
  obtain ⟨u, hu, h⟩ := C.exists_mem_isotropicQuotientCycle_integralForm_eq v hs hm
  exact ⟨u, hu, fun j ↦ by rw [map_add, h]; exact add_sub_cancel _ _⟩

namespace Splitting

variable {C} (S : C.Splitting)

/-- The pairing of two quotient classes is unchanged by projecting the first lift
onto the orthogonal summand of the splitting. -/
theorem integralForm_isotropicQuotientMap_eq_projOrthogonal (x v : P) :
    (E).integralForm (L.isotropicQuotientMap C.nullClass x) (L.isotropicQuotientMap C.nullClass v) =
      L.integralForm (S.projOrthogonal x : L) v := by
  have hv : L.integralForm C.nullClass v = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp v.property) _ (mem_span_singleton_self _)
  have hx : L.integralForm C.nullClass x = 0 :=
    (LinearMap.BilinForm.mem_orthogonal_iff.mp x.property) _ (mem_span_singleton_self _)
  rw [S.coe_projOrthogonal, integralForm_restrictRadicalQuotientMap]
  simp [hx, hv]

/-- For an even class `w` and `k = C.weightedPairing w`, there is a direction `t` for which
`eichlerTransvection t * S.cyclicShiftHom k` sends `D_i` to `D_{i+k}` and acts on the cycle
orthogonal by `x ↦ x - (w · xbar) δ`. -/
theorem exists_eichlerTransvection_mul_cyclicShiftHom (w : E) (hw : Even ((E).integralNorm w)) :
    ∃ t : L.evenOrthogonal C.nullClass,
      let g := eichlerTransvection C.integralNorm_nullClass t *
        S.cyclicShiftHom (.ofAdd (C.weightedPairing w))
      (∀ i, g.carrierEquiv (C.comp i) = C.comp (i + C.weightedPairing w)) ∧
      ∀ x : P, (x : L) ∈ C.cycleOrthogonal →
        g.carrierEquiv x = (x : L) -
          (E).integralForm w (L.isotropicQuotientMap C.nullClass x) • C.nullClass := by
  obtain ⟨u, hu, h⟩ :=
    C.exists_mem_isotropicQuotientCycle_integralForm_add_eq S.compCoeff
      (by simp [S.sum_compCoeff]) w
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
    rw [← hv, C.isotropicQuotientComp_def,
      S.integralForm_isotropicQuotientMap_eq_projOrthogonal, C.coe_nullOrthogonalComp] at hj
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
