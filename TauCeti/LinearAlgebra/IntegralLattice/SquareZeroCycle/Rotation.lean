/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.WeightedPairing

/-!
# Displacements of isometries rotating a square-zero cycle

For an isometry rotating the components by `k` and translating the cycle orthogonal by
a functional `f`, the class of `g(e) - e` for any degree-one vector `e` maps to `(f, k)`
under the joint negative and weighted pairing. This gives one inclusion in the image
description of the translation group without requiring the ambient lattice to be unimodular.
-/

public section

open Submodule
namespace TauCeti.IntegralLattice.SquareZeroCycle

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)

/-- An isometry rotating the components fixes their sum. -/
theorem carrierEquiv_nullClass_of_rotation (g : Isometry L L) {k : ZMod n}
    (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) :
    g.carrierEquiv C.nullClass = C.nullClass := by
  simp only [C.nullClass_def, map_sum, hg]
  exact Equiv.sum_comp (Equiv.addRight k) C.comp

/-- The displacement under a rotation is perpendicular to the null class. -/
theorem sub_mem_nullOrthogonal_of_rotation (g : Isometry L L) {k : ZMod n}
    (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) (x : L) :
    g.carrierEquiv x - x ∈ P := by
  rw [← C.nullOrthogonal_def, mem_nullOrthogonal_iff, map_sub, LinearMap.sub_apply, sub_eq_zero]
  simpa only [C.carrierEquiv_nullClass_of_rotation g hg] using
    g.carrierEquiv_map_integralForm x C.nullClass

/-- Rotating the components translates the first moment of the intersection numbers by the
rotation index times the intersection with the null class. -/
theorem sum_mul_integralForm_of_rotation (g : Isometry L L) {k : ZMod n}
    (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) (x : L) :
    ∑ i : ZMod n, i * (L.integralForm (C.comp i) (g.carrierEquiv x) : ZMod n) =
      (∑ i : ZMod n, i * (L.integralForm (C.comp i) x : ZMod n)) +
        k * (L.integralForm C.nullClass x : ZMod n) := by
  rw [← Equiv.sum_comp (Equiv.addRight k)]
  simp only [Equiv.coe_addRight, ← hg, g.carrierEquiv_map_integralForm, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, C.nullClass_def, map_sum, LinearMap.sum_apply,
    Int.cast_sum]

/-- The weighted pairing of the displacement equals the rotation index times the degree. -/
theorem weightedPairing_displacement (g : Isometry L L) {k : ZMod n}
    (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) (e : L) :
    C.weightedPairing (L.isotropicQuotientMap C.nullClass ⟨g.carrierEquiv e - e,
      C.sub_mem_nullOrthogonal_of_rotation g hg e⟩) =
        k * (L.integralForm C.nullClass e : ZMod n) := by
  rw [weightedPairing_apply]
  simp only [isotropicQuotientComp_def, IntegralLattice.isotropicQuotientMap,
    integralForm_restrictRadicalQuotientMap, coe_nullOrthogonalComp, map_sub, Int.cast_sub,
    mul_sub, Finset.sum_sub_distrib, C.sum_mul_integralForm_of_rotation g hg, add_sub_cancel_left]

/-- For an isometry translating the cycle orthogonal, the displacement of any degree-one
class represents both the translation functional and the rotation index. -/
theorem negPairingOnOrthogonalProdWeightedPairing_displacement (g : Isometry L L)
    {k : ZMod n} (hg : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k))
    (f : Module.Dual ℤ C.isotropicQuotientOrthogonal)
    (hf : ∀ x : P, ∀ hx : (x : L) ∈ C.cycleOrthogonal,
      g.carrierEquiv x = (x : L) +
        f ⟨L.isotropicQuotientMap C.nullClass x, by
          rw [C.isotropicQuotientOrthogonal_eq_map]
          exact ⟨x, hx, rfl⟩⟩ • C.nullClass)
    (e : L) (he : L.integralForm e C.nullClass = 1) :
    C.negPairingOnOrthogonalProdWeightedPairing
      (L.isotropicQuotientMap C.nullClass ⟨g.carrierEquiv e - e,
        C.sub_mem_nullOrthogonal_of_rotation g hg e⟩) = (f, k) := by
  rw [negPairingOnOrthogonalProdWeightedPairing_apply, C.weightedPairing_displacement g hg,
    L.isSymm_integralForm.eq C.nullClass, he, Int.cast_one, mul_one]
  congr 1
  apply LinearMap.ext
  rintro ⟨y, hy⟩
  rw [C.isotropicQuotientOrthogonal_eq_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have h := g.carrierEquiv_map_integralForm e x
  have hδ : L.integralForm (g.carrierEquiv e) C.nullClass = 1 := by
    simpa only [C.carrierEquiv_nullClass_of_rotation g hg, he] using
      g.carrierEquiv_map_integralForm e C.nullClass
  rw [hf x hx, map_add, map_zsmul, hδ, zsmul_eq_mul, mul_one] at h
  rw [negPairingOnOrthogonal_apply]
  simp only [isotropicQuotientMap, integralForm_restrictRadicalQuotientMap,
    map_sub, LinearMap.sub_apply, neg_sub]
  exact sub_eq_of_eq_add' h.symm

end TauCeti.IntegralLattice.SquareZeroCycle
